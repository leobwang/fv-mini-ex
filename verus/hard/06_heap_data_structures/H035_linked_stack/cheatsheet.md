# H035 · Linked stack: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `Vec` and
its view `v@`, `spec fn` (also recursive, with `decreases`), `Seq` and `seq![..]`, `&mut` parameters
with `old(..)`/`final(..)`. **New here:** heap lists `Option<Box<Node>>` and their recursive view,
`take()`, `unwrap()` and moving out of a `Box`, a cached field kept equal to the view, one-level
unfolding of a recursive spec fn, `decreases` on recursive exec functions and on loops over a list,
and the "done + left == whole" invariant of a loop that consumes a list.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H035` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing assignment (a relink, the cached length: R1, R2), an invariant (R8), or an `assert` that unfolds one more level (R3) |
| precondition not satisfied, pointing at `x.unwrap()` | the verifier does not know `x is Some` there | a loop guard `x.is_some()` (R7), a `requires`, or an `assert` that unfolds the view of `x` (R3, W1) |
| possible arithmetic underflow/overflow on `self.len + 1` / `- 1` | the cached field is not known to be in range | `well_formed()` in `requires` ties the field to the view, and a bound on the view does the rest (R4) |
| recursive function must have a decreases clause | a recursive exec `fn` has no termination measure | `decreases list_view(*l).len()` (R6) |
| loop must have a decreases clause | a `while` loop has no termination measure | `decreases list_view(cur).len()` (R7) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass, do not give the invariant again | the body's relinking is wrong, or the invariant is not of the "done + left" shape (R8) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met | a `recommends` of a spec fn (e.g. `s.last()` wants `s.len() > 0`) is not known; information, not an error | nothing, or add the fact to the invariant |

In the trees Verus writes, for a `&mut` parameter `c`, `mut_ref_current(old(c))` for `old(c)` (the
value at the start), `mut_ref_future(old(c))` for `final(c)` (the value at the end), and
`mut_ref_current(c)` for the value at that point; `v@` is `v.view()`. `==` between sequences in an
`ensures` is shown as `=~=`: Verus compares them element by element by itself there.

---

## Part 1 · `len`

Statement: return the number of values in the stack, given `well_formed()`: the cached field
`self.len` equals `self@.len()`.

### The cached length

**R1 · a cached field and its predicate** (`size` and `ok()` in the guide, `len` and
`well_formed()` in the exercise). `ok()` in `requires` puts "size == number of keys" in the
**context**. `ok()` in `ensures` adds it to the **goal list**, so every change to the chain needs the
matching change to `size`. Placeholders: `c: &mut Chain`, the moved-out chain `d: Chain`.

| Experiment | Verifier |
|---|---|
| off R1 `old(c).ok(),` | ✗ postcondition `d.ok()` · ✘ `d.ok()` |
| off R1 `c.size = 0;` | ✗ postcondition `final(c).ok()` · ✘ `(mut_ref_future(old(c))).ok()` |

Without the `requires`, nothing says the old `size` counts the keys that `d` now holds. Without the
assignment, `c` has no links but still its old `size`.

## Part 2 · `push`

Statement: put `x` in front: the new view is `seq![x] + old(self)@`, and `well_formed` is kept.
`old(self)@.len() < usize::MAX` leaves room for one more.

### Moving a list out of a `&mut` place

**R2 · `o.take()`** on an `Option` place (a field `self.head`, or `*c` for `c: &mut Option<..>`)
changes the **context**: it returns the old value and leaves `None` behind. It is how you move a
list out of a `&mut` place: a plain `let t = *c;` is a Rust error ("cannot move out of `*c` which is
behind a mutable reference"). Whatever you take, you put a value back yourself. Placeholders:
`c d: &mut Option<Box<Link>>`, swapped through `t`.

| Experiment | Verifier |
|---|---|
| probe `assert(*c is None);` | ✓ known |
| probe `assert(t == *old(c));` | ✓ known |
| off R2 `*c = d.take();` | ✗ postcondition `keys(*final(c)) == keys(*old(d))` |

### The view of a new node

**R3 · one-level unfolding.** A recursive spec fn is unfolded **one level** by itself, at each call
that appears in a goal or a fact: `keys(Some(Box::new(Link { key: a, tail: e })))` becomes
`seq![a] + keys(e)`, and that inner `keys(e)` stays folded. To unfold the next level, make the inner
call appear on its own: an `assert` about `keys(e)` changes the **context**. That is why `push` and
`pop` need no proof code (one level is all they use), and why a deeper look needs a step. Here even
a one-link chain needs it, since `keys(None)` is one level down. Placeholders: `a: u32`,
`e: Option<Box<Link>>` (None).

| Experiment | Verifier |
|---|---|
| probe `assert(keys(Some(Box::new(Link { key: a, tail: e }))) == seq![a] + keys(e));` | ✓ known |
| off R3 `assert(keys(e).len() == 0);` | ✗ postcondition `keys(r) == seq![a]` |

### Arithmetic on the cached field

**R4 · overflow on the cached field.** Exec arithmetic on `size` adds an **overflow** goal to the
goal list. `ok()` turns a bound on the keys (spec code, no overflow) into a bound on `size` (a
`usize`); the exercise's `old(self)@.len() < usize::MAX` plays the bound's part. Placeholders:
`c: &Chain`, the answer `n: usize`.

| Experiment | Verifier |
|---|---|
| off R4 `c.ok(),` | ✗ postcondition `n == keys(c.first).len() + 2` · ✗ overflow `c.size + 2` |
| off R4 `keys(c.first).len() + 2 <= usize::MAX,` | ✗ overflow `c.size + 2` · ✘ `c.size + 2 < 4294967296` · ✘ `c.size + 2 < 18446744073709551616` |

The two `✘` lines are Verus checking both possible sizes of `usize` (32 and 64 bits).

## Part 3 · `pop`

Statement: on an empty stack answer `None` and change nothing; otherwise answer `Some` of the first
value and drop it from the view. `well_formed` is kept.

### Taking a node apart

**R5 · `o.unwrap()` and `*b`.** `unwrap()` adds a **goal**: its precondition `o is Some`.
`let l = *b;` moves the `Link` out of its `Box` `b`, so `l.key` and `l.tail` can be used (and moved)
separately. In `pop`, `match self.head.take() { None => …, Some(node) => … }` gives the `Box`
without an `unwrap`. Placeholders: `c: Option<Box<Link>>`, its first link `l`.

| Experiment | Verifier |
|---|---|
| off R5 `c is Some,` | ✗ precondition `let b = c.unwrap();` · ✗ postcondition `k == keys(c)[0]` |
| probe `assert(keys(c) == seq![l.key] + keys(l.tail));` | ✓ known |
| probe `let b2 = l.tail.unwrap();` | ✗ precondition `let b2 = l.tail.unwrap();` |

The second probe fails for two reasons: nothing says `c` has two links, and `keys(l.tail)` is one
level down (R3).

### Worked combination

**W1 · R2 + R5 + R3 + R1 + R4:** remove the **second** link of a `Chain` with at least two links.
Take the chain (R2), unwrap and unbox the first link (R5). `keys(l.tail)` is one level down, so an
`assert` about it comes before unwrapping it (R3). Relink the first link to the third and lower
`size` (R1); the `- 1` cannot underflow because `ok()` ties `size` to the keys (R4).

| Experiment | Verifier |
|---|---|
| off W1 `old(c).ok(),` | ✗ overflow `c.size = c.size - 1;` · ✗ postcondition `final(c).ok()` · ✘ `0 <= (mut_ref_current(c)).size - 1` |
| off W1 `assert(keys(l.tail).len() > 0);` | ✗ precondition `let b2 = l.tail.unwrap();` · ✗ postcondition `final(c).ok()` |
| off W1 `c.first = Some(Box::new(Link { key: l.key, tail: l2.tail }));` | ✗ postcondition `final(c).ok()` · ✗ postcondition `keys(final(c).first) == keys(old(c).first).remove(1)` |
| off W1 `c.size = c.size - 1;` | ✗ postcondition `final(c).ok()` · ✘ `(mut_ref_future(old(c))).ok()` |

`pop` is the same moves one link earlier: no `assert` is needed there, because it only looks one
level down.

## Part 4 · `to_vec`

Statement: return a `Vec` whose view is the stack's view. No `well_formed` needed. The milestone
`push_all(out, l)` appends the values of the list `l` to `out`.

### A recursive walk by shared reference

**R6 · `decreases` on a recursive exec `fn`.** A recursive exec function adds a **termination**
goal: it needs `decreases e`, and every recursive call must make `e` smaller. Walking a list by
shared reference, `match c { None => …, Some(b) => … &b.tail … }` with `b: &Box<Link>`, the number of
keys left decreases: `keys(b.tail)` is one shorter than `keys(*c)` (one-level unfolding, R3).
Placeholders: `c: &Option<Box<Link>>`, the copy `r`.

| Experiment | Verifier |
|---|---|
| off R6 `decreases keys(*c).len(),` | ✗ termination `fn r6_copy(c: &Option<Box<Link>>)` |

The error points at the function's signature and stops the run: nothing else is verified until
the `decreases` is there.

## Part 5 · `reverse`

Statement: relink the nodes so the view becomes `old(self)@.reverse()`, without a `Vec`;
`well_formed` is kept. The milestones `lemma_reverse_cons` and `lemma_reverse_reverse` are the two
`Seq` facts of the loop step and of the end.

### A loop over an owned list

**R7 · `while cur.is_some()` with `decreases keys(cur).len()`.** In the body `cur is Some` is known,
so `cur.unwrap()` is allowed (R5). The loop adds a **termination** goal to the goal list: every pass
must shrink `keys(cur).len()`, which moving `cur` to its tail does (R3). Placeholders: the owned
list `cur`.

| Experiment | Verifier |
|---|---|
| off R7 `decreases keys(cur).len(),` | ✗ termination `while cur.is_some()` |
| probe `assert(cur is Some);` | ✓ known |

### The invariant of a loop that consumes a list

**R8 · "done + left == whole".** A loop that consumes a list keeps, in its invariant (**goal
list**), the whole as the done part followed by what is left: `whole == done + keys(cur)`. When the
loop ends `keys(cur)` is empty, so the done part is the whole. `old(c)` in an invariant is `c` at the
start of the function, even after `c.take()`. In the exercise the done part is the reversed list,
read back in the original order. Placeholders: `c: &mut Option<Box<Link>>`, the done part `w@`.

| Experiment | Verifier |
|---|---|
| off R8 `keys(*old(c)) == w@ + keys(cur),` | ✗ postcondition `w@ == keys(*old(c))` · ✘ `w.view() =~= keys((mut_ref_current(old(c))))` |
| probe `assert(keys(cur) == Seq::<u32>::empty());` | ✓ known |

### Worked combination

**W2 · R5 + R7 + R8 + R3:** the last key of a non-empty chain, by walking a `Box` `b` to the last
link. Invariant: the chain from `b` on has the same last key as the whole (what is left still
determines the answer). The loop stops when `b.tail` is `None`; `keys(b.tail)` is one level down
from `keys(Some(b))`, so an `assert` says it is empty (R3).

| Experiment | Verifier |
|---|---|
| off W2 `keys(Some(b)).last() == keys(c).last(),` | ✗ postcondition `k == keys(c).last()` |
| off W2 `assert(keys(b.tail).len() == 0);` | ✗ postcondition `k == keys(c).last()` |

The exercise's loop has W2's shape with R8's invariant: one node moves from `cur` to the front of
`rev` per pass, and both views unfold one level by themselves.

## Traps

- **`old(self)` and `final(self)` in `ensures`.** In an `ensures` of a `&mut self` method, write
  `old(self)@` for the view at the start and `final(self)@` for the view at the end; inside the body
  and in a loop invariant, `old(self)` is still the start, even after `self.head.take()`.
- **`self.len` must stay equal to the view's length** (R1). Every method that relinks the list
  updates `len` too, or `final(self).well_formed()` fails.
- **`take()` leaves `None` behind** (R2). Forgetting to put the rest back gives "postcondition not
  satisfied" on `well_formed` and on the view clause at once.
- **`*node` moves the node out of its `Box`** (R5): use `n.val` and `n.next` afterwards, not
  `node.val` after the move.
- **Recursive exec code and loops need `decreases`** (R6, R7). The error ("must have a decreases
  clause") stops the whole run; the measure is the length of the view of what is left.
- **One level of unfolding only** (R3). `push`, `pop` and the reverse loop never look deeper, so
  they need no `assert`. If you write code that looks two links ahead (W1), assert something about
  the inner list first.
- **The two reverse lemmas are optional at this vstd version.** `Seq::reverse` is defined element by
  element, and the verifier proves both milestones with empty bodies and the loop without calling
  them. They state the step precisely; call them if your own loop needs the fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the cached length is right | `requires self.well_formed()`, then use `self.len`; update it on every relink | R1 |
| move a list out of a `&mut` field | `let h = self.head.take();` (the field becomes `None`) | R2 |
| the view of a new front node | nothing: `list_view(Some(Box::new(Node { val: x, next: h })))` unfolds one level by itself | R3 |
| unfold one level deeper | `assert(keys(inner).len() > 0);` (any fact about the inner call) | R3 |
| `len + 1` / `len - 1` cannot overflow | `well_formed()` in `requires` plus a bound on the view | R4 |
| take the first node apart | `let b = o.unwrap(); let n = *b;` (`unwrap` needs `o is Some`) | R5 |
| recursive walk by shared reference | `match l { None => …, Some(b) => … f(&b.next) … }` with `decreases list_view(*l).len()` | R6 |
| loop over an owned list | `while cur.is_some() invariant … decreases list_view(cur).len()` | R7 |
| invariant of a consuming loop | `whole == done + list_view(cur)` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
