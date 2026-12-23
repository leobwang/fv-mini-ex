# M077 · In-order traversal of a BST is sorted: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn` and `spec fn` with `requires`/`ensures`, `assert`, `Seq`
and `Set`, recursive spec fns with `decreases`; Rust enums, `Box` and `match`; `&mut` parameters
with `old`/`final` (M076). **New here:** a `Box` tree with two views of its keys (a `Set` and a
`Seq`), a proof by induction on a tree (`decreases t`, the lemma called on both subtrees), the
three-part split of an in-order sequence, a helper lemma that ties the `Seq` view to the `Set`
view so a `forall` over `Set` membership fires on `Seq` entries, and an exec method that recurses
into both subtrees with one `&mut Vec` accumulator.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M077` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on the frozen `forall\|i: int, j: int\| …` of `lemma_inorder_sorted` | some pair `i < j` is not ordered by what the verifier knows | the missing piece: an induction hypothesis (R1), the helper on a subtree (R4, W1), or the three-part split (R2) |
| postcondition not satisfied, on a forall over `t.inorder()[i]` (your helper) | the indices of `t.inorder()` are not placed in its parts | the three-part split (R2), after the calls on both subtrees (R1) |
| postcondition not satisfied, on `final(out)@ == old(out)@ + self.inorder()` | one of the three pieces is missing or out of order | left subtree, then `out.push(*key)`, then right subtree (R5) |
| precondition not satisfied, at a recursive call, `failed precondition` on a forall over `t.keys().contains(k)` | your helper has a bound over `keys()` in its `requires`; the subtree's keys are not shown to be among `t`'s | state the helper as membership in its `ensures` instead (see Traps) |
| recursive function must have a decreases clause | a recursive `proof fn` or `fn` without `decreases`; reported before verification starts | `decreases t,` (proof fn), `decreases self,` (method) (R1, R5) |
| could not prove termination (at a recursive call) | the call is not on a smaller tree | call on a subtree (`*left`, `left.…`), not on `t` or `self` (R5) |
| mismatched types (E0308) at a call or a push | in a proof fn the subtree is `*left` (the `Box` holds it); in the method, `key` is a `&u64` | `lemma(*left)`, `out.push(*key)` |
| `s =~= t` followed by `datatype is opaque here` | a failed `==` between sequences, compared element by element | look at which piece of the sum is missing |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M077` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M077`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall` (your helper without `#[trigger]`), not an error; only the `verification results:: N verified, M errors` line counts | nothing, or mark the trigger yourself (see Traps) |

In the trees Verus writes a parameter `b` as `old(b)`, `*old(out)` as `mut_ref_current(old(out))`
and `*final(out)` as `mut_ref_future(old(out))`; `.view()` is `@` and `.add(s)` is `+ s`.

---

## Part 1 · `lemma_inorder_sorted`

Statement: a `Tree` is `Leaf` (empty) or `Node { left, key, right }`, a `key: u64` between two
subtrees in `Box`es. `t.keys()` is the `Set` of its keys, `t.inorder()` the `Seq` of its keys read
left to right (`left.inorder() + seq![key] + right.inorder()`). `t.bst()` says that at every node
every key of the left subtree is `< key` and every key of the right subtree is `> key`, as two
`forall`s over `left.keys().contains(k)` and `right.keys().contains(k)`. Prove that in a `bst`,
`t.inorder()[i] < t.inorder()[j]` for all indices `0 <= i < j < t.inorder().len()`. You also
write a helper lemma (outside the spec regions) that connects the two views.

The guide's own tree, used as the placeholder in every entry below: a bush,
`enum Bush { Bare, Fork { lo: Box<Bush>, tag: u32, hi: Box<Bush> } }`. `b.tags()` is the `Set` of its
tags, `b.row()` the tags read from the lowest branch to the highest (`lo.row() + seq![tag] +
hi.row()`), `b.forks()` the number of forks, `b.below(cap)` says every tag is `< cap`, and
`b.peaked()` says every fork's tag is larger than all the tags on its two branches (through
`lo.below(tag)` and `hi.below(tag)`). `row` plays the exercise's `inorder`, `tags` its `keys`,
`lo`/`tag`/`hi` its `left`/`key`/`right`. `peaked` is not `bst`: it compares a fork with its
branches through `below`, not through a `Set`.

### Induction on a tree

**R1 · a proof fn that calls itself on `*lo` and `*hi`, with `decreases b`** changes the
**context**. Each call's `ensures` is the induction hypothesis for that branch, and the verifier then
unfolds `b`'s spec fns one level and finishes. `decreases b` on a datatype value counts a boxed
field (`*lo`) as smaller. In a proof fn the match binds the fields as values, and `*lo` is the
sub-bush (`lo` is its `Box`). When the goal involves both branches, both calls are needed.
Placeholders: `b: Bush`, the goal `b.row().len() == b.forks()`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases b,` | ✗ termination `proof fn r1_row_len(b: Bush)` |
| probe `assert(lo.row().len() == lo.forks());` | ✗ unknown |
| off R1 `r1_row_len(*lo);` | ✗ postcondition `b.row().len() == b.forks()` |
| off R1 `r1_row_len(*hi);` | ✗ postcondition `b.row().len() == b.forks()` |

Without `decreases b,` Verus stops before verifying: "recursive function must have a decreases
clause". The probe sits before the calls: the branch's fact is not known until its call.

### The three-part split

**R2 · `assert(b.row() == lo.row() + seq![tag] + hi.row());`** changes the **context**: the
equation is known, and with it `b.row().len() == lo.row().len() + 1 + hi.row().len()`. A goal that
is a `forall` over the indices `i < b.row().len()` needs that length. The verifier proves the
equation when asked, and knows single entries such as `b.row()[0]` (the probe), yet without the
line the `forall` fails. With it, each `b.row()[i]` is `lo.row()[i]`, `tag` or
`hi.row()[i - lo.row().len() - 1]`, and the branches' `forall`s fire there. Placeholders: `b` with
`b.below(cap)`, the goal `forall|i| … b.row()[i] < cap`.

| Experiment | Verifier |
|---|---|
| probe `assert(lo.row().len() > 0 ==> b.row()[0] < cap);` | ✓ known |
| off R2 `assert(b.row() == lo.row() + seq![tag] + hi.row());` | ✗ postcondition `forall\|i: int\| 0 <= i < b.row().len() ==> #[trigger] b.row()[i] < cap` |

Asserting only the length, `assert(b.row().len() == lo.row().len() + 1 + hi.row().len());`, also
works (measured on the guide and on the exercise). `=~=` in place of `==` works too.

### A forall over a Set fires at `contains`

**R3 · `assert(b.tags().contains(b->tag));`** changes the **context**. A `forall|k| #[trigger]
s.contains(k) ==> P(k)` is used only at terms `s.contains(x)`: `P(x)` is not known for an `x` that no
line puts into such a term. The assert creates the term (membership in a `union`/`insert` is proved
by itself), and the `forall` fires at `b->tag`. R4 creates such terms for every entry of a `Seq`
at once. Placeholders: `b: Bush` with `b is Fork`, `b->tag` its tag (`->` reads a field of a variant).

| Experiment | Verifier |
|---|---|
| probe `assert(b->tag < cap);` | ✗ unknown |
| off R3 `assert(b.tags().contains(b->tag));` | ✗ postcondition `b->tag < cap` |

### A lemma that puts every `Seq` entry into a `Set`

**R4 · a lemma whose `ensures` is `forall|i| … s.contains(#[trigger] q[i])`** changes the
**context** after its call: each term `q[i]` that a later line mentions gets the fact
`s.contains(q[i])`, and with that term a `forall` over `s.contains(k)` (R3) fires at `q[i]`. The
place of the `#[trigger]` decides this. The twin `r4_in_set_wide` states the same fact with the
trigger on the whole `contains(…)` term; no line ever creates that term, so the twin never fires:
the probe, placed after the twin's call, is unknown. Placeholders: a plain `q: Seq<u32>` and
`q.to_set()`, the `Set` of `q`'s entries (vstd); the verifier proves both lemmas from `to_set`'s
definition with empty bodies. The goal is `forall|i| … q[i] < cap`, given `forall|k| #[trigger]
q.to_set().contains(k) ==> k < cap`. In the exercise the `Set` is `keys()`, not a `to_set`, so the
lemma you write needs a proof of its own.

| Experiment | Verifier |
|---|---|
| probe `assert(q[0] < cap);` | ✗ unknown |
| off R4 `r4_in_set(q);` | ✗ postcondition `forall\|i: int\| 0 <= i < q.len() ==> #[trigger] q[i] < cap` |

### Worked combination

**W1 · a second lemma, called on each branch, + R2.** `peaked()` speaks about the branches through
`below(tag)`, a property of the whole branch, and says nothing about the indices of its row. A
lemma about the branch (R2's `r2_below_row`, at `cap = tag`) turns that into a `forall` over the
branch's row entries; the split (R2) then places every index of `b.row()`. There is no induction
here: the facts come from another lemma, not from this lemma's own hypothesis. Placeholders: `b` with
`b.peaked()` and `b is Fork`, the goal `forall|i| … b.row()[i] <= b->tag`.

| Experiment | Verifier |
|---|---|
| probe `assert(lo.row().len() > 0 ==> lo.row()[0] < tag);` | ✗ unknown |
| off W1 `r2_below_row(*lo, tag);` | ✗ postcondition `forall\|i: int\| 0 <= i < b.row().len() ==> #[trigger] b.row()[i] <= b->tag` |
| off W1 `r2_below_row(*hi, tag);` | ✗ postcondition `forall\|i: int\| 0 <= i < b.row().len() ==> #[trigger] b.row()[i] <= b->tag` |
| off W1 `assert(b.row() == lo.row() + seq![tag] + hi.row());` | ✗ postcondition `forall\|i: int\| 0 <= i < b.row().len() ==> #[trigger] b.row()[i] <= b->tag` |

In the exercise the conjuncts of `bst` are `forall`s over `left.keys().contains(k)` (R3), not a
`below`-style property, so the second lemma you need is a different one: it must hand those
`forall`s a `contains` term for each entry of `left.inorder()`, the way R4's lemma does for
`q.to_set()`. You call it next to the induction
hypotheses (R1) and before the split (R2). The induction hypotheses order a pair inside one subtree;
the helper and `bst` order a left entry, `key` and a right entry.

## Part 2 · `append_inorder`

Statement: `self.append_inorder(out)` adds `self`'s keys, in order, to the end of `out`:
`final(out)@ == old(out)@ + self.inorder()`, where `old(out)@` is `out`'s contents at the start
and `final(out)@` at the return.

### Recursion with a `&mut Vec` accumulator

**R5 · an exec method that recurses into both branches with one `&mut Vec`** changes the
**context** at each call: the callee's `ensures` says what it appended, and the `old(out)` it speaks
of is `out` as it stands at that call, not at the start. After `out.push(x)`, `out@` is the previous
`out@` with `x` added at the end (`out@.push(x)` in spec terms). The verifier
regroups the pieces (`+` is associative) to match the `ensures` by itself. A recursive method needs
`decreases self` (the tree itself); a call on a branch (`lo.f(out)`) is on a smaller tree, a call
on `self` is not. In a `match self` on `&self`, the fields are references: `tag: &u32`, so push
`*tag`. Placeholders: `self: &Bush`, `out: &mut Vec<u32>`, `b.pre()` (each fork's tag before its
branches).

| Experiment | Verifier |
|---|---|
| off R5 `decreases self,` | ✗ termination `fn r5_push_pre(&self, out: &mut Vec<u32>)` |
| off R5 `lo.r5_push_pre(out);` | ✗ postcondition `final(out)@ == old(out)@ + self.pre()` |
| probe `assert(out@ == old(out)@ + seq![*tag] + lo.pre());` | ✓ known |
| off R5 `hi.r5_push_pre(out);` | ✗ postcondition `final(out)@ == old(out)@ + self.pre()` |
| probe `self.r5_push_pre(out);` | ✗ termination `self.r5_push_pre(out);` |

Without `decreases self,` Verus stops before verifying: "recursive function must have a decreases
clause". The probe after the first call shows what that call's `ensures` gave: `out` now holds the
old contents, the tag and `lo`'s part.

## Traps

- **State the helper as membership, not as a bound.** A helper such as "if every key of `t` is
  `< c`, every entry of `t.inorder()` is `< c`" puts a `forall` over `t.keys()` in its `requires`.
  Its recursive calls then fail with "precondition not satisfied": the verifier does not show by
  itself that the subtree's keys are among `t`'s. A helper whose `ensures` says where each entry of
  `t.inorder()` lives needs no `requires` and serves both sides of `key`.
- **Trigger the helper's `forall` on the entry `t.inorder()[i]`.** Without `#[trigger]`, Verus
  picks that term itself but prints a "low confidence" note. Marking the whole `contains(…)` term
  as the trigger makes both lemmas fail with "postcondition not satisfied": nothing then creates
  that term for the `bst` `forall` to use (R4's twin shows the same on `q.to_set()`).
- **The three-part assert is needed although it is provable** (R2). Without it, single entries
  such as `t.inorder()[0]` are known, but the `forall` over all indices fails.
- **`*left`, not `left`, in a proof call; `*key`, not `key`, in the push.** In a proof fn the match
  binds the `Box`; in the method on `&self` it binds references. Both mistakes are "mismatched types"
  (E0308) before verification.
- **Both induction hypotheses and both helper calls.** Each of the four calls is needed; dropping
  any one gives "postcondition not satisfied" on the frozen `ensures`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`row` is the guide's in-order view (the exercise's `inorder`), `tags` its key set (`keys`).

| Need | Write | Entry |
|---|---|---|
| induction on a tree in a proof fn | `decreases b,` then `lemma(*lo); lemma(*hi);` in the `Fork` arm | R1 |
| place every index of the in-order view in its parts | `assert(b.row() == lo.row() + seq![tag] + hi.row());` | R2 |
| the same, by length only | `assert(b.row().len() == lo.row().len() + 1 + hi.row().len());` | R2 |
| make a `forall` over `s.contains(k)` fire at `x` | a line with the term `s.contains(x)`, e.g. `assert(s.contains(x));` | R3 |
| make it fire at every `Seq` entry | a lemma `ensures forall\|i\| … s.contains(#[trigger] q[i])`, called first | R4 |
| facts about a branch that its own property does not state | call a second lemma on `*lo` and `*hi` | W1 |
| recurse into both branches with one `&mut Vec` | `decreases self,` then the pieces in the view's order (for `pre`: `out.push(*tag); lo.f(out); hi.f(out);`) | R5 |
| field of a variant in spec code | `b->tag`, `b is Fork` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
