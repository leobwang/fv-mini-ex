# H032 · Iterator adapters with a ghost view: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). The guide's trait **Gen** (with `type Out`, `wf()`,
`todo()` and `emit()`) stands for `Iter`. **R1** is **emit** in **impl Gen for Repeat**; **R2** is
**r2_test** (with **Rule**'s spec fn **tied**); **R3** to **R7** are **r3_build**, **r4_fuel**,
**r5_split**, **r6_skip_small** and **r7_count**; **W1** is **w1_first_two** and **W2** is
**w2_first_hit**. Toggle a step, save, and watch the same errors appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants and `decreases`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, `Seq`; and the topic so far: closure literals with
`requires`/`ensures` and `f.requires`/`f.ensures` (E091), a trait with `spec fn` members and method
contracts and its impls (M061, M062), `old`/`final` of a `&mut`. **New here:** a trait with an
associated type and a ghost view of what is left (`rest()`), impls of it on generic structs that
hold another iterator, a closure and a `Ghost<spec_fn>`; the opaque `Seq::filter` and
`reveal_with_fuel`; the library lemma `filter_distributes_over_add` fired by a `=~=` split; loops
that pull from a `&mut` iterator with `decreases` on its view.

**Symbols.** `rest()` is the `Seq` of items an iterator will still produce; it is computed from the
current state only (it is *non-prophetic*: unlike `std`'s `remaining()`, it never depends on what
future calls will do), so its length can be a `decreases` measure. `inv()` is the well-formedness
`next` needs. `spec_fn(A) -> B` is the type of a spec-level function value; `Ghost<spec_fn(A) -> B>`
holds one in an exec struct, and `g@` reads it. `s.filter(p)` keeps the elements `x` of `s` with
`p(x)`, in order; `s.map_values(f)` replaces each `x` by `f(x)`; `s.take(n)` is the first `n`
elements; `s.drop_first()` is `s` without `s[0]`. `s =~= t` is *extensional equality* of sequences: the
same length and the same element at every index. Asserting it makes the verifier check those
element facts, after which `s == t` is known.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H032` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at an `ensures` of `next` **in the trait**, `at the end of the function body` of an impl's `next` | that impl's body does not establish the clause for its own `rest()` | fix the body (R1); the impl does not restate the contract |
| postcondition not satisfied … `at this exit`, under a `return` inside a loop | at that `return`, the invariant and the branch do not give the clause | an invariant that carries the missing fact (R6, R7, W2), or a lemma call before the step (R5) |
| precondition not satisfied at `self.inner.next()` or `it.next()`, pointing at `old(self).inv()` in the trait | inside the loop, `inv()` of the current iterator is not known; the tree is one unsplit line, `(mut_ref_current(tmp%)).inv()` with "expand-errors is currently limited in its support for resolving generic trait functions" (`inv()` of a generic `I` has no body to split) | restate it in the invariant (R6) |
| Call to non-static function fails to satisfy `callee.requires(args)` | at a direct closure call `(self.f)(x)`, `f.requires((x,))` is not known | the struct's well-formedness (`inv()`, `tied()`) must say `f` accepts every argument (R2) |
| possible arithmetic underflow/overflow | an exec `+`/`-` may leave its type's range (`self.n - 1` with `n == 0`) | a guard before it, or a bound in the invariant (R7) |
| error[E0599]: no method named `f` found … field, not a method | `self.f(x)` calls a method, not the closure in field `f` | write `(self.f)(x)` (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `mut_ref_current(old(self))` is `old(self)`, `mut_ref_future(old(self))` is
`final(self)`, and `%return` is the result `r`. A `Seq` equality is shown as `=~=`, and a line
`datatype is opaque here` under it only means the tree stops splitting there.
`ClosureReq(f, (x))` is `f.requires((x,))`.

---

## Part 1 · `VecIter`'s `next`

Statement: `VecIter { v: Vec<u64>, pos: usize }` has `rest() == v@.subrange(pos, v.len())` and
`inv() == (pos <= v.len())` (frozen). Write `next`: hand out `v[pos]` and move on, or return `None`
at the end.

### An impl with an associated type

**R1 · `impl Gen for Repeat { type Out = u32; … }`** changes the **goal list**: `type Out = u32;`
fixes the associated type, and `emit` must prove `Gen`'s `ensures` with `Out = u32` and `Repeat`'s
spec fn bodies, which are known inside the impl (`todo()` is `k` copies of `x`). The impl restates
no contract. The verifier sees by itself that `k - 1` copies are the `k` copies' `drop_first()`: an
`==` between sequences written in an `ensures` is checked element by element. Placeholders:
`Repeat { x: u32, k: usize }`, `todo() == Seq::new(k as nat, |i: int| x)`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.todo().len() == self.k);` | ✓ known |
| off R1 `self.k = self.k - 1;` | ✗ postcondition `final(self).todo() == (if old(self).todo().len() == 0 {` · ✘ `(mut_ref_future(old(self))).todo() =~= if (mut_ref_current(old(self))).todo().len() == 0` |

`VecIter`'s `next` is the same: one field moves on, and the frozen `rest()` follows.

## Part 2 · `Map`'s `next`

Statement: `Map { inner, f, sf }` has `rest() == inner.rest().map_values(sf)`, and its `inv()` says
the inner `inv()`, that `f` accepts every item, and that `f`'s result on `x` is `sf(x)`. Write
`next`: pass the inner item through `f`.

### Calling a closure field

**R2 · a closure field tied to a `Ghost<spec_fn>`** changes the **context**. A field holding a
closure is called as `(self.f)(&x)`: the call's goal is `f.requires((&x,))`, and afterwards
`f.ensures((&x,), b)` is known. `tied()` gives both. Its first conjunct,
`forall|x: u8| #[trigger] self.f.requires((&x,))`, is the goal at every `x` (without it the call
fails with "Call to non-static function fails to satisfy `callee.requires(args)`"). Its second
turns "`f`'s result is `b`" into `b == sf(x)`, a fact about a function value that a spec (a filter,
a `map_values`) can use. `self.f(&x)` is rustc error E0599: `f` is a field, not a method. A
closure that takes its argument by value, as `Map`'s `F: Fn(I::Item) -> u64` does, is called as
`(self.f)(x)`, and the tuples become `(x,)`.
Placeholders: `Rule { f: F, sf: Ghost<spec_fn(u8) -> bool> }` with `F: Fn(&u8) -> bool`.

| Experiment | Verifier |
|---|---|
| off R2 `&&& forall\|x: u8, b: bool\| #[trigger] self.f.ensures((&x,), b) ==> b == (self.sf@)(x)` | ✗ postcondition `b == (self.sf@)(x),` · ✘ `old(self).sf(old(x))` |

### Building one

**R3 · a struct literal with a closure and its ghost value** changes the **goal list**: the
closure literal's `ensures` is what makes `tied()` true, and `Ghost(|x: u8| x > 9)` is the spec
value it must match. A closure with no `requires` accepts every argument. The frozen client builds
`Map` and `Filter` this way. Placeholders: the closure `|x: &u8| -> (b: bool) ensures b == (*x > 9)`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures b == (*x > 9)` | ✗ precondition `let b = big.r2_test(12);` · ✘ `b == big.sf(x)` |

`Map`'s `next` needs no proof: match the inner `next`, and on `Some(x)` return
`Some((self.f)(x))`; `inv()` does what `tied()` does here.

## Part 3 · `Filter`'s `next`

Statement: `Filter { inner, p, sp }` has `rest() == inner.rest().filter(sp)`, with `inv()` tying
the closure `p` to `sp` as `Map`'s does. Write `next`: skip inner items until `p` accepts one, and
prove the two milestones about `Seq::filter` that it needs.

### Unfolding an opaque spec fn

**R4 · `reveal_with_fuel(Seq::filter, k);`** changes the **context**. `s.filter(p)` is opaque:
nothing about it is known, not even for a literal sequence. With fuel `k` its definition unfolds
`k` levels, each peeling the **last** element; a sequence of `n` elements needs `n + 1` levels to
reach the empty one. Plain `reveal(Seq::filter)` is fuel 1. One fact needs no reveal: vstd's
`lemma_filter_len`, on by default, gives `s.filter(p).len() <= s.len()`, so the filter of an empty
sequence is empty (the probe also verifies with the R4 step off). That is why `Filter`'s
`return None` needs no lemma. Placeholders: `a b: u8`, `p: spec_fn(u8) -> bool` with `p(a)` and
`!p(b)`.

| Experiment | Verifier |
|---|---|
| probe `assert(Seq::<u8>::empty().filter(p).len() == 0);` | ✓ known |
| off R4 `reveal_with_fuel(Seq::filter, 3);` | ✗ postcondition `seq![a, b].filter(p) == seq![a],` |

With fuel 2 instead of 3 the same postcondition fails.

### Splitting so a library lemma fires

**R5 · `assert(s =~= t + u);`** changes the **context**: `=~=` (Symbols) checks the two sides
element by element, afterwards `s == t + u` is known, and the
term `(t + u).filter(p)` matches the trigger of `filter_distributes_over_add`, a vstd lemma that is
on by default: `(t + u).filter(p) == t.filter(p) + u.filter(p)`. The probe shows the lemma alone; the
step connects it to `s`. Placeholders: `s: Seq<u8>`, `0 <= k <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert((s.subrange(0, k) + s.subrange(k, s.len() as int)).filter(p) == s.subrange(0, k).filter(p) + s.subrange(k, s.len() as int).filter(p));` | ✓ known |
| off R5 `assert(s =~= s.subrange(0, k) + s.subrange(k, s.len() as int));` | ✗ postcondition `s.filter(p) == s.subrange(0, k).filter(p) + s.subrange(k, s.len() as int).filter(p),` |

### Pulling in a loop

**R6 · a `loop` that pulls from a `&mut` iterator** changes the **goal list**. Inside the loop only
the invariant describes the iterator, so `emit`'s `requires` is restated for the current `g`.
`decreases g.todo().len()` is a spec value that each `emit` shortens (its `ensures` says the new
`todo()` is the old one's `drop_first()`). A `return` inside the loop ends it, with the function's
`ensures` as the goal there. In `Filter`'s `next` the iterator is the field `self.inner` of a
`&mut self`: the same holds for all of `self`. Placeholders: `G: Gen<Out = u32>`, `g: &mut G`.

| Experiment | Verifier |
|---|---|
| off R6 `g.wf(),` | ✗ precondition `match g.emit() {` |

### Worked combinations

**W1 · R4 + R5:** the filter of a sequence whose first element is kept and second dropped. Unfold
the two-element part with R4's lemma, and split after two elements (R5). `lemma_filter_head` is
the same shape with one element.

| Experiment | Verifier |
|---|---|
| off W1 `r4_fuel(s[0], s[1], p);` | ✗ postcondition `s.filter(p) == seq![s[0]] + s.subrange(2, s.len() as int).filter(p),` |
| off W1 `assert(s =~= seq![s[0], s[1]] + s.subrange(2, s.len() as int));` | ✗ postcondition `s.filter(p) == seq![s[0]] + s.subrange(2, s.len() as int).filter(p),` |

**W2 · R2 + R6:** pull from `g` until the rule accepts a byte. `first_hit(s, sp)` (the first
element of `s` that `sp` accepts) peels the **first** element, so the verifier unfolds it by
itself. Invariant: the `requires` for the current `g` and for the rule (R6: a `requires` about a
parameter the loop never changes is not known inside it either), and "skipping a rejected byte does
not change the answer": `first_hit` of what is left equals `first_hit` of what there was at entry.
`Filter`'s second invariant is that shape, with `Filter`'s own `rest()` as the answer.

| Experiment | Verifier |
|---|---|
| off W2 `rule.tied(),` | ✗ precondition `if rule.r2_test(x) {` · ✘ `ClosureReq(rule.f, (x))` |
| off W2 `first_hit(g.todo(), rule.sf@) == first_hit(old(g).todo(), rule.sf@),` | ✗ postcondition `return None;` · ✗ postcondition `return Some(x);` · ✘ `first_hit((mut_ref_current(old(g))).todo(), old(rule).sf) is None` |

`filter` peels the last element, so `Filter` needs `lemma_filter_head` where `first_hit` needed
nothing: call it on the inner `rest()` before each inner `next`, under a test that it is non-empty.

## Part 4 · `Take`'s `next`

Statement: `Take { inner, n }` has `rest() == inner.rest().take(n)` when `n <= inner.rest().len()`,
and `inner.rest()` otherwise. Write `next`: hand out at most `n` more items. This uses R1 only:
return `None` at once when `n == 0` (`rest()` is then empty), otherwise call the inner `next` and
decrement `n`. No proof is needed: the verifier sees by itself that `s.take(n).drop_first()` is
`s.drop_first().take(n - 1)`, because the `ensures` compares the sequences element by element.

What the contract does not check: at `n == 0`, `rest()` is `inner.rest().take(0)`, empty whatever
the inner iterator holds, and nothing in `Iter` lets a caller look at `Take`'s inner iterator. So a
`Take` that calls the inner `next` first and only then returns `None` also verifies (with the
decrement still guarded). It is still correct for `collect` and the client; it just consumes one
inner item for nothing. Returning first is the lazy-adapter habit of Rust's own `Take`, and the
spec does not force it: a view-only contract sees only what the adapter will still produce.

## Part 5 · `collect`

Statement: for any `I: Iter<Item = u64>` with `inv()`, return a `Vec` whose view is the `rest()`
the iterator had at entry.

### What is done plus what is left

**R7 · `invariant n + g.todo().len() == old(g).todo().len()`** changes the **goal list**: "what is
done, plus what is left, is what there was at entry". `old(g)` is `g` at the start of the
function, which the loop never changes. When `todo()` is empty the invariant is the `ensures`.
Placeholders: a count `n: usize`, `G: Gen<Out = u32>` with `old(g).todo().len() <= 1000`.

| Experiment | Verifier |
|---|---|
| off R7 `n + g.todo().len() == old(g).todo().len(),` | ✗ postcondition `n == old(g).todo().len(),` · ✗ overflow `n = n + 1;` |

Without the line nothing bounds `n` either, hence the overflow. In `collect` the done part is
the `Vec` itself, and "done followed by left" is a `Seq` concatenation; a push of the front item
keeps it with no `=~=`.

## Traps

- **`Seq::filter` is opaque** (R4). Nothing about a filter is known until you reveal it or use a
  lemma. `reveal(Seq::filter)` is only one level: in `lemma_filter_one` it leaves "postcondition
  not satisfied"; `seq![x]` needs fuel 2.
- **`filter` peels the last element** (R4), but `next` takes the first. That is why
  `lemma_filter_head` splits `s` as `seq![s[0]] + s.drop_first()` (R5). vstd also has
  `s.drop_first().lemma_filter_prepend(s[0], p)`: with it and the same `=~=` split,
  `lemma_filter_head` verifies without `lemma_filter_one`.
- **`lemma_filter_head` requires a non-empty sequence.** Called on the inner `rest()` without the
  length test, it gives "precondition not satisfied" at the call.
- **A loop in a `&mut self` method forgets `self`** (R6). Restate `self.inv()`; without it the
  inner `next`'s `requires` fails, and so does `final(self).inv()`.
- **A rejected item must not change `Filter`'s `rest()`** (W2). Without that invariant both
  returns fail the last `ensures`.
- **`Take` with `n == 0` needs a guard before `self.n - 1`.** Without the early return (or some
  other test of `n`), it is a "possible arithmetic underflow/overflow". Returning before the inner
  `next` is good Rust, but the verifier does not ask for it (Part 4).
- **A closure field is called as `(self.f)(x)`** (R2): `self.f(x)` is rustc error E0599.
- **The impls restate no contract.** Each `next` proves the trait's `ensures`, and failures point
  at the trait (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| implement a trait with an associated type | `impl Gen for Repeat { type Out = u32; … fn emit(&mut self) -> (r: Option<u32>) { … } }` | R1 |
| call a closure stored in a field | `(self.f)(&x)` (argument by reference), `(self.f)(x)` (by value) | R2 |
| the closure's result as a spec value | well-formedness `forall\|x, b\| #[trigger] self.f.ensures((&x,), b) ==> b == (self.sf@)(x)` | R2 |
| build a struct with a closure and its ghost value | `Rule { f: \|x: &u8\| -> (b: bool) ensures b == (*x > 9) { *x > 9 }, sf: Ghost(\|x: u8\| x > 9) }` | R3 |
| unfold an opaque recursive spec fn `k` levels | `reveal_with_fuel(Seq::filter, k);` | R4 |
| filter of a concatenation | `assert(s =~= t + u);` then `filter_distributes_over_add` fires by itself | R5 |
| pull from a `&mut` iterator in a loop | `loop invariant g.wf(), … decreases g.todo().len(), { match g.emit() { … } }` | R6 |
| "done plus left is what there was" | `invariant n + g.todo().len() == old(g).todo().len()` | R7 |
| "skipping does not change the answer" | `invariant answer(g.todo()) == answer(old(g).todo())` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
