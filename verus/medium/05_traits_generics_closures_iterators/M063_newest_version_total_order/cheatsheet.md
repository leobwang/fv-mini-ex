# M063 · Newest version via a total-order trait: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, except
**R5** and **R6**, which are **impl Rank for Clock** (R6 is its **below_exec**). **W1** is
**w1_raise**. Toggle a step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and
its view `v@`, `spec fn`, `proof fn`, `proof { }` blocks, `assert forall … implies … by { }`; and
M061/M062: a trait with `spec fn` members and method contracts, `impl Trait for S`, a fn generic
over `T: Trait`. **New here:** a trait's laws as `proof fn` members; calling them as lemmas
(`T::law(..)`) from generic code, once or once per index inside an `assert forall`; using a
disjunction law where an exec test answered "no"; proving the laws in an impl; an exec
lexicographic comparison.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M063` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied before loop | the invariant is false at the start; for a generic `T`, often a fact as plain as `v[0].le(v[0])` that only a law gives | the law call before the loop (R1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | the law call that the branch is missing (R1, R4) |
| assertion failed, on an `assert forall … implies … by { }` | the block does not prove the body for an arbitrary index | a law call at that index inside the block (R3) |
| precondition not satisfied, pointing at a law call and at a `requires` in the trait | the law's `requires` is not known at those arguments | call it where the `requires` holds: inside the `assert forall` (R3), or in the branch that knows it |
| precondition not satisfied, pointing at an index `v[best]` and into vstd's `std_specs/vec.rs` | the index is not known to be below `v.len()` | an invariant that bounds it (`best < k`; see Traps) |
| postcondition not satisfied, pointing at an `ensures` in the trait, from an impl's fn | that impl's body does not establish the trait's ensures for its type (a law, or the exec test) | fix the body (R6); the impl restates no contract |
| postcondition not satisfied on a generic fn's own `ensures` | the facts so far do not give it; for a generic `T`, a law call is usually missing | the law call (R1, R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees, `old(b)` is the parameter `b` as passed in, and `tmp%` is an argument already
computed (`v[0]` in R3's probe).

---

## Part 1 · `newest`

Statement: `TotalOrder` (despite the name, a total preorder: no antisymmetry law, so ties are
allowed) has a spec fn `le(x, y)`, written `x.le(y)` ("`x` is at most `y`"), with no body, three
laws
(`le_refl`: `x.le(x)`; `le_trans`: `x.le(y)` and `y.le(z)` give `x.le(z)`; `le_total`:
`x.le(y) || y.le(x)`) and an exec test `leq` with `b == self.le(*other)`. For any
`T: TotalOrder + Copy` and a nonempty `v`, return an index `i < v.len()` with every `v[j]` le
`v[i]`; with ties, any such index will do. In `newest`, `le` has no body: the laws and `leq` are
the only facts about it. The `Copy` bound is only a convenience (it allows `let x = v[k];`): the
law calls take spec values and `v[best].leq(&v[k])` borrows, so `newest` verifies without it.

### A law, called once

**R1 · a law call `T::below_self(a);` inside `proof { }`** changes the **context**: afterwards the
law's `ensures` at `a` is known. In a fn generic over `T: Rank`, `below` has no body, so without a
law call nothing is known about it, not even `a.below(a)`. A law's arguments are spec values, and a
spec index is an `int`: with `k: usize` from a `for` loop, write `v[k as int]`, not `&v[k]` (and
not `v[k]`, which is "mismatched types: expected `int`, found `usize`"). Placeholders: trait `Rank` with `spec fn below`, laws `below_self`,
`below_chain`, `below_either`, exec test `below_exec`; `a: T`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.below(a));` | ✗ unknown |
| off R1 `T::below_self(a);` | ✗ postcondition `a.below(a)` |

### The exec test in an `if`

**R2 · `if a.below_exec(&b)`** changes the **context**: by `below_exec`'s `ensures`, the then branch
knows `a.below(b)` and the else branch knows `!a.below(b)`, and nothing more. In the guide the
`requires` supply the rest; in `newest` a law does (R4). Placeholders: `a b: T` with
`a.below(a)`, `b.below(b)` and `a.below(b) || b.below(a)` required; the result `r`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.below(b));` | ✓ known |
| off R2 `r = b;` | ✗ postcondition `b.below(r)` · ✘ `old(b).below(r)` |
| probe `assert(!a.below(b));` | ✓ known |

### A law, once per index

**R3 · a law with `requires`, called inside `assert forall|j| P(j) implies Q(j) by { … }`**,
changes the **context**: the block proves `Q(j)` for an arbitrary `j` with `P(j)`, by one law call
at that `j`, and afterwards `Q` holds for every such `j`. The law's `requires` at `j` are goals at
the call. Inside the block they are known (`P(j)` and the `requires` give them); called once
outside, at `v[0]`, they are not, because `v` may be empty. Placeholders: `v: &Vec<T>` with every
`v[j]` below `m`, and `m.below(c)`.

| Experiment | Verifier |
|---|---|
| probe `T::below_chain(v[0], m, c);` | ✗ precondition `T::below_chain(v[0], m, c);` · ✘ `tmp%.below(m)` |
| off R3 `T::below_chain(v[j], m, c);` | ✗ assertion `implies v[j].below(c)` |

In `newest` this is the new-best branch: every scanned `v[j]` is le `v[best]`, which is le `v[k]`.

### The other answer of the test

**R4 · a disjunction law, `T::below_either(a, b);`**, changes the **context**: it gives
`a.below(b) || b.below(a)`. Where `!a.below(b)` is known (the else branch of the exec test), that
is `b.below(a)`. The exec test answers one way; the law supplies the other. Placeholders: `a b: T`
with `!a.below(b)` required.

| Experiment | Verifier |
|---|---|
| probe `assert(b.below(a));` | ✗ unknown |
| off R4 `T::below_either(a, b);` | ✗ postcondition `b.below(a)` |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** `m` is at or above every element of `v`; return `r` at or above every
element, `m`, and a new value `x`. Test `m` against `x` with `below_exec` (R2). If `x` is the new
top: every `v[j]` is below `x` by `below_chain` through `m`, in an `assert forall` (R3), and `x` is
below itself (R1). Otherwise `m` stays: `below_exec` said only `!m.below(x)`, `below_either` turns
that into `x.below(m)` (R4), and `m` is below itself (R1).

| Experiment | Verifier |
|---|---|
| off W1 `T::below_chain(v[j], m, x);` | ✗ assertion `implies v[j].below(x)` |
| off W1 `T::below_self(x);` | ✗ postcondition `x.below(r)` · ✘ `old(x).below(r)` |
| off W1 `T::below_either(m, x);` | ✗ postcondition `x.below(r)` · ✘ `old(x).below(r)` |
| off W1 `T::below_self(m);` | ✗ postcondition `m.below(r)` · ✘ `old(m).below(r)` |

`newest` puts one such pass inside a `for` loop: the scanned part `v[0..k)` plays `v`, `v[best]`
plays `m` and `v[k]` plays `x`. The invariant is the second `ensures` with `v.len()` replaced by
`k`, plus `best < k`; at `k == 1` it needs `v[0]` le itself (R1).

## Part 2 · Version's laws and `leq`

Statement: `Version { major, minor, patch: u16 }` implements `TotalOrder` with a frozen `le`:
semver precedence without pre-release tags, that is, compare `major`, then `minor` on equal
majors, then `patch` on equal majors and minors. Prove the three laws for `Version` and write
`leq`. This `le` is also antisymmetric (a true total order), so among distinct versions the
newest index is unique: that is what lets the frozen client prove `i == 1`.

### The impl's laws

**R5 · an impl of the trait** changes the **goal list**: each law is a goal for the impl's type,
the trait's `ensures` with the impl's body of the spec fn put in, and the trait's `requires` are
known inside it. The impl writes no contract. For a comparison of integer fields with no
recursion, Verus proves the laws with empty bodies. Change the relation and a law fails, pointing
at its `ensures` in the trait. Placeholders: `Clock { h: u8, m: u8 }` with `below` comparing
hours, then minutes.

| Experiment | Verifier |
|---|---|
| probe `\|\| self.m < o.m` | ✗ postcondition `a.below(c)` · ✗ postcondition `r == self.below(*o)` |
| probe `assert(a.h <= c.h);` | ✓ known |

The first probe adds "or fewer minutes" to `below`: `(5, 0)` is below `(0, 9)`, which is below
`(1, 0)`, but `(5, 0)` is not below `(1, 0)`, so `below_chain` fails (and `below_exec` no longer
matches). The second probe sits in `below_chain`'s empty body: the trait's `requires`, with
Clock's `below` put in, are known there.

### The exec test, field by field

**R6 · `below_exec`'s body** changes the **goal**: it must return exactly `below`. For a
field-by-field (lexicographic) comparison, write one early `return` per field that decides: when
the hours differ they decide, and only on equal hours do the minutes. Placeholders: `Clock`.

| Experiment | Verifier |
|---|---|
| off R6 `return self.h < o.h;` | ✗ postcondition `r == self.below(*o)` |

`leq` has three fields, so two early returns, then the patch comparison. Pasting `le`'s formula
into `leq` as one exec expression also verifies (the result is still exactly `le`); the early
returns are the form that stays readable as fields are added.

## Traps

- **For a generic `T`, `le` has no body** (R1). Not even `v[0].le(v[0])` is known without
  `T::le_refl(v[0])`. Every fact about `le` comes from a law call or from `leq`'s `ensures`.
- **Laws are proof fns:** call them inside `proof { }`, with spec arguments (`v[k as int]`). A call
  in exec code is rejected ("cannot call function … with mode proof").
- **`le_trans` has `requires`.** Call it inside the `assert forall` block, at the index `j`, where
  `v[j].le(v[best])` is known from the invariant (R3). Write `implies`, not `==>`, in
  `assert forall`, or the left side is not known in the block.
- **`leq` returning `false` says only "not le"** (R2). `le_total` turns it into the other
  direction (R4).
- **The new best must be le itself** (R1): at the next `k` it is one of the scanned elements.
- **`best < k`** keeps `v[best]` in range in the body and gives `best < v.len()` after the loop.
  Without it, `v[best]` gives "precondition not satisfied" pointing into vstd's `std_specs/vec.rs`,
  and the `ensures` `i < v.len()` fails.
- **Compare only with `leq`.** The bound is `TotalOrder`, not `Ord`, so `T` has no `<=` or `cmp`.
  (With `T: Ord` at the pin, a generic `T` gets no usable non-strict law: `<=` needs
  `obeys_partial_cmp_spec`, and reflexivity and transitivity of `cmp_spec(..) != Greater` do not
  follow even after revealing vstd's `laws_cmp` definitions. Strict transitivity (`Less`, `Less`
  gives `Less`) does, but a best-so-far loop needs the non-strict laws: that is why this problem
  has its own trait.)
- **`Version`'s laws need no body** (R5), and the impl restates no contract: a `requires` on an impl
  fn is rejected ("trait method implementation cannot declare requires clauses").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a law at one value | `proof { T::le_refl(x); }` | R1 |
| compare in exec code | `if a.leq(&b) { … } else { … }`: then `a.le(b)`, else `!a.le(b)` | R2 |
| a law at every index | `assert forall\|j: int\| P(j) implies Q(j) by { T::le_trans(v[j], m, c); }` | R3 |
| "not `a` le `b`" to "`b` le `a`" | `proof { T::le_total(a, b); }` | R4 |
| prove a law in an impl | nothing to write for a comparison of fields; the goal is the trait's ensures | R5 |
| a lexicographic exec test | `if a.f != b.f { return a.f < b.f; } … a.g <= b.g` | R6 |
| one pass of "best so far" | test, then R3 + R1 on a new best, or R4 on the old one | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
