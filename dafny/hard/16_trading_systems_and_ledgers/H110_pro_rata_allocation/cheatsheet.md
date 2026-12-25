# H110 · Pro-rata allocation with FIFO remainder: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences, slices and updates `s[i := v]`; and M192 (the head-first `Sum`, its update lemma
`SumUpdate`, and calling it before the sequence changes). **New here:** nonlinear arithmetic
(products and floor division) handled one step per lemma, proof by contradiction with a lemma
call, `{:induction false}` with your own recursive call on two sequences, a sequence
comprehension with a `requires`, a `forall` statement that calls a lemma at every index, a
disjunctive loop invariant, and a sequence equality that turns one sum into another.

**Pro-rata matching.** A limit order book keeps, at each price, the resting (passive) orders that
wait there, in time priority. An aggressor (an incoming order that trades against them) fills
`F` lots at that price. Most stock exchanges match FIFO (first in, first out): the oldest order
fills first. Many futures markets (the interest-rate contracts of the CME, the Chicago
Mercantile Exchange, for example) match **pro rata**: every resting order gets a share
proportional to its size, so a large order cannot be starved by small early ones. Shares must be
whole lots, so each is rounded down: order `i` of size `q[i]` in a level of total `T = Sum(q)`
gets `floor(F * q[i] / T)`. The lots lost to rounding (fewer than one per order, so fewer than
`|q|`) are the **remainder**; the CME hands it out FIFO, to the earliest orders first, each
topped up to its full size. The exercise is that algorithm cut down to the named subset: no
minimum-allocation threshold (the CME's version can drop shares below a minimum size) and no
top-order priority (it can first give a bonus to the order that set the price). The spec pins
the answer down completely: given the base shares, "extra lots only behind full orders",
"never more than `q[i]`" and "exactly `F` lots" leave one allocation (without the upper bound
the extra lots could pile onto the first order).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H110` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the lemma call or invariant that supplies the missing fact (R3, R6, W2) |
| Verification out of resource (Name) | the solver gave up inside `Name`: with products and `/` it searches without end. It does not mean false (and not true either): the proof is unfinished | move each product step into its own lemma and call it (R1, R2); in a method, a missing fact often shows this way too |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant after the pass | the update lemma call before the change (R6), or a missing invariant it depends on (W2) |
| assertion might not hold | the asserted fact is not known there | the invariant or lemma that gives it; for a product step, a lemma call instead of the `assert`: the call does not depend on how the product is written (R1, Traps) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the verifier cannot show the lemma's `requires` | the lemma call that gives it, earlier (`SumScaleLe` before `CancelT`) |
| index out of range | an index not known to be in bounds, in code, an invariant or a lambda | the length invariant first (it is never inferred), or the lambda's `requires` (R4) |
| value does not satisfy the subset constraints of 'nat' | an `int` that may be negative is stored in a `nat`, here `rem - give` or a `rem` declared as `int` | declare `rem: nat` and cap `give` by `rem` |
| result of operation might violate subset type constraint for 'nat' | an operation on `nat`s may go negative, here `q[i] - a[i]` | the invariant `a[k] <= q[k]` |

---

## Part 1 · `ProRata`

Statement: for a level `q` with `Sum(q) > 0` and a fill `F <= Sum(q)`, return `a` with
`|a| == |q|`, `Sum(a) == F`, every `a[i]` between the base share `F * q[i] / Sum(q)` and `q[i]`,
and the FIFO remainder clause: if a later order `j` got more than its base share, every earlier
order `i` is full. `Sum` is head-first and compiled, so code may call it (compute
`T := Sum(q)` once). Five milestones split the work: `BaseAlloc` (the base shares, their bound
and their total), `FloorLe`, `SumScaleLe`, `CancelT` (three arithmetic facts) and `SumUpdate`
(M192's). You add one product lemma such as the guide's `MulMono`.

### Nonlinear steps

**R1 · a lemma call for a nonlinear step, `MulMono(d, k + d, x);`** changes the **context**: the
product inequality `d * x <= (k + d) * x` is known, without the verifier searching for it. With
products and `/` together the verifier's nonlinear search often fails or runs out of resources,
even for a true one-line fact. An `assert` of the step is the same search: here,
`assert x * d <= x * (k + d);` in place of the call gives "assertion might not hold", and so do
the other three ways of ordering the two products (`d * x`, `(k + d) * x`; all four measured).
Whether such an assert works depends on how the products are written (in the exercise some
orders verify: see Traps); a lemma call does not. `MulMono` itself, alone in a lemma with no
division, verifies with an empty body. So: one small lemma per step, proved in a clean context,
then called. The exercise's `FloorLe` is this shape.
Placeholders: `x` meals, `d` of every `k + d` vegetarian, `MulMono(y, z, c)`: `y <= z` gives
`y * c <= z * c`.

| Experiment | Verifier |
|---|---|
| off R1 `MulMono(d, k + d, x);` | ✗ out of resource `lemma R1_veg(x: nat, k: nat, d: nat)` |

**R2 · proof by contradiction, `if <negated goal> { L(..); }`** changes the **context** inside the
branch: the negated goal is known there, and the lemma call adds a fact that contradicts it. Then
the branch cannot happen, so after the `if` the goal holds. For `x / d <= y / d`: if `x / d` were
larger it would be at least `y / d + 1`, and `MulMono` at `y / d + 1` and `x / d` multiplies that
back by `d`, past `y`. The exercise's `CancelT` (`S * T <= F * T` gives `S <= F`) is this shape:
the branch is `S > F`. Placeholders: `x <= y`, `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert x / d >= y / d + 1;` | ✓ known |
| off R2 `MulMono(y / d + 1, x / d, d);` | ✗ out of resource `lemma R2_DivMono(x: nat, y: nat, d: nat)` |
| probe `assert false;` | ✓ known |

The first probe is the negated goal, known inside the branch. The second, after the call, shows
the branch is contradictory: everything is known there.

### A sum by induction

**R3 · `{:induction false}` plus a recursive call on the tails** changes the **context**: the
lemma's own `ensures` at `s[1..]` and `t[1..]` (the induction hypothesis) is known. Without the
attribute Dafny inducts by itself and this lemma verifies with an empty body (measured); with it,
the call is yours. Products by a constant (here 3) or by a variable (the exercise's `T` and `F`)
distribute over the head-first sum with no further step. Placeholders: `s` crates, `t` bottles,
`3 * s[k] <= t[k]`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_crates(s[1..], t[1..]);` | ✗ postcondition `ensures 3 * Total(s) <= Total(t)` |

### Building the base shares

**R4 · `seq(n, k requires 0 <= k < n => e)`** changes the **context**: the result has length `n`,
and entry `k` is `e` at `k` for every `k`. The lambda body is checked on its own, so an index in
it needs the `requires` (the broken alternative below). A floor fact comes with it, no step:
`r[k] * d <= s[k]` for `r[k] == s[k] / d`. That is why `SumScaleLe`'s `requires`
`b[k] * T <= F * q[k]` needs nothing at its call in `BaseAlloc`. Placeholders: `s: seq<nat>`,
`d > 0`.

| Experiment | Verifier |
|---|---|
| probe `var bad := seq(\|s\|, k => s[k] / d);` | ✗ index `var bad := seq(\|s\|, k => s[k] / d);` |
| probe `assert forall k :: 0 <= k < \|s\| ==> r[k] == s[k] / d;` | ✓ known |
| probe `assert forall k :: 0 <= k < \|s\| ==> r[k] * d <= s[k];` | ✓ known |

**R5 · `forall k | R(k) ensures P(k) { L(k); }`** changes the **context**: it proves `P(k)` for an
arbitrary `k`, with the lemma at that `k`, and afterwards `forall k :: R(k) ==> P(k)` is known. It
is how a per-entry lemma (R1, R2) reaches every entry. The exercise's `BaseAlloc` needs it for
`b[k] <= q[k]`, with `FloorLe` at `q[k]`. Placeholders: `s[k] <= t[k]` pointwise, `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `forall k \| 0 <= k < \|s\| ensures s[k] / d <= t[k] / d { }` | ✗ out of resource `method R5_forall(s: seq<nat>, t: seq<nat>, d: nat)` |
| off R5 `forall k \| 0 <= k < \|s\| ensures s[k] / d <= t[k] / d { R2_DivMono(s[k], t[k], d); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> s[k] / d <= t[k] / d` |

The probe is the same `forall` with an empty body: the verifier tries the division fact itself
at every `k` and runs out of resources.

### One entry changes

**R6 · M192's update lemma, on `Total`:** a recursive call on the tail at `i - 1` changes the
**context**: `Total(s[i := v])` is known in terms of `Total(s)`. Dafny already knows that
`s[i := v][1..]` is `s[1..][i - 1 := v]`, so no extensionality step. In a loop, call it on the
sequence BEFORE you update it (M192). Placeholders: `s: seq<nat>`, `i < |s|`, `v: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert s[i := v][1..] == s[1..][i - 1 := v];` | ✓ known |
| off R6 `R6_update(s[1..], i - 1, v);` | ✗ postcondition `ensures Total(s[i := v]) == Total(s) - s[i] + v` |

### Worked combinations

**W1 · R4 + R3:** pack each pallet's bottles into crates of 3, rounding down, and bound the crate
total. The comprehension gives the floor fact, which is exactly R3's `requires`. `BaseAlloc` is
W1 with `T` for 3, plus R5 (`FloorLe` at every entry) and `CancelT` to divide the total by `T`.

| Experiment | Verifier |
|---|---|
| off W1 `R3_crates(c, b);` | ✗ postcondition `ensures 3 * Total(c) <= Total(b)` |

**W2 · R6 + a disjunctive invariant + a sequence equality:** buckets already hold `lvl[k]` litres
of `cap[k]`; pour `w` more into them in order, each up to the brim. The invariant
`left == 0 || forall k :: 0 <= k < i ==> f[k] == cap[k]` says the water ran out, or every bucket
passed is full. In the body, the update lemma comes before `f` changes. After the loop, water
left means `f == cap` element by element; asserting that equality turns `Total(f)` into
`Total(cap)`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant left == 0 \|\| forall k :: 0 <= k < i ==> f[k] == cap[k]` | ✗ assertion `assert f == cap;` |
| off W2 `R6_update(f, i, f[i] + p);` | ✗ invariant maintained `invariant Total(f) + left == Total(lvl) + w` |
| probe `assert Total(f) == Total(cap);` | ✗ unknown |
| off W2 `assert f == cap;` | ✗ postcondition `ensures left == 0 \|\| Total(f) == Total(cap)` |

The probe sits inside `if left > 0`, before the equality: every bucket is known full there, entry
by entry, but not as one sequence, so the sums are not yet equal.

The exercise's FIFO pass is W2 with `rem` for `left`, `a` for `f` and `q` for `cap`: its
`room` is `q[i] - a[i]` and its `give` is W2's `p`, so
`give := if rem < room then rem else room`. It starts from `a := base` instead of
`lvl`, and adds two invariants W2 does not have: every entry stays at least its base share, and
the FIFO clause so far (an order with more than its base has only full orders before it).

## Traps

- **An asserted product step depends on how you write the product; a lemma call does not.**
  An `assert` makes the verifier search for the product fact in the current context, and the
  search is sensitive to the order of the factors. Measured in the exercise, in place of the
  `MulMono` call: in `FloorLe`, `assert F * x <= T * x;` and `assert F * x <= x * T;` run out
  of resources, while `assert x * F <= x * T;` and `assert x * F <= T * x;` verify; in
  `CancelT`'s `S > F` branch, `assert (F + 1) * T <= S * T;` gives "assertion might not hold",
  while `assert T * (F + 1) <= T * S;` (and the two mixed orders) verify. In R1 all four orders
  fail. `MulMono(y, z, c)` verifies alone with an empty body and works at every call whatever
  the order, so it is the robust step; an assert that happens to verify is fine too, but a
  harmless-looking reordering can break it.
- **"Verification out of resource" does not mean false.** It names the method or lemma whose
  proof the solver gave up on. In `BaseAlloc` and `FloorLe` a missing fact shows this way (no
  `FloorLe` forall, no `MulMono` call, sometimes no `CancelT` call), not as a named postcondition.
- **`SumScaleLe` carries `{:induction false}`.** Dafny's automatic induction would prove it with
  an empty body. The attribute makes the milestone a real exercise: its recursive call on
  `q[1..]` and `b[1..]` is yours (R3).
- **`rem` and `give` are `nat`s, and `give` is capped twice.** `var rem := F - Sum(base);` (an
  `int`) gives "value does not satisfy the subset constraints of 'nat'" at `give`. That is the
  only error with a `room` local as in W2; written inline,
  `give := if rem < q[i] - a[i] then rem else q[i] - a[i]`, it also brings the postcondition
  error on `Sum(a) == F`. Capping `give` only by the room fails at
  `rem := rem - give` (q = [1, 3], F = 1: base [0, 0], rem 1, then room 3 at order 1). Capping it
  only by `rem` breaks the size bound (q = [1, 1, 2], F = 3: base [0, 0, 1], rem 2, and order 0
  would get 2 lots of its 1).
- **The length invariant comes first, and is never inferred.** Without `|a| == |q|` every
  invariant that indexes `a` fails with "index out of range" (five errors in three invariants).
- **`SumUpdate` before the update.** Called after `a := a[i := …]` it describes one more change
  to the new `a`, and the no-lot-lost invariant is "not maintained" (M192).
- **The after-loop step is the whole of `Sum(a) == F`.** Without `assert a == q;` under
  `if rem > 0`, the verifier knows every order is full only entry by entry, and cannot rule out
  a leftover `rem` (W2).
- **Spec terms are `F * q[i] / Sum(q)`.** In `BaseAlloc`, `var T := Sum(q);` is fine: the verifier
  knows `T == Sum(q)` and matches the two forms.
- **A failed `ensures` or `assert` is assumed afterwards**, so errors that follow from it may not
  be reported. With the empty `ProRata` all four `ensures` are unprovable (`a` is
  unconstrained), but only two are reported (`|a| == |q|` and `Sum(a) == F`); the base-share and
  FIFO ensures show up once those two are fixed. Fix the first error first, then rerun.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a product inequality | `lemma MulMono(y: nat, z: nat, c: nat) requires y <= z ensures y * c <= z * c {}`, then call it | R1 |
| a `<=` fact by contradiction | `if x / d > y / d { MulMono(y / d + 1, x / d, d); }` (the branch is impossible) | R2 |
| your own induction over two sequences | `lemma {:induction false} L(q, b) … { if \|q\| > 0 { L(q[1..], b[1..]); } }` | R3 |
| the base shares | `seq(\|q\|, k requires 0 <= k < \|q\| => F * q[k] / T)` | R4 |
| `floor(x / d) * d <= x` | nothing: known for a comprehension entry | R4 |
| a per-entry lemma at every entry | `forall k \| 0 <= k < \|q\| ensures P(k) { L(k); }` | R5 |
| how `Sum` changes at one entry | `SumUpdate(a, i, v);` BEFORE `a := a[i := v];` | R6 |
| "ran out, or everything so far is full" | `invariant rem == 0 \|\| forall k :: 0 <= k < i ==> …` | W2 |
| equal sums from equal entries | `assert a == q;` (element by element, no step) | W2 |
| the smaller of two `nat`s | `var g: nat := if x < y then x else y;` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
