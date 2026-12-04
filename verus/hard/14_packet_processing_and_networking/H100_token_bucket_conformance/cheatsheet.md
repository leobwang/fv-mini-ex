# H100 · Token bucket conformance: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 marks a
line of the type invariant `Jar::inv`, R2 is the method `Jar::r2_room`). Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn` and `spec fn` with `requires`/`ensures`, `u64`, `Seq`
with `s.len()`, `s[i]`, `s.push(x)` and `s.drop_last()`, recursive spec fns with `decreases`, lemma
calls, struct methods with `&self`/`&mut self` and `old`/`final`, `Ghost<T>` struct fields, and
`#[verifier::type_invariant]` with `use_type_invariant` (M051). **New here:** a type invariant you
design for a frozen constructor and a frozen exec contract, the whole-struct assignment
`*self = Tb { .. }` after a lemma about the new literal, a ghost history `Seq` and a windowed sum
over it (one unfolding after a push, an induction on `drop_last`), `by (nonlinear_arith)` for
products of two variables, and `assert forall … implies … by { … }` for a quantified conjunct.

**Terms.** A *token bucket* (RFC 2697, the committed bucket of the single-rate three-color marker)
holds up to `burst` tokens and gains `rate` tokens per cycle. A packet of `cost` tokens *conforms*
when the bucket holds at least `cost` tokens; a conforming packet is admitted and takes its tokens
away, any other is dropped. Here the refill is computed when a packet arrives:
`refilled(now) = min(burst, tokens + rate * (now - last))`, `last` being the cycle of the previous
call. The ghost `log` lists `(cycle, cost)` of every admitted packet, and
`admitted_in(log, t1, t2)` sums the costs logged at cycles `t` with `t1 <= t < t2`, the half-open
*window* `[t1, t2)`. The *arrival curve* `(sigma, rho) = (burst, rate)` of network calculus says that
every window holds at most `burst + rate * (t2 - t1)` tokens of admitted traffic.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H100` checks that.
To try a SKELETON checkpoint, copy `problem.rs` or your solution and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition`) | what the verifier knows at the return does not give that clause; for a milestone whose ensures is `(Tb { .. }).inv()`, the ✘ marks the conjunct of `inv` that failed | the lemma call or `assert` that supplies the missing fact |
| assertion failed, on an `assert forall … by { … }` | the block did not prove the body for an arbitrary point | a lemma call inside the block, at that point (R7), or a split (`if`) with one step per case |
| precondition not satisfied | a call's `requires` is not known at the call: a lemma whose `requires` is `tb.inv()` called without `use_type_invariant`, or `lemma_after_last` without the "nothing logged ahead" fact | supply the fact first (R2, or the invariant's conjunct) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave `u64` | the bound from the type invariant (R2), or a test first |
| constructed value may fail to meet its declared type invariant | a struct literal, also `*self = Tb { .. }`, whose fields are not known to satisfy `inv`; the ✘ marks the conjunct | call the lemma whose ensures is `inv` of that literal, before the literal (W1) |
| value may fail to meet its declared type invariant after assignment | one field assignment `self.f = e`: `inv` is re-checked with the other fields still old | assign the whole struct at once with `*self = Tb { .. }` (W1) |
| Could not automatically infer triggers for this quantifier | Verus does not pick a term with arithmetic in an argument (`last + 1`) as a trigger, and stops before verifying | mark that term `#[trigger]` (R7) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `mut_ref_current(self)` is `*self` at that point of a `&mut self` method, and
`mut_ref_future(old(self))` is `final(self)`. `tmp%` is a value built earlier on the line (the struct
literal being checked), `clip(u64, x)` is `x as u64`, and `old(j)` is the parameter `j`. A `Ghost`
field prints without its `@`: `tmp%.log` is `log@`, `tmp%.adds` is `adds@`. Literals print in
decimal (`u64::MAX` is `18446744073709551615`).

---

## Part 1 · `inv`

Statement: the body of the bucket's `#[verifier::type_invariant]`. Verus checks it at every `Tb`
literal, including `new`'s frozen one (`tokens == burst`, empty log), which gets no proof. `offer`'s
contract never mentions it, so it is yours to choose; it must be strong enough that `offer` can keep
it and that the arrival curve follows from it.

### The type invariant

**R1 · `#[verifier::type_invariant]`** changes the **goal list**: every struct literal (also
`*self = Jar { .. }`) and every single field assignment is a goal, "`inv` holds for this value". In
exchange `inv` is true of every value there is, and `use_type_invariant` (R2) hands it over. A
conjunct that some function needs, and that `inv` lacks, shows up as an error in that function.
Placeholders: `Jar` with `n` marbles, room `cap`, and the ghost list of handfuls `adds`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& self.n <= self.cap` | ✗ overflow `self.cap - self.n` · ✗ overflow `if k <= self.cap - self.n {` · ✘ `0 <= (mut_ref_current(self)).cap - (mut_ref_current(self)).n` |
| probe `&&& false` | ✗ unknown: constructed value may fail to meet its declared type invariant, at the literal in `empty` |

So a frozen constructor keeps `inv` honest: `false` (or any conjunct that `new`'s literal breaks)
fails at the constructor, not in your code.

### Asking for the invariant

**R2 · `proof { use_type_invariant(&*self); }`** changes the **context** of a `&mut self` method:
`inv` of the current `*self` becomes known. Nothing else gives it, not even at the start of the
method. (In a `&self` method the line is `use_type_invariant(self)`.) Placeholders: `r2_room`
returns `cap - n`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.n <= self.cap);` | ✗ unknown |
| off R2 `proof { use_type_invariant(&*self); }` | ✗ overflow `self.cap - self.n` · ✘ `0 <= (mut_ref_current(self)).cap - (mut_ref_current(self)).n` |

In the exercise the same missing line gives one more error: "precondition not satisfied" on
`lemma_refill`'s `tb.inv()`, as W1's second row shows on the jar.

### Which conjuncts

The SKELETON names four roles: the tokens fit (`offer`'s `tokens + gain`, R2), nothing logged after
`last` (what `lemma_after_last` needs, R4), a *tight* form at `last` that also counts the tokens left,
and the arrival curve for every window. The last one is the ensures itself, and the tight form is the
part you have to find: the arrival curve alone holds in states that `offer` would break (the
SKELETON gives one). Quantify the windows over `int`, and mark a trigger whose argument has
arithmetic (`self.last + 1`) as R7 explains.

## Part 2 · `offer`

Statement: refill to `refilled(now)`, then admit the packet exactly when `cost <= refilled(now)`,
taking the cost and logging `(now, cost)`; otherwise drop it. `rate` and `burst` never change, `last`
becomes `now`, and after the call every window `[t1, t2)` of the log meets the arrival curve.

### What a push adds

**R3 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**. A recursive spec fn that
peels off the last element unfolds one level by itself on `s.push(x)`, into a term about
`s.push(x).drop_last()`. The verifier does not see that this is `s`; `=~=` compares the two element
by element, and afterwards the unfolded term is about `s`. Placeholders: `big_sum(s, lo)`, the sum of
the elements `>= lo`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).last() == x);` | ✓ known |
| off R3 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `big_sum(s.push(x), lo) == big_sum(s, lo) + if x >= lo { x } else { 0 },` |

`lemma_admitted_push` is this entry on the log.

### Induction on a sequence

**R4 · a recursive lemma call on `s.drop_last()`** changes the **context**: it is the induction
hypothesis, the lemma's ensures for the shorter sequence. Its `requires` for `s.drop_last()` come
from the `forall` over `s`; with one unfolding of the spec fn they give the ensures for `s`.
`decreases s.len()` makes the recursion well founded. Placeholders: every element is `< lo`, so
`big_sum(s, lo) == 0`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_none_big(s.drop_last(), lo);` | ✗ postcondition `big_sum(s, lo) == 0` |

`lemma_after_last` has two ensures; one recursive call proves both.

### Products of two variables

**R5 · `assert(p * (c - a) == p * (b - a) + p * (c - b)) by (nonlinear_arith);`** changes the
**context**. The ordinary solver treats `p * (c - a)` as an opaque term and does not distribute `p`
over a difference; the nonlinear prover does. Placeholders: `p, a, b, c: int`, with bounds on `x` and
`y`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * (c - a) == p * (b - a) + p * (c - b));` | ✗ unknown |
| off R5 `assert(p * (c - a) == p * (b - a) + p * (c - b)) by (nonlinear_arith);` | ✗ postcondition `x + y <= p * (c - a)` |

In `lemma_refill` this splits `rate * (now - t1)` at `last`: the old tight form covers
`rate * (last - t1)`, the idle cycles add `rate * (now - last)`. Both the capped and the uncapped
refill then follow by linear arithmetic, with no further split.

**R6 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal list**: `A` and `B` are
goals where the assert stands, and the nonlinear prover proves `F` from them and the types alone. It
does not see the function's `requires`, so a fact that `F` needs (`0 <= p`) goes in the assert's own
`requires`. Placeholders: `p, a, b: int` with `0 <= p`, `a <= b`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * a <= p * b) by (nonlinear_arith);` | ✗ unknown |
| off R6 `assert(p * a <= p * b) by (nonlinear_arith) requires 0 <= p, a <= b;` | ✗ postcondition `x <= p * b` |

In `lemma_take` this widens the tight form's `rate * (last - t1)` to a window that ends after `last`.

### A quantified conjunct

**R7 · `assert forall|lo: int| P(lo) implies Q(lo) by { … }`** changes the **context**: it proves
`Q` at an arbitrary `lo` with `P(lo)` known, using the block, and then the `forall` is known. A lemma
call outside the block would fix one `lo`. A term with arithmetic in an argument (`lo + 1`, in the
exercise `last + 1` and `now + 1`) is not picked as a trigger by itself: mark it `#[trigger]`.
Placeholders: pushing `x` does not change the sum of the elements `>= lo + 1` for `lo > x`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|lo: int\| lo > x implies big_sum(s.push(x), lo + 1) == big_sum(s, lo + 1) by { r3_push(s, x, lo + 1); }` | ✗ unknown: Could not automatically infer triggers for this quantifier (Verus stops before verifying) |
| off R7 `r3_push(s, x, lo + 1);` | ✗ assertion `assert forall\|lo: int\| lo > x implies #[trigger] big_sum(s.push(x), lo + 1) == big_sum(s, lo + 1) by {` |

`lemma_refill` has one such assert forall (over the starts `t1 <= now`), `lemma_take` two (the tight
form, and every window). The other conjuncts of the new literal need nothing.

### Worked combination

**W1 · R1 + R2 + R3:** put `k` marbles in the jar when they fit. `w1_add_keeps` states that the
*new* literal meets `inv`, and proves it with R3 at `lo = 0`. `w1_add` asks for `inv` of the old jar
(R2), tests the room without overflow, calls the lemma on the old value `*self`, and then assigns
the whole struct at once.

| Experiment | Verifier |
|---|---|
| off W1 `r3_push(j.adds@, k as int, 0);` | ✗ postcondition `(Jar { n: (j.n + k) as u64, cap: j.cap, adds: Ghost(j.adds@.push(k as int)) }).inv(),` |
| off W1 `proof { use_type_invariant(&*self); }` | ✗ precondition `proof { w1_add_keeps(*self, k); }` · ✗ overflow `if k <= self.cap - self.n {` · ✘ `tmp%.inv()` |
| probe `let bad = Jar { n: self.n + k, cap: self.cap, adds: Ghost(self.adds@.push(k as int)) };` | ✗ unknown: constructed value may fail to meet its declared type invariant, with ✘ on the conjunct `n == big_sum(adds, 0)` (the literal comes before the lemma call) |

`offer` is W1 twice: a refill (`lemma_refill`, then the literal with tokens `t`, `last` = `now`)
and, when the packet fits, a take at the same cycle (`lemma_take`, then the literal with the cost
taken and the entry pushed).

## Traps

- **The arrival curve alone is not an invariant.** It holds in a state with a full bucket right after
  a burst logged at `last`, and `offer(last, burst)` then breaks it. Add the tight form at `last`,
  which charges the tokens left against the traffic already sent.
- **Windows are half-open, `[t1, t2)`.** The traffic "up to and including `last`" is
  `admitted_in(log, t1, last + 1)`, not `admitted_in(log, t1, last)`.
- **A type invariant is re-checked at every field assignment.** Updating `tokens`, `last` and the log
  one by one fails at the first one; assign `*self = Tb { .. }` once, after the lemma (W1).
- **`use_type_invariant` is not automatic** (R2). Without it `tokens + gain` may overflow, and the
  lemmas' `requires tb.inv()` fail.
- **`admit` is not a usable function name in this repository**: the checker rejects `admit(` as the
  Verus escape hatch, which is why the exec function is called `offer`.
- **`rate * (now - t1)` does not split by itself** (R5), and `rate * a <= rate * b` needs
  `0 <= rate` in the assert's own `requires` (R6).
- **A trigger with `+ 1` in an argument** must be marked by hand (R7); Verus stops before verifying
  otherwise.
- **A passing probe `assert` stays a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a struct invariant every value obeys | `#[verifier::type_invariant] spec fn inv(self) -> bool { &&& … }` | R1 |
| the invariant of `*self` in a `&mut self` method | `proof { use_type_invariant(&*self); }` | R2 |
| unfold a last-element spec fn after a push | `assert(s.push(x).drop_last() =~= s);` | R3 |
| induction on a sequence | `if s.len() > 0 { lemma(s.drop_last(), …); }` with `decreases s.len()` | R4 |
| split a product over a difference | `assert(p * (c - a) == p * (b - a) + p * (c - b)) by (nonlinear_arith);` | R5 |
| a product grows with its factor | `assert(p * a <= p * b) by (nonlinear_arith) requires 0 <= p, a <= b;` | R6 |
| prove a `forall` with a lemma at each point | `assert forall\|t: int\| P(t) implies #[trigger] Q(t) by { lemma(t); }` | R7 |
| keep the invariant across a change of several fields | `proof { lemma_keeps(*self, …); } *self = S { … };` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
