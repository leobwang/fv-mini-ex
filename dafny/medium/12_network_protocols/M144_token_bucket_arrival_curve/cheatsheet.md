# M144 · Token bucket output obeys its arrival curve: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, `if`, datatypes and
their fields, sequences. **New here:** a system that evolves tick by tick as a recursive spec
function, sums over a window of ticks `[i, j)`, induction on a window from its left end, a
`decreases` clause for a lemma whose index moves up, `{:induction false}`, and the main idea:
strengthening a statement that is true but not inductive, by replacing a constant with the
system's state.

**The domain in one paragraph.** A token-bucket shaper smooths a bursty packet stream before it
enters a network (Linux `tc tbf`, the shapers in switches and NICs). Tokens drip into a bucket at
rate R per tick, up to its depth B; a packet may leave only by spending a token, and packets
without one wait in a queue (the backlog). Whatever arrives, the output then satisfies an arrival
curve: in any window of n ticks at most B + R·n packets leave. Network calculus (Cruz 1991; Le
Boudec and Thiran) calls this a (σ, ρ) = (B, R) arrival curve, and every delay and buffer bound
for the next hop starts from it. B is the burst: a bucket that has been idle and filled up can
send B at once, then only R per tick. The exercise proves the curve for B = 5 and R = 2, for
every arrival sequence and every window. The curve has R of slack in this model: a tick refills
before it sends, so a window of n ≥ 1 ticks sends at most B + R·(n − 1) (reached by
`arr = [9, 9, 9]`, which sends 5, 2, 2). The exercise states the standard (σ, ρ) form B + R·n.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M144` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call that supplies the missing fact, or a stronger statement (R3) |
| the same error at `if i < j {` in an induction lemma | the step from `[i + 1, j)` to `[i, j)` failed: the recursive call is missing, or the statement is too weak to pass from one window to the next | add the call (R1), or strengthen the statement (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller in the default measure | a `decreases` clause with a measure that does shrink (R2) |
| Verification out of resource | the verifier gave up before finding a proof or a counterexample | here: the helper's statement is false; check it on a small example by hand |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `Conforms`

Statement: for every arrival sequence `arr` and every window `[i, j)` inside it, the shaper sends
at most `B + R * (j - i)` packets in that window: `SumOut(arr, i, j) <= B + R * (j - i)`. The
shaper is frozen: `At(arr, t)` is the bucket before tick `t` (tokens `tok` and `backlog`), `Tick`
does one tick (refill to `Refill = min(B, tok + R)`, send `Sent = min(backlog + arr[t], Refill)`),
and `SumOut` adds up `Out` over the window, peeling off its first tick. An induction on the window
with `Conforms`'s own statement fails: the rest of the window may send `B + R * (n - 1)`, and the
first tick alone up to `B`. The proof is a helper lemma with a stronger statement, proved by
induction from the window's left end, then one call.

### Induction on a window

**R1 · a recursive call on the rest of the window, `R1_asked(xs, lo + 1, hi);`** changes the
**context**: the lemma's own `ensures` for `[lo + 1, hi)` becomes known. That is the induction
hypothesis. `Eaten` and `Asked` peel off the first day of the window, so Dafny unfolds both one
day by itself, and with the hypothesis and the day's own fact (`Ate(xs, lo) <= xs[lo]`) it gets
the window `[lo, hi)`. `{:induction false}` on the lemma stops Dafny from finding the hypothesis on
its own (automatic induction), so the call is visibly the step. Placeholders: `xs: seq<nat>`, the
window `lo hi: nat`; `Eaten` is what a child ate from a jar, `Asked` what it asked for.

| Experiment | Verifier |
|---|---|
| probe `assert Eaten(xs, lo + 1, hi) <= Asked(xs, lo + 1, hi);` | ✗ unknown |
| off R1 `R1_asked(xs, lo + 1, hi);` | ✗ postcondition `ensures Eaten(xs, lo, hi) <= Asked(xs, lo, hi)` |

The probe sits just before the call: unfolding gives `Eaten(xs, lo, hi)` in terms of
`Eaten(xs, lo + 1, hi)`, but nothing bounds the rest. Only the call does. The one error points at
`if lo < hi {` with the `ensures` as its related location.

**R2 · `decreases hi - lo`** changes the **goal list**: every recursive call must make the measure
smaller, and this replaces the default measure, the parameters in order `(xs, lo, hi)`. The call
moves `lo` *up* to `lo + 1` and keeps `xs` and `hi`, so the default does not shrink. The window's
length `hi - lo` does, and `requires lo <= hi` keeps it at or above 0. (A recursion on
`[lo, hi - 1)` would need no clause: `hi` gets smaller.) Placeholders: as in R1, with every
`xs[t] <= 3`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases hi - lo` | ✗ termination `R2_cap(xs, lo + 1, hi);` |

### A statement strong enough to be inductive

**R3 · replacing a constant by the state at the window's start** changes the **goal**.
`Eaten(xs, lo, hi) <= C` (the jar starts with `C` cookies) is true, but an induction on it fails:
the hypothesis for `[lo + 1, hi)` allows `C` more, and day `lo` alone may eat up to `C`. The fix is
to prove *more*: `Eaten(xs, lo, hi) <= Jar(xs, lo)`, the cookies actually in the jar when the
window starts. That statement passes from `[lo + 1, hi)` to `[lo, hi)`: what day `lo` eats plus
what it leaves is what was there. The constant comes back at the end, from a separate bound on the
state (W1). Placeholders: `Jar(xs, t)`, the jar before day `t`; `Ate(xs, t)`, what day `t` eats.

| Experiment | Verifier |
|---|---|
| probe `assert Eaten(xs, lo + 1, hi) <= Jar(xs, lo + 1);` | ✗ unknown |
| off R3 `R3_left(xs, lo + 1, hi);` | ✗ postcondition `ensures Eaten(xs, lo, hi) <= Jar(xs, lo)` |
| probe `assert Ate(xs, lo) + Jar(xs, lo + 1) == Jar(xs, lo);` | ✓ known |

The first probe is the hypothesis, before the call gives it. The second probe, after the call, is
the one-day step: Dafny gets it from one unfolding of `Jar` and `Ate`, with no help. When the
one-step fact is known by unfolding, the stronger statement is the right one.

### Worked combination

**W1 · R1 + R2 + R3:** no window eats more than `C`. `W1_window` calls the stronger lemma
`R3_left` (R3) and then needs `Jar(xs, lo) <= C`. That is a fact about every day before `lo`: the
jar is never refilled, so it never grows, but the verifier sees only one day at a time, and
`W1_full` proves it by its own induction on `t`, counting down to day 0 (R1, here with no
`decreases`: `t` gets smaller).

| Experiment | Verifier |
|---|---|
| off W1 `W1_full(xs, t - 1);` | ✗ postcondition `ensures Jar(xs, t) <= C` |
| off W1 `R3_left(xs, lo, hi);` | ✗ postcondition `ensures Eaten(xs, lo, hi) <= C` |
| probe `assert Jar(xs, lo) <= C;` | ✗ unknown |
| off W1 `W1_full(xs, lo);` | ✗ postcondition `ensures Eaten(xs, lo, hi) <= C` |

The probe is the point of W1: after the call to `R3_left`, the bound on the state at `lo` is still
missing. In the exercise, ask the same question with a probe at the same place. Whether the
answer is ✓ or ✗ depends on how the state is defined.

## Traps

- **The cap is load-bearing.** On a copy of your finished solution, replace `Refill`'s body by
  `b.tok + R` (a bucket with no depth). Your helper still verifies, but `Conforms` fails (one
  postcondition error, related location its `ensures`), and it is false: with `arr = [0, 0, 0,
  10]` the idle ticks pile up 11 tokens, and tick 3 sends all 10 packets, more than `B + R = 7`.
  The depth B is what bounds the burst after a quiet period.
- **The helper must count the refills.** A helper with only the start's tokens on the right
  (no `R * (j - i)` term) is false, and Dafny reports "Verification out of resource" on the helper
  instead of a postcondition error. Check a candidate statement by hand on a short window first.
- **Which end to peel.** `SumOut` peels off the window's *first* tick, so the induction runs from
  the left end: the recursive call is on `[i + 1, j)`, and the stronger statement is about the
  bucket at `i`. A helper that recurses on `[i, j - 1)` (with the tokens left at `j` added on the
  left) fails at its `if i < j {`: that needs `SumOut(arr, i, j)` split at its last tick, which
  Dafny does not know without a lemma of its own.
- **`decreases` on the helper.** The call moves `i` up, so the default measure fails ("cannot prove
  termination; try supplying a decreases clause" at the call). Write `decreases j - i` (R2).
- **Automatic induction can hide the step.** Without `{:induction false}`, Dafny may find the
  recursive call itself and verify the helper with an empty body. That proof is fine, but it
  hides the induction. With `{:induction false}` the call is needed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here usually a statement too weak to be inductive, or a missing call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction step on a window `[lo, hi)` | `if lo < hi { R1_asked(xs, lo + 1, hi); }` | R1 |
| termination when the left end moves up | `decreases hi - lo` | R2 |
| a true bound that is not inductive | replace the constant by the state at the window's start: `Eaten(xs, lo, hi) <= Jar(xs, lo)` | R3 |
| check the one-step fact of a candidate statement | probe `assert Ate(xs, lo) + Jar(xs, lo + 1) == Jar(xs, lo);` after the call | R3 |
| get the constant back | call the strong lemma, then a bound on the state: `W1_full(xs, lo);` | W1 |
| a bound on a state defined by recursion on `t` | probe it first; if unknown, an induction on `t` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
