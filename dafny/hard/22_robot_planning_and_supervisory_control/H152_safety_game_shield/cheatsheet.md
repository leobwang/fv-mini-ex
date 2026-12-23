# H152 · Solve a safety game, then shield an agent: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, functions, lemmas, `requires`/`ensures`, `while` and `for`
loops with invariants, sequences, sets (`<=`, `<`, `-`, `in`, and `|S|`, the number of members)
and `forall`/`exists` in specs; E141 (the one-step shield). **New here:** a compiled set
comprehension with a bounded `exists` inside, `while true` with a set-valued `decreases`, a round
counter tied to a ghost function and to a size, an invariant that quantifies over sets
(maximality), a lemma by induction on a set (`var x :| x in A;` and a recursive call), a
recursive search function with `decreases` and an `exists` in its `requires`, and a loop inside a
lemma whose body mentions the term a `requires` needs.

**The domain in one paragraph.** A robot runs a learned policy (a learning agent) that may
propose unsafe actions. A shield sits between the agent and the robot: it passes each proposal
through when it is safe and replaces it otherwise (runtime assurance; shielded RL, Alshiekh et
al. 2018). What "safe" means comes from a safety game in discrete time. States are
`0 .. n - 1`, actions `0 .. m - 1`. In state `s` the controller plays an action `a`, and then
the environment (the disturbance: wind, other agents, sensor error) moves the robot to ANY state
in the set `succ[s][a]`. No probabilities: the disturbance is an adversary. `safe` is the set of
allowed states. A controlled invariant `C` is a set of states from each of which some action
keeps every successor in `C`; the controller can then stay in `C` forever. The winning region
`W` is the largest controlled invariant inside `safe`, the classic greatest fixpoint
`W = safe ∩ Pre(W)`, where `Pre(W)` is the set of states of `W` with an action whose successors
all lie in `W`. It is computed by iterating `Pre` from `safe`: `safe ⊇ Pre(safe) ⊇ Pre(Pre(safe))
⊇ …`, and since each round before the fixpoint deletes at least one state, at most `|safe|`
rounds are needed (`Iter(…, safe, k)` is the set after `k` rounds). A state outside `W` is lost:
from it the disturbance can force the robot out of `safe` eventually. The shield keeps the robot
in `W` by allowing only actions whose successors all lie in `W`. `Shield` here extends E141's
`Shield(safe, a, fallback)`: E141's safe set is the set of actions `a` with `succ[s][a] <= W`, and
its fallback becomes a search over the actions. A successor `t >= n` is allowed in `succ`, but no
controlled invariant contains it, so an action that may lead there is never chosen. Not
modelled: probabilities, costs, liveness (reaching a goal), and partial observation.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H152` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end of the body), what the verifier knows does not imply that `ensures` | a missing invariant (R3, R5, R7), a missing lemma call (R6), or a missing case in a function body |
| cannot prove termination; try supplying a decreases clause for the loop | a `while true` loop has no measure: there is no guard to guess one from | `decreases S` on a set that shrinks every pass (R2) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order); `k + 1` grows | `decreases <bound> - k`, with the bound that `k` counts up to (R4: `decreases \|v\| - k`) |
| decreases expression might not decrease | the written measure is not shown smaller at the end of a pass | a measure the pass visibly shrinks, or a lemma that shows it |
| this invariant could not be proved to be maintained by the loop | one pass does not give the invariant again | often a forall the verifier did not use (mention its trigger term, R5), or a size fact that needs a step (R6) |
| index out of range | an index (`v[k]`, `mirrors[p]`) is not known to be in range | a `requires` that bounds it (R1, R4) |
| function precondition could not be proved (+ related location: the `requires`) | a function is applied where its `requires` is not known | establish it first, or require it yourself (W2) |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var x :\| P(x);` where `exists x :: P(x)` is not known | a condition the verifier can see is satisfiable (Traps: `x in B && x !in A`, not `x in B - A`) |
| a call to a ghost function is allowed only in specification contexts (also: ghost predicate) | compiled code (here: `Step`'s body) calls `Pre` or `CanStay` | write the condition out with a bounded `exists` (R1) |
| quantifiers in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for 'a' | an `exists` in compiled code with no range for its variable | bound it: `exists a :: 0 <= a < m && …` (R1) |
| to be compilable, the value of a let-such-that expression must be uniquely determined | `var b :\| P(b); …` in a compiled function, where several `b` fit | a recursive search (R4) |

---

## Part 1 · `Solve`

Statement: return the winning region `W` and the number of rounds `rounds`. The five `ensures`
say `W <= safe`, `W` is a controlled invariant, every controlled invariant inside `safe` is a
subset of `W` (maximality), `W` is what `rounds` rounds of `Pre` leave of `safe`, and
`rounds <= |safe|`. Maximality is what rules out `W := {}`, which satisfies the first two; the
last two pin down how `W` was computed and bound the work. The algorithm is a greatest-fixpoint
iteration: start from `safe` and repeatedly delete the states that cannot stay, until nothing
changes. The milestones: `Step` computes one round (`Pre` is ghost, so code cannot call it);
`SubLe` and `CardLt` are the size facts that bound `rounds`.

### One round: a comprehension with a choice inside

**R1 · `set p | p in S && exists k :: lo <= k < hi && P(p, k)`** changes the **context**: `p`
is a member exactly when `p` is in `S` and some `k` in `lo .. hi - 1` satisfies `P`. Compiled
code may compute it, because `p` ranges over the finite set `S` and `k` over an integer range.
Its condition is checked like any expression: an index inside it must be in range for every `p`
in `S`, which is what the `requires` gives. Placeholders: `mirrors: seq<seq<nat>>` (the servers
hosting each package), `up: set<nat>` (servers online), `S` a set of packages.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall p :: p in S ==> p < \|mirrors\|` | ✗ index `ensures forall p :: p in F <==> p in S && exists k :: 0 <= k < \|mirrors[p]\| && mirrors[p][k] in up` · ✗ index `set p \| p in S && exists k :: 0 <= k < \|mirrors[p]\| && mirrors[p][k] in up` |
| probe `assert p in F;` | ✓ known |
| probe `assert F <= S;` | ✓ known |

`assert p in F;` is known because the `requires` of `R1_use` mentions `mirrors[p][0]`: that
term is the witness the inner `exists` needs. In the exercise, `Step`'s comprehension ranges over
`W` and its `exists` over the actions `0 .. m - 1`, and `Step`'s `requires` plays R1's step. Its
`ensures` compares the result with the ghost `Pre(m, succ, W)`: the verifier checks the two sets
member by member by itself.

### The loop and its measure

**R2 · `while true` with `decreases S`** changes the **goal list**. A `while true` loop has no
guard to guess a measure from, so you write one. A set measure goes down when the new set is a
**proper** subset of the old one (`S' < S`), which is exactly what "not yet a fixpoint" means
after `if S' == S { return; }` with `S'` built from `S`. The loop is left only by `return`. Dafny
also knows, at the loop head, that `S` is a subset of its value on entry, with no invariant: the
"measure at most its entry value" fact of ANNOTATION_EFFECTS, for a set measure. Placeholders:
`S0: set<nat>`, the halving filter `x / 2 in S`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases S` | ✗ termination `while true` |
| probe `assert S <= S0;` | ✓ known |
| probe `assert S' < S;` | ✓ known |
| probe `assert \|S'\| < \|S\|;` | ✗ unknown |

The first probe sits at the loop head and no invariant mentions `S0`: the set measure supplies
it. The last probe is the gap R6 closes: a proper subset has fewer members, but the verifier
needs a step for that. In the exercise that gap is what stands between the loop and
`rounds <= |safe|`.

### Counting the rounds

**R7 · a loop counter tied to the work done, with two invariants,** changes the **goal list**.
`invariant S == Strip(S0, bad, i)` says `S` is a ghost function of the counter; the verifier
unfolds `Strip(S0, bad, i + 1)` one level by itself, so one pass keeps it. `invariant |S| + r <=
|S0|` makes a second counter `r` pay with the size of `S`: `r` goes up only when `S` loses a
member, so `r` can never pass `|S0|`. Without them, what the loop did is forgotten after it.
Placeholders: `bad: seq<nat>` (elements to remove), `Strip(S, bad, k)` (`S` without `bad[0]`, …,
`bad[k - 1]`), `r` the number of removals that hit.

| Experiment | Verifier |
|---|---|
| off R7 `invariant S == Strip(S0, bad, i)` | ✗ postcondition `ensures S == Strip(S0, bad, \|bad\|)` |
| off R7 `invariant \|S\| + r <= \|S0\|` | ✗ postcondition `ensures r <= \|S0\|` |
| probe `assert \|S - {bad[i]}\| == \|S\| - 1;` | ✓ known |

The probe is the one size fact the verifier has by itself: removing a member makes the set one
smaller. In the exercise a round removes a whole proper subset's worth of states at once, which
is not that fact: the size invariant needs a step, the `CardLt` call (R6; the one assert
`W == W' + (W - W')` in its place verifies too). `Iter(m, succ, safe, k + 1)` unfolds to `Pre`
of `Iter(…, k)` as `Strip` does, and `Step`'s `ensures` says `Pre`.

### The maximality invariant

**R3 · an invariant that quantifies over sets, `invariant forall C :: Good(C) ==> C <= S`,**
changes the **goal list**: it says no good set `C` ever loses a member, whatever `C` is. It
holds at the start when `S` starts as everything allowed, and one pass keeps it when the pass
removes only elements that no good `C` contains. Placeholders: `bad: seq<nat>` (elements to
remove), `Avoids(C, bad)` (no element of `bad` is in `C`).

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall C :: C <= S0 && Avoids(C, bad) ==> C <= S` | ✗ postcondition `ensures forall C :: C <= S0 && Avoids(C, bad) ==> C <= S` |

In the exercise the pass is one round: a state `s` of a controlled invariant `C <= W` has an
action whose successors lie in `C`, hence in `W`, so the round keeps `s`. The verifier finds
that action by itself.

### Sizes of sets: induction on a set

**R6 · a lemma that calls itself on smaller sets, after `var x :| x in A;`,** changes the
**context**: it is an induction on the size of a set. Dafny knows only a few size facts by itself
(`|A - {x}| == |A| - 1` when `x` is in `A`); a size bound between two different sets needs a step.
When one set contains the other, `assert B == A + (B - A);` is enough; for sets that are only
related, as here, it needs such a lemma. `var x :| x in A;` names one member (`A` is not empty in
that branch); the recursive call is the induction hypothesis on `A - {x}`, and its `requires` must
hold there. Placeholders: `A`, `B` sets of numbers; the requires says doubling sends every member of
`A` into `B`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_doubles(A - {x}, B - {2 * x});` | ✗ postcondition `ensures \|A\| <= \|B\|` |
| probe `assert \|B - {2 * x}\| == \|B\| - 1;` | ✓ known |
| probe `assert forall y :: y in A - {x} ==> 2 * y in B - {2 * x};` | ✓ known |

The two probes are the two things the recursive call needs: the second is its `requires`, and
the first turns its `ensures` into `|A| - 1 <= |B| - 1`. In the exercise, `SubLe` is an
induction of this shape; which member to remove from `B` is the question its SKELETON asks.
Dafny's automatic induction does not do it (without the call: the postcondition error).
`CardLt` then needs one member of `B` outside `A`, which exists because `A < B` (Traps: how to
name it), and one call of `SubLe`.

### Worked combination

**W1 · R1 + R2 + R3:** the largest set of packages inside `avail` that can be installed alone
(`Closed(deps, C)`: every package of `C` is real, `p < |deps|`, and has its dependencies
`deps[p]` inside `C`). Start from every available real package; each pass keeps the packages
whose dependencies are all still in `S`, until nothing changes. One invariant (R3); the bounds
come from the measure (R2). At the fixpoint, `S == S'` says every member's dependencies are in
`S`: that is `Closed(deps, S)`, with no step.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall C :: C <= avail && Closed(deps, C) ==> C <= S` | ✗ postcondition `ensures forall C :: C <= avail && Closed(deps, C) ==> C <= S` |
| off W1 `decreases S` | ✗ termination `while true` |
| probe `assert forall p :: p in S ==> p < \|deps\|;` | ✓ known |

The exercise's loop is W1's with three changes: each state has `m` successor sets (one per
action), so a round keeps a state when SOME action stays (R1's `exists`, inside `Step`); the
loop also counts its rounds, with R7's two invariants; and keeping the size invariant needs the
proper-subset fact, `CardLt`, at every pass that does not return (R6).

## Part 2 · `Shield`

Statement: given a state `s` that can stay in `W` (`CanStay`) and the agent's proposal `a`,
return an action whose successors all lie in `W`, equal to `a` whenever `a` is such an action
(minimal interference). Without the second `ensures`, "always return the first staying action"
would do; without the first, "return `a`" would. `Shield` is a function, not a method, so that
`ShieldedRun`'s `requires` can apply it. The milestone `Search` finds the first staying action
from `k` on.

### Searching the actions

**R4 · a recursive search function** changes the **goal list** twice. `decreases |v| - k` gives
the termination goal a measure: `k` goes up, so `|v| - k` goes down (the default measure, the
parameters in order, does not). `requires exists i :: k <= i < |v| && …` promises a hit from `k`
on. It keeps `v[k]` in range, gives the `ensures` something to find, and holds again at the
recursive call, because the promised `i` is not `k` when `v[k]` is not a hit. Placeholders:
`v: seq<int>`, a hit is `v[i] <= cap`.

| Experiment | Verifier |
|---|---|
| off R4 `requires exists i :: k <= i < \|v\| && v[i] <= cap` | ✗ index `if v[k] <= cap then k` |
| off R4 `decreases \|v\| - k` | ✗ termination `R4_find(v, cap, k + 1)` |
| probe `assert exists i :: k + 1 <= i < \|v\| && v[i] <= cap;` | ✓ known |

The probe sits in the `else` branch: the verifier moves the promise from `k` to `k + 1` by
itself. In the exercise the bound `k` counts up to is the number of actions `m`.

### Worked combination

**W2 · R4 + a `requires` the caller must establish:** pick a radio channel. Keep the requested
channel `c` when it is clear (`noise[c] <= cap`); otherwise search from channel 0 (R4). The
search's `requires` at `k = 0` is `AnyClear(noise, cap)`, so `W2_pick` must require it.

| Experiment | Verifier |
|---|---|
| off W2 `requires AnyClear(noise, cap)` | ✗ precondition `R4_find(noise, cap, 0)` |

In the exercise, `CanStay(m, succ, s, W)` in `Shield`'s `requires` plays `AnyClear`, and the
verifier turns it into `Search`'s `requires` at `k = 0` by itself.

## Part 3 · `ShieldedRun`

Statement: a run `states[0], states[1], …` starts in `W`, and each step goes to some successor
of the shielded proposal, `states[i + 1] in succ[states[i]][Shield(…, states[i], props[i])]`.
Then every state is in `safe`. The disturbance is any: the run is arbitrary apart from that
`requires`. The guard `states[i] in W` makes the `requires` well formed: `Shield` may be applied
only where `CanStay` holds, and that is known only for members of `W`. The milestone `RunInW`
proves the run stays in `W`; then `W <= safe` finishes.

### Induction along the run

**R5 · a `for` loop inside a lemma, with `assert x[i] in S;` in its body,** changes the
**context**. The loop is an induction along the sequence: the invariant "every element up to
`i` is in `S`", written in index form, is kept one index at a time. The `requires` about step `i`
is a `forall`, and the verifier uses it only at terms it has seen. Writing `xs[i] in S` (already
known from the invariant at `j = i`) puts that term into the proof, so the `requires` is used at
`i`. Placeholders: `S: set<int>`, `Near(S, x)` (the members of `S` within distance 2 of `x`),
`xs` the positions of a patrol.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall j :: 0 <= j <= i ==> xs[j] in S` | ✗ postcondition `ensures forall i :: 0 <= i < \|xs\| ==> xs[i] in S` · ✗ assertion `assert xs[i] in S;` |
| off R5 `assert xs[i] in S;` | ✗ invariant maintained `invariant forall j :: 0 <= j <= i ==> xs[j] in S` |
| probe `assert xs[i + 1] in S;` | ✓ known |

Invariants here are in index form (`forall j :: 0 <= j <= i ==> …`), never slices `xs[..i]`:
they then read as the `ensures` with the bound replaced by `i`, and the verifier matches them
against the `ensures` with no extra step. R5 loops to `|xs| - 1` because its `requires` gives
`|xs| >= 1`; the exercise has `|props|` steps, so its loop is `for i := 0 to |props|`, legal for
any length. `Shield`'s first `ensures` gives `succ[…][Shield(…)] <= W`, which puts
`states[i + 1]` in `W`.

## Traps

- **`|A| < |B|` from `A < B` is not automatic** (R2's last probe). Without the `CardLt` call,
  `Solve`'s size invariant fails: "this invariant could not be proved to be maintained by the
  loop". Neither size lemma verifies with an empty body, and Dafny's automatic induction does
  not prove `SubLe`: write the recursive call, or the one assert `B == A + (B - A)`, which is
  enough for both.
- **`var x :| x in B - A;` fails.** In `CardLt`, it gives "cannot establish the existence of LHS
  values that satisfy the such-that predicate": the verifier does not see that `B - A` is
  non-empty. `var x :| x in B && x !in A;` works, from `A < B` directly.
- **`decreases |W|` loses a free fact.** With `CardLt` called, `decreases |W|` is accepted, but
  the subset fact of a set measure (R2) is gone: "a postcondition could not be proved on this
  return path", related location `ensures W <= safe`. Add `invariant W <= safe`, or use
  `decreases W`.
- **`Pre` and `CanStay` are ghost.** `Pre(m, succ, W)` as `Step`'s body gives "a call to a ghost
  function is allowed only in specification contexts"; `set s | s in W && CanStay(m, succ, s, W)`
  gives the same for a ghost predicate. Write the `exists` out, with its range: without
  `0 <= a < m`, Dafny says "quantifiers in non-ghost contexts must be compilable".
- **No `:|` in a compiled function.** `var b :| 0 <= b < m && succ[s][b] <= W; b` in `Shield` gives
  "to be compilable, the value of a let-such-that expression must be uniquely determined":
  several actions may stay. `Search` picks the first one, a unique value. (In a lemma `:|` is
  fine: nothing is compiled.)
- **The `requires` guard in the run lemmas is needed.** Without `states[i] in W &&`, the
  `requires` itself is rejected: "index out of range" and "function precondition could not be
  proved" (related location `CanStay`'s `exists`), at the `Shield(…)` application.
- **The `assert` in the run loop is not redundant.** It states a known fact, but removing it
  gives "this invariant could not be proved to be maintained by the loop": the forall in the
  `requires` is used only at terms the verifier has seen (R5).
- **Some facts come free.** A round keeping every controlled invariant, the fixpoint being a
  controlled invariant, and `Step`'s `requires` at each pass need no proof steps once the
  invariants are written. Writing them, and the size argument behind `rounds <= |safe|`, is the
  work.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the elements of `S` that have a choice | `set p \| p in S && exists k :: 0 <= k < m && P(p, k)` | R1 |
| make an index inside a comprehension legal | `requires forall p :: p in S ==> p < \|v\|` | R1 |
| loop until a set stops changing | `while true decreases S { var S' := …; if S' == S { return; } S := S'; }` | R2 |
| `S <= S0` at the loop head for free | `decreases S` (a set measure is at most its entry value) | R2 |
| the loop's set is the k-th iterate | `invariant S == F(S0, k)` with `F` a ghost function of the counter | R7 |
| a counter paid for by removals | `invariant \|S\| + r <= \|S0\|` | R7 |
| "no good set is ever removed" | `invariant forall C :: Good(C) ==> C <= S` | R3 |
| greatest fixpoint, maximal | start from everything allowed; R2 loop; R3 invariant | W1 |
| a size bound between two sets | `lemma L(A, B) … { if A != {} { var x :\| x in A; L(A - {x}, …); } }` | R6 |
| name a member of `B` outside `A` | `var x :\| x in B && x !in A;` (not `x in B - A`) | R6 |
| first index from `k` that satisfies `P` | `function F(…, k) requires exists i :: k <= i < n && P(i) decreases n - k { if P(k) then k else F(…, k + 1) }` | R4 |
| pass a proposal, else fall back to a search | `if Ok(a) then a else F(…, 0)` with the search's `requires` in yours | W2 |
| induction along a sequence in a lemma | `for i := 0 to \|xs\| - 1 invariant forall j :: 0 <= j <= i ==> P(xs[j])` (needs `\|xs\| >= 1`; over `n` steps of a run, `for i := 0 to n`) | R5 |
| make a `requires` forall fire at `i` | `assert xs[i] in S;` (mention its trigger term) | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
