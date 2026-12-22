# M265 · Manhattan heuristic is admissible on a 4-grid: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, sequences and slices
`s[1..]`, recursive functions, `forall` and `exists` in specs. **New here:** a proof by induction
written as a recursive lemma call under `{:induction false}`, calling a given lemma to add one
instance of its fact, the "out of resource" message that a missing multiplication step gives,
function-typed parameters (`cost: Cell -> nat`), and proving an `exists` by naming a witness.

**The domain in one paragraph.** A* finds a cheapest path on a grid by always expanding the cell
with the least `g + h`, where `g` is the cost paid so far and `h(x)` estimates the cost still to
pay from `x` to the goal. A* returns an optimal path when `h` is **admissible**: it never
overestimates, so `h(x)` is at most the cost of every walk from `x` to the goal. (A* that keeps a
closed set and never reopens a cell needs the stronger property below, consistency.) The usual
way to prove admissibility is **consistency**: one move from `a` to `b` lowers `h` by at most the
cost of that move; adding this up along a walk gives admissibility. On a 4-connected grid where entering any
cell costs at least `cmin`, `h(x) = cmin · (Manhattan distance to the goal)` is consistent,
because one axis move changes the Manhattan distance by exactly 1. With diagonal moves of cost 1
it is not admissible: one diagonal move covers Manhattan distance 2 (8-grid planners use the
Chebyshev or octile distance instead). The model: `Cell(r, c)` over integers, `cost(z)` the cost
of entering cell `z`, a walk's cost the sum over the cells it enters (the start is free). `Cell`
and `Adj4` are word for word the text of E140 (Grid neighbours, 4-connected) and M263
(Occupancy-grid path checker); `Walk` states "consecutive cells are `Adj4`" in the same index
form as M263's postconditions, `forall i :: 0 <= i < |p| - 1 ==> Adj4(p[i], p[i + 1])`.
Obstacles are not modelled (a blocked cell is one no walk enters; the theorem covers every walk,
so it covers those that avoid obstacles), and neither is the A* search itself.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); for a probe that is a call, the error it gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M265` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma (or of the branch the error points to), what the verifier knows does not imply that `ensures` | the missing call: the recursive call (R1) or the witness (R3) |
| Verification out of resource (`LemmaName`), at the lemma's name | the verifier searched for a proof until its resource limit and gave up. Here the cause is a product of two unknowns (`cmin * H(a, g)`): the verifier does not find multiplication steps such as "`x <= y + 1` gives `k * x <= k * y + k`" by itself | call the lemma that states the step (R2); the error is not "false", it is "no proof found in time" |
| a precondition for this call could not be proved (+ related locations: the `requires`, and the part of a predicate that fails) | the arguments of a lemma call are not known to satisfy its `requires` | call it only where they hold (inside `if \|p\| > 1`), or with the right arguments |
| assertion might not hold (+ related location: the part of a predicate that fails) | the asserted fact is not known there: a probe that fails, or a witness that does not satisfy the predicate | a step that supplies it, or another witness |

---

## Part 1 · `Admissible`

Statement: for every walk `p` that ends at `g`, `cmin * H(p[0], g) <= Cost(cost, p)`, given that
every cell costs at least `cmin`. `Cost` peels off the **first** cell: `Cost(cost, p)` is
`cost(p[1]) + Cost(cost, p[1..])`, so the walk from `p[1]` on, `p[1..]`, is the smaller instance.
`Consistent` is the one-step fact, already proved; its two `assert`s are the multiplication step
that the verifier does not find alone. `cost` is a function-typed parameter: `cost(z)` applies
it, and the lemma holds for every such function.

### The induction

**R1 · `{:induction false}` and a recursive call `L(s[1..]);`** change the **context**. The
attribute turns off Dafny's automatic induction, so the lemma knows nothing about shorter
sequences until you call it on one. The call, inside `if |s| > 0` so that `s[1..]` is shorter,
adds the lemma's `ensures` at `s[1..]`: the induction hypothesis. A function that peels off the
first element (`Total`, the exercise's `Cost`) unfolds by itself one step, from `s` to `s[1..]`,
which is why the call is on `s[1..]`. Placeholders: `s: seq<nat>`, every entry at least 1,
`Total(s)` = the sum of the entries.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s[1..]) >= \|s\| - 1;` | ✗ unknown |
| off R1 `R1_atLeast(s[1..]);` | ✗ postcondition `ensures Total(s) >= \|s\|` |
| probe `assert Total(s) == s[0] + Total(s[1..]);` | ✓ known |

The first probe sits before the call: the fact about `s[1..]` is not known until the call
supplies it. The last probe sits after it: the unfolding of `Total` one step is known by itself.

### The one-step lemma

**R2 · a lemma call `L(e1, e2);`** changes the **context**: afterwards `L`'s `ensures` holds at
those arguments. It also adds `L`'s `requires` at those arguments to the **goal list**, at the
call. One call gives one instance, so two moves need two calls. The guide's `Drop` (given, with
its proof) is a multiplication step, like the exercise's `Consistent`; without the call the
verifier looks for that step, does not find it, and stops at its resource limit.
Placeholders: `toll: int -> nat` with every toll at least `k`, points `a`, `b`, `c`, `g` on a
number line, moves `a -> b -> c` that go down by at most one unit each.

| Experiment | Verifier |
|---|---|
| probe `Drop(toll, k, b, a, g);` | ✗ precondition `requires a <= b + 1` |
| off R2 `Drop(toll, k, a, b, g);` | ✗ out of resource `lemma R2_twoMoves` |
| off R2 `Drop(toll, k, b, c, g);` | ✗ out of resource `lemma R2_twoMoves` |

The probe calls `Drop` for the move `b -> a`, whose `requires` (`b <= a + 1`) is not known: the
error points at the call and at `Drop`'s `requires`.

### Worked combination

**W1 · R1 + R2:** a route on a number line that never drops more than one unit per move, through
points that each cost at least `k`, pays at least `k` for every unit it descends to `g`. In the
branch `|s| > 1`: the recursive call on `s[1..]` (R1), then `Drop` at the first move
`(s[0], s[1])` (R2). `Drop`'s `requires` `s[0] <= s[1] + 1` is the `forall` of `Down1(s)` at
`i = 0`, which the verifier finds by itself.

| Experiment | Verifier |
|---|---|
| off W1 `W1_fare(toll, k, s[1..], g);` | ✗ postcondition `ensures k * (s[0] - g) <= Fare(toll, s)` |
| probe `assert k * (s[1] - g) <= Fare(toll, s[1..]);` | ✓ known |
| off W1 `Drop(toll, k, s[0], s[1], g);` | ✗ out of resource `lemma {:induction false} W1_fare` |

## Part 2 · `NotAdmissible8`

Statement: some 8-connected walk `p` (`Walk8`) has `H(p[0], p[|p| - 1]) > |p| - 1`. With every
move costing 1, `|p| - 1` (the number of moves) is the walk's cost, so this walk costs less than
the Manhattan heuristic says: the heuristic overestimates on an 8-grid.

### The witness

**R3 · an `exists` goal** changes the **goal**: Dafny does not invent a witness for it. Assert
the predicate at a concrete value, `assert P(w);`, and the `exists` follows. The predicate is
named, so its call `P(x)` is the trigger of the `exists`, and the assert puts the matching term
`P(w)` in front of the verifier. For a sequence, write the witness as a literal (`[0, 5]`); the
verifier evaluates `|w|`, `w[0]`, `w[1]` on a literal by itself. Placeholders: `Steep(s)` = `s`
has two entries and the second is more than 3 above the first.

| Experiment | Verifier |
|---|---|
| probe `assert exists s :: Steep(s);` | ✗ unknown |
| probe `assert Steep([0, 2]);` | ✗ assertion `assert Steep([0, 2]);` |
| off R3 `assert Steep([0, 5]);` | ✗ postcondition `ensures exists s :: Steep(s)` |

The first probe, before the step, shows the verifier does not find a witness alone. The second
shows a wrong witness: `2 - 0 > 3` is false, so the assert fails.

In the exercise, the witness is a walk of two cells. A straight move is a walk but not a short
cut (`H` = 1 = its cost), so the postcondition still fails; a jump of two cells is not a walk,
so the assert fails at the `forall` of `Walk8`.

## Traps

- **`{:induction false}` is why the recursive call is yours.** Without the attribute, Dafny's
  automatic induction supplies the call on `p[1..]` by itself, and the `Consistent` call alone
  proves `Admissible`. With it, leaving the call out gives "a postcondition could not be proved
  on this return path" at the `if` line. The point of the exercise is to write that call, so
  keep the induction in `Admissible` itself.
- **Out of resource does not mean false.** Dropping the `Consistent` call gives "Verification out
  of resource (Admissible)", reported at the lemma's name rather than at a line, because the
  verifier gave up looking for the multiplication step. Calling `Consistent` for the wrong move,
  `(p[1], p[0])`, gives the same: its `requires` hold (`Adj4` is symmetric), but its fact is
  about the other direction.
- **Guard the recursive call.** Without `if |p| > 1`, the call on `p[1..]` may get the empty
  sequence, which is not a walk: "a precondition for this call could not be proved", related
  locations `requires Walk(p)` and `|p| >= 1` in `Walk`.
- **Name the predicate of an `exists`.** The `exists` in `NotAdmissible8` has `Walk8(p)` as its
  trigger. An inline `exists` over integers with only arithmetic in its body (no function call
  on the bound variables), such as `exists dr: int, dc: int :: -1 <= dr <= 1 && … && dr + dc > 1`,
  has no trigger: Dafny warns "Could not find a trigger for this quantifier", and the checker
  treats warnings as errors. Wrap the body in a named predicate, as `Walk8` and `Steep` are.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence, first element peeled | `if \|s\| > 0 { L(s[1..]); … }` in a `{:induction false}` lemma | R1 |
| the base case (one-cell walk) | nothing: `H(g, g) == 0 == Cost(cost, [g])` by itself | R1 |
| one instance of a given lemma's fact | `L(e1, e2);` (its `requires` must hold at `e1, e2`) | R2 |
| a multiplication step the verifier misses ("out of resource") | call the lemma that states it, e.g. `Consistent(cost, cmin, a, b, g);` | R2 |
| the requires `Adj4(p[0], p[1])` from `Walk(p)` | nothing: the `forall` of `Walk` at `i = 0` is found by itself | W1 |
| prove `exists x :: P(x)` | `assert P(w);` with a concrete `w` (a sequence literal for a `seq`) | R3 |
| apply a function-typed parameter | `cost(z)`; a lemma about `cost` holds for every function | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
