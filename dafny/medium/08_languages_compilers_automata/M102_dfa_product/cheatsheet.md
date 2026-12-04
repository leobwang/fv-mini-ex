# M102 · Product construction: intersection and union: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R3 has two
lemmas, `R3_WalkFrom` and `R3_WalkFromZero`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, sequences,
slices `w[1..]`; and E101: the automaton model of this topic (`datatype DFA<!S>`, the front-first
`Run`) and induction on a word whose hypothesis starts from a **new state**. **New here:** tuple
types `(S, T)` as a state type, lambdas stored in datatype fields, a lemma with two type
parameters, and **generalizing** a statement (from the start state to any state) so that it can
be proved by induction, then using the general lemma at the start state.

**Words.** A **DFA** (deterministic finite automaton) over a state type `S` is
`DFA(delta, start, acc)`: `delta(q, c)` is the next state after character `c` in state `q`
(total: every state has a move on every character), `start` the start state, `acc(q)` whether `q`
accepts. `Run(d, q, w)` is the state reached from `q` after the word `w`, first character first.
`d` **accepts** `w`, `Accepts(d, w)`, when `d.acc(Run(d, d.start, w))`; the set of accepted words
is the **language** of `d`. The **product** of two DFAs `a` (states `S`) and `b` (states `T`) is
the DFA with states `(S, T)` that runs both side by side: from `(p, q)` on `c` it goes to
`(a.delta(p, c), b.delta(q, c))`. With the acceptance test "both accept" its language is the
intersection of the two languages; with "at least one accepts", the union. A **tuple** `(x, y)`
has components `.0` and `.1`. A **lambda** `(p: int, c: char) => e` is a function value written in
place. **The modeling rules:** a DFA here is a generic `datatype DFA<!S>` with a total transition
function (the `!` because `S` appears left of an arrow), a word is a `seq<char>`, and a language is
given by `Accepts`, never by the construction under study.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M102` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the opening brace for a straight-line body, or the `if \|w\| > 0` branch) the context does not give the `ensures` | the missing call: the induction call from the moved state (R3), or the call of the general lemma at the start state |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| type of the receiver is not fully determined at this program point | a resolution error, before verification: a lambda parameter without a type, used as `pq.0` | write the type: `(pq: (S, T), c: char) => …` |
| index out of range | `w[0]` where `\|w\| > 0` is not known | move the call under the `if \|w\| > 0` guard |
| cannot prove termination; try supplying a decreases clause | a recursive call where the default measure (the parameters in order) does not go down, e.g. an `int` start or a pair parameter `pq: (S, T)` that comes first | `decreases \|w\|` |

---

## Part 1 · `Product`

Statement: write the body of `Product(a, b, both)`, a `DFA<(S, T)>`. `ProductCorrect` (Part 2)
says what it must do: with `both = true` accept exactly the words both `a` and `b` accept, with
`both = false` exactly those at least one accepts. The stub returns a DFA that stays in its start
pair and accepts nothing, which fails both. The construction runs both automata at once: a state
is a pair, each component moves with its own automaton, and `acc` combines the two answers.

### Pairs as states

**R1 · a tuple type `(A, B)`** changes the **context**: `(x, y)` builds a pair, `.0` and `.1` read
its components, and the verifier knows both rules by itself. Two pairs are equal exactly when both
components are (third probe), so a pair equation in an `ensures` is two equations, and one fact
about a pair gives both components. Order matters: `(x, y)` is not `(y, x)`. Placeholders:
`x y: int`, `pr: (int, int)`.

| Experiment | Verifier |
|---|---|
| probe `assert (x, y).0 == x && (x, y).1 == y;` | ✓ known |
| probe `assert pr == (pr.0, pr.1);` | ✓ known |
| probe `assert pr == (x, y) <==> pr.0 == x && pr.1 == y;` | ✓ known |
| probe `assert (x, y) == (y, x);` | ✗ unknown |

### Lambdas in fields

**R2 · a lambda in a datatype field** changes the **context**. A field of function type, like
`delta: (S, char) -> S`, is filled with a lambda `(p: int, c: char) => e`. A function such as
`Mirror(r)` that builds the record is not recursive, so every use unfolds it, and applying the
field to arguments substitutes them into the lambda's body: the first two probes. Give each lambda
parameter its type; for a pair parameter used as `pq.0` it is required (*Reading the verifier
output*). What the verifier does **not** do is compare two functions as wholes:
`Mirror(Mirror(r))` and `r` agree at every argument (third probe), but the records are not known
to be equal (fourth). So state facts about applications (`d.delta(q, c)`), not about functions.
Placeholders: `datatype Rule = Rule(move: (int, char) -> int, home: int)`, a walking rule;
`Mirror(r)` reflects it through 0.

| Experiment | Verifier |
|---|---|
| probe `assert Mirror(r).home == -r.home;` | ✓ known |
| probe `assert Mirror(r).move(p, c) == -r.move(-p, c);` | ✓ known |
| probe `assert Mirror(Mirror(r)).move(p, c) == r.move(p, c);` | ✓ known |
| probe `assert Mirror(Mirror(r)) == r;` | ✗ unknown |

In the exercise, `Product(a, b, both).delta((p, q), c)` reduces the same way, to the pair of the
two moves; that is what makes the induction call of Part 2 line up.

## Part 2 · `ProductCorrect`

Statement: for every word `w`, `Accepts(Product(a, b, true), w) <==> Accepts(a, w) && Accepts(b, w)`
and `Accepts(Product(a, b, false), w) <==> Accepts(a, w) || Accepts(b, w)`. Both sides speak of runs
from start states only. The lemma carries `{:induction false}`, as every automaton lemma of this
topic; here it changes nothing (an empty body fails with or without it), because the proof needs a
statement the lemma does not contain.

### Generalize, then instantiate

**R3 · a general lemma from any start, used at one start** changes the **context** twice. A fact
about a run from **one** start (`Walk(0, w)`, or the product's start pair) cannot be its own
induction hypothesis: the run unfolds to a run from the state after `w[0]`, and the hypothesis at
`w[1..]` is still about the old start. The probe in `R3_WalkFromZero` shows it: the call on
`w[1..]` is valid, and the fact still does not follow. So state the fact from **any** start
(`R3_WalkFrom(p, w)`) and prove that by the call from the new start (E101's step; the first probe
is the unfolding that needs it). The fixed-start lemma is then one call of the general one, at its
start. The general guide lemma carries `{:induction false}` because Dafny's automatic induction
would prove it alone; the exercise's helper it does not prove (Traps). Placeholders: `Walk(p, w)`, the walker's end position from `p`;
`CountR(w)`, the number of `'R'`s; the fact `Walk(p, w) == p + 2 * CountR(w) - |w|`.

| Experiment | Verifier |
|---|---|
| probe `assert Walk(p, w) == Walk(Step(p, w[0]), w[1..]);` | ✓ known |
| off R3 `R3_WalkFrom(Step(p, w[0]), w[1..]);` | ✗ postcondition `ensures Walk(p, w) == p + 2 * CountR(w) - \|w\|` |
| probe `if \|w\| > 0 { R3_WalkFromZero(w[1..]); assert Walk(0, w) == 2 * CountR(w) - \|w\|; }` | ✗ unknown |
| off R3 `R3_WalkFrom(0, w);` | ✗ postcondition `ensures Walk(0, w) == 2 * CountR(w) - \|w\|` |

The first `off` row reports at the `if |w| > 0` branch, the second at the opening brace of
`R3_WalkFromZero`. In the exercise the general lemma is your helper (any pair `(p, q)`, any
`both`), and `ProductCorrect` is the fixed-start lemma: two calls, one per value of `both`, since
`Product(a, b, true)` and `Product(a, b, false)` are different terms.

## Worked combinations

**W1 · R1 + R3: a pair state.** `Track(pn, w)` reads `w` front first and keeps a pair
(position, count of `'R'`s so far); both components change on every character. `W1_TrackFrom`
states the fact from any start pair `(p, n)` and calls itself from the pair after `w[0]`, each
component moved its own way. Its `ensures` is one pair equation, so the call gives both components
at once (R1); before the call, not even the first component is known (the first probe).
`W1_Track`, from `(0, 0)`, is one call of it.

| Experiment | Verifier |
|---|---|
| probe `assert Track((p, n), w).0 == Walk(p, w);` | ✗ unknown |
| off W1 `W1_TrackFrom(Step(p, w[0]), n + (if w[0] == 'R' then 1 else 0), w[1..]);` | ✗ postcondition `ensures Track((p, n), w) == (Walk(p, w), n + CountR(w))` |
| off W1 `W1_TrackFrom(0, 0, w);` | ✗ postcondition `ensures Track((0, 0), w) == (Walk(0, w), CountR(w))` |
| probe `assert Track((0, 0), w).1 == CountR(w);` | ✓ known |

**W2 · R2 + R3: a rule built from a lambda, generalized.** `Go(r, p, w)` walks `w` by the rule `r`
from `p`. `Shift(r, k)` is `r` moved `k` to the right: its `move` is the lambda
`(p: int, c: char) => r.move(p - k, c) + k`. The fact is about the run from `Shift(r, k).home`;
the general version is from any `p + k`. The field application reduces by itself (the first probe,
R2), so the call from the new start `r.move(p, w[0])` is the hypothesis needed, and the
fixed-start lemma is one call at `r.home`.

| Experiment | Verifier |
|---|---|
| probe `assert Shift(r, k).move(p + k, w[0]) == r.move(p, w[0]) + k;` | ✓ known |
| off W2 `W2_ShiftFrom(r, k, r.move(p, w[0]), w[1..]);` | ✗ postcondition `ensures Go(Shift(r, k), p + k, w) == Go(r, p, w) + k` |
| probe `assert Shift(r, k).home == r.home + k;` | ✓ known |
| off W2 `W2_ShiftFrom(r, k, r.home, w);` | ✗ postcondition `ensures Go(Shift(r, k), Shift(r, k).home, w) == Go(r, r.home, w) + k` |

The exercise is W1 and W2 together: a pair state (W1) whose moves are a lambda in a record (W2),
over two generic automata, plus an `acc` lambda that W1 and W2 do not have.

## Traps

- **The statement about the start pair is too weak.** `ProductCorrect` calling itself on `w[1..]`
  verifies nothing: two postcondition errors at its `if |w| > 0` branch. So does a helper stated
  only from `(a.start, b.start)` (one error at its branch). The helper must speak of any pair
  `(p, q)` (R3).
- **Move the pair in the call.** The helper's call on `w[1..]` must start from
  `(a.delta(p, w[0]), b.delta(q, w[0]))`, i.e. pass `a.delta(p, w[0])` and `b.delta(q, w[0])`.
  From `(p, q)` it terminates but proves a fact about the wrong term: one postcondition error at
  the branch.
- **One call per value of `both`.** The helper at `both = true` says nothing about
  `Product(a, b, false)`: with only that call, one error, related location the union `ensures`.
- **`{:induction false}` changes nothing here, in either direction.** `ProductCorrect` fails with an
  empty body with or without it. Your helper fails with an empty body with or without it too
  (measured, with the states as `p: S, q: T` and as one `pq: (S, T)`), so the recursive call is
  needed either way. Contrast the guide's `R3_WalkFrom`, over an `int` start, which automatic
  induction does prove.
- **Type the lambda's pair parameter.** `(pq, c) => (a.delta(pq.0, c), b.delta(pq.1, c))` is
  rejected before verification: "type of the receiver is not fully determined at this program
  point", at `pq.0` and `pq.1`. Write `(pq: (S, T), c: char) => …`. The same holds for `acc`.
- **Functions are not compared whole.** Two lambdas that agree at every argument are not known to
  be equal (R2's fourth probe). State the helper about `Run`, which applies `delta`, not about
  `delta` itself.
- **`DFA<!S>`.** Your own automaton-like types need the same `!` when the parameter appears left of
  an arrow; the spec already has it.
- **Guard the call.** The helper's call uses `w[0]`; outside `if |w| > 0` it gives "index out of
  range".
- **`decreases` depends on how the helper takes its states.** With two parameters `p: S, q: T`
  it needs none: type-parameter types are left out of the default measure, so the call that
  shortens `w` terminates by itself. With one parameter `pq: (S, T)` the pair is a datatype
  value, it comes before `w` in the default measure, and the moved pair is not smaller: one
  error, "cannot prove termination; try supplying a decreases clause", at the recursive call;
  `decreases |w|` fixes it (measured). The guide's lemmas over `int` starts need it too.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a pair and its components | `(x, y)`, `pr.0`, `pr.1` | R1 |
| pair equality | componentwise: `pr == (x, y) <==> pr.0 == x && pr.1 == y` | R1 |
| a DFA over pairs | `DFA((pq: (S, T), c: char) => (…, …), (a.start, b.start), (pq: (S, T)) => …)` | R1, R2 |
| a lambda in a field | `(p: int, c: char) => e`, every parameter typed | R2 |
| apply a lambda field | nothing: `F(x).field(args)` reduces by itself | R2 |
| compare two functions | do not: compare their applications | R2 |
| a fixed-start fact by induction | prove it from any start, then call that at the start | R3 |
| the induction call from the moved pair | `L(…, a.delta(p, w[0]), b.delta(q, w[0]), w[1..]);` under `if \|w\| > 0` | R3, W1 |
| a lemma over two automata | `lemma {:induction false} L<S, T>(a: DFA<S>, b: DFA<T>, …)` | |
| one fact gives both components | an `ensures` that is a pair equation | W1 |
| a termination measure for an `int` start or a pair parameter | `decreases \|w\|` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
