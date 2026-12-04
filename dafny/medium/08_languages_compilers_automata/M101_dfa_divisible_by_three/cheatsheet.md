# M101 · Design a DFA for multiples of three: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, `if`, recursive
functions, sequences and slices `s[..k]`, `s[k..]`. **New here:** designing an automaton for a
given language, strengthening a lemma to a state invariant, a snoc lemma for a function that reads
its word front first, induction on the prefix `w[..|w| - 1]`, a recursive call from a new start
with `decreases |w|`, and keeping a modular-arithmetic fact in a lemma of its own.

**Words.** A **DFA** (deterministic finite automaton) reads a word one symbol at a time. It has
finitely many **states**, a **start state**, a **transition function** (here `Delta(q, b)`: the
state after reading the bit `b` in state `q`) and a set of **accepting states**. It **accepts** a
word when the state after the last symbol is accepting. Here the states are `0`, `1`, `2`, the
start and the only accepting state is `0`, and the words are bit sequences read most significant
bit first, so `Value(w)` is the number they spell in binary. `x % 3` is the remainder of `x`
divided by 3 (always `0`, `1` or `2` in Dafny, even for negative `x`). A **state invariant** says
what the state after reading `w` tells about `w`. A **snoc lemma** describes a function on
`w + [b]`, a word with one symbol appended (snoc is cons backwards). **The modeling rules:** values
are unbounded `int`/`nat` (no overflow), the automaton's transition function is total, and the
language accepted is fixed by the frozen `Value`, not by the automaton you design.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the failures it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M101` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the `if \|w\| > 0 {` branch, or the body's opening brace) the context does not imply that `ensures` | the missing assert or lemma call on that path |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller under the default measure (the parameters in order) | `decreases \|w\|` when the word shrinks but the state does not |
| Verification out of resource (LemmaName) | the verifier gave up within its resource limit; this is not a counterexample | state the missing intermediate fact: an `assert`, or a small lemma and a call |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Delta`

Statement: write the body of `Delta(q, b)`, keeping its frozen `ensures Delta(q, b) < 3`. `Div3`
(Part 2) says what it must do: starting in `0`, the run ends in `0` exactly when the bits read
spell a multiple of 3. The stub's `Delta` (always `0`) accepts every word, so `Div3` is false
for it: `Value([true]) == 1` and yet `[true]` is accepted. Three states cannot remember the whole
number read so far. Decide what part of it a state can remember that still tells "multiple of 3"
at the end, and how that part changes with one more bit: reading `b` after a word of value `v`
gives the value `2 * v + b` (the old bits move one place left).

### Remainders

**R1 · `x % m` with a literal `m > 0`** changes the **context**: `x % m < m` and
`x == m * (x / m) + x % m` are known with no step. So a `Delta` whose body ends in `% 3` meets its
`ensures` by itself. A fact that takes a remainder early, `(10 * (s % 9) + d) % 9 == (10 * s + d)
% 9` in the guide, is proved with an empty body when it stands alone. With more in the context the
same kind of goal can make the verifier give up: the fourth probe adds one true fact and the lemma
runs out of resource, at every limit tried. "Out of resource" is a failed search, not a false
claim. Keep such a fact in a small lemma of its own and call it where a longer proof needs it.
Placeholders: `R1_Mod(s, d)`, base 10 and modulus 9.

| Experiment | Verifier |
|---|---|
| probe `assert s % 9 < 9;` | ✓ known |
| probe `assert s == 9 * (s / 9) + s % 9;` | ✓ known |
| probe `assert (10 * s + d) % 9 < 9;` | ✓ known |
| probe `assert 0 <= s % 9 < 9;` | ✗ out of resource `lemma R1_Mod(s: int, d: int)` |

The exercise needs a lemma of this kind and calls it in its state-invariant proof: without the
call that proof runs out of resource (SKELETON checkpoint).

## Part 2 · `Div3`

Statement: `Accepts(w) <==> Value(w) % 3 == 0` for every bit word `w`. The lemma carries
`{:induction false}`, so a hypothesis exists only where a proof calls a lemma. Its own hypothesis
would not help: knowing whether a shorter word is accepted does not say which state the run is
in. You write three lemmas (anywhere outside the spec regions; Dafny ignores declaration order),
then `Div3` is one call.

### Appending one symbol

**R2 · `assert (w + [c])[1..] == w[1..] + [c];`** changes the **context**. A function that reads
its word front first (`CountR` in the guide, `Run` in the exercise) unfolds on `w + [c]`, for
`|w| > 0`, to its first symbol and the term `(w + [c])[1..]`. The induction hypothesis, the call on
`w[1..]`, is about `w[1..] + [c]`: a different term until the assert compares the two sequences
element by element (extensionality). Both lines are needed under `{:induction false}`. An empty
`w` needs no step. Placeholders: `R2_CountSnoc(w, c)`: `CountR(w + [c]) == CountR(w) + (1 if c is
'R', else 0)`.

| Experiment | Verifier |
|---|---|
| probe `assert (w + [c])[0] == w[0];` | ✓ known |
| probe `assert CountR(w + [c]) == (if w[0] == 'R' then 1 else 0) + CountR((w + [c])[1..]);` | ✓ known |
| off R2 `assert (w + [c])[1..] == w[1..] + [c];` | ✗ postcondition `ensures CountR(w + [c]) == CountR(w) + (if c == 'R' then 1 else 0)` |
| off R2 `R2_CountSnoc(w[1..], c);` | ✗ postcondition `ensures CountR(w + [c]) == CountR(w) + (if c == 'R' then 1 else 0)` |

**R3 · a recursive call from a new start, with `decreases |w|`,** changes the **context** and the
**goal list**. `Walk(p, w)` unfolds to a walk on `w[1..]` from `Step(p, w[0])`, so the hypothesis
must be about that start, and the call passes it. The call also adds a termination goal: the
default measure is the parameters in order, and the start `p` comes first and is not smaller at
the call. `decreases |w|` names what does go down. The exercise's snoc lemma has the same shape:
`q` comes first in its default measure and the call passes `Delta(q, w[0])`, which need not be
smaller, so it needs the same clause (a lemma whose state is a type parameter, as in E101, does
not: Dafny leaves type parameters out of the default measure). Placeholders: the walker `Step`/`Walk`,
`R3_Pos(p, w)`: `Walk(p, w) == p + 2 * CountR(w) - |w|`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases \|w\|` | ✗ termination `R3_Pos(Step(p, w[0]), w[1..]);` |
| probe `assert Walk(p, w) == Walk(Step(p, w[0]), w[1..]);` | ✓ known |
| off R3 `R3_Pos(Step(p, w[0]), w[1..]);` | ✗ postcondition `ensures Walk(p, w) == p + 2 * CountR(w) - \|w\|` |

The exercise's snoc lemma is R2 and R3 together: the extensionality assert, then the call on
`w[1..]` from the new start `Delta(q, w[0])`.

### Splitting off the last symbol

**R4 · `assert w == u + [x];`**, with `u := w[..|w| - 1]` and `x := w[|w| - 1]`, changes the
**context**. A lemma about `u + [x]`, such as R2's snoc lemma, says nothing about `w` until the
verifier knows the two are the same sequence; the assert proves it element by element, and then
`w` and `u + [x]` are one term. A function that peels off the last symbol (`Score` in the guide,
`Value` in the exercise) needs no step: it unfolds on `w` by itself to `u` and `x`. The prefix
`u` is a slice of `w`, so a recursive call on `u` passes the default termination check.
Placeholders: `R4_CountLast(w)` with `requires |w| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert \|u + [x]\| == \|w\|;` | ✓ known |
| off R4 `assert w == u + [x];` | ✗ postcondition `ensures CountR(w) == CountR(w[..\|w\| - 1]) + (if w[\|w\| - 1] == 'R' then 1 else 0)` |

### Strengthening the claim

**R5 · calling a stronger lemma** changes the **context**. `R5_Home` says only when the walker ends
at `0`. Its own hypothesis on a shorter word is useless: `Walk(0, w)` continues from `1` or `-1`,
not from `0`, and "ends at 0 or not" does not say where it ends. The probe makes that call and the
claim stays unknown. `R3_Pos` says exactly where the walker ends; that statement is inductive, and
one call of it at `p = 0` gives the claim. In the exercise, "accepted or not" is the weak claim;
the strong one says which state the run ends in, in terms of `Value(w)`. Placeholders:
`R5_Home(w)`: `Walk(0, w) == 0 <==> 2 * CountR(w) == |w|`.

| Experiment | Verifier |
|---|---|
| probe `R5_Home(w[1..]); assert Walk(0, w) == 0 <==> 2 * CountR(w) == \|w\|;` | ✗ unknown |
| off R5 `R3_Pos(0, w);` | ✗ postcondition `ensures Walk(0, w) == 0 <==> 2 * CountR(w) == \|w\|` |

## Worked combinations

**W1 · R2 + R4 + a call on the prefix:** casting out nines. A decimal number and the sum of its
digits have the same remainder mod 9; here the digits are `1` for `'R'` and `0` otherwise, so the
digit sum is `CountR(w)`. `Score` peels off the last symbol and `CountR` the first, so the
induction runs over the prefix `u`: split `w` as `u + [x]` (R4), call the lemma on `u` (the
hypothesis), and R2's snoc lemma rewrites `CountR(u + [x])`. `Score(w)` unfolds to
`10 * Score(u)` plus the last digit by itself, and the mod-9 arithmetic is automatic here.

| Experiment | Verifier |
|---|---|
| off W1 `assert w == u + [x];` | ✗ postcondition `ensures Score(w) % 9 == CountR(w) % 9` |
| off W1 `W1_Nines(u);` | ✗ postcondition `ensures Score(w) % 9 == CountR(w) % 9` |
| probe `assert Score(u) % 9 == CountR(u) % 9;` | ✓ known |
| off W1 `R2_CountSnoc(u, x);` | ✗ postcondition `ensures Score(w) % 9 == CountR(w) % 9` |

The exercise's state-invariant lemma has W1's shape with two changes: the front-first function is
the run `Run(0, ·)`, whose snoc lemma (R2 + R3) ends in one `Delta` step, and the arithmetic is
not automatic there, so it also calls the mod-step lemma (R1). `Div3` itself is then R5: one call.

## Traps

- **`Div3` is too weak to be its own hypothesis.** "Is the shorter word accepted" does not say
  which state the run is in, so no proof of `Div3` by induction on `Div3` works. Prove a state
  invariant (which state the run ends in, in terms of `Value(w)`) and call it (R5).
- **The two functions read in opposite directions.** `Run` reads `w[0]` first; `Value` peels off
  the last bit. Induct on the prefix `w[..|w| - 1]`, where `Value` unfolds by itself, and bridge
  `Run` with a snoc lemma (R2 + R3). Inducting on `w[1..]` instead would need `Value` to unfold
  at the front, which it does not.
- **`decreases |w|` on the snoc lemma.** The default measure is the parameters in order, so `q`
  comes first, and at the call it changes to `Delta(q, w[0])`, which need not be smaller. The
  default measure fails with "cannot prove termination" (an `int` state would too). With a
  generic state type (E101's `RunAppend<S>`) no clause is needed.
- **Out of resource is not "false".** Without the mod-step call, the state-invariant lemma gives
  "Verification out of resource", even though every fact it needs is true and each is provable in
  isolation. Give the verifier the intermediate fact: the mod-step lemma (R1), or an
  `assert` of `Value(w)`'s one-step unfolding, which also works. In the guide, adding even a true
  fact (`assert 0 <= s % 9 < 9;`) can cause the same failure.
- **`{:induction false}`.** `Div3` carries it, so the only hypotheses are the calls you write. Your
  own lemmas may omit it: Dafny then inducts by itself and their recursive calls (and, in the
  state-invariant lemma, the mod-step call) become optional, while the extensionality asserts and
  the snoc call stay needed. The solution keeps the attribute, so each case shows what it uses.
- **Any `Delta` that type-checks is accepted until the proof runs.** The `ensures Delta(q, b) < 3`
  only fixes the number of states. A wrong design (e.g. forgetting the bit, or shifting the wrong
  way) shows up as a postcondition error in your lemmas, not at `Delta`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function's result below `m` | end its body in `% m` (no step) | R1 |
| an arithmetic fact the verifier loses in a long proof | `lemma ModStep(v: int, c: int) ensures … { }`, then a call | R1 |
| unfold a front-first function on `w + [c]` | `assert (w + [c])[1..] == w[1..] + [c];` | R2 |
| induction hypothesis from a new start | `L(Delta(q, w[0]), w[1..], …);` under `if \|w\| > 0` | R3 |
| termination when the state changes | `decreases \|w\|` on the lemma | R3 |
| use a lemma about `u + [x]` on `w` | `var u, x := w[..\|w\| - 1], w[\|w\| - 1]; assert w == u + [x];` | R4 |
| induction on the prefix | `L(w[..\|w\| - 1]);` (a slice counts as smaller) | R4, W1 |
| a claim too weak to induct on | prove a stronger equation in its own lemma, then one call | R5 |
| design a DFA | decide what each state says about the word read so far; `Delta` updates it for one more symbol | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
