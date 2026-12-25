# E063 · A DFA as a record of functions: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: `datatype` with a constructor and fields, functions and lemmas with
`ensures`, strings (`string` is `seq<char>`, a character literal is `'a'`), function types `A -> B`
and lambdas `x => e` (E038). **New here:** datatype fields whose type is a function, lambdas with two
parameters stored in a datatype value, the variance annotation `!S`, and a `const` holding a
datatype value.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E063` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, and inside it the conjunct, e.g. `Accepts(EvenAs, "")`) | with the constant's value, running the machine on that string gives the wrong answer; or the constant has no value at all, and then every conjunct is reported | check that string by hand: start, one step per character, then accept |
| formal type parameter 'S' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'S' as '-S' or '!S') | a resolution error, not a verification error: a datatype field mentions `S` on the left of `->`, so `S` needs a variance mark. `!S` (non-variant) is the one that always works; `-S` fails when `S` also appears on its own, as `start: S` does | write `datatype D<!S>` (frozen in the exercise) |
| arguments must have comparable types (got char and string) | a resolution error: `c == "a"` compares a character with a one-character string | the character literal `'a'` |
| incorrect argument type at index 1 for datatype constructor parameter 'step' (expected (bool, char) -> bool, found ? -> ?) | a resolution error: the lambda has one parameter where the field's type has two | `(s, c) => e`, with the parentheses |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `EvenAs`

Statement: `DFA<S>` is a deterministic finite automaton with states of type `S`: a start state,
`step(s, c)` the next state after reading character `c` in state `s`, and `accept(s)` whether `s` is
accepting. `Run(d, s, w)` reads `w` from `s` one character at a time; `Accepts(d, w)` runs from
`start` and tests the final state. `EvenAs: DFA<bool>` must accept exactly the strings with an even
number of `'a'`s. `Test` checks five strings. `Toggles` checks one step from any state `s`: the
start state is accepting, and reading `c` changes `accept` exactly when `c == 'a'`.

### A record of functions in a constant

**R1 · `const C: T := D(v, (s, k) => e1, s => e2)`, a datatype value whose fields are lambdas.** A
datatype field may have a function type, such as `wait: (S, nat) -> S` or `rings: S -> bool`; when
the type parameter `S` appears left of an arrow there, the datatype must declare it `!S`. A value is
built by calling the constructor with lambdas as arguments; a lambda with two parameters needs the
parentheses, `(s, k) => e`. `const C: T := e` changes the **context** everywhere: the verifier knows
`C == e`, and applying a stored field, `Egg.wait(3, 4)`, runs that lambda's body on `3, 4`. A const
written without `:= e` is legal, but then `C` is an arbitrary value of type `T` and nothing about it
is known. Placeholders: `datatype Timer<!S> = Timer(start: S, wait: (S, nat) -> S, rings: S -> bool)`,
a kitchen timer; `Egg` counts minutes up to 5, stays at 5, and rings at 5.

| Experiment | Verifier |
|---|---|
| off R1 `:= Timer(0, (s, k) => if s + k >= 5 then 5 else s + k, s => s == 5)` | ✗ postcondition `ensures Egg.rings(Egg.wait(Egg.wait(Egg.start, 3), 4))` · ✗ postcondition `ensures !Egg.rings(Egg.wait(Egg.start, 3))` · ✗ postcondition `ensures Egg.rings(Later(Egg, Egg.start, [2, 2, 2]))` · ✗ postcondition `ensures !Egg.rings(Later(Egg, Egg.start, [2, 2]))` |
| probe `assert Egg.start == 0;` | ✓ known |
| probe `assert Egg.wait(3, 4) == 5;` | ✓ known |
| probe `assert Egg.rings(5);` | ✓ known |

Without the step, `Egg` is some timer nobody chose, so every `ensures` about it fails, in R1 and in
W1. With it, each field of `Egg` is known, and applying a field computes: `Egg.wait(3, 4)` is
`if 3 + 4 >= 5 then 5 else 3 + 4`, which is `5`.

### Worked combinations

**W1 · R1 + a recursive run:** `Later(t, s, ks)` waits `ks[0]` minutes, then `ks[1]`, and so on,
like the exercise's `Run`. On a **literal** list such as `[2, 2, 2]` the verifier unfolds `Later`
one element at a time by itself, applying `Egg`'s lambdas as it goes, so the `ensures` need no proof.
On an arbitrary list `ks` it cannot unfold `Later`: a true fact about `Later(Egg, 5, ks)` is unknown
(it would need a lemma by induction).

| Experiment | Verifier |
|---|---|
| probe `assert Later(Egg, Egg.start, [2, 2]) == 4;` | ✓ known |
| probe `assert Later(Egg, 5, ks) == 5;` | ✗ unknown |

The exercise is R1 with `bool` states: a constructor call `DFA(…, …, …)` with a start value and two
lambdas, written after `END SPEC` as `:= …`. `Test` runs on literal strings, so as in W1 it needs no
proof once the value is right, and `Toggles` needs none either (it is one step, not a run).

## Traps

- **The value goes after `END SPEC`.** The frozen line is `const EvenAs: DFA<bool>` with no value;
  the stub's `:= DFA(…) // TODO` follows it. Deleting the `:= …` line still resolves, but `EvenAs`
  becomes an arbitrary DFA: `Test` fails once per string and `Toggles` twice (seven errors).
- **`!S` is frozen and cannot be an experiment.** Without it (or with `-S`) the file does not
  resolve at all, so neither the exercise nor the guide can show it by toggling a line. The message
  is in *Reading the verifier output*.
- **`'a'`, not `"a"`.** `c` is a `char`; comparing it with a string is a resolution error.
- **The checker cannot force the lambdas.** Named functions also work:
  `function Flip(s: bool, c: char): bool { … }` and then `DFA(true, Flip, …)` verifies too, since a
  function's name is a value of its arrow type. The exercise asks for lambdas because topics 08, 14
  and 19 store them in datatypes; R1 shows the shape.
- **`Test` checks five strings only.** A machine that agrees on those strings but treats another
  character wrongly fails in `Toggles`. `Toggles` speaks about `accept` only, so either meaning of
  the bool state works, as long as start, step and accept agree on it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a record with a function field | `datatype D<!S> = D(start: S, step: (S, char) -> S, accept: S -> bool)` | R1 |
| a type parameter left of an arrow | `!S` (non-variant) in the datatype's header | R1 |
| a lambda with two parameters | `(s, c) => e` (parentheses required) | R1 |
| a named value of a datatype | `const C: D<bool> := D(v, (s, c) => …, s => …)` | R1 |
| call a stored function | `C.step(s, 'a')`, `C.accept(s)` | R1 |
| a recursive run on a literal input | nothing: the verifier unfolds it by itself | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
