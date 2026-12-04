# E102 · Refine an abstract counter: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the module marked **Rn** there. Toggle
its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, the type `nat`. **New here:**
the module model this topic uses: an interface as an `abstract module` (an abstract type, bodiless
functions with contracts, an abstraction function to a mathematical value, lemmas proved from the
contracts alone), and an implementation as a module that `refines` it, redeclaring each function
with a body that Dafny checks against the inherited contracts.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Some probes here are not asserts but a piece of a wrong body (`if s then true else`): uncommented,
the piece joins the line below it and the body is wrong on purpose.

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E102` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at a body in the refining module (+ related location: an `ensures` in the abstract module) | that body does not satisfy a contract it inherited | change the body (R2) |
| a postcondition could not be proved on this return path, at a lemma in the abstract module | the contracts alone do not give the lemma: there is no body to unfold | a stronger contract (R1); in the exercise the abstract module is frozen and already right |
| there is a difference in name of parameter 0 ('x' versus 'c') of function Val compared to corresponding function in the module it refines (and: unresolved identifier: x) | a resolution error, before verification: the redeclaration renamed a parameter | use the abstract module's parameter names |
| a refining function is not allowed to add preconditions | a resolution error: the redeclaration has a `requires` | remove it; the body must work for every argument |
| a compiled function cannot be changed into a ghost function in a refining module: Val | a resolution error: the redeclaration says `ghost function` | keep plain `function`, as in the abstract module |
| Warning: This ensures clause is part of a bodyless function (+ related location: refining module) | the refining module leaves a function out, so it has no body and its `ensures` is never proved. Warnings fail the checker | redeclare the function with a body |

---

## Part 1 · `NatCounter`

Statement: `CounterSpec` is an interface for a counter. `type C` is how a counter is stored, left
open. `Val(c)` is the number the counter `c` stands for: the **abstraction function**, from the
stored representation to the mathematical value. `Zero()` is a counter whose value is 0 and
`Inc(c)` one whose value is one more than `c`'s. These are bodiless functions: only their
contracts exist. `TwoIncs` (two increments from zero give value 2) is proved inside `CounterSpec`
from the contracts alone. `NatCounter` refines `CounterSpec` with `C = nat`; the stub already
redeclares `Val`, `Zero` and `Inc` with `CounterSpec`'s signatures, and you write the bodies.

### What a client of an interface knows

**R1 · a bodiless function with `ensures`, in an `abstract module`** changes the **context**:
wherever `Flip(t)` appears, its `ensures` at `t` is known, and nothing else, because there is no
body to unfold. `type S` with no `= …` says nothing about the values of `S`. So a lemma in the
abstract module is proved from the contracts alone; it is proved once and holds in every module
that refines this one. A non-abstract module may not leave a function bodiless (see *Reading the
verifier output*); an `abstract module` may. Placeholders: `SwitchSpec` with a switch state
`S`, `On(s)`, `Off()`, `Flip(s)` with `ensures On(Flip(s)) == !On(s)`, and the lemma `FlipTwice`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures On(Flip(s)) == !On(s)` | ✗ postcondition `ensures On(Flip(Flip(s))) == On(s)` |
| probe `assert On(Flip(s)) == !On(s);` | ✓ known |
| probe `assert On(s);` | ✗ unknown |

The first probe is the contract at work; the second shows that nothing about a particular state
is known. Without the contract, `FlipTwice` has nothing to go on.

### Giving the interface a body

**R2 · `module M refines Spec`, with a function redeclared with a body,** changes the **goal
list**: every `ensures` the function has in `Spec` becomes a goal for that body, checked in `M`.
The redeclaration repeats only the signature, with `Spec`'s parameter names; the `ensures` are
inherited, so you do not write them again (repeating one is allowed and changes nothing). A
redeclaration cannot add a `requires`. `type S = bool` fixes the representation. Inside `M` the
bodies are known as well, so `M` can prove facts that `Spec` could not. Placeholders:
`BoolSwitch` with `type S = bool`, `On(s) = s`, `Off() = false`, `Flip(s) = !s`.

| Experiment | Verifier |
|---|---|
| probe `if s then true else` | ✗ postcondition `ensures On(Flip(s)) == !On(s)` |
| probe `assert Flip(s) == !s;` | ✓ known |

The first probe makes `Flip(true)` return `true`. The error is reported at the body in
`BoolSwitch`, and its related location is the `ensures` in `SwitchSpec`: the contract was
written once, in the interface, and every implementation must meet it.

### Worked combinations

**W1 · R1 + R2:** a parity bit. `ParitySpec` proves from its contracts alone that two ticks from
the start land on an even value (R1). `NatParity` stores the number of ticks as a `nat`, and its
abstraction function `Even(p) = p % 2 == 0` computes the abstract value from it: the stored value
and the value it stands for need not be the same. Each body is checked against the inherited
`ensures` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `ensures Even(Start())` | ✗ postcondition `ensures Even(Tick(Tick(Start())))` |
| off W1 `ensures Even(Tick(p)) == !Even(p)` | ✗ postcondition `ensures Even(Tick(Tick(Start())))` |
| probe `1 +` | ✗ postcondition `ensures Even(Tick(p)) == !Even(p)` |

The exercise is W1 with a counter for the parity bit: there `C = nat` stores the value itself, so
`Val` is simpler than `Even`.

## Traps

- **Same parameter names.** Renaming `c` to `x` in a redeclaration is rejected before
  verification: "there is a difference in name of parameter 0 ('x' versus 'c')", plus "unresolved
  identifier: x" in the body, because the body is read with the abstract module's names.
- **No new `requires`.** A refining function must accept every argument the interface allows:
  "a refining function is not allowed to add preconditions".
- **The error appears where the body is, not where you went wrong.** With `Val` still `0`, the
  error is at `Inc`'s body: `Val` has no contract of its own, so only `Zero` and `Inc` are
  checked, through it. Fix the abstraction function first.
- **Leaving a function out is not a shortcut.** If `NatCounter` drops `Zero`, it inherits it
  without a body. Dafny then never proves `Zero`'s `ensures` and warns ("part of a bodyless
  function"); the checker treats warnings as errors.
- **`TwoIncs` needs no work.** It was proved in `CounterSpec` from the contracts, and your bodies
  now satisfy those contracts. A client that uses `CounterSpec` relies only on its contracts.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an interface | `abstract module Spec { type S  function F(s: S): T ensures … }` | R1 |
| a type whose representation is left open | `type S` (in an abstract module) | R1 |
| a lemma every implementation inherits | `lemma L() ensures … { … }` in the abstract module, from contracts only | R1 |
| an implementation | `module M refines Spec { type S = nat  … }` | R2 |
| give an inherited function a body | repeat its signature, same parameter names, no `ensures`: `function F(s: S): T { … }` | R2 |
| the value a stored state stands for | an abstraction function `Val(s)`, `Even(p)`, … with a body in `M` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
