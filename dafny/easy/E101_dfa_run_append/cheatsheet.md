# E101 · Running a DFA on a concatenation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, sequences,
slices `s[1..]` and concatenation `u + v`. **New here:** the automaton model this topic uses (a
generic `datatype DFA<!S>` with a function-typed transition field, and the front-first run `Run`),
induction on a word whose hypothesis is needed at a **new start state**, and the two
extensionality steps that let a front-recursive function see through `u + v`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E101` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the `if` branch, the `else` branch, or the end of the lemma) the context does not give the `ensures` | the missing step on that path: the induction call (R1) or an extensionality assert (R2, R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `u[0]` where `\|u\| > 0` is not known | move the code under the `if \|u\| > 0` guard |
| formal type parameter 'S' is not used according to its variance specification (it is used left of an arrow) | a resolution error, before verification: a datatype `<S>` with a field of type `(S, char) -> S` | declare it `<!S>` |
| cannot prove termination; try supplying a decreases clause | a recursive call where the default measure (the parameters in order) does not go down, e.g. an `int` start position that comes first | `decreases \|w\|` |

---

## Part 1 · `RunAppend`

Statement: a **DFA** (deterministic finite automaton) over a state type `S` is the value
`DFA(delta, start, acc)`: `delta(q, c)` is the next state after reading character `c` in state
`q` (a total function: every state has a move on every character), `start` is the start state and
`acc(q)` says whether `q` is accepting. `Run(d, q, w)` is the state reached from `q` after reading
the word `w` (a `seq<char>`), **first character first**: `q` for the empty word, else
`Run(d, d.delta(q, w[0]), w[1..])`. A word `w` is accepted when `d.acc(Run(d, d.start, w))`; this
problem does not use `start` or `acc`, the later automaton problems do. `RunAppend` says that
reading `u + v` from `q` ends where reading `v` ends when it starts from the state `u` led to.

Two marks in the spec. `DFA<!S>`: the type `S` occurs to the left of an arrow in the type of
`delta`, `(S, char) -> S`, and Dafny accepts that only for a type parameter declared non-variant
with `!`; a plain `<S>` is a resolution error. `{:induction false}` on `RunAppend`: Dafny's
automatic induction is off, so the induction hypothesis is known only where your proof calls the
lemma. (Dafny's own induction does not find this proof either: with the attribute removed, the
empty body still fails.)

### Induction from a new start

**R1 · a recursive lemma call from a new start, `L(Step(p, w[0]), k, w[1..]);`** changes the
**context**: the lemma's own `ensures` at the shorter word `w[1..]` **and** the start
`Step(p, w[0])` becomes known (the induction hypothesis). A front-first function such as `Walk`
(or `Run`) unfolds `Walk(p, w)` to a walk on `w[1..]` from `Step(p, w[0])`, so a hypothesis from
the old start `p` is about the wrong term. Every argument of the call may change; only the
measure must go down. The call uses `w[0]`, so it sits under `if |w| > 0`; the empty word is the
base case. Placeholders: `Step(p, c)`, one move of a walker on the integer line (`'R'` right, any
other character left); `Walk(p, w)`, where the walker ends from `p` after the moves `w`, read
front first; `ensures Walk(p + k, w) == Walk(p, w) + k` (starting `k` further right ends `k`
further right). The guide's `Walk` and `R1_shift` carry `decreases |w|`, because their first
parameter is an `int` that does not go down; the exercise needs none (see Traps).

| Experiment | Verifier |
|---|---|
| probe `assert Walk(p + k, w) == Walk(Step(p + k, w[0]), w[1..]);` | ✓ known |
| probe `assert Walk(Step(p + k, w[0]), w[1..]) == Walk(Step(p, w[0]), w[1..]) + k;` | ✗ unknown |
| off R1 `R1_shift(Step(p, w[0]), k, w[1..]);` | ✗ postcondition `ensures Walk(p + k, w) == Walk(p, w) + k` |

The first probe shows that one unfolding is free; the second, that the fact about the new start
is not, until the call.

### The tail of a concatenation

**R2 · `assert (u + v)[1..] == u[1..] + v;`** changes the **context**. For `|u| > 0`,
`Walk(p, u + v)` unfolds by itself to a walk on `(u + v)[1..]`, and `(u + v)[0] == u[0]` is
known. But `(u + v)[1..]` and `u[1..] + v` are different terms to the verifier, so a hypothesis
about `u[1..] + v` does not apply. The assert makes it compare the two sequences element by
element (extensionality); afterwards they are the same term. Placeholders: `requires |u| > 0`,
`ensures Walk(p, u + v) == Walk(Step(p, u[0]), u[1..] + v)`.

| Experiment | Verifier |
|---|---|
| probe `assert (u + v)[0] == u[0];` | ✓ known |
| probe `assert Walk(p, u + v) == Walk(Step(p, u[0]), (u + v)[1..]);` | ✓ known |
| off R2 `assert (u + v)[1..] == u[1..] + v;` | ✗ postcondition `ensures Walk(p, u + v) == Walk(Step(p, u[0]), u[1..] + v)` |

### The empty prefix

**R3 · `assert u + v == v;`** (for an empty `u`) changes the **context**. The verifier knows
`u == []` and `|u + v| == |v|`, but not that `u + v` and `v` are the same term, so `Walk(p, u + v)`
does not turn into `Walk(p, v)`. The assert is extensionality again: equal lengths, equal
elements. Placeholders: `requires |u| == 0`, `ensures Walk(p, u + v) == Walk(p, v)`.

| Experiment | Verifier |
|---|---|
| probe `assert u == [];` | ✓ known |
| probe `assert \|u + v\| == \|v\|;` | ✓ known |
| off R3 `assert u + v == v;` | ✗ postcondition `ensures Walk(p, u + v) == Walk(p, v)` |

Both probes pass and the postcondition still fails without the step: knowing `u` is empty is not
the same as knowing the term `u + v` is `v`.

### Worked combinations

**W1 · R2 + R3 + a recursive call:** `CountR(w)` counts the `'R'`s of `w`, front first. Counting
over `u + v` adds the counts: `CountR(u + v) == CountR(u) + CountR(v)`. Split on `|u| > 0`. In
the branch, the tail assert (R2) and the call on `u[1..]`; `CountR` has no start position, so the
call is the plain one. In the `else` branch, `u + v` is `v` (R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert (u + v)[1..] == u[1..] + v;` | ✗ postcondition `ensures CountR(u + v) == CountR(u) + CountR(v)` |
| off W1 `W1_count(u[1..], v);` | ✗ postcondition `ensures CountR(u + v) == CountR(u) + CountR(v)` |
| probe `assert CountR(u + v) == CountR(v);` | ✗ unknown |
| off W1 `assert u + v == v;` | ✗ postcondition `ensures CountR(u + v) == CountR(u) + CountR(v)` |

The exercise is W1's shape with R1's call: `Run`, like `Walk`, changes its start state as it reads,
so the recursive call starts from the state after the first character.

## Traps

- **The hypothesis must start from the new state.** `RunAppend(d, q, u[1..], v)` is a valid call
  (it terminates) but proves a fact about the wrong term: the postcondition still fails on the
  `if |u| > 0` branch. Start from `d.delta(q, u[0])` (R1).
- **The base case is not free.** With `|u| == 0`, `Run(d, q, u)` is `q`, but `Run(d, q, u + v)`
  becomes `Run(d, q, v)` only after `assert u + v == v;` (R3). Without it the postcondition fails
  on the `else` branch.
- **Both branch steps are needed.** The call alone fails (the hypothesis is about `u[1..] + v`, the
  unfolding about `(u + v)[1..]`), and the assert alone fails (no hypothesis): the same
  postcondition error on the `if |u| > 0` branch.
- **Guard the call.** Calling the lemma on `d.delta(q, u[0])` outside the `if` gives "index out of
  range" at `u[0]`.
- **`DFA<!S>`, not `DFA<S>`.** The transition field `delta: (S, char) -> S` uses `S` left of an
  arrow, which a plain (covariant) `<S>` forbids: Dafny reports that 'S' is not used according to
  its variance specification and suggests `-S` or `!S`. Only `!S` fits: `S` also occurs to the
  right of an arrow and as a plain field (`start: S`), which `-S` rejects. The spec already says
  `<!S>`; your own automaton types need the same mark.
- **No `decreases` needed on `RunAppend`.** Dafny leaves a parameter whose type is a type
  parameter (`q: S`) out of the default measure, so the call that changes `q` and shortens `u`
  terminates by itself. The same lemma over an `int` state would fail with "cannot prove
  termination" until it says `decreases |u|`, as the guide's `R1_shift` does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here, a missing call or a missing extensionality step.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a word read front first | `if \|u\| > 0 { …; L(…, u[1..], …); } else { … }` in a lemma `L` | R1 |
| the hypothesis from the state after `u[0]` | `L(d, d.delta(q, u[0]), u[1..], v);` | R1 |
| turn off Dafny's own induction | `lemma {:induction false} L(…)` | R1 |
| unfold a front-recursive function past `u[0]` of `u + v` | `assert (u + v)[1..] == u[1..] + v;` | R2 |
| an empty prefix disappears | `assert u + v == v;` (when `\|u\| == 0`) | R3 |
| induction over `u + v` with no start state | R2's assert and the call under the guard, R3's assert in `else` | W1 |
| a generic automaton with a transition function | `datatype DFA<!S> = DFA(delta: (S, char) -> S, start: S, acc: S -> bool)` | |
| a recursion whose `int` first parameter does not go down | `decreases \|w\|` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
