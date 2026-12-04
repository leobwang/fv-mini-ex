# M129 · Lock server refines one lock: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is the function `Blank` and the lemma `R1_blank`; W1 is `W1_refines`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M127: a protocol as a ghost state machine (`Init`, named steps, `Next`), an `exists`
invariant and its obligations, a witness `assert P(t);` for an `exists` goal, naming a known
`exists` with `var x: T :| P(x);`, and splitting `Next` with `if exists … { var … :| …; } else { … }`.
Dafny basics: lemmas, datatypes, sequences. **New here:** refinement to a spec machine through an
abstraction function, `:|` inside a function body, a function's `requires` at each use, pinning
lemmas, and stuttering.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the part of a predicate that failed. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M129` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| function precondition could not be proved (+ related location `requires Inv(s)` and the `exists` line of `Inv`) | `Abs(t)` is written where `Inv(t)` is not known | call the lemma that ensures `Inv(t)` first (`InvStep`, `InitInv`) (R2) |
| a precondition for this call could not be proved | the same for a lemma call, e.g. `AbsHolder(s', …)` before `Inv(s')` is known | the same |
| a postcondition could not be proved on this return path, reported at an `if` or `} else {` line (+ related location the `SpecNext` ensures) | that branch ends without a spec step: `SpecNext` is an `exists` over the node and no witness was given | `assert SpecRelease(Abs(s), Abs(s'), i);` or the `SpecAcquire` one (W1) |
| assertion might not hold (+ related location `a == None && a' == Some(i)`) | the spec step's assert fails at one of its halves; the column points at the half (here `a' == Some(i)`: `Abs(s')` is not known) | a pinning lemma at `s'` (R3) |
| a postcondition could not be proved on this return path, in `AbsHolder` (+ related location `ensures Abs(s) == Some(i)`) | your `Abs` does not name the holder | map `HeldBy(n)` to `Some(n)` |

---

## Part 1 · `Abs`

Statement: a **refinement** proof shows that the protocol behaves like a much smaller **spec
machine**. Here the spec state is an `Option<Node>`: `Some(i)` when node `i` holds the one lock,
`None` when it is free. The **abstraction function** `Abs` maps each protocol state to a spec state.
Refinement then means: `Abs` of the initial state is the spec's initial state, and every protocol
step moves `Abs` by one spec step, or leaves it unchanged (a **stutter**). `Abs` needs only be
defined on states that satisfy `Inv`, so it has `requires Inv(s)`. Two frozen lemmas,
`AbsHolder` and `AbsFree`, **pin** `Abs` down: a holder `i` gives `Some(i)`, no holder gives
`None`. Their bodies are empty and frozen, so the verifier must prove them from your `Abs` alone;
a constant `Abs` fails them.

**R1 · `var k: nat :| BlankAt(t, k); k` in a function body** changes the **context** at every use
`Blank(t)`: `Blank(t)` is some `k` with `BlankAt(t, k)`, always the same one for the same `t`, and
that is all the verifier knows about it. The `:|` needs its `exists` known, which the function's
`requires` supplies. This is an abstraction function: it reads the witness of the invariant and
returns the spec state. Placeholders: the guide's `Strip(cells)`, a row of tiles with `0` as the
blank; `BlankAt(t, k)` (cell `k` is the one blank); `OneBlank(t)` (some `k: nat` has
`BlankAt(t, k)`); `Blank(t)`, the blank's position.

| Experiment | Verifier |
|---|---|
| probe `assert BlankAt(t, Blank(t));` | ✓ known |
| probe `assert t.cells[Blank(t)] == 0;` | ✓ known |
| probe `assert Blank(t) == 0;` | ✗ unknown |

In the exercise the witness is a pair, `var e: nat, loc: Loc :| LockAt(s, e, loc);`, and the
value is read off `loc`. Which witness Dafny picks does not matter: the holders conjunct of
`LockAt` fixes `loc`.

## Part 2 · `RefinesInit`

Statement: from `Init(s)`, prove `Inv(s)` and `SpecInit(Abs(s))`. The second `ensures` mentions
`Abs(s)`, which is defined only where `Inv(s)` holds; the first `ensures` comes first so that the
second is well-formed.

**R2 · a function's `requires` at each use** changes the **goal list**: writing `Blank(t')` adds
the goal `OneBlank(t')`. A lemma call that ensures it (the guide's `Keeps`, the exercise's
`InitInv` and `InvStep`) supplies it. Placeholders: `Move(t, t')`, one move of the strip, and the
given `Keeps(t, t')`: `OneBlank(t) && Move(t, t') ==> OneBlank(t')`.

| Experiment | Verifier |
|---|---|
| off R2 `Keeps(t, t');` | ✗ precondition `assert Blank(t') < \|t'.cells\|;` |

The error is "function precondition could not be proved", and its related locations are the
`requires OneBlank(t)` of `Blank` and the `exists` line of `OneBlank`.

## Part 3 · `RefinesStep`

Statement: from `Inv(s)` and one `Next` step, prove `Inv(s')` and that the step maps to a spec
step: `SpecNext(Abs(s), Abs(s'))`, or the stutter `Abs(s) == Abs(s')`. `SpecNext` is an `exists`
over the node, so each branch gives the spec step and its node, as a witness (M127's R1).

**R3 · a pinning lemma call `BlankIs(t', 2);`** changes the **context**: its `ensures` says what
the function's value is at that state. The verifier knows `Blank(t')` only as "some `k` with
`BlankAt(t', k)`". To conclude `k == 2` it must use the `forall` of `BlankAt` at cell 2, and it
uses a `forall` only at terms already in the proof: nothing mentions `t'.cells[2]`. The lemma's
`requires` mentions it, and its `ensures` gives the value outright. Placeholders:
`BlankIs(t, k)`: `OneBlank(t)` and cell `k` blank give `Blank(t) == k` (it verifies with an empty
body, like the exercise's `AbsHolder`); a strip `t'` whose cells are `t`'s with cell 2 set to `0`.

| Experiment | Verifier |
|---|---|
| probe `assert Blank(t') == 2;` | ✗ unknown |
| off R3 `BlankIs(t', 2);` | ✗ postcondition `ensures Blank(t') == 2` |

In the exercise the same gap appears in the `Accept(m)` branch: `Abs(s')` is a `:|` choice, and the
verifier does not use the holders conjunct at `m.dst` by itself. `AbsHolder(s', m.dst);` gives
`Abs(s') == Some(m.dst)`. (`Abs(s)` there it works out alone: under `Inv`, a grant above
`epoch[m.dst]` is the one in flight, so nobody holds.)

### Worked combination

**W1 · R2 + R3 (+ M127's split and witness):** the strip refines the spec machine whose state is
the blank's position `p` and whose one step is `Go(p, p', j)` (`p' == j`); `SpecMove(p, p')` is
`exists j: nat :: Go(p, p', j)`. First `Keeps(t, t')` (R2). Split `Move` into its two kinds. A
`Slide(i, j)` moves the blank to cell `j`: pin `Blank(t')` at `j` (R3), then assert `Go` at `j`
(the witness). A `Paint(i, v)` is a stutter: name the old blank `k` and pin `Blank(t')` at `k`.

| Experiment | Verifier |
|---|---|
| off W1 `Keeps(t, t');` | ✗ precondition `BlankIs(t', j);` · ✗ precondition `BlankIs(t', k);` |
| off W1 `BlankIs(t', j);` | ✗ assertion `p' == j` |
| probe `assert SpecMove(Blank(t), Blank(t'));` | ✗ unknown |
| off W1 `assert Go(Blank(t), Blank(t'), j);` | ✗ postcondition `if exists i: nat, j: nat :: Slide(t, t', i, j) {` |
| off W1 `BlankIs(t', k);` | ✗ postcondition `} else {` |

The probe is the `exists` goal with no witness: the verifier does not invent the `j`. In the
exercise no step stutters: `Release(i, j)` is `SpecRelease` at node `i`, `Accept(m)` is
`SpecAcquire` at node `m.dst`. The stutter disjunct is part of the general statement, and a
protocol with internal steps needs it.

## Traps

- **`Abs(s')` before `InvStep`.** Without `InvStep(s, s');` the first use of `Abs(s')` fails
  ("function precondition could not be proved"), and so does a call `AbsHolder(s', …)` ("a
  precondition for this call could not be proved"). A failed check is assumed afterwards, so
  `ensures Inv(s')` itself is not reported: fix the first error first.
- **The wrong pinning lemma.** In the `Accept` branch `AbsFree(s);` does not help: `Abs(s)` is
  already known, and the assert still fails at `a' == Some(i)`. The missing fact is about `s'`.
- **Mentioning the term works too.** `assert s'.held[m.dst];` in place of `AbsHolder(s', m.dst);`
  also verifies: it puts the term that the holders `forall` needs into the proof (R3). The pinning
  lemma says what you mean.
- **Other `Abs` bodies pass.** `if exists i: Node :: s.held[i] then Some(var i: Node :| s.held[i]; i) else None`
  verifies with the same lemma bodies. Without the type (`var e, loc :| …`) the solution's `Abs`
  still verifies: `e` is only passed to `LockAt`, which makes it a `nat` (unlike M127, where
  `e + 1` made it an `int`).
- **A wrong `Abs` fails.** The constant `None` fails `AbsHolder` (and `RefinesInit` and the
  `Release` branch); the constant `Some(0)` also fails `AbsFree` and the `Acquire` branch;
  `Some(0)` in place of `Some(loc.node)` fails `AbsHolder` and the `Release` branch. That is what
  the pinning lemmas are for.
- **Do not change the frozen lemmas.** `InitInv`, `InvStep`, `AbsHolder` and `AbsFree` are part of
  the spec. The work is `Abs`'s body and the two `Refines` lemmas, between the frozen `{` and
  its `}`: the opening brace sits inside the spec region, so no clause can be added to them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the usual missing fact is `Inv` of the next state, a pinning lemma, or a
  spec-step witness.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an abstraction function over an `exists` invariant | `ghost function Abs(s: S): A requires Inv(s) { var x: T :\| P(s, x); F(x) }` | R1 |
| use `Abs(t)` | first make `Inv(t)` known: `InitInv(t);` / `InvStep(s, t);` | R2 |
| `Abs(t)`'s value at a state | call a pinning lemma: `AbsHolder(t, n);` | R3 |
| a spec step as the goal (`SpecNext` is an `exists`) | `assert SpecAcquire(Abs(s), Abs(s'), n);` with the node | W1 |
| refinement of `Init` | `Inv` lemma, then the spec's init follows | R2 |
| refinement of `Next` | `InvStep`, split `Next`, per branch: pin `Abs(s')` if needed, assert the spec step | W1 |
| a step that leaves `Abs` unchanged | a stutter: prove `Abs(s) == Abs(s')` (pin both) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
