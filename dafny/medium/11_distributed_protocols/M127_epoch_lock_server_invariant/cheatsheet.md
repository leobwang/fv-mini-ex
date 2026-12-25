# M127 · Epoch lock server: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequence update `s[i := v]`, sets, `exists` and `forall`. **New here:** a protocol
as a ghost state machine (`Init`, named steps, `Next`) over a set network, the three obligations
of an inductive invariant, witnesses for an `exists` goal, naming a known `exists` with `:|`, and
splitting `Next` into its steps.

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
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M127` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at an `exists` line) | the `ensures` is an `exists` and no witness term is in the proof | `assert P(t);` at a concrete witness `t` (R1) |
| assertion might not hold (+ related location at one conjunct of a predicate) | the asserted predicate fails at that conjunct for the arguments you gave; one error per failing conjunct | change the witness so that conjunct holds (the wrong epoch, or the wrong place) |
| value does not satisfy the subset constraints of 'nat' | an `int` is passed where a `nat` is expected, often a `:\|` variable written without a type | write the type: `var e: nat :\| …` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists, such as a step's parameter before the split on `Next` | split first: `if exists a :: StepA(…) { var a :\| StepA(…); … }` (R3) |
| a postcondition could not be proved, reported at an `if` or `} else {` line | that branch's path ends without the `ensures` | the missing witness assert in that branch |

---

## Part 1 · `InitInv`

Statement: the protocol is a ghost state machine. A state has `held` and `epoch` (one entry per
node, `WF` says both have length 3) and `net`, the set of every `Grant` ever sent. `Init` is the
start state, `Release(s, s', i, j)` and `Accept(s, s', m)` are the two kinds of step, each with its
parameters, and `Next(s, s')` says some step with some parameters leads from `s` to `s'`. A
property that holds at `Init` and is kept by every `Next` step holds in every reachable state: that
is an **inductive invariant**. Here it is frozen: `Inv(s)` says some epoch `e` and some place `loc`
satisfy `LockAt(s, e, loc)`. Its three obligations are `InitInv`, `InvStep` and `InvSafe`
(`Inv ==> Safety`). `InvSafe` verifies with an empty body: from a known `exists`, the verifier
uses the facts inside it by itself. The other two have an `exists` as their **goal**, and that is
the part the verifier will not do alone.

**R1 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it only tries terms already in the proof. Asserting `P` at a concrete `t`
puts the term `P(t)` in, and the `exists` follows. A wrong witness fails, and the related location
is the conjunct of `P` that fails at `t`; that tells you what to change. Placeholders: the guide's
`Pair(x, y)`, `Half(p, k)` (`x == 2k` and `y >= k`), `EvenInv(p)` (some `k: nat` has `Half(p, k)`).

| Experiment | Verifier |
|---|---|
| probe `assert EvenInv(p);` | ✗ unknown |
| probe `assert Half(p, 2);` | ✗ assertion `&& p.x == 2 * k` |
| off R1 `assert Half(p, 3);` | ✗ postcondition `exists k: nat :: Half(p, k)` |

The first probe is the stub's situation: the `exists` is true, but nothing names a `k`.

## Part 2 · `InvStep`

Statement: from `Inv(s)` and one `Next` step from `s` to `s'`, prove `Inv(s')`. Three moves: name
the witnesses `Inv(s)` already has (R2), split `Next` into its two steps with their parameters
(R3), and in each branch give the new witness (R1). W1 does all three on the guide's machine.

**R2 · `var k: nat :| Half(p, k);`** changes the **context**. From a known `exists` (a `requires`,
or an earlier fact) it takes a name `k` with `Half(p, k)` known, and nothing else about `k`. The
name is what you build the next witness from. Usually you declare and choose at once. In the
guide, `k` is declared first (as `0`) only so that the file still resolves with the step
commented out; the line after the step, `assert Half(p.(x := p.x + 2, y := p.y + 1), k + 1);`, is
an R1 step built from the name. Write the type: with `var j :| Half(p, j);` alone Dafny infers `j`
from its uses, and a later `j + 1` passed where `Half` expects a `nat` makes `j` an `int`.
Placeholders: `p: Pair` with `EvenInv(p)`, `ensures EvenInv(p.(x := p.x + 2, y := p.y + 1))`.

| Experiment | Verifier |
|---|---|
| probe `assert p.x == 2 * k;` | ✗ unknown |
| probe `var j :\| Half(p, j); assert Half(p.(x := p.x + 2, y := p.y + 1), j + 1);` | ✗ unknown |
| off R2 `k :\| Half(p, k);` | ✗ assertion `&& p.x == 2 * k` |
| probe `assert k == p.x / 2;` | ✓ known |

Before the step `k` is still `0`, so the first probe fails. The second probe is the untyped form:
it fails with "value does not satisfy the subset constraints of 'nat'" twice (at `Half(p, j)` and
at `j + 1`) plus an "assertion might not hold". Without the step, the R1 line after it is checked
at `k == 0` and fails at the conjunct `x == 2k`. After the step, `k` is pinned down: the only such
value is `p.x / 2`.

**R3 · `if exists d: nat :: Add(p, p', d) { var d: nat :| Add(p, p', d); … } else { … }`**
changes the **goal list**: one goal per kind of step. A `:|` needs a known `exists`. Before the
`if`, `Step(p, p')` is only a disjunction of two steps, so a `:|` for the `Add` parameter fails
("cannot establish the existence of LHS values that satisfy the such-that predicate"). In the
first branch the condition is a known `exists`, so the `:|` names the step's parameter `d`, with
`Add(p, p', d)` known. In the `else` branch the first disjunct of `Step` is false, so the other one
is known. With more step kinds, nest the `if`s, or end with a `:|` for the last one.
Placeholders: `Step(p, p')`, which is `(exists d: nat :: Add(p, p', d)) || Reset(p, p')`; the
lemma returns the parameter of an `Add` step, `ensures Reset(p, p') || Add(p, p', d)`, and `d`
starts at `0` only so that the file resolves with the step commented out.

| Experiment | Verifier |
|---|---|
| probe `var d0: nat :\| Add(p, p', d0);` | ✗ unknown |
| probe `assert Add(p, p', d);` | ✗ unknown |
| off R3 `d :\| Add(p, p', d);` | ✗ postcondition `ensures Reset(p, p') \|\| Add(p, p', d)` |
| probe `assert Reset(p, p');` | ✓ known |

The first probe sits before the `if`: that is the error you get if you try to name a step's
parameter without splitting first.

### Worked combination

**W1 · R2 + R3 + R1:** `Step` keeps `EvenInv`. Name the old witness `k` (R2), split on the step
(R3), and give each branch its new witness (R1): `Add` with parameter `d` moves it to `k + d`,
`Reset` to `0`. Keeping the old witness in the `Add` branch fails at the conjunct that the step
broke.

| Experiment | Verifier |
|---|---|
| probe `assert Half(p', k);` | ✗ assertion `&& p.x == 2 * k` |
| off W1 `assert Half(p', k + d);` | ✗ postcondition `if exists d: nat :: Add(p, p', d) {` |
| off W1 `assert Half(p', 0);` | ✗ postcondition `} else {` |

A missing witness is reported at the branch whose path ends without it: the `if` line for the
first branch, the `} else {` line for the second. In the exercise, the old witness in a branch
fails at the conjuncts of `LockAt` that the step changed, which tells you how the step moved the
lock and the epoch.

## Traps

- **Empty bodies fail even though every fact is easy.** The verifier proves each conjunct of
  `LockAt` at the new state by itself, once it has the term `LockAt(s', e', loc')` to check.
  Without a witness it has nothing to check: the error points at the `exists` line of `Inv`.
- **Type the `:|` variables that go into a `nat`.** `var e, loc :| LockAt(s, e, loc);` makes `e`
  an `int`, because a later witness passes `e + 1` where a `nat` is expected (R2's second probe):
  "value does not satisfy the subset constraints of 'nat'" at that line and at every `LockAt`
  with `e`. Write `var e: nat, loc: Loc :| …`. (`i`, `j` and `m` in the step branches get
  their types from `Release` and `Accept`.)
- **One `:|` per step, inside its branch.** A single
  `var i: Node, j: Node, m: Msg :| Release(s, s', i, j) || Accept(s, s', m);` followed by
  `if Release(s, s', i, j)` verifies the `Release` branch, but the `Accept` branch then fails with
  three "assertion might not hold" errors. Split on `exists` first, as in R3.
- **Do not change `InvSafe`.** It is frozen and already proved; the work is the two lemmas after it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the usual missing fact is a witness.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists x :: P(x)` | `assert P(t);` at a concrete `t` | R1 |
| find which part of a wrong witness fails | read the related location: the conjunct of `P` | R1 |
| use a known `exists x :: P(x)` by name | `var x: T :\| P(x);` (with the type) | R2 |
| one goal per kind of step | `if exists a: A :: StepA(s, s', a) { var a: A :\| StepA(s, s', a); … } else { … }` | R3 |
| name a step's parameter | `:\|` only inside the branch whose condition is that step's `exists` | R3 |
| prove `Init ==> Inv` for an `exists` invariant | one witness assert at the start state | R1 |
| prove `Inv && Next ==> Inv'` | name the old witness, split `Next`, a new witness per branch | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
