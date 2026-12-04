# E122 · Join in a diamond security lattice: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, functions and predicates, `if-then-else` expressions, lemmas
with `requires`/`ensures`. **New here:** a security lattice (levels ordered by "may flow to"), the
least upper bound (join) and greatest lower bound (meet), a predicate over a finite datatype that
the verifier decides case by case, a lemma with a frozen empty proof as the specification of a
function, and probing one concrete case with `assert`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E122` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (at a lemma's `{}`; related location: the `ensures`) | for some arguments the function the lemma talks about breaks that `ensures` | find the arguments with a concrete probe (R3), then fix that case of the function |
| Related location: this proposition could not be proved (inside `Flows`/`Sub`, at `a == b`) | the predicate is false for the failing arguments; Dafny marks its last disjunct, which says nothing about which arguments | a concrete probe (R3) |
| assertion might not hold | the asserted fact is not known there; on constructor values, it is false | read it as "false" and try another value |

---

## Part 1 · `Join`

Statement: a **security level** labels data. `Level` has four values: `Low` (public), `Left` and
`Right` (two separate compartments, such as two tenants' secrets) and `High` (both). `Flows(a, b)`
says data at level `a` may flow into a container at level `b`: `Low` flows everywhere, everything
flows to `High`, each level flows to itself, and nothing else. `Left` and `Right` are
**incomparable**: neither flows to the other. Drawn with `Low` at the bottom and arrows for
"flows to", the levels form a diamond, not a chain:

```
        High
       /    \
    Left    Right
       \    /
        Low
```

An **upper bound** of `a` and `b` is a level both flow to. The **join** `Join(a, b)` is the
**least** upper bound: an upper bound that flows to every other upper bound `c`. It is the level of
data computed from data at `a` and data at `b`. The frozen lemma `JoinIsLub` is the specification:
its first `ensures` is "upper bound", its second "least". Its proof is frozen as `{}`, so the only
thing you write is `Join`'s body. The least clause makes the join unique, so the lemma pins `Join`
down completely.

### Levels as a finite datatype

**R1 · a `predicate` over a datatype with finitely many values** changes the **context**: wherever
`Sub(x, y)` appears, its body is known. On constructor values the verifier computes it. On a
variable `x` it tries every constructor by itself, so a fact true for all values needs no case
split from you. Placeholders: the guide's `datatype Grant = NoGrant | Net | Disk | Gpu | AllGrant`
(what a sandboxed tool may touch) and `Sub(x, y)`, "grant `x` is contained in grant `y`", with the
same shape as `Flows`: `x == NoGrant || y == AllGrant || x == y`. `Net`, `Disk` and `Gpu` are
pairwise incomparable.

| Experiment | Verifier |
|---|---|
| off R1 `requires Sub(x, Net) && Sub(x, Disk)` | ✗ postcondition `ensures x == NoGrant` |
| probe `assert Sub(Net, AllGrant);` | ✓ known |
| probe `assert Sub(Net, Disk) \|\| Sub(Disk, Net);` | ✗ unknown |
| probe `assert Sub(NoGrant, x) && Sub(x, x) && Sub(x, AllGrant);` | ✓ known |

The lemma `R1_below_both` is the key fact for incomparable values: the only grant below both
`Net` and `Disk` is `NoGrant`. The verifier proves it by trying all five grants. The second probe
fails because it is false: two devices are incomparable.

### A lemma as the specification

**R2 · a lemma as the specification of a function** changes the **goal list**. The function has no
`ensures`. A separate lemma with an empty body states what it must satisfy, for all arguments. The
verifier proves the lemma by unfolding the function and the predicate at the lemma's arguments and
trying every constructor. If the function is wrong, the error is on the lemma's `ensures`, never
inside the function. Placeholders: `R2_Min(x, y)`, the smaller of two grants as on a chain
(`if Sub(x, y) then x else y`), and `R2_MinIsLower(x, y)`, "it is below both", for comparable
`x`, `y`.

| Experiment | Verifier |
|---|---|
| off R2 `if Sub(x, y) then x else` | ✗ postcondition `ensures Sub(R2_Min(x, y), x) && Sub(R2_Min(x, y), y)` |
| off R2 `requires Sub(x, y) \|\| Sub(y, x)` | ✗ postcondition `ensures Sub(R2_Min(x, y), x) && Sub(R2_Min(x, y), y)` |

The second row is the chain trap: "the smaller of the two" works only when one is below the other.
On `Net` and `Disk` the chain rule returns `Disk`, which is not below `Net`.

### Finding the failing case

**R3 · an `assert` at constructor arguments** changes the **context**: the verifier computes the
function there, so a probe at one concrete case shows which case breaks a lemma. A failing probe
on constructor values means the fact is false. Placeholders: `R2_Min` at `Net`, `Disk`, `AllGrant`.

| Experiment | Verifier |
|---|---|
| probe `assert R2_Min(Net, Disk) == Disk;` | ✓ known |
| probe `assert Sub(R2_Min(Net, Disk), Net);` | ✗ unknown |
| probe `assert Sub(R2_Min(Net, AllGrant), Net);` | ✓ known |

In the exercise, write such probes in a lemma of your own (JoinIsLub's proof is frozen), at the
pairs where `Join`'s branches disagree with what the lemma needs.

### The best bound

**R4 · a "greatest" (or "least") clause** `Sub(z, x) && Sub(z, y) ==> Sub(z, F(x, y))`, for every
`z`, changes the **goal**: `F(x, y)` must be at least as big as every common lower bound. A bound
alone is easy (`NoGrant` is below everything); this clause rules it out, and makes the bound
unique. Placeholders: `R4_floor(x, y, z)` (probes about `NoGrant`) and `R4_unique(m, x, y)`: if
`x` is in `y` and `m` is a greatest lower bound of both, then `m == x`.

| Experiment | Verifier |
|---|---|
| probe `assert Sub(NoGrant, x) && Sub(NoGrant, y);` | ✓ known |
| probe `assert Sub(z, x) && Sub(z, y) ==> Sub(z, NoGrant);` | ✗ unknown |
| off R4 `requires forall z :: Sub(z, x) && Sub(z, y) ==> Sub(z, m)` | ✗ postcondition `ensures m == x` |

The exercise's second `ensures` is the same clause upside down: `Join(a, b)` must flow to every
common upper bound `c`. The constant `High` is an upper bound of everything and fails it.

### Worked combinations

**W1 · R1 + R2 + R4:** the **meet** of two grants, the greatest grant contained in both (what a
tool keeps when two policies must both allow it). The comparable cases first, R2's chain rule in
both orders. What is left is two different devices, whose only common lower bound is `NoGrant`
(R1). The lemma `W1_MeetIsGreatestLower` is the specification (R2), with a greatest clause (R4).
The two probes are wrong shortcuts.

| Experiment | Verifier |
|---|---|
| off W1 `if Sub(x, y) then x else` | ✗ postcondition `ensures Sub(z, x) && Sub(z, y) ==> Sub(z, W1_Meet(x, y))` |
| off W1 `if Sub(y, x) then y else` | ✗ postcondition `ensures Sub(z, x) && Sub(z, y) ==> Sub(z, W1_Meet(x, y))` |
| probe `if x != y then NoGrant else` | ✗ postcondition `ensures Sub(z, x) && Sub(z, y) ==> Sub(z, W1_Meet(x, y))` |
| probe `if !Sub(x, y) && !Sub(y, x) then x else` | ✗ postcondition `ensures Sub(W1_Meet(x, y), x) && Sub(W1_Meet(x, y), y)` |

Dropping a comparable line, or answering `NoGrant` too often, still gives a lower bound, so the
greatest clause fails. Keeping `x` for two incomparable devices is not a lower bound at all.
`Join` is W1 upside down: upper bounds instead of lower, `Flows(a, b)` gives `b` instead of `a`,
and the incomparable case is the top of the diamond instead of the bottom.

## Traps

- **The diamond is not a chain.** The max rule `if Flows(a, b) then b else a` fails: on `Left` and
  `Right` it gives `Left`, and `Right` does not flow to `Left`. The error is on JoinIsLub's first
  `ensures`.
- **An upper bound is not enough.** The constant `High` satisfies the first `ensures` and fails the
  second: `Join(Low, Left)` must flow to `Left`. Data at `Low` mixed with data at `Left` is `Left`
  data, not `High` data; labelling it `High` would over-classify it.
- **The error is on the lemma.** `Join` has no `ensures`, so a wrong `Join` shows up as a
  postcondition error at JoinIsLub's `{}`. Its related location inside `Flows` (at `a == b`) does
  not tell you which levels fail; probe concrete pairs in a lemma of your own (R3).
- **JoinIsLub's proof is frozen.** You cannot add steps to it; it is checked as it stands, for all
  `a`, `b`, `c`. Only `Join`'s body is yours.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. On constructor values with no variables, though, a failing `assert` is false.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a finite set of levels | `datatype Level = Low \| Left \| Right \| High` | R1 |
| the order on levels | `predicate Flows(a: Level, b: Level) { … }` | R1 |
| a fact about every level | an empty-body lemma; the verifier tries every constructor | R1 |
| specify a function without `ensures` | `lemma L(a, b) ensures P(F(a, b)) {}` | R2 |
| the comparable cases of a join | `if Flows(a, b) then b else if Flows(b, a) then a else …` | R2, W1 |
| find the failing case | `assert P(F(Left, Right));` in a lemma of your own | R3 |
| upper bound | `Flows(a, J) && Flows(b, J)` | R4 |
| least upper bound | also `Flows(a, c) && Flows(b, c) ==> Flows(J, c)` for every `c` | R4 |
| join / meet of two incomparable levels | their only common upper / lower bound (list them case by case) | R1, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
