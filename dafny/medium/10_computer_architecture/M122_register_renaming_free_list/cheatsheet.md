# M122 · Register renaming and the free list: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the declaration **Rn_…** there.
Toggle its step or uncomment its probes and watch the same results appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and their fields, sequences (`s[i]`, `s[i := v]`, `x in s`),
sets (`x in A`, `A - {x}`, `A + {y}`, `|A|`), `ghost predicate` and `ghost function`, lemmas with
`requires`/`ensures`. **New here:** register renaming (alias table, physical register file, free
list), a data invariant you write yourself and frozen lemmas with empty bodies that test it, a
pairwise-distinct (injective) table, the size of a set after removing and adding one element, an
abstraction function read through an index table, and reading a failing lemma's related
locations to find the missing conjunct.

**Register renaming.** An instruction names an **architectural register** (here `r0..r3`, the ISA's
registers). An out-of-order core keeps the values in a larger **physical register file** `prf`
(here `p0..p7`). The **register alias table** `rat` says, for each architectural register `r`, which
physical register `rat[r]` holds its current value. Every instruction that writes `rd` gets a
fresh physical register `p` from the **free list** `free`, writes its result there, and `rat[rd]`
becomes `p`. Two writes to `rd` then go to two different physical registers, so a later write
never has to wait for an earlier reader (the write-after-read and write-after-write "false
dependences" disappear). The old physical register of `rd` holds a value nobody can name any
more, so it goes back to the free list. The MIPS R10000 renamed its integer registers onto
64 physical ones with a map table and a free list; it freed the old register only when the
redefining instruction **graduated** (retired), so that a mispredicted branch or an exception could
roll the map back. This model is in order and has no speculation, so `Exec` frees it at once (the
named deviation in the GOAL). **`Arch(s)`** is the abstraction function: the ISA's view of the
state, register `r` holding `prf[rat[r]]`. "Renaming is invisible" is the commuting diagram
`Arch(Exec(s, …)) == ArchStep(Arch(s), …)`: running the renamed machine and then looking through
`rat` gives what the ISA would compute.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M122` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the lemma's `ensures` does not follow from its `requires` and what the verifier unfolds | here: strengthen `Inv`; the lemma bodies are frozen |
| Related location: this proposition could not be proved (inside `Inv`) | the conjunct of `Inv` that the step breaks: it may be true, but `Inv` does not say enough to keep it | add a supporting conjunct that rules out the bad state (R4) |
| index out of range (at a line of `Inv`) | `Inv`'s body is checked on its own, without `WF`, so `s.rat[r]` needs `r < \|s.rat\|` right there | bound the index by `\|s.rat\|` |
| function precondition could not be proved | a function with a `requires` (`Arch`, `Exec`) is used where its `requires` is not known, e.g. inside `Inv` | do not call `Arch` in `Inv`; state facts about `rat`, `free` and `prf` directly |
| assertion might not hold | the asserted fact is not known there (guide probes) | the step that would supply it |

---

## Part 1 · `Inv`

Statement: write the body of `ghost predicate Inv(s: R)`. The three frozen lemmas after it are its
tests, with empty bodies, so each must follow from `WF` and `Inv` by themselves: `InitInv` (the
start state satisfies `WF` and `Inv`), `ExecOk` (for every instruction and every `p` in `free`:
`Exec` keeps `WF` and `Inv`, and `Arch` commutes with it), and `FreeCount` (`free` has exactly
`NP - NA` members, so it has one to give). `Inv := true` fails `ExecOk` and `FreeCount`;
`Inv := false` fails `InitInv`. There is no proof code to write: each failure says what `Inv` lacks.

### Tables and sets

**R1 · `s[k := v]` keeps a pairwise-distinct table distinct when `v !in s`** (`requires v !in s`
changes the **context**). `Distinct(s)` is `forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]`: no
value occurs twice, so the table is injective (one-to-one). Updating entry `k` keeps every other
entry, so the result is distinct exactly when `v` differs from all of them. The probes show that
the `i < j` form gives the `i != j` form, and "entry `k` differs from every other entry", with no
step. Placeholders: `s: seq<nat>`, `k < |s|`, `v: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `requires v !in s` | ✗ postcondition `ensures Distinct(s[k := v])` |
| probe `assert forall i, j :: 0 <= i < \|s\| && 0 <= j < \|s\| && i != j ==> s[i] != s[j];` | ✓ known |
| probe `assert forall i :: 0 <= i < \|s\| && i != k ==> s[i] != s[k];` | ✓ known |

**R2 · set size: `|A + {y}| == |A| + 1` needs `requires y !in A`**, which changes the **context**.
Adding an element that is already a member changes nothing, so then the size stays. The verifier
knows some size facts with no step: removing a member lowers the size by one, a literal of
distinct numbers has its obvious size, and a set whose size is not 0 has a member (so an `exists`
over a set of known size needs no witness). It does not know that a subset is no larger: for
`A <= B` that needs a step, `assert B == A + (B - A);` (or an induction lemma). Placeholders:
`A B: set<nat>`, `x y: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires y !in A` | ✗ postcondition `ensures \|A + {y}\| == \|A\| + 1` |
| probe `assert x in A ==> \|A - {x}\| == \|A\| - 1;` | ✓ known |
| probe `assert \|{5, 6, 7}\| == 3;` | ✓ known |
| probe `assert \|A\| == 3 ==> exists z :: z in A;` | ✓ known |
| probe `assert B <= A ==> \|B\| <= \|A\|;` | ✗ unknown |

In the exercise `Exec` does both at once: `(s.free - {p}) + {s.rat[rd]}`.

### A view through a table

**R3 · a view through an index table, and `requires c !in dial`,** which changes the **context**.
`Shown(dial, book)` is `seq(|dial|, k requires 0 <= k < |dial| => book[dial[k]])`: button `k` shows
the number of contact `dial[k]`. Two sequences are compared element by element with no step, so
"the view is unchanged" verifies with an empty body when every button's value is. Overwriting
`book[c]` for a contact that no button names changes no button. The probe then points button `k`
at `c`: the view changes at `k` only, to the new value. `Arch` in the exercise is such a view,
with `rat` for `dial` and `prf` for `book`. Placeholders: `dial: seq<nat>`, `book: seq<int>`,
`c < |book|`, `v: int`, `k < |dial|`.

| Experiment | Verifier |
|---|---|
| off R3 `requires c !in dial` | ✗ postcondition `ensures Shown(dial, book[c := v]) == Shown(dial, book)` |
| probe `assert Shown(dial[k := c], book[c := v]) == Shown(dial, book)[k := v];` | ✓ known |

### Finding the missing conjunct

**R4 · an invariant lemma with an empty body** (`requires Ok(t) ensures Ok(Step(t))`) changes the
**goal list**. The verifier unfolds `Ok` and `Step` by itself. When the lemma fails, the error has
two related locations: the `ensures`, and "this proposition could not be proved" at the **conjunct
of `Ok` that the step breaks**. A conjunct can hold in every reachable state and still not be kept
by a step, because some unreachable state satisfies `Ok` and steps out of it (a counterexample to
induction). The fix is a **supporting conjunct** that rules that state out. The guide's lot: every
parked car has a permit; `Replace(t, k, c)` sends away the car in spot `k`, cancels its permit and
parks a new car `c`. If another spot holds the same car number, that car loses its permit. Ok is
written one conjunct per line, so a line can be commented out. Placeholders:
`Lot(cars: seq<nat>, permits: set<nat>)`, `k < |cars|`, a new car `c !in cars`.

| Experiment | Verifier |
|---|---|
| off R4 `&& Distinct(t.cars)` | ✗ postcondition `ensures R4_Ok(Replace(t, k, c))` (related location: the first conjunct, `t.cars[k] in t.permits`) |

The lot *removes* a car from a set and needs the others to stay in it. The exercise's `Exec` *adds*
a register to a set: ask which registers must stay out of it.

### Worked combination

**W1 · R3 + R4:** a double-buffered screen. The display shows buffer `front`; `Draw` writes into
buffer `back`; `Flip` swaps the two names, so the viewer never sees a half-drawn frame. `W1_Ok`'s
first conjunct holds only sizes and bounds (`Draw`'s precondition). The second is the design:
`Draw` writes a buffer the screen does not show (R3), and `Flip` keeps that (R4). Without it,
`Draw` may overwrite the buffer on screen. Double buffering is renaming with one name and two
storage slots.

| Experiment | Verifier |
|---|---|
| off W1 `&& s.front != s.back` | ✗ postcondition `ensures Seen(Draw(s, v)) == Seen(s)` |

The exercise has four names, eight slots, and a set of spare slots instead of one `back`.

## Traps

- **`Inv` is checked on its own.** Its body must be well-formed for every `s`, with no `WF`. A
  conjunct `forall r :: 0 <= r < NA ==> s.rat[r] …` gives "index out of range": bound `r` by
  `|s.rat|`, or make `WF(s)` the first conjunct.
- **`s.free != {}` is kept by every step and still fails.** `Exec` always puts `rd`'s old register
  back, so a nonempty list stays nonempty. But `FreeCount` asks for the exact size: `free` never
  grows or shrinks, it stays at exactly `NP - NA` members, and "nonempty" does not give that.
- **The `Arch` error has no related location inside `Inv`.** A failing
  `Arch(Exec(…)) == ArchStep(…)` points only at the `ensures`: ask for which state `s` and which
  `p` the write `prf[p := v]` would change what an architectural register reads.
- **The related location names the conjunct that breaks, not the one that is missing.** Leave the
  broken conjunct in; add what rules out the state that breaks it (R4).
- **`true` and `false` are rejected.** `Inv := true` fails `ExecOk`'s `Arch` ensures and
  `FreeCount`; `Inv := false` fails `InitInv`. Every `Inv` that passes holds of every state `Exec`
  reaches from the start state.
- **No witness needed for `exists p :: p in s.free`.** A set whose size is known not to be 0 has a
  member (R2's probe); the size conjunct gives it.
- **Real cores free later.** The R10000 returns the old register at retirement, not at execute,
  because a squashed instruction must be able to restore the old mapping. A model with
  speculation would need the old register in a reorder-buffer entry and a rollback step; this one
  is in order.
- **Several errors: fix the first.** A failing `ensures` is assumed afterwards. `./check` shows the
  first errors of a long report as one line each; run `./check -v dafny M122` or read the editor's
  Problems panel for the rest.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a conjunct you can switch off | one per line, `&& …` | R4 |
| no value twice in a table | `forall i, j :: 0 <= i < j < \|s\| ==> s[i] != s[j]` | R1 |
| update keeps a table distinct | the new value is not in the table (`v !in s`) | R1 |
| a set's size after adding `y` | `\|A + {y}\| == \|A\| + 1` when `y !in A` | R2 |
| a set's size after removing a member | `\|A - {x}\| == \|A\| - 1` when `x in A` (known) | R2 |
| a member of a set of known size | nothing: `\|A\| == n > 0` gives `exists z :: z in A` | R2 |
| a subset `A <= B` is no larger | `assert B == A + (B - A);`, or an induction lemma (not known by itself) | R2 |
| a write that does not change a view | the written slot is named by no index of the view | R3 |
| a lemma fails on `Inv(Step(…))` | read the related location: that conjunct breaks; add what rules out the bad state | R4 |
| a lemma fails on a view `ensures` | find the state where the step changes what a reader sees; rule it out in `Inv` | R3, W1 |
| index a seq inside `Inv` | bound by `\|s.rat\|`, not by a constant | |
| try a checkpoint | a copy of the file, checked with `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
