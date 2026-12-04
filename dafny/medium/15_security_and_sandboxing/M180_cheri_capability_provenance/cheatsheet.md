# M180 · CHERI capabilities cannot be forged: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and `match`, sequences and
slices, ghost functions; left folds such as `Resolve` (M172). **New here:** proving a property of
every run of a machine: generalizing from the boot state to any state that satisfies the
invariant, induction on the program from the next state, a measure for a lemma whose first
argument grows, and reading a step function built from datatype updates `c.(tag := false)` and
map updates `mem[a := w]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M180` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return the context does not imply the `ensures`; in a lemma about a fold, usually the induction hypothesis is missing or is about the wrong state | a recursive call from the state after the first item (R2), the invariant as a `requires` (R1), or a call of the general lemma (R4) |
| Related location: this proposition could not be proved (pointing into `Safe`) | which conjunct of the predicate failed: Safe's register clause, its memory clause, or both (two errors) | the same fix; the location only says which part was not known |
| cannot prove termination; try supplying a decreases clause | the recursive call does not shrink the default measure (the parameters in order), which happens when the state parameter comes first | `decreases \|prog\|` (R3) |
| a precondition for this call could not be proved | a call's `requires` is not known at its arguments: for a recursive call from the next state, the invariant is not kept by one step | a stronger invariant (see "Why Safe covers memory" below) |
| assertion might not hold | the asserted fact is not known there | the call that would supply it |

---

## Part 1 · `Provenance`

Statement: a CHERI capability `Cap(tag, base, top, addr, perms)` is a pointer `addr` with the
range `[base, top)` it may access, the operations `perms` it allows (`PLoad`, `PStore`,
`PLoadCap`, `PStoreCap`), and a hardware `tag` bit; an untagged capability authorizes nothing,
whatever its other fields hold. A `Machine` has registers `regs` and memory `mem`, a map from
addresses to capability-sized words, each with its own tag. `Exec(m, i)` runs one instruction:

| Instruction | Effect (when its registers exist and its check passes; otherwise nothing) |
|---|---|
| `CSetBounds(cd, cs, len)` | `cd :=` `cs` narrowed to `[addr, addr + len)`; tagged only if `cs` was tagged and the new range lies inside the old one |
| `CAndPerm(cd, cs, mask)` | `cd :=` `cs` with `perms * mask` (set intersection) |
| `CIncOffset(cd, cs, off)` | `cd :=` `cs` with `addr + off`; bounds unchanged |
| `CClearTag(cd, cs)` | `cd :=` `cs` with the tag clear |
| `StoreData(cb, bits)` | if `CanUse(regs[cb], PStore)`: `mem[addr] :=` any bits, tag clear |
| `StoreCap(cb, cs)` | if `CanUse(regs[cb], PStoreCap)`: `mem[addr] := regs[cs]`, tag included |
| `LoadCap(cd, cb)` | if `CanUse(regs[cb], PLoadCap)`: `cd := mem[addr]`, tag included (an unwritten word is untagged) |

`CanUse(auth, p)`: `auth` is tagged, holds `p`, and its `addr` lies in `[base, top)`. `Run(m,
prog)` runs `prog` front to back, like M172's `Resolve`. `Init(root)` puts `root` in all `NRegs = 4`
registers with memory empty. `Within(c, root)`: `c`'s range and perms lie inside `root`'s. `Safe(m,
root)`: every **tagged** capability, in a register or in memory, is `Within` root. `Provenance`
says `Safe` holds after every program the attacker can write.

The spec is written with **datatype updates** and **map updates** (ANNOTATION_EFFECTS,
*Expressions*): `c.(tag := false)` is `c` with only the tag changed, `m.(regs := m.regs[cd := c])`
is `m` with only register `cd` changed, `m.mem[a := w]` is `mem` with only address `a` changed. The
verifier knows all of that with no step, which is why one instruction keeps `Safe` by itself.

**Why the attacker cannot forge.** `StoreData` may write the bits of a capability with any bounds
and every permission, but always with the tag clear, and `LoadCap` copies the tag along with the
bits, so those bits come back untagged. The only ways to make a tagged value are to copy one
(`StoreCap`, `LoadCap`, or `CIncOffset`, which copies with `addr` moved; `Within` ignores `addr`)
or to shrink one (`CSetBounds` inside the old range, `CAndPerm`).

**What the checks are for.** `Provenance` does not depend on `CanUse`: in a copy of the solution
with `CanUse`'s body replaced by `true`, the proof still verifies. Provenance comes from
monotonicity (no instruction grows bounds or perms, or sets a tag); the load and store checks
decide which addresses a program can reach, which `Safe` does not talk about. `PLoad` (a plain data
load) is in `Perm` but no instruction of this subset uses it.

**Why Safe covers memory.** `LoadCap` moves a word from memory into a register. The register clause
alone is not kept by one step: as the invariant of the helper lemma it gives "a precondition for
this call could not be proved" at the recursive call. `Safe` carries both clauses, and with both,
every instruction keeps it with no proof step.

### Generalizing the start

**R1 · `requires I(x)` on a lemma about any start state** changes the **context**: `I(x)` is known
at the start of the lemma for an arbitrary `x`, and every call of the lemma, the recursive one
included, must prove `I` at its own argument. A claim about one fixed start (`Walk(0, s) >= 0`;
`Safe` after a run from `Init(root)`) becomes a claim about every start that satisfies the
invariant. Placeholders: the level `x: int`, `s: seq<int>`, the invariant `x >= 0`.

| Experiment | Verifier |
|---|---|
| off R1 `requires x >= 0` | ✗ postcondition `ensures Walk(x, s) >= 0` |

Without the `requires`, the claim is false at `s = []` for a negative `x`, so the empty case fails.

### Induction on the program

**R2 · a recursive call at the next state, `L(<state after s[0]>, s[1..]);`** changes the
**context**: it adds the induction hypothesis, the `ensures` for the rest of the fold from the
state the first item leads to. `Walk(x, s)` unfolds to exactly that term, so the hypothesis closes
the goal. The call's `requires` (the next state still satisfies the invariant) is one step of the
fold, which the verifier checks by itself. Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| probe `assert Walk(x, s) == Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..]);` | ✓ known |
| probe `assert (if x + s[0] < 0 then 0 else x + s[0]) >= 0;` | ✓ known |
| off R2 `R2_next_state(if x + s[0] < 0 then 0 else x + s[0], s[1..]);` | ✗ postcondition `ensures Walk(x, s) >= 0` |

The second probe is the one-step fact the call needs. In the exercise it is "one instruction keeps
`Safe`", and it is just as automatic: the verifier splits `Exec`'s seven cases by itself.

**R3 · `decreases |ops|`** changes the **goal list**: the termination goal at the recursive call
becomes "`|ops|` got smaller". With no `decreases`, the measure is the parameters in order. When the
state parameter comes first, as in `R3_measure(st, ops)`, the measure starts with the next state,
which need not be smaller (a `Push` makes the stack longer; an instruction makes a new machine).
If the sequence comes first instead, the default measure already shrinks and no `decreases` is
needed (in the exercise, a helper with parameters `(prog, m, root)` verifies without one).
Placeholders: `st: seq<int>`, `ops: seq<Op>`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases \|ops\|` | ✗ termination `R3_measure(Do(st, ops[0]), ops[1..]);` |

### Back to the fixed start

**R4 · calling the general lemma at the start, `R1_any_start(0, s);`** changes the **context**:
its `ensures` at the start state is exactly the fixed-start claim. Its `requires` at that state,
the invariant at the start, is a goal at the call. Placeholders: `s: seq<int>`, start `0`.

| Experiment | Verifier |
|---|---|
| probe `assert Walk(0, s) >= 0;` | ✗ unknown |
| off R4 `R1_any_start(0, s);` | ✗ postcondition `ensures Walk(0, s) >= 0` |

### Worked combinations

**W1 · R1 + R2 + R3:** `Replay` keeps "every value on the stack is positive" (`Pos`) from any
positive stack, when every `Push` in the log is positive (`PosLog`). The invariant goes in the
`requires`, the body makes one call from `Do(st, ops[0])` on `ops[1..]`, and the measure is
`|ops|`. The exercise is W1 with the log condition dropped: every instruction keeps `Safe`, whatever
the attacker wrote.

| Experiment | Verifier |
|---|---|
| off W1 `requires Pos(st) && PosLog(ops)` | ✗ postcondition `ensures Pos(Replay(st, ops))` |
| probe `assert Pos(Do(st, ops[0]));` | ✓ known |
| probe `assert PosLog(ops[1..]);` | ✓ known |
| off W1 `W1_replay_pos(Do(st, ops[0]), ops[1..]);` | ✗ postcondition `ensures Pos(Replay(st, ops))` |

The two probes are the call's `requires`: both follow from the current state and log with no step.

**W2 · R4:** the fixed start is the empty stack. `Pos([])` holds with no step (nothing to check),
as `Safe(Init(root), root)` does in the exercise (every register is `root`, memory is empty).

| Experiment | Verifier |
|---|---|
| probe `assert Pos([]);` | ✓ known |
| off W2 `W1_replay_pos([], ops);` | ✗ postcondition `ensures Pos(Replay([], ops))` |

## Traps

- **The fixed-start claim is not its own hypothesis.** `if |prog| > 0 { Provenance(root,
  prog[1..]); }` gives two "a postcondition could not be proved on this return path" errors, one
  per clause of `Safe`: that call is about a run of `prog[1..]` from `Init(root)`, while the rest
  of `prog` runs from the state after `prog[0]`.
- **Dafny's own induction on your lemma.** A lemma without `{:induction false}` gets an induction
  hypothesis from Dafny. For the helper lemma that hypothesis is enough once the lemma terminates
  (a `decreases` on the program, or the program as the first parameter): then an empty body
  verifies, and so does a recursive call from the wrong state (`m` instead of the next state),
  because Dafny's hypothesis, not the call, does the work. With the machine first and no measure,
  an empty body gives two "a postcondition could not be proved on this return path" errors. Mark
  the lemma `{:induction false}`, as the guide's are, if you want the call you write to be the one
  that counts: then a missing or wrong call gives those two errors.
- **The default measure is the parameters in order.** With the machine before the program and no
  `decreases`, the recursive call gives "cannot prove termination; try supplying a decreases clause".
- **No lemma for one instruction is needed.** Dafny proves `Safe(Exec(m, i), root)` from
  `Safe(m, root)` by itself: a separate step lemma with an empty body verifies, but adds nothing.
- **A tagged capability only.** `Safe` says nothing about untagged words, so `StoreData` writing
  bits with huge bounds is fine: those bits stay untagged.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing hypothesis, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim about every start that satisfies the invariant | `lemma L(x, s) requires I(x) ensures …` (the claim about the fold from `x`) | R1 |
| the induction hypothesis for a front-to-back fold | `if \|s\| > 0 { L(<state after s[0]>, s[1..]); }` | R2 |
| a measure when the state argument comes first | `decreases \|s\|` on the sequence that shrinks | R3 |
| only your own recursive calls as hypotheses | `lemma {:induction false} L(…)` | R2 |
| the fixed-start claim | one call `L(<start state>, s);` | R4 |
| one step keeps the invariant | nothing, when the step function is non-recursive (`match`, updates) | R2 |
| why memory is in the invariant | a value loaded from memory must already satisfy it | Part 1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
