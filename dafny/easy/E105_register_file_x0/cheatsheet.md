# E105 · Register file with hardwired x0: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function, method or lemma **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions with a one-expression body, `ensures` on a function, the conditional
expression `if c then e1 else e2`, lemmas with an empty body used as tests (E003, E004), and
sequences `seq<int>` with `|s|` and `s[i]`. **New here:** the sequence update `s[i := v]`, a write
that a conditional expression drops, and why a spec about slot 0 must name `s[0]` itself. The
domain: a register file and RISC-V's hardwired register x0, the convention every later
architecture problem in this topic freezes.

**The domain.** A CPU's registers are numbered 0 to 31. The register file `rf` holds their values:
register `r` is slot `rf[r]` of a 32-element sequence. In RISC-V, register x0 always reads as 0
(it is wired to ground), and an instruction that names x0 as its destination writes nothing. So
`Rd(rf, 0)` is 0 whatever `rf[0]` holds, and `Wr(rf, 0, v)` must leave `rf` unchanged. Later
problems state "slot 0 holds 0" as an invariant; it survives every write only because `Wr` never
writes slot 0.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E105` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing at a lemma's `{}` (+ related location: the `ensures`) | with the function bodies as written, that `ensures` of the lemma does not follow. In this exercise the lemma is frozen, so the function is what is wrong | fix the function body (`Wr`); the related location says which property it breaks |
| a postcondition could not be proved on this return path, pointing into a function body (+ related location: the function's `ensures`) | on that arm of the body, the value does not satisfy the `ensures` | fix the value of that arm, or the test that chooses it |
| index out of range, at an `ensures` such as `F(s)[i] >= 0` | the `ensures` reads element `i` of the result, but the result's length is not known there | an `ensures \|F(s)\| == \|s\|` placed before it (clauses are checked top to bottom) |
| then expected | an `if` inside an expression (a function body) is written as a statement, with braces | `if c then e1 else e2` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Wr`

Statement: `Wr(rf, rd, v)` is the register file after writing `v` to register `rd`. The frozen lemma
`WrSpec` says, for every register `r < 32`: the result has length 32; slot 0 keeps its value; and
reading `r` through `Rd` gives `v` if `r` is the destination and not x0, and the old value
`Rd(rf, r)` otherwise. Together these give `Wr(rf, 0, v) == rf`: a write to x0 changes nothing.
`WrSpec`'s body is empty and inside the frozen region: it is a test of `Wr`.

### Updating a sequence

**R1 · `s[i := v]`** changes the **context**. It is a new sequence (`s` itself never changes): the
same length as `s`, `v` at index `i`, every other element equal to `s`'s. The verifier knows all
three with no step; the update itself adds the goal `i < |s|`. Writing back the value already
there gives a sequence equal to `s`; writing a value not known to equal `s[i]` does not.
Placeholders: `s: seq<int>`, `i: nat` with `i < |s|`, `R1_Bump` adds 1 at `i`, the probe method
names `t := s[i := v]`.

| Experiment | Verifier |
|---|---|
| off R1 `[i := s[i] + 1]` | ✗ postcondition `ensures R1_Bump(s, i)[i] == s[i] + 1` |
| probe `assert \|t\| == \|s\|;` | ✓ known |
| probe `assert t[i] == v;` | ✓ known |
| probe `assert forall j :: 0 <= j < \|s\| && j != i ==> t[j] == s[j];` | ✓ known |
| probe `assert t == s;` | ✗ unknown |
| probe `assert s[i := s[i]] == s;` | ✓ known |

Without the step the body is `s`, which keeps the length but not `s[i] + 1` at `i`; the error points
at `s`, with the `ensures` as related location.

### Dropping a write

**R2 · `if c then s else s[i := v]`** changes the **context**: in the `then` arm the result *is* `s`,
the same sequence, so every fact about `s` holds of it (equality too, with no step); in the `else`
arm R1's facts hold. That is how a write is dropped. Placeholders: `R2_Raise(s, i, v)`, which
writes `v` into slot `i` only when it does not lower the slot (`v < s[i]` drops it).

| Experiment | Verifier |
|---|---|
| off R2 `if v < s[i] then s else` | ✗ postcondition `ensures R2_Raise(s, i, v)[i] >= s[i]` |

Without the step every write goes through, and a smaller `v` lowers the slot. The error points at
the remaining arm `s[i := v]`.

### What a reader does not see

**R3 · a fact stated through a reader** changes the **goal** less than it seems: it constrains only
the slots the reader looks at. The guide's `At(s, k)` reads slots `1 .. |s| - 1` of a 1-based
table, and slot 0 is padding. Writing slot 0 changes the sequence, yet every read agrees, so
`R3_PaddingInvisible` (`At(s[0 := v], k) == At(s, k)`) verifies with an empty body: the verifier
unfolds `At` (no recursion) and uses R1's facts. `Rd` treats slot 0 the same way, which is why
`WrSpec` has a separate `ensures` about `Wr(rf, rd, v)[0]`. Placeholders: `s: seq<int>`, `v: int`,
`k: nat` with `1 <= k < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s[0 := v][0] == s[0];` | ✗ unknown |
| probe `assert s[0 := v] == s;` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2 + R3:** a table of write-once slots, where 0 means empty. `W1_Claim(s, i, v)` writes
`v` into slot `i` only if the slot is empty, and drops the write otherwise. The lemma
`W1_ClaimSlots` states the length and what every slot `j` holds afterwards, with an empty body, the
same shape as `WrSpec`. The verifier unfolds `W1_Claim` at the lemma, so when the function is
wrong, the error is reported at the **lemma**, not in the function (which has no `ensures`).

| Experiment | Verifier |
|---|---|
| off W1 `if s[i] != 0 then s else` | ✗ postcondition `ensures W1_Claim(s, i, v)[j] == (if j == i && s[i] == 0 then v else s[j])` |
| probe `assert W1_Claim(s, i, v) == s[i := v];` | ✗ unknown |

Without the step a taken slot is overwritten. The probe fails because the write is dropped when
the slot is taken: then the result is `s`, which differs from `s[i := v]` unless `s[i] == v`.

The exercise combines them: `Wr` is a conditional expression (R2) whose x0 arm returns `rf` itself
and whose other arm is a sequence update (R1), tested by the frozen lemma `WrSpec`, as in W1. Its
slot-0 `ensures` is there because of R3.

## Traps

- **Updating slot `rd` even when `rd == 0` passes every read.** `Rd` never looks at slot 0 (R3), so
  `rf[rd := v]` satisfies the read-after-write `ensures`. It fails `Wr(rf, rd, v)[0] == rf[0]`:
  hardware drops writes to x0, it does not store them in a slot nobody reads.
- **Zeroing slot 0 is not dropping the write.** `rf[0 := 0]` in the x0 arm fails the same
  `ensures` when `rf[0]` is not 0. The x0 arm is `rf` itself.
- **The errors appear at `WrSpec`, not at `Wr`.** `Wr` has no `ensures`, so its body is never wrong
  on its own; the lemma's `ensures` are the tests. The related location names the property that
  fails.
- **An `ensures` that indexes a result needs its length first.** `F(s)[i]` in an `ensures` is an
  "index out of range" error unless an earlier `ensures` gives `|F(s)|` (that is why `WrSpec` starts
  with `|Wr(rf, rd, v)| == 32`, which `Rd(Wr(rf, rd, v), r)` needs too).
- **A function body is an expression.** `if rd == 0 { rf } else { … }` is a parse error, "then
  expected".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sequence with slot `i` replaced by `v` | `s[i := v]` (same length, other slots unchanged) | R1 |
| a write that is sometimes dropped | `if c then s else s[i := v]` | R2 |
| "the result is the input itself" | the arm `then s` (equality needs no step) | R2 |
| a property of a slot no reader looks at | an `ensures` on `F(s)[0]` itself, not through the reader | R3 |
| test a function with no `ensures` | a lemma with an empty body whose `ensures` mention it | W1 |
| an `ensures` that indexes `F(s)` | put `ensures \|F(s)\| == …` before it | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert P;` | |
