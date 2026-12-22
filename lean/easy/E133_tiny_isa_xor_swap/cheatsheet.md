# E133 · Running the tiny ISA: XOR swap and aliasing: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `simp`, `have`, `intro`, structures and `match`;
bit vectors (E083). **New here:** Mathlib's `Function.update`, and the tiny instruction set (ISA) that the
computer-architecture topic uses:

- **A word** is `Word := BitVec 8`, 8 bits. **A register number** is `Reg := Fin 8`, one of `0, …, 7`.
- **The register file** is a function `rf : Reg → Word`, and `rf r` is the value in register `r`.
- **`wr rf rd v`** is the register file after writing `v` to register `rd`. Register 0 (x0) is always zero in
  hardware, so `wr` ignores a write to it. For any other `rd` it is `Function.update rf rd v`: the function
  that returns `v` at `rd` and agrees with `rf` everywhere else.
- **A program** is a list of instructions. **The state** `⟨pc, rf⟩ : St` is the program counter and the
  register file. `exec i s` executes one instruction, `istep prog s` fetches the one at `pc` and executes it,
  and `run prog n s` takes `n` steps. If `pc` is past the end, the machine has halted and a step changes nothing.
- **Aliasing** means that two names refer to the same register, here `swapProg a a`.

The two runs on paper, with `x` and `y` the values in `a` and `b` at the start:

| After | `a ≠ b`: value in `a` | `a ≠ b`: value in `b` | Same register: value in `a` |
|---|---|---|---|
| start | `x` | `y` | `x` |
| `a := a ^^^ b` | `x ^^^ y` | `y` | `x ^^^ x = 0` |
| `b := a ^^^ b` | `x ^^^ y` | `x ^^^ y ^^^ y = x` | `0` |
| `a := a ^^^ b` | `x ^^^ y ^^^ x = y` | `x` | `0` |

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", for example `P : Mach → Prop`. The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- The guide has its own machine, which plays the role of the exercise's. It has four 4-bit cells, and cell 3 is
  read-only:

| Guide | Exercise | What it is |
|---|---|---|
| `Op.copy dst src`, `Op.inc dst` | `Instr.xor rd rs1 rs2`, … | an instruction |
| `Mach`, with fields `pos` and `cell` | `St`, with fields `pc` and `rf` | the state |
| `put c d v` | `wr rf rd v` | a write; ignored for cell 3 / register 0 |
| `act o m` | `exec i s` | execute one instruction |
| `tick code m` | `istep prog s` | fetch and execute |
| `go code n m` | `run prog n s` | `n` steps |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ pc := 0, rf := rf }` | the state `⟨0, rf⟩` |
| `(run prog 3 s).rf a` | the value in register `a` after three steps from `s` |
| `x ^^^ y` | the bitwise exclusive or. It groups to the left: `x ^^^ y ^^^ z` is `(x ^^^ y) ^^^ z` |
| `0#8` | the 8-bit word 0 |
| `Function.update f i v` | the function `f`, except that it returns `v` at `i` |
| `Function.update f i v j` | that function applied to `j` |
| `prog[k]?` | the element at index `k`: `some i`, or `none` past the end |
| `¬r = a` | the same as `r ≠ a`; `simp` writes it this way |

---

## Part 1 · `xor_swap`

Statement: if `a` and `b` are different registers and neither is x0, then after three steps `pc` is 3, `a` and
`b` have exchanged their values, and every other register is unchanged.

The skeleton begins with a `have` and a `refine ⟨?_, ?_, ?_, ?_⟩`; both are in `TACTIC_STATES.md`.

### Running a program

One `simp [...]` with the names of the definitions does R1–R3 for every step.

**R1 · `simp only [go]`** changes the **goal**: a concrete number of steps becomes that many nested single
steps. Placeholders: `(code : List Op) (m : Mach) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (go code 2 m)` | `⊢ P (tick code (tick code m))` |

**R2 · `simp [tick]`** changes the **goal**: one step becomes the execution of the instruction at the current
position. `simp` looks up `[o₀, o₁][1]?` by itself and picks the `some` branch of the `match`. Placeholders:
`(o₀ o₁ : Op) (c : Fin 4 → BitVec 4) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (tick [o₀, o₁] { pos := 1, cell := c })` | `⊢ P (act o₁ { pos := 1, cell := c })` |

**R3 · `simp only [act]`** changes the **goal**: executing a known instruction becomes the new state.
Placeholders: `(d s : Fin 4) (c : Fin 4 → BitVec 4) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (act (Op.copy d s) { pos := 0, cell := c })` | `⊢ P { pos := 0 + 1, cell := put c d (c s) }` |

### Reading a register after a write

**R4 · `simp [f, h]`**, with `h` a fact `d ≠ 3`, changes the **goal**: it unfolds `f` and removes the
`if d = 3`, because `h` says which branch is taken. Placeholders:
`(c : Fin 4 → BitVec 4) (d : Fin 4) (v : BitVec 4) (hd : d ≠ 3) (P : (Fin 4 → BitVec 4) → Prop)`.

| Before | After `simp [put, hd]` |
|---|---|
| `hd : d ≠ 3 ⊢ P (put c d v)` | `⊢ P (Function.update c d v)` |

**R5 · `Function.update_self`, `Function.update_of_ne`** change the **goal**: they read an updated function.
The lemmas are `Function.update f i v i = v` and `j ≠ i → Function.update f i v j = f j`. In the second, the
index you **read** comes first in `j ≠ i`. `simp` uses both by itself, but it must be given the fact `j ≠ i`.
Placeholders: `{α β : Type} [DecidableEq α] (f : α → β) (i j : α) (v : β) (P : β → β → Prop)`. The bracket
says that equality on `α` can be tested; `Fin n` qualifies.

| Before | After `rw [Function.update_self]` | After `rw [Function.update_of_ne hji]` |
|---|---|---|
| `hji : j ≠ i ⊢ P (Function.update f i v i) (Function.update f i v j)` | `⊢ P v (Function.update f i v j)` | `⊢ P v (f j)` |

**R6 · `h.symm`** is a term, not a tactic: from `h : i ≠ j` it makes a proof of `j ≠ i`. Pass it to `simp` as
`h.symm`, or add it to the **context** with `have`. Placeholders: `{α : Type} (i j : α) (G : Prop)`.

| Before | After `have h' : j ≠ i := h.symm` |
|---|---|
| `h : i ≠ j ⊢ G` | `h' : j ≠ i ⊢ G` |

**W1 · run, then read** (guide W1): `simp [go, tick, act]` runs a program of two instructions and stops at the
second line below. `simp [put, hi, hj, hij.symm]` closes it. The two calls also work as one.

```lean-goal
⊢ (go [Op.copy i j, Op.inc j] 2 { pos := 0, cell := c }).cell j = c j + 1
⊢ put (put c i (c j)) j (put c i (c j) j + 1#4) j = c j + 1#4
```

### Exclusive or

**R7 · `rw [BitVec.xor_assoc]`** changes the **goal**: it regroups to the right. The lemma is
`x ^^^ y ^^^ z = x ^^^ (y ^^^ z)`. Placeholders: `{w : Nat} (x y z : BitVec w) (P : BitVec w → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x ^^^ y ^^^ z)` | `⊢ P (x ^^^ (y ^^^ z))` |

**R8 · `rw [BitVec.xor_self]`** changes the **goal**: a word xor itself is zero. `simp` uses this lemma by
itself. Placeholders: `{w : Nat} (x : BitVec w) (P : BitVec w → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x ^^^ x)` | `⊢ P 0#w` |

**R9 · `rw [BitVec.xor_zero]`** changes the **goal**: xor with zero does nothing. Placeholders: as in R8.

| Before | After |
|---|---|
| `⊢ P (x ^^^ 0#w)` | `⊢ P x` |

**R10 · `rw [BitVec.xor_comm x y]`** changes the **goal**: it swaps two operands. The lemma is
`x ^^^ y = y ^^^ x`. Give both operands, so that `rw` changes `x ^^^ y` and not the outermost `^^^`.
Placeholders: as in R7.

| Before | After |
|---|---|
| `⊢ P (x ^^^ y ^^^ z)` | `⊢ P (y ^^^ x ^^^ z)` |

**W2 · an xor chain** (guide W2): R7, R8, then R9, which closes the last line.

```lean-goal
⊢ x ^^^ y ^^^ z ^^^ z = x ^^^ y
⊢ x ^^^ y ^^^ (z ^^^ z) = x ^^^ y
⊢ x ^^^ y ^^^ 0#w = x ^^^ y
```

---

## Part 2 · `xor_swap_alias`

Statement: if both names are the same register `a`, and it is not x0, the program leaves 0 in `a`. So `a ≠ b`
in Part 1 is needed: a swap of a register with itself should change nothing, but this program loses the value.

No new entries: run the program with R1–R3, then read the register with R4 and R5. `simp` applies R8 on the
way, so you do not need `rw` here.

---

## Traps

- `simp` needs `a ≠ b` in the direction of the read: reading `b` after a write to `a` asks for `b ≠ a`. If
  a `Function.update … a … b` is left in the goal, add `hab.symm` (R6). Register `a` needs both directions.
- If `if a = 0 then … else …` is left in the goal, `simp` was not given `ha`.
- If `istep [...] …` or `wr …` is left in the goal, that name is missing from the list you gave `simp`.
- For the last claim, do `intro r hra hrb` before `simp`, and give it `hra` and `hrb`. Without them it cannot
  decide whether `r` is `a` or `b`.
- `rw [BitVec.xor_comm]` without operands swaps the outermost `^^^`. For register `a` that gives
  `rf a ^^^ (rf a ^^^ rf b) = rf b`, and `rw [cancel]` then fails with "Did not find an occurrence of the pattern".
- `decide` fails with "Expected type must not contain free variables": `rf` and `a` are variables here.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for all four goals | `have cancel : ∀ x y : Word, … := by …` before `refine` | TACTIC_STATES |
| run a concrete program | `simp [run, istep, swapProg, exec]` | R1–R3 |
| see through `wr` | add `wr` and `ha : a ≠ 0` to the `simp` list | R4 |
| read the register just written | `rw [Function.update_self]`, or `simp` | R5 |
| read another register | `rw [Function.update_of_ne h]` with `h : read ≠ written`, or `simp [h]` | R5 |
| `a ≠ b` → `b ≠ a` | `hab.symm` | R6 |
| `x ^^^ y ^^^ z` → `x ^^^ (y ^^^ z)` | `rw [BitVec.xor_assoc]` | R7 |
| `x ^^^ x` → `0#w` | `rw [BitVec.xor_self]` | R8 |
| `x ^^^ 0#w` → `x` | `rw [BitVec.xor_zero]` | R9 |
| `x ^^^ y` → `y ^^^ x` | `rw [BitVec.xor_comm x y]` | R10 |
| see the state | infoview | |
