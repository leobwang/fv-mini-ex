# M207 · x0 stays zero on every run: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `rw`, `have`, `induction`, structures and `match`.
The machine is the one of [E133](../../../easy/E133_tiny_isa_xor_swap/cheatsheet.md); it is defined again below.
**New here:** facts about **every** program and **every** number of steps, so `simp` cannot just run the machine.

- **A word** is `Word := BitVec 8`, 8 bits. **A register number** is `Reg := Fin 8`, one of `0, …, 7`.
- **The register file** is a function `rf : Reg → Word`, and `rf r` is the value in register `r`.
- **`wr rf rd v`** is the register file after writing `v` to register `rd`. Register 0 (x0) is hardwired to zero,
  so `wr` ignores a write to it. For any other `rd` it is Mathlib's `Function.update rf rd v`: the function
  that returns `v` at `rd` and agrees with `rf` everywhere else.
- **The state** `⟨pc, rf⟩ : St` is the program counter (the index of the next instruction) and the register file.
- **`exec i s`** executes instruction `i`. `add`, `xor` and `addi` write one register through `wr`. The branch
  `beq` compares two registers and only changes `pc`: to `pc + off` if they are equal (or to 0 if that is
  negative), and to `pc + 1` if not.
- **`istep prog s`** fetches the instruction at `pc` and executes it. If `pc` is past the end, the machine has
  halted and the state stays the same.
- **`run prog n s`** takes `n` steps. It does the **first** step, then recurses:
  `run prog (n + 1) s = run prog n (istep prog s)`. So the start state changes at every recursive call.

## How to read an entry

Each entry is one tactic, or one lemma used with a tactic. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq α]` is a
  requirement on `α`; each entry says what it means.
- The guide has its own machine, which plays the role of the exercise's. It has four 4-bit cells, and cell 3 is
  read-only:

| Guide | Exercise | What it is |
|---|---|---|
| `Op.copy dst src`, `Op.inc dst` | `Instr.add rd rs1 rs2`, … | an instruction |
| `Mach`, with fields `pos` and `cell` | `St`, with fields `pc` and `rf` | the state |
| `put c d v` | `wr rf rd v` | a write; ignored for cell 3 / register 0 |
| `act o m` | `exec i s` | execute one instruction |
| `tick code m` | `istep prog s` | fetch and execute |
| `go code n m` | `run prog n s` | `n` steps |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `(run prog n s).rf 0` | the value in x0 after `n` steps from `s` |
| `run prog n (run prog m s)` | `m` steps from `s`, then `n` more |
| `prog[s.pc]?` | the instruction at `pc`: `some i`, or `none` past the end |
| `(match prog[s.pc]? with …).rf 0` | register 0 of whichever state the `match` returns |
| `{ pc := s.pc + 1, rf := s.rf }.rf 0` | field `rf` of a state written out, applied to 0. It equals `s.rf 0` by `rfl` |
| `Function.update rf rd v 0` | the updated register file, read at register 0 |
| `¬rd = 0` | the same as `rd ≠ 0` |
| `h✝`, `i✝`, `rs1✝` | a name Lean made up. You cannot type it; name it with `rename_i` (R7, R9) |
| `x ^^^ y` | the bitwise exclusive or of two words. No step here needs a fact about it |
| `↑s.pc` | the natural number `pc` cast to an integer, so that a branch offset may be negative |
| `(↑s.pc + off).toNat` | the branch target as a natural number again. `Int.toNat` turns a negative integer into 0 |

---

## Part 1 · `run_add`

Statement: `run prog (m + n) s = run prog n (run prog m s)`. Running `m + n` steps is the same as running `m`
steps and then `n` more steps from the state you reached.

**R1 · `induction n generalizing a with`** changes the **goal list**: one goal becomes two. The second gains an
induction hypothesis `ih` about **every** `a`. Write the cases as `| zero => …` and `| succ k ih => …`.
You need `generalizing a` whenever the recursive call gets a different `a`. Any hypothesis about `a` is
generalized with it. Placeholders: `{α : Type} (P : Nat → α → Prop) (n : Nat) (a : α)`.

| Before | After |
|---|---|
| `n : Nat, a : α ⊢ P n a` | `a : α ⊢ P 0 a`, `ih : ∀ (a : α), P k a, a : α ⊢ P (k + 1) a` |

**R2 · `rw [Nat.zero_add]`** changes the **goal**. The lemma is `0 + n = n`. Placeholders:
`(n : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (0 + n)` | `⊢ P n` |

**R3 · `rw [go]`** changes the **goal**: one call of a recursive definition becomes the right-hand side of the
clause that matches, one step only. The step count must be written as `0` or as `… + 1`; otherwise `rw` skips
that call. Placeholders: `(code : List Op) (k : Nat) (m : Mach) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (go code 0 m)` | `⊢ P m` |
| `⊢ P (go code (k + 1) m)` | `⊢ P (go code k (tick code m))` |

**R4 · `rw [Nat.add_right_comm]`** changes the **goal**: it swaps the last two summands. The lemma is
`a + b + c = a + c + b`. With `b = 1` it moves a `+ 1` to the end, where R3 can see it. Placeholders:
`(a b c : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a + b + c)` | `⊢ P (a + c + b)` |

**R5 · `rw [ih]`, where `ih` starts with `∀`** changes the **goal**: `rw` finds the argument by matching, so you
do not write it. Placeholders: `{α β : Type} (f g : α → β) (b : α) (P : β → Prop)`.

| Before | After |
|---|---|
| `ih : ∀ (a : α), f a = g a ⊢ P (f b)` | `⊢ P (g b)` |

**W1 · induction with a changing argument** (guide W1). `dbl n a` doubles `a`, `n` times, and changes its
argument like `run` does: `dbl (n + 1) a = dbl n (2 * a)`. The claim is `dbl n (2 * a) = 2 * dbl n a`.
These are the goals of the case `k + 1`, with `ih : ∀ (a : Nat), dbl k (2 * a) = 2 * dbl k a`: R3, R3, then R5
closes the last line. There `ih` is used at `2 * a`, not at `a`.

```lean-goal
⊢ dbl (k + 1) (2 * a) = 2 * dbl (k + 1) a
⊢ dbl k (2 * (2 * a)) = 2 * dbl (k + 1) a
⊢ dbl k (2 * (2 * a)) = 2 * dbl k (2 * a)
```

---

## Part 2 · `run_x0`

Statement: if `s.rf 0 = 0`, then `(run prog n s).rf 0 = 0`, for every program, every `n` and every such `s`. No
instruction can change x0, and no branch can reach a place where it changes.

The proof goes from small to large: one write (`hwr`), one step (`hstep`), then `n` steps. R1 and R3 are used
again for the last part.

### One write

**R6 · `unfold f`** changes the **goal**: a call of `f` becomes its body, so you can see the `if` or `match`
in it. Placeholders: `(c : Fin 4 → BitVec 4) (d : Fin 4) (v : BitVec 4) (P : (Fin 4 → BitVec 4) → Prop)`.

| Before | After `unfold put` |
|---|---|
| `⊢ P (put c d v)` | `⊢ P (if d = 3 then c else Function.update c d v)` |

**R7 · `split` on an `if`** changes the **goal list**: one goal per branch. Each gains the condition, or its
negation, under a made-up name; `rename_i hq` gives it the name `hq`. Placeholders:
`{α : Type} (q : Prop) [Decidable q] (x y : α) (P : α → Prop)`. The bracket says that Lean can test `q`;
equality of registers and of words qualifies.

| Before | After `split`, then `rename_i hq` in each goal |
|---|---|
| `⊢ P (if q then x else y)` | `hq : q ⊢ P x`, `hq : ¬q ⊢ P y` |

**R8 · `rw [Function.update_of_ne (Ne.symm h)]`** changes the **goal**: a read at an index that was not updated
is a read of the old function. The lemma is `j ≠ i → Function.update f i v j = f j`: the index you **read**
comes first. `split` gives the other direction, `¬i = j`, and `Ne.symm` turns it around. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (i j : α) (v : β) (P : β → Prop)`. The bracket says that equality on
`α` can be tested; `Fin n` qualifies.

| Before | After |
|---|---|
| `h : ¬i = j ⊢ P (Function.update f i v j)` | `⊢ P (f j)` |

### One step

**R9 · `split` on a `match`** changes the **goal list**: one goal per branch. In the `some` branch the context
gains the value that was found and an equation that says where; name both with `rename_i x hx`. Placeholders:
`{α β : Type} (l : List α) (i : Nat) (b : β) (f : α → β) (P : β → Prop)`.

| Before | After `split`, then `rename_i x hx` in the second goal |
|---|---|
| `⊢ P (match l[i]? with \| none => b \| some x => f x)` | `⊢ P b`, `x : α, hx : l[i]? = some x ⊢ P (f x)` |

**R10 · `cases o with`** changes the **goal list**: one goal per constructor, with the constructor's arguments
in the context. Several constructors can share a proof: `| add | xor | addi => …`. Placeholders:
`(P : Op → Prop) (o : Op)`.

| Before | After |
|---|---|
| `o : Op ⊢ P o` | `d s : Fin 4 ⊢ P (Op.copy d s)`, `d : Fin 4 ⊢ P (Op.inc d)` |

**R11 · `simp only [act]`** changes the **goal**: executing a known instruction becomes the new state.
Placeholders: `(d s : Fin 4) (m : Mach) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (act (Op.copy d s) m)` | `⊢ P { pos := m.pos + 1, cell := put m.cell d (m.cell s) }` |

If a field is read from the new state, `simp only` also picks that field: `(act (Op.inc d) m).pos` becomes
`m.pos + 1`. If the new state is behind an `if`, as for `beq`, the `if` stays: `split` it (R7), and `rfl`
closes both goals.

### All steps

**R12 · `h₁.trans h₂`** is a term, not a tactic: from `a = b` and `b = c` it makes a proof of `a = c`. The
**context** gains it when you use `have`. Placeholders: `{α : Type} (a b c : α) (G : Prop)`.

| Before | After `have h : a = c := h₁.trans h₂` |
|---|---|
| `h₁ : a = b, h₂ : b = c ⊢ G` | `h : a = c ⊢ G` |

**R13 · `exact ih _ h`** closes the **goal** with an induction hypothesis that has a condition. Lean reads the
state `_` off the goal, and `h` must prove the condition **at that state**. If you want to see the condition
first, write `refine ih _ ?_`. Placeholders: `{α : Type} (Q R : α → Prop) (b : α)`.

| Before | After `refine ih _ ?_` |
|---|---|
| `ih : ∀ (a : α), Q a → R a, h : Q b ⊢ R b` | `⊢ Q b` |

**W2 · a fact kept by every run** (guide W2). The position of the guide's machine never moves back, so a lower
bound `b ≤ m.pos` still holds after `n` steps.

- One step, `tick_pos`: `m.pos ≤ (tick code m).pos`. R6, R9, then R10 and R11 for each instruction. If the
  machine has halted, the goal is `m.pos ≤ m.pos`. For an instruction:

```lean-goal
⊢ m.pos ≤ (act o m).pos
⊢ m.pos ≤ m.pos + 1
```

- All steps: R1 with `generalizing m`, then R3. This is the case `k + 1`, with
  `ih : ∀ (m : Mach), b ≤ m.pos → b ≤ (go code k m).pos`. R13 closes it: `h` and `tick_pos` prove the condition
  at `tick code m`.

```lean-goal
⊢ b ≤ (go code (k + 1) m).pos
⊢ b ≤ (go code k (tick code m)).pos
```

---

## Traps

- **No `generalizing s`.** Then `ih` is only about the start state, but the goal is about `istep prog s`. In
  `run_add`, `rw [ih]` fails with "Did not find an occurrence of the pattern `run prog (k + n) s`". In `run_x0`,
  `exact ih` fails with "Type mismatch".
- **Induction on `n` in `run_add`.** The case `k + 1` gets stuck at
  `run prog k (run prog m (istep prog s)) = run prog (k + 1) (run prog m s)`: the extra step is first on the left
  and in the middle on the right. Induct on `m`.
- **`rw [run]` before R4.** `k + 1 + n` does not end in `+ 1`, so `rw` skips the left side and unfolds the right
  one. The first `rw [run]` gives no error, but `run prog (k + 1 + n) s` stays. A second `rw [run]` then fails
  with "Failed to rewrite using equation theorems for `run`".
- **`Function.update_of_ne hrd` without `Ne.symm`** fails with "Did not find an occurrence of the pattern
  `Function.update ?f 0 ?v rd`": the lemma looks for a read of `rd` after a write to 0. Also, `hrd.symm` fails
  with "Invalid field `symm`", because `split` states the fact as `¬rd = 0`. Write `Ne.symm hrd`.
- **`split` before `unfold`** fails with "Could not split an `if` or `match` expression in the goal": the `match`
  is still hidden inside `istep`.
- **`cases i` without `rename_i i hi`** fails with "Unknown identifier `i`".
- **`exact ih _ h`** in the case `k + 1` fails with "Application type mismatch": `h` says that x0 is 0 in `s`,
  and `ih` needs it in `istep prog s`. That is what `hstep` is for.
- **`intro` missing.** `hwr` and `hstep` start with `∀`. Without `intro`, `split` fails with "Could not split an
  `if` or `match` expression in the goal", even after `unfold`.
- `try?` and `grind` are banned. `try?` finds the whole proof of `run_add`, and `grind` finishes it once the
  induction is written. The point is to see why the induction works.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct when the state changes | `induction m generalizing s with` | R1 |
| `0 + n` → `n` | `rw [Nat.zero_add]` | R2 |
| unfold one step of `run` | `rw [run]` | R3 |
| `k + 1 + n` → `k + n + 1` | `rw [Nat.add_right_comm]` | R4 |
| use `ih` at another state | `rw [ih]` for an equation, `exact ih _ h` with a condition | R5, R13 |
| see the `if` or `match` in a definition | `unfold wr`, `unfold istep` | R6 |
| one goal per branch | `split`, then `rename_i` to name what is new | R7, R9 |
| read a register that was not written | `rw [Function.update_of_ne (Ne.symm hrd)]` | R8 |
| one goal per kind of instruction | `cases i with` | R10 |
| execute a known instruction | `simp only [exec]` | R11 |
| `a = b`, `b = c` → `a = c` | `h₁.trans h₂` | R12 |
| see the state | infoview | |
