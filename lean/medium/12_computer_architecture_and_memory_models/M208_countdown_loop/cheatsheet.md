# M208 · A countdown loop terminates and multiplies: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). The machine is the one of E133, and what you need of it is
repeated here. **New here:** a run whose length is not known in advance, and arithmetic on machine words:

- **A word** is `Word := BitVec 8`, 8 bits, with `+` and `*` mod 256. **A register number** is `Reg := Fin 8`.
- **The register file** is a function `rf : Reg → Word`, and `rf r` is the value in register `r`.
- **`wr rf rd v`** is the register file after writing `v` to register `rd`. Register 0 (x0) is always zero in
  hardware, so `wr` ignores a write to it. For any other `rd` it is `Function.update rf rd v`: the function
  that returns `v` at `rd` and agrees with `rf` everywhere else.
- **The state** `⟨pc, rf⟩ : St` is the program counter and the register file. `exec i s` executes one
  instruction, `istep prog s` fetches the one at `pc` and executes it, and `run prog k s` takes `k` steps. If
  `pc` is past the end, the machine has halted and a step changes nothing.
- **`beq rs1 rs2 off`** ("branch if equal") adds `off` to `pc` if the two registers hold the same word, and 1
  otherwise. Since x0 is zero, `beq 1 0 4` tests whether register 1 is zero. This is why `rf 0 = 0` is a
  hypothesis: a register file is any function, and `h0` says that this one respects the hardware rule.
- **The branch target** is `((s.pc : Int) + off).toNat`. The offset can be negative, so the sum is computed in
  `Int`, and `Int.toNat` turns it back into a `Nat`: a negative integer becomes 0. Here the targets are
  0 + 4 = 4 and 3 - 3 = 0, and `simp` computes both.
- **`x ^^^ y`** in `exec` is the bitwise exclusive or of two words. `loopProg` has no `xor` instruction, so you
  will not work with it.

The run on paper for `n = 2`, with `x` and `y` the values in registers 2 and 3 at the start:

| Steps so far | `pc` | register 1 | register 2 |
|---|---|---|---|
| 0 | 0 | 2 | `x` |
| 4 | 0 | 1 | `x + y` |
| 8 | 0 | 0 | `x + y + y` |
| 9 | 4 | 0 | `x + y + y` |

## How to read an entry

Each entry is one tactic, or one lemma used with a tactic. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", for example `P : Mach → Prop`. The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- The guide has its own machine, which plays the role of the exercise's. It has four 4-bit cells, and cell 3 is
  read-only:

| Guide | Exercise | What it is |
|---|---|---|
| `Op.copy dst src`, `Op.inc dst` | `Instr.add rd rs1 rs2`, … | an instruction |
| `Mach`, with fields `pos` and `cell` | `St`, with fields `pc` and `rf` | the state |
| `put c d v` | `wr rf rd v` | a write; ignored for cell 3 / register 0 |
| `act o m` | `exec i s` | execute one instruction |
| `tick code m` | `istep prog s` | fetch and execute |
| `go code k m` | `run prog k s` | `k` steps |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℕ` | `Nat` |
| `{ pc := 0, rf := rf }` | the state `⟨0, rf⟩` |
| `let s := run …; s.pc = 4 ∧ …` | the claim with `s` short for that state. `simp` replaces `s` by its value |
| `BitVec.ofNat 8 n` | the number `n` as an 8-bit word: `n` mod 256 |
| `x.toNat`, with `x` a word | `BitVec.toNat`: the number that `x` stands for, from 0 to 255 |
| `(↑pc + off).toNat` | `Int.toNat`: that integer as a `ℕ`, and 0 if it is negative. `↑` turns the `ℕ` into an `Int` |
| `x ^^^ y` | bitwise exclusive or of two words. You see it only if `simp` gets stuck inside `exec` |
| `0#8`, `255#8` | the 8-bit words 0 and 255. `0xFF#8` is printed `255#8` |
| `Function.update f i v` | the function `f`, except that it returns `v` at `i` |
| `prog[k]?` | the element at index `k`: `some i`, or `none` past the end |
| `ih : n < 256 → ∀ (rf : Reg → Word), …` | the induction hypothesis: it accepts any register file (R1) |

---

## Part 1 · `loop_correct`

Statement: let register 0 be zero and register 1 hold `n < 256`. Then there is a number of steps `k` after
which `pc` is 4 (the program has ended), registers 0 and 1 are zero, register 2 has grown by `n` times
register 3, and register 3 is unchanged. The `∃ k` is termination, and the rest is the postcondition.

Why `n < 256`? The theorem is also true without it, because `BitVec.ofNat 8 n` depends only on `n` mod 256. But this
induction needs it: it makes the word for `n + 1` nonzero (`hne`), so the loop is entered. For `n + 1 = 256` that word
is 0, and the loop ends at once instead of making one more trip.

The skeleton also uses `refine ⟨1, ?_⟩`, `have` and `rw`; they are in `TACTIC_STATES.md`.

### Induction for every state at once

**R1 · `induction n generalizing x with`** changes the **goal list**: one goal becomes two, and in the second the
induction hypothesis `ih` holds for every `x`, not only for the current one. Write the cases as `| zero => …` and
`| succ n ih => …`. Placeholders: `{α : Type} (P : ℕ → α → Prop) (n : ℕ) (x : α)`. Hypotheses about `n` or `x`
(here `hn`, `h0`, `h1`) become premises of `ih`, which you must prove when you use it (R11).

| Before | After |
|---|---|
| `n : ℕ, x : α ⊢ P n x` | `x : α ⊢ P 0 x`, `ih : ∀ (x : α), P n x, x : α ⊢ P (n + 1) x` |

### Running a program

One `simp [...]` with the names of the definitions does R2–R4 for every step, and R5 and R6 if you add the facts.

**R2 · `simp only [go]`** changes the **goal**: of `k + 2` steps, two come off the **front** and `k` are left,
even though `k` is a variable. Placeholders: `(code : List Op) (m : Mach) (k : ℕ) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (go code (k + 2) m)` | `⊢ P (go code k (tick code (tick code m)))` |

**R3 · `simp [tick]`** changes the **goal**: one step becomes the execution of the instruction at the current
position. `simp` looks up `[o₀, o₁][1]?` by itself and picks the `some` branch of the `match`. Placeholders:
`(o₀ o₁ : Op) (c : Fin 4 → BitVec 4) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (tick [o₀, o₁] { pos := 1, cell := c })` | `⊢ P (act o₁ { pos := 1, cell := c })` |

**R4 · `simp only [act]`** changes the **goal**: executing a known instruction becomes the new state.
Placeholders: `(d s : Fin 4) (c : Fin 4 → BitVec 4) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `⊢ P (act (Op.copy d s) { pos := 0, cell := c })` | `⊢ P { pos := 0 + 1, cell := put c d (c s) }` |

**R5 · `simp [hc]`**, with `hc` a fact about the test of an `if`, changes the **goal**: the `if` becomes one of
its branches. In the exercise a `beq` is such an `if`. Placeholders:
`(c : Fin 4 → BitVec 4) (m₁ m₂ : Mach) (P : Mach → Prop)`.

| Before | After |
|---|---|
| `hc : c 1 ≠ 0#4 ⊢ P (if c 1 = 0#4 then m₁ else m₂)` | `⊢ P m₂` |
| `hc : c 1 = 0#4 ⊢ P (if c 1 = 0#4 then m₁ else m₂)` | `⊢ P m₁` |

**R6 · `simp [put]`** changes the **goal**: it reads cells after writes. When all the cell numbers are literals,
`simp` compares them by itself. Placeholders:
`(c : Fin 4 → BitVec 4) (u v : BitVec 4) (P : BitVec 4 → BitVec 4 → BitVec 4 → Prop)`.

| Before | After |
|---|---|
| `⊢ P (put (put c 0 u) 1 v 0) (put (put c 0 u) 1 v 1) (put (put c 0 u) 1 v 2)` | `⊢ P u v (c 2)` |

**W1 · two steps off the front** (guide W1): the claim is that `k + 2` steps from the start are `k` steps from
the state after two instructions, for every `k`. `simp [go, tick, act]` gives the state below, and `simp [put]`
closes it. The two calls also work as one.

```lean-goal
⊢ go [Op.copy 0 1, Op.inc 2] k { pos := 2, cell := put (put c 0 (c 1)) 2 (put c 0 (c 1) 2 + 1#4) } = go [Op.copy 0 1, Op.inc 2] k { pos := 2, cell := put (put c 0 (c 1)) 2 (c 2 + 1#4) }
```

### Words as numbers

**R7 · `have h' := congrArg BitVec.toNat h`** changes the **context**: from an equality of words it adds the
equality of their numbers. Placeholders: `{w : ℕ} (x y : BitVec w) (G : Prop)`.

| Before | After |
|---|---|
| `h : x = y ⊢ G` | `h : x = y, h' : x.toNat = y.toNat ⊢ G` |

**R8 · `simp at h'`, `simp`** change the **context** or the **goal**: `toNat` of `ofNat`, and of a sum, becomes a
number with a `%`, because words wrap around at `2 ^ w`. Here `w = 4`, so `% 16`; in the exercise it is `% 256`.
Placeholders: `(a b : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h' : (BitVec.ofNat 4 (a + 1)).toNat = (0#4).toNat ⊢ G` | `h' : (a + 1) % 16 = 0 ⊢ G` |
| `⊢ (BitVec.ofNat 4 a + 3#4).toNat = (BitVec.ofNat 4 b).toNat` | `⊢ (a + 3) % 16 = b % 16` |

**R9 · `omega`** **closes** a goal about `ℕ` that follows by linear arithmetic from the context. It understands
`%` by a literal such as 16. It closes, for `(a : ℕ)`:

```lean-goal
⊢ (a + 2 + 14) % 16 = a % 16
```

It also closes `False` when the context is contradictory, for example `ha : a + 1 < 16` with
`h : (a + 1) % 16 = 0`.

**R10 · `apply BitVec.eq_of_toNat_eq`** changes the **goal**: to prove two words equal, prove their numbers equal.
Placeholders: `{w : ℕ} (x y : BitVec w)`.

| Before | After |
|---|---|
| `⊢ x = y` | `⊢ x.toNat = y.toNat` |

**W2 · adding 14 to a 4-bit word subtracts 2** (guide W2): R10, R8, then R9 closes the last line. The 14 plays the
role of -2, because 14 + 2 = 16.

```lean-goal
⊢ BitVec.ofNat 4 (a + 2) + 14#4 = BitVec.ofNat 4 a
⊢ (BitVec.ofNat 4 (a + 2) + 14#4).toNat = (BitVec.ofNat 4 a).toNat
⊢ (a + 2 + 14) % 16 = a % 16
```

### Using the induction hypothesis

**R11 · `obtain ⟨k, hk⟩ := ih a y hy`** changes the **context**: it gives `ih` its premises in order, then takes
the `∃` apart into a witness `k` and the fact `hk` about it. You choose `y`. Placeholders:
`{α : Type} (Q : α → Prop) (R : ℕ → α → Prop) (A G : Prop) (y : α)`.

| Before | After |
|---|---|
| `ih : A → ∀ (x : α), Q x → ∃ k, R k x, a : A, hy : Q y ⊢ G` | `k : ℕ, hk : R k y ⊢ G` |

A premise can be proved on the spot: `(by omega)` for `n < 256`, `(by simp [wr])` for a fact about a register.

**R12 · `simp [put] at hk`, then `simp [hk]`** change the **context**, then the **goal**. The first simplifies `hk`,
and the second uses each part of its `∧`. Both sides must be simplified the same way, or `simp` finds no match.
Placeholders: `(c : Fin 4 → BitVec 4) (v x y : BitVec 4) (P : BitVec 4 → Prop)`.

| Before | After `simp [put] at hk` | After `simp [hk]` |
|---|---|---|
| `hk : x = put c 1 v 1 ∧ y = put c 1 v 2 ⊢ x = v ∧ P y` | `hk : x = v ∧ y = c 2 ⊢ x = v ∧ P y` | `⊢ P (c 2)` |

**W3 · a process that stops** (guide W3): `move` takes a token from the left pile to the right pile, and `moves k`
does it `k` times. The claim is that some number of moves empties the left pile. R1 generalizes the right pile
`b`, because it has changed after one move. In the second case, `obtain ⟨k, hk⟩ := ih (b + 1)`,
`refine ⟨k + 1, ?_⟩`, one unfolding and `rw [hk]` give these goals:

```lean-goal
⊢ ∃ k, moves k (a + 1, b) = (0, b + (a + 1))
⊢ moves (k + 1) (a + 1, b) = (0, b + (a + 1))
⊢ moves k (a, b + 1) = (0, b + (a + 1))
⊢ (0, b + 1 + a) = (0, b + (a + 1))
```

### Algebra on words

**R13 · `BitVec.ofNat_add`** splits `ofNat` of a sum. The lemma is
`BitVec.ofNat w (a + b) = BitVec.ofNat w a + BitVec.ofNat w b`. State it for `b = 1` as a `have`, with a plain `1` on
the right: `have hs : BitVec.ofNat w (a + 1) = BitVec.ofNat w a + 1 := BitVec.ofNat_add a 1`. Then `rw [hs]`
changes the **goal**. Placeholders: `(w a : ℕ) (P : BitVec w → Prop)`.

| Before | After `have hs : …` | After `rw [hs]` |
|---|---|---|
| `⊢ P (BitVec.ofNat w (a + 1))` | `hs : BitVec.ofNat w (a + 1) = BitVec.ofNat w a + 1 ⊢ P (BitVec.ofNat w (a + 1))` | `⊢ P (BitVec.ofNat w a + 1)` |

**R14 · `ring`** **closes** an equation that holds in every commutative ring. Words are one: `+` and `*` mod `2 ^ w`
obey the usual laws. It treats a term such as `BitVec.ofNat w a` as an unknown. It closes, for `(x y z : BitVec w)`:

```lean-goal
⊢ x * (y + 1) + z = z + x + y * x
```

---

## Traps

- `induction n with`, without `generalizing rf`, gives an `ih` about the **old** register file, with the premise
  `rf 1 = BitVec.ofNat 8 n`. But `h1` says `rf 1 = BitVec.ofNat 8 (n + 1)`, so you can never use it. Giving `ih` a
  register file then fails with "Application type mismatch".
- State `hne` as `rf 1 ≠ 0#8`. With `rf 1 ≠ 0` it is still true, but `simp` writes the test of the branch as
  `rf 1 = 0#8` and does not see that `hne` decides it. The goal of `body` then stays full of `match` and `if`.
- The first `beq` compares register 1 with register 0. Without `h0` in the `simp` list, the test is never
  decided: it stays `0#8 = rf 0` in the case n = 0 (where `h1` is used), and `rf 1 = rf 0` in `body`.
- Without `dec` in the `simp` list, `body` stops with `rf 1 + 255#8` on the left and `BitVec.ofNat 8 n` on the right.
- Do not write `k + 4` steps as "first `k`, then 4". `run` takes its steps from the front, so `body` puts the known
  4 steps first and leaves the `k` steps of `ih` for the end.
- `intro s` on the goal `let s := …; …` hides the run behind the name `s`, and `simp [run]` cannot unfold it. Leave
  the `let` alone.
- `rw [body]` must come before `simp`. Otherwise the goal still speaks about `k + 4` steps from `rf`, and `hk` about
  `k` steps from the new register file.
- `simp [wr, hk]` without `simp [wr] at hk` first makes no use of `hk`: the goal then says `Function.update …`
  where `hk` still says `wr …` (R12).
- `omega` does not look inside `BitVec.ofNat` or `toNat` of a sum. If it fails with atoms such as `(0#8).toNat` in its
  counterexample, `simp` (R8) is missing.
- `ring` does not split `BitVec.ofNat 8 (n + 1)`, and it takes `1#8` for one more unknown. That is why R13 is stated
  with a plain `1`. After `rw [BitVec.ofNat_add]` alone, the goal has `1#8` and `ring` fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction where the state changes | `induction n generalizing rf with \| zero => … \| succ n ih => …` | R1 |
| give the number of steps | `refine ⟨1, ?_⟩`, `refine ⟨k + 4, ?_⟩` | TACTIC_STATES |
| run known instructions | `simp [run, istep, loopProg, exec]` | R2–R4 |
| decide a branch | add the fact, `rf 1 = 0#8` or `rf 1 ≠ 0#8`, and `h0` | R5 |
| read a register after writes | add `wr` to the `simp` list | R6 |
| equal words → equal numbers | `have h' := congrArg BitVec.toNat h` | R7 |
| prove words equal through numbers | `apply BitVec.eq_of_toNat_eq` | R10 |
| `toNat` → a number with `%` | `simp`, `simp at h'` | R8 |
| linear arithmetic with `%` | `omega` | R9 |
| use an `ih` that gives `∃ k` | `obtain ⟨k, hk⟩ := ih (by omega) newRf (by simp [wr, h0]) (by simp [wr])` | R11 |
| finish several claims from one `∧` | `simp [wr] at hk`, then `simp [wr, hk]` | R12 |
| split `BitVec.ofNat 8 (n + 1)` | `have hs : … = BitVec.ofNat 8 n + 1 := BitVec.ofNat_add n 1` | R13 |
| algebra on words | `ring` | R14 |
| see the state | infoview | |
