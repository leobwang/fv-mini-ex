# M204 · Peephole optimisation of stack code is a refinement: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including `Option`. **New here:** functional induction
(`fun_induction`; E084 is a warm-up), running code that can fail, and refinement as the meaning of
"this optimisation is correct". Core Lean only, no Mathlib.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- The entries run on toy objects, defined at the top of `guide.lean`:
  - `squash : List Nat → List Nat` turns two neighbouring zeros into one. Its equations are, in order,
    `0 :: 0 :: l`, `n :: l` and `[]`.
  - `addAll l acc` adds the numbers in `l` to `acc`, one at a time.
  - `walk : List Cmd → Nat → Option Nat` runs the commands `up` and `down` on a counter. `down` at 0
    gives `none`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `st` | a stack, top first: in `b :: a :: st`, `b` was pushed last |
| `run c s st = some r` | the code `c` runs to the end and leaves the stack `r` |
| `run c s st = none` | stack underflow: some `add` or `mul` found fewer than two values |
| `run c s st = some r → run (peep c) s st = some r` | refinement: a success of `c` is a success of `peep c`, with the same stack. Nothing is said when `c` fails |
| `Instr.push a :: c`, `Cmd.up :: c` | the code that starts with this instruction (you may type `.push a :: c`) |
| `∀ (l_1 : List Nat), n = 0 → l = 0 :: l_1 → False` | an earlier equation did not match: not both `n = 0` and `l` starting with `0` |
| `fun x => 0` | the state in which every variable is 0 |

---

## Part 1 · `peep_refines`

Statement: if `run c s st = some r`, then `run (peep c) s st = some r`, for every code `c`, state `s` and
stacks `st`, `r`.

### Induction along a function

**R1 · `fun_induction f l generalizing b`** changes the **goal list**: one goal per equation of `f`, in the
order they are written. In each goal, `f l` is already replaced by the right side of that equation, and
there is an IH for each recursive call, whatever the length of the pattern. `generalizing b` makes the IH
hold for every `b`. Placeholders: `(P : List Nat → Nat → Prop) (l : List Nat) (b : Nat)`.

| Before | After |
|---|---|
| `⊢ P (squash l) b` | `ih1✝ : ∀ (b : Nat), P (squash l✝) b ⊢ P (0 :: squash l✝) b`, `ih1✝ : ∀ (b : Nat), P (squash l✝) b ⊢ P (n✝ :: squash l✝) b`, `⊢ P [] b` |

The `✝` marks a name you cannot type; R2 replaces these names.

**R2 · `fun_induction … with | case1 l ih => … | case2 n l hne ih => …`** changes the **context**: you choose
the names. The order is: the variables of the equation, then one hypothesis (`hne`) per earlier equation
that could have matched but did not, then the IH. If a hypothesis `h` mentions the generalised variable, it
becomes a premise of `ih`. The guide writes `=> ?_` to keep a case open for viewing; in the exercise the
case's proof goes there. Placeholders: as in R1, with `(Q : Nat → Prop) (h : Q b)`.

| Case | State inside it |
|---|---|
| `case1 l ih` | `ih : ∀ (b : Nat), Q b → P (squash l) b, h : Q b ⊢ P (0 :: squash l) b` |
| `case2 n l hne ih` | `hne : ∀ (l_1 : List Nat), n = 0 → l = 0 :: l_1 → False, ih : ∀ (b : Nat), Q b → P (squash l) b, h : Q b ⊢ P (n :: squash l) b` |
| `case3` | `h : Q b ⊢ P [] b` |

### Running a partial function

**R3 · `simp only [f] at h ⊢`** changes the **context and the goal**: every `f …` whose equation is known
takes its steps. `at h` changes only `h`; plain `simp only [f]` changes only the goal. If no equation is known
yet, it fails with ``error: `simp` made no progress``: split first (R4, R5, R10). Placeholders:
`(c : List Cmd) (n r : Nat)`.

| Before | After |
|---|---|
| `h : walk (Cmd.up :: c) n = some r ⊢ walk (Cmd.down :: c) (n + 1) = some r` | `h : walk c (n + 1) = some r ⊢ walk c n = some r` |

**R4 · `rcases l with _ | ⟨x, l⟩`** changes the **goal list**: `l` is empty, or it has a first element `x`. The
tail may reuse the name `l`, and hypotheses that mention `l` are updated too. Placeholders:
`{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `x : α, l : List α ⊢ P (x :: l)` |

**R5 · `rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩`** changes the **goal list**: no element, exactly one, or at least two.
It is R4's pattern used again in the place of the tail. Placeholders: as in R4.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `x : α ⊢ P [x]`, `x y : α, l : List α ⊢ P (x :: y :: l)` |

**R6 · `cases h`** with `h : none = some r` **closes** the goal, whatever it is: `none` and `some r` are
different constructors of `Option`, so `h` cannot hold. Placeholders: `{α : Type} (r : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : none = some r ⊢ G` | no goal |

**R7 · `rw [Int.add_zero] at h`** changes the **context**. The lemma is `a + 0 = a`. Placeholders:
`(a : Int) (P : Int → Prop)`.

| Before | After |
|---|---|
| `h : P (a + 0) ⊢ P a` | `h : P a ⊢ P a` |

**R8 · `rw [Int.mul_one] at h`** changes the **context**. The lemma is `a * 1 = a`. Placeholders: as in R7.

| Before | After |
|---|---|
| `h : P (a * 1) ⊢ P a` | `h : P a ⊢ P a` |

**R9 · `exact ih _ h`** **closes** the goal with a generalised IH. Lean finds the value for `_` by matching `h`
and the goal. Placeholders: `{β : Type} (P Q : β → Prop) (b : β)`.

| Before | After |
|---|---|
| `ih : ∀ (b : β), Q b → P b, h : Q b ⊢ P b` | no goal |

**R10 · `cases i with | up => … | down => …`** changes the **goal list**: one goal per constructor of `i`'s type.
A constructor with an argument names it, as in `| push n => …`. As in R2, the guide writes `=> ?_` to keep a
case open; in the exercise the case's proof goes there. Placeholders: `(P : Cmd → Prop) (i : Cmd)`.

| Before | After |
|---|---|
| `i : Cmd ⊢ P i` | `⊢ P Cmd.up`, `⊢ P Cmd.down` |

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1: `addAll (squash l) acc = addAll l acc`.** Induction along `squash` with `acc` generalised (R1, R2), then
one step of `addAll` on both sides (R3). In case1, shown here before and after R3, this leaves two starting values that are equal by
computation on `Nat`, so `exact ih _` closes it:

```lean-goal
⊢ addAll (0 :: squash l) acc = addAll (0 :: 0 :: l) acc
⊢ addAll (squash l) (acc + 0) = addAll l (acc + 0 + 0)
```

**W2: if `walk c n = some r`, then `walk c (n + 1) = some (r + 1)`.** `up` runs at once (R3, R9). `down` cannot
run until Lean knows whether the counter is 0, so split there and only there (R4's idea on a number). At 0
the hypothesis turns into `none = some r` (R3 → R6); above 0 both sides run (R3 → R9).

---

## Part 2 · `peep_not_exact`

Statement: there are a code `c`, a state `s` and a stack `st` on which `run (peep c) s st` and `run c s st`
differ. So the refinement of Part 1 cannot be strengthened to an equality.

**R11 · `refine ⟨a, b, ?_⟩`** changes the **goal**: you give one value per `∃`, and the statement about these
values is left. As a complete term it is `⟨a, b, proof⟩`. Placeholders:
`{α β : Type} (Q : α → β → Prop) (a : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, Q x y` | `⊢ Q a b` |

**R12 · `decide`** **closes** a statement that Lean can check by computing. A `≠` between two results of type
`Option Nat` or `Option (List Int)` qualifies when every input is concrete.

| Before | After |
|---|---|
| `⊢ walk [Cmd.down, Cmd.up] 0 ≠ walk [Cmd.up, Cmd.down] 0` | no goal |

**W3: `∃ l acc, addAll l acc ≠ acc`.** The term `⟨[3], 0, by decide⟩` gives both values and the proof (R11, R12).

---

## Traps

- **Forgetting `generalizing st`.** The IH is then about the original stack only. In case1, `exact ih h` fails
  with `Application type mismatch`: `h` has type `run c s ((a + b) :: st) = some r` but is expected to have type
  `run c s st = some r`. This is a dead end; go back to step 1.
- **`induction c` instead of `fun_induction peep c`.** In the `cons` case `peep (i :: c)` has no known equation,
  so `simp only [peep]` fails with ``error: `simp` made no progress``. Even after a case split, the first
  three rules call `peep` on a tail that is two or three instructions shorter, and `ih` is not about that tail.
- **Running before splitting.** In case4, `simp only [run] at h ⊢` fails with ``error: `simp` made no progress``
  while the instruction is unknown, and again for `add` and `mul` while the stack is unknown. In case2 it does
  not fail, but it stops at `h : run (Instr.add :: c) s (0 :: st) = some r`.
- **`simp [run] at h` instead of `simp only`.** On the empty stack it closes the goal by itself, and a following
  `cases h` fails with `No goals to be solved`. Drop the `cases h`; this costs only a step.
- **Skipping R7.** Over `Int`, `x + 0` and `x` are not equal by unfolding alone. `exact ih _ h` then fails: `h` has
  type `run c s ((x + 0) :: st) = some r` but is expected to have type `run c s (x :: st) = some r`.
- **Trying to prove equality.** With `run (peep c) s st = run c s st` as the claim, case2 on the empty stack
  leaves `run (peep c) s [] = none`, which is false for some `c`. The hypothesis `h` is what removes this case.
- **`decide` on the whole `∃`.** It fails with `failed to synthesize Decidable …`: there are infinitely many
  codes, states and stacks to try. Give the values first (R11).
- **A witness that does not work.** `decide` says so: `Tactic decide proved that the proposition … is false`.
- **The rules are tried in order.** `push 5; push 0; add` is rewritten by the first rule, to `push (5 + 0)`. The
  rule for `push 0; add` is used only when the instruction just before it is not a `push`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| follow the equations of `f`, for every `b` | `fun_induction f l generalizing b with` | R1, R2 |
| run known instructions in `h` (R3 also does the goal) | `simp only [run] at h` | R3 |
| is the list empty? | `rcases l with _ \| ⟨x, l⟩` | R4 |
| does the list have two elements? | `rcases l with _ \| ⟨x, _ \| ⟨y, l⟩⟩` | R5 |
| `h : none = some r` | `cases h` | R6 |
| `a + 0`, `a * 1` in `h` | `rw [Int.add_zero] at h`, `rw [Int.mul_one] at h` | R7, R8 |
| use a generalised IH with a premise | `exact ih _ h` | R9 |
| which instruction? | `cases i with` | R10 |
| prove `∃ x y z, …` | `⟨a, b, c, proof⟩` | R11 |
| concrete `≠` | `by decide` | R12 |
