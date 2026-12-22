# H127 · 3-stage pipeline with forwarding refines the ISA: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). The instruction set is the one of E133 without its branch, and
H124 has a smaller pipeline for the same ISA, but nothing from their proofs is needed. **New here:** a data
hazard, and a proof that forwarding removes it:

- **The ISA** (instruction set architecture) is the machine the programmer sees. `istep prog s` executes one
  whole instruction.
- **The pipeline** works on three instructions in each cycle. `pstep fwd prog p` is one cycle. Every stage works
  on the old state `p`.
- **Data hazard**: an instruction reads a register in the same cycle in which the instruction before it writes
  that register. The register file still has the old value.
- **Forwarding** (or bypassing): the read `fwd e rf r` looks at the instruction in `e` first. If that one is about
  to write `r`, the read takes the result directly from the arithmetic unit `alu`.
- **Burch-Dill flushing** compares the two machines. `flush p` is the ISA state that the pipeline state `p`
  stands for: complete the instructions in `e` and `d`, and fetch nothing. The theorem is a square: a cycle and
  then `flush` gives the same state as `flush` and then one ISA step.

A program of two instructions `i₀`, `i₁`, starting with an empty pipeline:

| Cycle | Fetch into `d` | Read the operands, `d` to `e` | Compute and write, from `e` |
|---|---|---|---|
| 1 | `i₀` | | |
| 2 | `i₁` | `i₀` | |
| 3 | | `i₁` | `i₀` |
| 4 | | | `i₁` |

In cycle 3 `i₁` reads while `i₀` writes. That is the hazard. A wrong operand is stored in `e` in cycle 3 and
becomes a wrong register value in cycle 4. `flush` does not use the stored operands, so it shows the error
only after cycle 4.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- The guide has its own objects, the scoreboard of a game. They play these roles:

| Guide | Exercise | What it is |
|---|---|---|
| `s : ℕ → ℕ`, the scores | `rf : Reg → Word` | a function that is updated at one point |
| `Event`, with `player` and `score` | `Instr`, with `dst` and `alu` | a kind, and functions on it |
| `play t s`, `play_eq` | `exec i s`, `exec_eq` | one step by cases, and the same step as one formula |
| `after o s` | `complete o rf` | the step for an `Option` |
| `Referee`, with `s`, `todo`, `note` | `Pipe`, with `rf`, `d`, `e` | a state with two optional fields |
| `Honest d` | `Inv p` | a claim about the stored values, if there are any |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ pc := a, rf := f, d := none, e := l }` | the pipeline state `⟨a, f, none, l⟩` |
| `{ pc := …, rf := f, … }.rf` | a field of a state written out in full. It is `f`; `rfl`, `exact` and `contradiction` see through it, `subst` does not (R15) |
| `e := some (j, a, b)` | the latch `e` holds instruction `j` and its two operands `a` and `b` |
| `Option.map Prod.fst p.e` | `p.e.map Prod.fst`: only the instruction in `e`, without the operands |
| `Function.update rf r v` | the function `rf`, except that it returns `v` at `r` |
| `¬dst j = r` | the same as `dst j ≠ r` |
| `match (motive := …) p.d, rf with …` | a definition by cases, unfolded. Ignore the `motive` part |
| `f^[n] x` | `f` applied `n` times to `x` |
| `5#8` | the number 5 as an 8-bit word |

---

## Part 1 · `fwd_ok` (milestone)

Statement: `fwd e rf r = wb e rf r`. Reading `r` with forwarding, before the write-back, gives the value that `r`
has after it.

**R1 · `obtain _ | ⟨a, b⟩ := o`** changes the **goal list**: one goal for `none`, one for `some (a, b)`. For a
latch there is one more name: `obtain _ | ⟨j, a, b⟩ := e`. Placeholders:
`(P : Option (ℕ × ℕ) → Prop) (o : Option (ℕ × ℕ))`.

| Before | After |
|---|---|
| `⊢ P o` | `⊢ P none`, `a b : ℕ ⊢ P (some (a, b))` |

**R2 · `unfold f`** changes the **goal**: the name `f` is replaced by its body. `unfold f g` does two names.
Placeholders: `(t : Event) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (player t)` | `⊢ P (match t with \| Event.win k n => k \| Event.lose k => k)` |

**R3 · `by_cases h : A`** changes the **goal list**: the same goal twice, once with `h : A` and once with
`h : ¬A`. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : A ⊢ G`, `h : ¬A ⊢ G` |

**R4 · `simp [h]`** changes the **goal**: `h` decides the `if`. A negated `h` works too, and you can give several.
Placeholders: `(k r x y : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : k = 0 ⊢ P (if k = 0 then x else y)` | `⊢ P x` |
| `h : ¬k = 0, hr : ¬k = r ⊢ P (if k ≠ 0 ∧ k = r then x else y)` | after `simp [h, hr]`: `⊢ P y` |

**R5 · `subst h`** changes the **context** and the **goal**: `h` is an equation with a variable on one side. The
variable is replaced by the other side everywhere, and `h` disappears. Placeholders:
`(f : ℕ → ℕ) (j r : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : f j = r ⊢ P r` | `⊢ P (f j)` |
| `h : r = f j ⊢ P r` | `⊢ P (f j)` |

**R6 · `Function.update_self`** changes the **goal**. The lemma is `Function.update f a v a = v`: an update, read
where it was written. `simp` uses it by itself. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : β → Prop)`. `[DecidableEq α]` means that `=` on `α`
can be computed; `Reg` and `ℕ` qualify.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

**R7 · `Function.update_of_ne (Ne.symm h)`** changes the **goal**. The lemma is
`r ≠ a → Function.update f a v r = f r`: an update, read somewhere else. It wants (read) ≠ (written). If your
hypothesis is the other way round, `Ne.symm` turns it. Use it with `rw [_]` or give it to `simp`.
Placeholders: as in R6, and `(r : α)`.

| Before | After |
|---|---|
| `h : ¬a = r ⊢ P (Function.update f a v r)` | `⊢ P (f r)` |

**W1 · writing the same value twice** (guide W1): R3 with `hr : k = r`. If equal, R5
and then `simp` (R6). If not, `simp` with R7.

```lean-goal
⊢ Function.update (Function.update s k v) k v r = Function.update s k v r
```

---

## Part 2 · `inv_step`

Statement: after any cycle, the operands stored in `e` are the values of the source registers in the new register
file. Nothing is assumed about the state before the cycle.

**R8 · `obtain ⟨s, _ | k, o⟩ := d`** changes the **goal list**: the state `d` is replaced by its fields, and the
`Option` field in the middle is split. For `p : Pipe` there are four fields: `⟨pc, rf, _ | i, e⟩` splits `d`, and
`⟨pc, rf, d, _ | ⟨j, a, b⟩⟩` splits `e`. Placeholders: `(P : Referee → Prop) (d : Referee)`.

| Before | After |
|---|---|
| `d : Referee ⊢ P d` | `⊢ P { s := s, todo := none, note := o }`, `⊢ P { s := s, todo := some k, note := o }` |

**R9 · `intro k v w h`** changes the **goal** and the **context**: the variables and the hypothesis of a
`∀ k v w, A → B` move to the context. A name defined as such a statement, here `Honest`, needs no `unfold`.
Placeholders: `(s : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ Honest { s := s, todo := none, note := none }` | `h : { s := s, todo := none, note := none }.note = some (k, v, w) ⊢ v = { s := s, todo := none, note := none }.s k ∧ w = { s := s, todo := none, note := none }.s (k + 1)` |

**R10 · `contradiction`** closes the **goal** when a hypothesis is impossible. It computes far enough to see
`none = some _`. Placeholders: `(s : ℕ → ℕ) (k v w : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : { s := s, todo := none, note := none }.note = some (k, v, w) ⊢ G` | closed |

**R11 · `cases h`**, with `h` an equation between two `some (_, _)`, changes the **context** and the **goal**: the
two sides must agree part by part, so the variables on one side are replaced by the terms on the other. It
computes the sides first if needed, so `h : (pstep …).e = some (j, a, b)` works. Placeholders:
`(s : ℕ → ℕ) (k j v : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `h : some (k, s k) = some (j, v) ⊢ P j v` | `⊢ P k (s k)` |

**R12 · `exact ⟨lem x, lem y⟩`** closes a **goal** `A ∧ B` when both parts are the same lemma at different values.
The parts need to agree with the lemma only up to computation. Placeholders:
`(f f' : ℕ → ℕ) (lem : ∀ r, f r = f' r) (x y : ℕ)`.

| Before | After |
|---|---|
| `⊢ f x = f' x ∧ f y = f' y` | closed |

**W2 · an invariant after a step** (guide W2): R8, then in each case R9 and R10 or R11. `look d` writes a note
about player `d.todo`:

```lean-goal
⊢ Honest (look { s := s, todo := some k, note := o })
⊢ v = (look { s := s, todo := some k, note := o }).s j ∧ w = (look { s := s, todo := some k, note := o }).s (j + 1)
⊢ { s := s, todo := some k, note := o }.s k = (look { s := s, todo := some k, note := o }).s k ∧ { s := s, todo := some k, note := o }.s (k + 1) = (look { s := s, todo := some k, note := o }).s (k + 1)
```

---

## Part 3 · `exec_eq`, `wb_ok` (milestones)

Statements: `exec` is "read the two source registers, compute with `alu`, write with `wr`". And if the operands
in `e` are right, the write-back gives the registers that the ISA gives.

**R13 · `cases t <;> rfl`** changes the **goal list**, then closes it: one goal per kind of `t`, and in each both
sides compute to the same term. The guide proves `play_eq` in this way. Placeholders: `(t : Event) (s : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ play t s = Function.update s (player t) (score t (s (player t)))` | closed |

**R14 · `obtain ⟨hv, hw⟩ := h k v w rfl`** changes the **context**: it applies the `∀ k v w, A → B ∧ C` in `h` and
takes the result apart. The `rfl` proves `A`, here `some (k, v, w) = some (k, v, w)`. Placeholders:
`(s : ℕ → ℕ) (t : Option ℕ) (k v w : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : Honest { s := s, todo := t, note := some (k, v, w) } ⊢ G` | `hv : v = { s := s, todo := t, note := some (k, v, w) }.s k, hw : w = { s := s, todo := t, note := some (k, v, w) }.s (k + 1) ⊢ G` |

**R15 · `dsimp only`** changes the **goal**, and `dsimp only at h` the **context**: it computes the fields of
states that are written out, and every `match` on a known value. It uses no lemmas. `dsimp only at ha hb` does two
hypotheses. Placeholders: `(s : ℕ → ℕ) (o : Option ℕ) (k v x : ℕ) (G : Prop) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `hv : v = { s := s, todo := o, note := none }.s k ⊢ G` | `hv : v = s k ⊢ G` |
| `⊢ P (match some k with \| none => x \| some k => x + k)` | `⊢ P (x + k)` |

**R16 · `simp only [f, lem]`** changes the **goal**: it evaluates the definition `f` and rewrites with `lem`
wherever it can, also inside the result. It uses nothing that you do not name. If both sides become equal, the
goal is closed. Placeholders: `(t : Event) (s : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)`.

| Before | After `simp only [after, play_eq]` |
|---|---|
| `⊢ P (after (some t) s)` | `⊢ P (Function.update s (player t) (score t (s (player t))))` |

---

## Part 4 · `commute`

Statement: a cycle followed by `flush` is `flush` followed by one ISA step. Both sides complete the same three
instructions:

| Instruction | On the left, in `flush (pstep fwd prog p)` | On the right, in `istep prog (flush p)` | They agree by |
|---|---|---|---|
| in `e` | written back by the cycle, `wb p.e p.rf` | completed by `flush` | `wb_ok`, with `Inv` |
| in `d` | moved to `e`, completed by `flush` | completed by `flush` | the fact `hd` |
| at `pc` | fetched into `d`, completed by `flush` | executed by `istep` | `exec_eq` |

**R17 · `cases l[i]? with \| none => … \| some x => …`** changes the **goal list**: the expression is replaced by
`none` in one goal and by `some x` in the other, everywhere in the goal. Any expression works, for example the
field `p.d`. Placeholders: `(l : List ℕ) (i : ℕ) (P : Option ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P l[i]?` | `⊢ P none`, `x : ℕ ⊢ P (some x)` |

**R18 · `rw [lem x h]`** changes the **goal**: the left side of the equation proved by the lemma becomes its right
side. `rw [← lem x h]` goes from right to left. Give the arguments in order, premises included. Placeholders:
`{σ : Type} (f f' : σ → ℕ) (Q : σ → Prop) (lem : ∀ x, Q x → f x = f' x) (x : σ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : Q x ⊢ P (f x)` | after `rw [lem x h]`: `⊢ P (f' x)` |
| `h : Q x ⊢ P (f' x)` | after `rw [← lem x h]`: `⊢ P (f x)` |

**W3 · two look-ups of the same thing** (guide W3): R2 for `stage`, then R17, `rfl` for `none`, and R16 with
`play_eq` for `some t`.

```lean-goal
⊢ after l[i]? s = stage l i s
```

---

## Part 5 · `refines`

Statement: `n` cycles followed by `flush` are `flush` followed by `n` ISA steps.

**R19 · `induction n generalizing x with`** changes the **goal list**: one goal becomes two, and `ih` speaks about
**every** `x`. Write the cases as `| zero => …` and `| succ n ih => …`. A hypothesis about `x` is generalized with
it, so `ih` asks for a proof of it for the state you choose. Placeholders:
`{σ : Type} (Q : σ → Prop) (P : ℕ → σ → Prop) (n : ℕ) (x : σ)`.

| Before | After |
|---|---|
| `h : Q x ⊢ P n x` | `h : Q x ⊢ P 0 x`, `ih : ∀ (x : σ), Q x → P n x, h : Q x ⊢ P (n + 1) x` |

**R20 · `rw [Function.iterate_succ_apply]`** changes the **goal**. The lemma is `f^[n + 1] x = f^[n] (f x)`: the
first step is done on its own. One `rw` rewrites one function `f`; use it twice if two are iterated.
Placeholders: `{σ : Type} (f : σ → σ) (n : ℕ) (x : σ) (P : σ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] x)` | `⊢ P (f^[n] (f x))` |

**W4 · `n` steps of two machines** (guide W4): R19, `rfl`, then R20 twice, R18 with `ih (walk q) h`, and R18 with
`walk_pos q h`. `walk` adds the step length to the position; the claim needs step length 2.

```lean-goal
⊢ (walk^[n + 1] q).pos = (fun x => x + 2)^[n + 1] q.pos
⊢ (walk^[n] (walk q)).pos = (fun x => x + 2)^[n] (q.pos + 2)
⊢ (fun x => x + 2)^[n] (walk q).pos = (fun x => x + 2)^[n] (q.pos + 2)
```

---

## Part 6 · `no_forward_bug`, `x0_guard_bug`

Statements: there are a program and a number of cycles after which the pipeline and the ISA differ, if reads go
only to the register file (`noFwd`), or if forwarding has no exception for x0 (`fwdX0`).

**R21 · `refine ⟨a, b, fun h => ?_⟩`** changes the **goal** and the **context**. It gives the two witnesses of an
`∃ x y, …`. Then `u ≠ v` means `u = v → False`, so `fun h =>` assumes the equation. Placeholders:
`{σ : Type} (f f' : ℕ → ℕ → σ) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, f x y ≠ f' x y` | `h : f a b = f' a b ⊢ False` |

**R22 · `have h2 := congrArg (fun d => d.s 2) h`** changes the **context**: equal states have equal scores for
player 2. The function says what to compare. Placeholders: `(d d' : Referee) (G : Prop)`.

| Before | After |
|---|---|
| `h : d = d' ⊢ G` | `h2 : d.s 2 = d'.s 2 ⊢ G` |

**R23 · `exact absurd h (by decide)`** closes any **goal**. `absurd h` wants a proof of `¬A` for `h : A`, and `decide`
finds it by evaluating `A`. That works for equations between numbers or 8-bit words without variables.
Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `h : score (Event.win 3 4) 1 = 0 ⊢ G` | closed |

**W5 · two machines that differ** (guide W5): R21 with an event and a number of steps, R22 for the score of player
1, R23. `slip` is `play` with a mistake that shows only from the second step on.

| After | State |
|---|---|
| R21 | `h : ((slip (Event.win 1 3))^[2] fun x => 0) = (play (Event.win 1 3))^[2] fun x => 0 ⊢ False` |
| R22 | `h2 : (slip (Event.win 1 3))^[2] (fun x => 0) 1 = (play (Event.win 1 3))^[2] (fun x => 0) 1 ⊢ False` |

---

## Traps

- **`Function.update_of_ne hr`** with `hr : ¬dst j = r` has the wrong direction. `simp` does not complain: it says
  that the argument is unused and leaves `rf r = Function.update rf (dst j) (alu j a b) r`. Write `Ne.symm hr`.
- **No case split on `dst j = 0`** in `fwd_ok` leaves goals with `if dst j = 0 then …`. The guard in `fwd` is there
  for this case: a write to x0 is ignored, so nothing may be forwarded.
- **`contradiction` before `intro`** in `inv_step` fails with "Tactic `contradiction` failed". The impossible
  equation is still inside the goal `Inv (…)`. Do `intro j a b h` first (R9).
- **`exact ⟨fwd_ok …, fwd_ok …⟩` before `cases h`** fails with "Application type mismatch": the goal still speaks
  about `a` and `b`. `h` says what they are (R11).
- **`subst ha` right after `obtain`** in `wb_ok` fails with "Tactic `subst` failed: 'a' occurs at …": the state on
  the right side of `ha` is written out and contains `a`. Do `dsimp only at ha hb` first (R15). For the same
  reason the pattern `obtain ⟨rfl, rfl⟩` fails.
- **`rfl` for `hd`** fails: `(pstep fwd prog p).e` is a `match` on `p.d`, which is not known. Do `cases p.d` first.
- **`rfl` in the last case of `commute`** fails: `exec i` is a `match` on `i`. Use `simp only` with `exec_eq`.
- **`split` instead of `cases prog[p.pc]?`** in `commute` decides only the `match`es. `complete prog[p.pc]? …` stays,
  and `rfl` fails. Use `cases` (R17).
- **No `generalizing p`** in `refines`: `ih` is then a fact about the start state only, and
  `ih (pstep fwd prog p)` fails with "Function expected at `ih`".
- **`rw [ih …]` before R20** fails with "Did not find an occurrence of the pattern": the goal still has `n + 1`.
- **`decide` on whole states** fails with "failed to synthesize `Decidable`": a register file is a function. Compare
  one register (R22).
- **"Tactic `decide` proved that the proposition … is false"** in Part 6: the two machines agree on the register
  you compare. Too few cycles (after 3 cycles `flush` still hides the error), the wrong register, or a program
  whose wrong value happens to be right: `add 1 0 0` writes 0, which is what the register held before.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| empty latch or an instruction | `obtain _ \| ⟨j, a, b⟩ := e` | R1 |
| see the body of a definition | `unfold fwd wb wr` | R2 |
| is `dst j` equal to `r`? | `by_cases hr : dst j = r` | R3 |
| decide an `if` with known facts | `simp [h0, hr]` | R4 |
| replace a variable by what it equals | `subst hr` | R5 |
| read an update where it was written | `simp`, or `Function.update_self` | R6 |
| read an update somewhere else | `Function.update_of_ne (Ne.symm hr)` | R7 |
| take a pipeline state apart | `obtain ⟨pc, rf, _ \| i, e⟩ := p` | R8 |
| prove `Inv _` | `intro j a b h` | R9 |
| `none = some _` in the context | `contradiction` | R10 |
| `some (…) = some (j, a, b)` in the context | `cases h` | R11 |
| one lemma for both parts of an `∧` | `exact ⟨lem x, lem y⟩` | R12 |
| an equation for each kind of instruction | `cases i <;> rfl` | R13 |
| use `Inv` | `obtain ⟨ha, hb⟩ := h j a b rfl` | R14 |
| clean up `{ … }.rf` | `dsimp only at ha hb` | R15 |
| evaluate definitions and use `exec_eq` | `simp only [complete, exec_eq]` | R16 |
| both sides look up `prog[p.pc]?` | `cases prog[p.pc]? with \| none => … \| some i => …` | R17 |
| use a milestone that is an equation | `rw [hd, ← wb_ok p h]` | R18 |
| induct when the state changes | `induction n generalizing p with` | R19 |
| `f^[n + 1] x → f^[n] (f x)` | `rw [Function.iterate_succ_apply]` | R20 |
| give a counterexample | `refine ⟨prog, n, fun h => ?_⟩` | R21 |
| compare one register | `have h2 := congrArg (fun s => s.rf 2) h` | R22 |
| `h2` is false by evaluation | `exact absurd h2 (by decide)` | R23 |
| see the state | infoview | |
