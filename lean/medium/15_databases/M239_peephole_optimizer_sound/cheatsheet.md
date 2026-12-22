# M239 · A peephole optimizer for relational algebra is sound: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, recursive functions, `cases`, `induction`. E143
(two selections in a row are one) is a good warm-up.
**New here:** relational algebra as a datatype whose type carries the number of columns, Mathlib's `Set`
(set-builder notation, images), and proofs about a peephole optimizer. *Peephole* means that it rewrites small
local patterns, here two adjacent nodes. It is built from *smart constructors*: functions that build a node but
simplify it first.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries on datatypes use a toy language of signals, defined at the top of the guide:

| Toy object | It is |
|---|---|
| `Sig n` | a signal with `n` channels: `inp n` (input), `gain c s` (amplify by `c`), `s.join t` (side by side, `n + m` channels) |
| `val x s` | the list of channel values when every input carries `x : ℤ` |
| `mkGain c s` | a smart constructor: like `gain c s`, but `mkGain c (.gain d s)` is `.gain (c * d) s` |
| `fuse s` | the optimizer: rebuilds `s` bottom-up with `mkGain` |

## Reading the goals

| You see | It means |
|---|---|
| `RA n` | a query whose result has `n` columns. `n` is an *index*: it is part of the type, and constructors change it |
| `RA.sel p q`, `RA.proj f q` | how the infoview prints `.sel p q`, `.proj f q` |
| `q₁.prod q₂`, `q₁.union q₂`, `q₁.diff q₂` | how it prints `.prod q₁ q₂`, `.union q₁ q₂`, `.diff q₁ q₂` |
| `Tuple n` | a row: a function `Fin n → ℕ`, where `Fin n` is `{0, …, n - 1}`. `t i` is column `i` |
| `evalSet D q` | the set of rows that query `q` returns on database `D` |
| `{t \| p t}` | the set of all `t` for which `p t` holds |
| `f '' S` | the image: the set of all `f x` with `x ∈ S` |
| `t ∘ f` | the function `fun i => t (f i)`: the row whose column `i` is column `f i` of `t` |
| `t ∘ g ∘ f` | `t ∘ (g ∘ f)`; `∘` groups to the right |
| `S ∪ T`, `S \ T` | union and difference of sets |
| `Fin.append u v` | the row `u` followed by the row `v` (a row of a product) |
| `p t && q t` | Boolean "and", a `Bool`; `p t = true ∧ q t = true` is the same fact as a `Prop` |
| `q✝`, `n✝` | a variable that `cases` or `induction` introduced and you did not name |

---

## Part 1 · `opt_sound`

Statement: for every database `D` and every query `q`, the optimized query `opt q` returns the same set of
rows as `q`. The proof has two layers: one helper lemma per smart constructor (R1–R6), then an induction on
the query that uses the helpers (R7–R9).

### The helpers: a smart constructor keeps the result

**R1 · `cases s with | gain d s => … | _ => …`** changes the **goal list**: one goal per constructor, with `s`
replaced by that constructor. There is no induction hypothesis. Name the constructor you care about;
`| _ => tac` runs `tac` on each of the others, whose arguments get names with `✝`. Lean works out the index: in the `join` case the number of
channels has become `n✝ + m✝`. In the guide the arms are `?_` so all goals stay open. Placeholders:
`(P : {n : ℕ} → Sig n → Prop) {n : ℕ} (s : Sig n)`.

| Before | After |
|---|---|
| `s : Sig n ⊢ P s` | `d : ℤ, s : Sig n ⊢ P (Sig.gain d s)`, `⊢ P (Sig.inp n)`, `s✝ : Sig n✝, t✝ : Sig m✝ ⊢ P (s✝.join t✝)` |

**R2 · `rfl`** **closes** an equation whose two sides compute to the same term. A `match` computes only when it
sees a constructor: `mkGain c (.inp n)` takes the last arm and becomes `.gain c (.inp n)`, but `mkGain c s`
with a variable `s` is stuck, so use R1 first. Two groupings of `∘` are also the same function by definition.
Placeholders: `(x c : ℤ) (n : ℕ)`, and `{α β γ δ : Type} (t : α → β) (g : γ → α) (f : δ → γ)`.

| Closes |
|---|
| `⊢ val x (mkGain c (Sig.inp n)) = val x (Sig.gain c (Sig.inp n))` |
| `⊢ (t ∘ g) ∘ f = t ∘ g ∘ f` |

### Equality of sets

**R3 · `ext a`** changes the **goal and the context**. It uses `Set.ext`: two sets are equal when they have the
same members. Placeholders: `{α : Type} (S T : Set α)`.

| Before | After |
|---|---|
| `⊢ S = T` | `a : α ⊢ a ∈ S ↔ a ∈ T` |

**R4 · `simp only [f, Set.mem_setOf_eq, Bool.and_eq_true]`** changes the **goal**: it computes. A function name
`f` stands for its defining equations, applied where the argument is a constructor. `Set.mem_setOf_eq` says
`(a ∈ {x | p x}) = p a`, and `Bool.and_eq_true` says `((a && b) = true) = (a = true ∧ b = true)`. Plain
`simp [f]` uses these two lemmas by itself. Placeholders: `(x c d : ℤ) {n : ℕ} (s : Sig n)`;
`{α : Type} (p : α → Prop) (a : α)`; `(a b : Bool)`.

| Before | After |
|---|---|
| `⊢ P (val x (mkGain c (Sig.gain d s)))` | `⊢ P (val x (Sig.gain (c * d) s))` by `simp only [mkGain]` |
| `⊢ P (val x (Sig.gain (c * d) s))` | `⊢ P (List.map (fun y => c * d * y) (val x s))` by `simp only [val]` |
| `⊢ P (a ∈ {x \| p x})` | `⊢ P (p a)` by `simp only [Set.mem_setOf_eq]` |
| `⊢ P ((a && b) = true)` | `⊢ P (a = true ∧ b = true)` by `simp only [Bool.and_eq_true]` |

**R5 · `tauto`** **closes** a goal that holds by the logic of `∧`, `∨`, `¬`, `→`, `↔` alone. Everything else,
such as `x ∈ S` or `p x = true`, is an unknown proposition to it, so compute first (R4). Placeholders:
`(A B C : Prop)`.

| Closes |
|---|
| `⊢ (A ∧ B) ∧ C ↔ B ∧ C ∧ A` |

**R6 · `rw [Set.image_image]`** changes the **goal**. The lemma is
`g '' (f '' s) = (fun x => g (f x)) '' s`: mapping twice is mapping once with the composed function. The
infoview prints the left side without parentheses. Placeholders:
`{α β γ : Type} (g : β → γ) (f : α → β) (s : Set α)`.

| Before | After |
|---|---|
| `⊢ P (g '' f '' s)` | `⊢ P ((fun x => g (f x)) '' s)` |

### The optimizer: induction on the query

**R7 · `induction s with | inp n => … | gain c s ih => … | join s t ihs iht => …`** changes the **goal list and
the context**: one goal per constructor, and one induction hypothesis for each argument that is itself a
`Sig`. Each hypothesis is about its own argument at its own index (`s : Sig n✝`, `t : Sig m✝`). Lean handles
the index; you do not mention it. The names after a constructor are its explicit arguments, then the
hypotheses. Placeholders: `(P : {n : ℕ} → Sig n → Prop) {n : ℕ} (s : Sig n)`.

| Before | After |
|---|---|
| `s : Sig n ⊢ P s` | `⊢ P (Sig.inp n)`, `c : ℤ, s : Sig n✝, ih : P s ⊢ P (Sig.gain c s)`, `s : Sig n✝, t : Sig m✝, ihs : P s, iht : P t ⊢ P (s.join t)` |

**R8 · `simp only [f, L, g, ih]`** changes the **goal**, then **closes** it. `f` is the optimizer, `L` your
helper lemma about the smart constructor, `g` the meaning function. The table shows the four rewrites one at
a time, and one call does them all. `L` applies although nothing is known about `fuse s`, because it is
stated for every signal. Placeholders: `(x c : ℤ) {n : ℕ} (s : Sig n)`,
`(L : ∀ {k : ℕ} (d : ℤ) (r : Sig k), val x (mkGain d r) = val x (.gain d r))`,
`(ih : val x (fuse s) = val x s)`.

| After | The goal is |
|---|---|
| (start) | `⊢ val x (fuse (Sig.gain c s)) = val x (Sig.gain c s)` |
| `simp only [fuse]` | `⊢ val x (mkGain c (fuse s)) = val x (Sig.gain c s)` |
| `simp only [L]` | `⊢ val x (Sig.gain c (fuse s)) = val x (Sig.gain c s)` |
| `simp only [val]` | `⊢ List.map (fun y => c * y) (val x (fuse s)) = List.map (fun y => c * y) (val x s)` |
| `simp only [ih]` | closed |

**R9 · `simp only [f, g, ihs, iht]`** changes the **goal**, then **closes** it: the same for a constructor that
the optimizer only rebuilds, so no helper is needed. Placeholders:
`(x : ℤ) {n m : ℕ} (s : Sig n) (t : Sig m)`, `(ihs : val x (fuse s) = val x s)`,
`(iht : val x (fuse t) = val x t)`.

| After | The goal is |
|---|---|
| (start) | `⊢ val x (fuse (s.join t)) = val x (s.join t)` |
| `simp only [fuse]` | `⊢ val x ((fuse s).join (fuse t)) = val x (s.join t)` |
| `simp only [val]` | `⊢ val x (fuse s) ++ val x (fuse t) = val x s ++ val x t` |
| `simp only [ihs, iht]` | closed |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: two set-builder sets.** `S : Set ℤ` and `a b : ℤ → Bool`. `ext x` (R3), then `simp only` with the two
lemmas of R4. What is left is pure logic, and `tauto` (R5) closes it:

```lean-goal
⊢ (x ∈ S ∨ b x = true) ∧ a x = true ↔ x ∈ S ∧ a x = true ∨ a x = true ∧ b x = true
```

**W2: two images in a row.** `rw [Set.image_image]` (R6), then `rfl` (R2):

```lean-goal
⊢ (fun l => [1] ++ l) '' (fun l => [2] ++ l) '' S = (fun l => [1, 2] ++ l) '' S
⊢ (fun x => [1] ++ ([2] ++ x)) '' S = (fun l => [1, 2] ++ l) '' S
```

**W3: the helper.** `val x (mkGain c s) = val x (.gain c s)` for every `s`: `cases s with` (R1), then
`simp [mkGain, val]` in the `gain` case (R4) and `| _ => rfl` for the rest (R2). Plain `simp` is used because it
also knows the library facts about `List.map` that finish this case.

**W4: the optimizer.** `val x (fuse s) = val x s`: `induction s with` (R7), `rfl` on `inp` (R2), R8 with W3 on
`gain`, R9 on `join`.

---

## Traps

- `grind` and `try?` are banned here, because the two helper lemmas are the point of the exercise and `grind` can do
  without them: `induction q <;> grind [opt, evalSet, mkSel.eq_def, mkProj.eq_def]` closes all six cases.
  (`mkSel.eq_def` is the equation that unfolds `mkSel` to its whole `match`. With plain `mkSel` and `mkProj` in the
  list, `grind` fails on `sel` and `proj`.)
- **State the helpers for an arbitrary `q`.** In the `sel` case the goal is about `mkSel p (opt q)`, and `opt q`
  can be any query. Without the helper, `simp only [opt, evalSet, ih]` stops at `evalSet D (mkSel p (opt q))`:
  the `match` in `mkSel` cannot choose an arm.
- Do not write `cases opt q` inside the induction. It replaces `opt q` in the goal but not in `ih`, so `ih` no
  longer says anything about the goal.
- `rfl` before `cases` fails for the same reason: `mkSel p q` with a variable `q` does not compute.
- `| _ => rfl` covers only the constructors you did not name. On `mkSel p (.sel p' q)` it fails, because the two
  sides are different sets of conditions that happen to be equivalent (R3–R5).
- Compute before `rw [Set.image_image]`. While the goal still says `evalSet D (…)` there is no `''` to match, and
  `rw` reports "Did not find an occurrence of the pattern".
- After `ext t`, plain `simp [mkSel, evalSet]` leaves a longer goal than `simp only` with the lemmas of R4: it
  repeats `t ∈ evalSet D q`. `tauto` closes both.
- `(fun t => t ∘ f) ''` runs "backwards": the inner projection `g` is applied to the row first, so the merged
  index map is `g ∘ f`, not `f ∘ g`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per constructor, no IH | `cases q with \| c a b => … \| _ => …` | R1 |
| both sides compute to the same term | `rfl` | R2 |
| `S = T` for sets → members | `ext t` | R3 |
| unfold on constructors, `t ∈ {x \| p x}` → `p t`, `&&` → `∧` | `simp only [names, Set.mem_setOf_eq, Bool.and_eq_true]` | R4 |
| regroup `∧` | `tauto` | R5 |
| two images → one | `rw [Set.image_image]` | R6 |
| `(t ∘ g) ∘ f` against `t ∘ (g ∘ f)` | `rfl` | R2 |
| induction on a query | `induction q with \| c a ih => …` | R7 |
| a node rebuilt by a smart constructor | `simp only [optimizer, helper, meaning, ih]` | R8 |
| a node that is only rebuilt | `simp only [optimizer, meaning, ih₁, ih₂]` | R9 |
| see the state | infoview | |
