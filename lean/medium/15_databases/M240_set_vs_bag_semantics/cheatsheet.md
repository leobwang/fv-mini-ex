# M240 · What transfers from set semantics to bag semantics: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, recursive functions, `induction`. M239
(relational algebra as a datatype) and E144 (tables as bags) are good warm-ups; what you need from them is
repeated here.
**New here:** two meanings of one query language, induction on a query under a condition on its shape,
Mathlib's membership lemmas for `Multiset`, and refuting a `∀` by a concrete example.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Prop → Prop` unless the entry says otherwise). The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` says that equality on
  `α` can be computed, and `[DecidablePred p]` that the condition `p` can. Rows `Fin n → ℕ` and conditions
  `p t = true` with `p t : Bool` meet them; Lean finds this by itself.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries on datatypes use a toy language of signals, defined at the top of the guide:

| Toy object | It is | In the exercise |
|---|---|---|
| `Sig n` | a signal with `n` channels: `inp n` (input), `delay s`, `gain c s` (amplify by `c`), `s.join t` (side by side) | `RA n` |
| `val x s` | the list of channel values when every input carries `x : ℤ` | `evalBag D q`, `evalSet D q` |
| `Passive s` | `s` contains no `gain` | `Positive q` |

## Reading the goals

| You see | It means |
|---|---|
| `Tuple n` | a row: a function `Fin n → ℕ`, where `Fin n` is `{0, …, n - 1}`. `t i` is column `i` |
| `fun x => 7` | the row with 7 in every column |
| `RA.sel p q`, `q₁.union q₂`, `(RA.rel 0 1).diff q` | how the infoview prints `.sel p q`, `.union q₁ q₂`, `.diff (.rel 0 1) q` |
| `evalSet D q`, `evalBag D q` | the answer of `q` as a set, and as a bag |
| `supp D` | the set database with the same rows as the bag database `D` |
| `Multiset (Tuple n)` | a bag of rows: copies count, order does not |
| `t ∈ A` for a bag `A` | `A` has at least one copy of `t` |
| `Multiset.count t A` | how many copies of `t` the bag `A` has |
| `A + B`, `A - B` | UNION ALL and EXCEPT ALL. `-` removes one copy per copy in `B` and stops at 0 |
| `Multiset.filter p A`, `Multiset.map f A` | WHERE, and `f` applied to every copy; also written `A.filter p`, `A.map f` |
| `A.bind g` | the sum of the bags `g u` over all copies `u` in `A` |
| `f '' S`, `S ∪ T`, `S \ T` | image, union and difference of sets |
| `{t \| p t}` | the set of all `t` for which `p t` holds |
| `t ∘ f`, `Fin.append u v` | the row `fun i => t (f i)`; the row `u` followed by the row `v` |
| `∃ a ∈ S, B a` | some `a` is in `S` and satisfies `B a` |
| `q✝`, `n✝` | a variable that `induction` introduced and you did not name |

---

## Part 1 · `positive_same_rows`

Statement: if `q` contains no `diff`, a row `t` is in the bag answer of `q` exactly when it is in the set answer
of `q` on the support of the database. The proof is an induction on `q`. In every case both sides are computed
(R4–R8) and the IHs replace the bag memberships by set memberships (R9, R10).

### Induction when the statement has a shape condition

**R1 · `induction s with | inp n => … | delay s ih => … | …`** changes the **goal list and the context**: one goal
per constructor. The condition `hs : Passive s` turns into the condition on that constructor, and each IH now
starts with `Passive s →`: it holds only for passive parts. A variable whose type mentions the index `n`, here
`i : Fin n`, becomes `∀ i` in the IH by itself. Placeholders:
`(P : {n : ℕ} → Sig n → Fin n → Prop) {n : ℕ} (s : Sig n) (hs : Passive s) (i : Fin n)`.

| Before | After |
|---|---|
| `hs : Passive s, i : Fin n ⊢ P s i` | `hs : Passive (Sig.inp n) ⊢ P (Sig.inp n) i` |
| | `ih : Passive s → ∀ (i : Fin n✝), P s i, hs : Passive s.delay ⊢ P s.delay i` |
| | `ih : Passive s → ∀ (i : Fin n✝), P s i, hs : Passive (Sig.gain c s) ⊢ P (Sig.gain c s) i` |
| | `ihs : Passive s → ∀ (i : Fin n✝), P s i, iht : Passive t → ∀ (i : Fin m✝), P t i, hs : Passive (s.join t) ⊢ P (s.join t) i` |

**R2 · `hs`, `hs.1`, `hs.2`, `hs.elim`** use the shape condition. Lean computes `Passive` of a constructor when it
needs to, so no `simp` or `unfold` comes first. Use these terms as the argument of an IH: `ih hs`, `ihs hs.1`,
`iht hs.2`. Placeholders: `{n m : ℕ} (s : Sig n) (t : Sig m) (c : ℤ) (A B G : Prop)`.

| State | `hs` computes to | Closed by |
|---|---|---|
| `ih : Passive s → G, hs : Passive s.delay ⊢ G` | `Passive s` | `exact ih hs` |
| `ihs : Passive s → A, iht : Passive t → B, hs : Passive (s.join t) ⊢ A ∧ B` | `Passive s ∧ Passive t` | `exact ⟨ihs hs.1, iht hs.2⟩` |
| `hs : Passive (Sig.gain c s) ⊢ G` | `False` | `exact hs.elim` |

**R3 · `rfl`** **closes** `A ↔ B` when both sides compute to the same proposition. Placeholders:
`{α : Type} (S : Multiset α) (a : α)`.

| Closes |
|---|
| `⊢ a ∈ S ↔ a ∈ {x \| x ∈ S}` |

### Computing a membership

**R4 · `simp only [f]`** changes the **goal**: a recursive function `f` applied to a constructor becomes the right
side of that arm. Put the lemmas of R5–R8 in the same call. Placeholders:
`(x : ℤ) {n m : ℕ} (s : Sig n) (t : Sig m)`, `P : List ℤ → Prop`, `f` is `val`.

| Before | After |
|---|---|
| `⊢ P (val x (s.join t))` | `⊢ P (val x s ++ val x t)` |

**R5 · `Multiset.mem_filter`, `Set.mem_setOf_eq`** change the **goal**: a row that passes a condition. The lemmas are
`a ∈ filter p s ↔ a ∈ s ∧ p a` and `(a ∈ {x | p x}) = p a`. Placeholders:
`{α : Type} (p : α → Prop) [DecidablePred p] (S : Multiset α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (a ∈ Multiset.filter p S)` | `⊢ P (a ∈ S ∧ p a)` |
| `⊢ P (a ∈ {x \| p x})` | `⊢ P (p a)` |

**R6 · `Multiset.mem_add`, `Set.mem_union`** change the **goal**: a row of a sum or a union is in one of the two parts.
Placeholders: `{α : Type} (a : α)`, and `(S T : Multiset α)` in the first row, `(S T : Set α)` in the second.

| Before | After |
|---|---|
| `⊢ P (a ∈ S + T)` | `⊢ P (a ∈ S ∨ a ∈ T)` |
| `⊢ P (a ∈ S ∪ T)` | `⊢ P (a ∈ S ∨ a ∈ T)` |

**R7 · `Multiset.mem_map`, `Set.mem_image`** change the **goal**: `b` is in the mapped collection when some element maps
to it. In both lemmas the equation has `b` on the right. Placeholders: `{α β : Type} (f : α → β) (b : β)`, and
`(S : Multiset α)` in the first row, `(S : Set α)` in the second.

| Before | After |
|---|---|
| `⊢ P (b ∈ Multiset.map f S)` | `⊢ P (∃ a ∈ S, f a = b)` |
| `⊢ P (b ∈ f '' S)` | `⊢ P (∃ x ∈ S, f x = b)` |

**R8 · `Multiset.mem_bind`** changes the **goal**: `b` is in the sum of the bags `g a` when it is in one of them.
Placeholders: `{α β : Type} (S : Multiset α) (g : α → Multiset β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (b ∈ S.bind g)` | `⊢ P (∃ a ∈ S, b ∈ g a)` |

### Using the induction hypothesis

**R9 · `rw [ih hs]`** changes the **goal**: it replaces one side of an `↔` by the other. Give the IH its condition first;
the row is found by matching. Placeholders:
`{α : Type} (C : Prop) (A B : α → Prop) (a : α) (hs : C) (ih : C → ∀ a, (A a ↔ B a))`.

| Before | After |
|---|---|
| `⊢ P (A a)` | `⊢ P (B a)` |

**R10 · `simp only [ih hs]`** changes the **goal** in the same way, also when the row is bound by an `∃`. `rw` cannot
rewrite there. Placeholders: as in R9, and `(Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (∃ a, A a ∧ Q a)` | `⊢ P (∃ a, B a ∧ Q a)` |

**R11 · `simp only [eq_comm]`** **closes** an `↔` whose two sides differ only in the direction of an equation. The lemma is
`a = b ↔ b = a`; `simp` turns all equations the same way around. You can put it into the same call as R10.
Placeholders: `{α β : Type} (A : α → Prop) (f : α → β) (b : β)`.

| Closes |
|---|
| `⊢ (∃ a, A a ∧ f a = b) ↔ ∃ a, A a ∧ b = f a` |

---

## Part 2 · `except_all_differs`

Statement: it is not true that for every bag database, every one-column query and every row, the row is in the bag
answer exactly when it is in the set answer. One counterexample proves this.

**R12 · `intro h`** changes the **goal and the context**: `¬ A` means `A → False`, so the claim becomes a hypothesis.
Placeholders: `{α : Type} (A : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∀ (x : α), A x` | `h : ∀ (x : α), A x ⊢ False` |

**R13 · `have h1 := h a b`** changes the **context**: it adds the claim for the `a` and `b` you choose. Here you write down
your counterexample. Placeholders: `{α β : Type} (A : α → β → Prop) (G : Prop) (a : α) (b : β)`.

| Before | After |
|---|---|
| `h : ∀ (x : α) (y : β), A x y ⊢ G` | `h1 : A a b ⊢ G` |

**R14 · `simp [names] at h1`** changes the **context**: it computes in `h1`. When `h1` becomes `False`, `simp` **closes** the
goal, whatever it is. In the example the two values are `[5]` and `[10]`. Placeholders: none.

| Closes |
|---|
| `h1 : val 5 (Sig.inp 1).delay = val 5 (Sig.gain 2 (Sig.inp 1)) ⊢ False` |

---

## Part 3 · `or_split_fails`

Statement: it is not true that `WHERE p₁ OR p₂` always returns the same bag as the UNION ALL of `WHERE p₁` and
`WHERE p₂`. For sets the two are equal. Start with R12 and R13.

**R15 · `exact absurd h1 (by decide)`** **closes** any goal. `absurd : a → ¬a → b`, and `decide` proves `¬` of `h1` by
evaluating it, which works for an equation between concrete bags. Placeholders: `(G : Prop)`.

| Closes |
|---|
| `h1 : {3, 3} = {3} ⊢ G` |

---

## Part 4 · `or_split_exclusive`

Statement: if no row satisfies both `p₁` and `p₂` (`hex`), then `WHERE p₁ OR p₂` returns the same bag as the UNION ALL
of the two selections. Compare the numbers of copies of one row (R16–R18), then split into cases (R19–R21).

**R16 · `ext a`** changes the **goal and the context**. It uses `Multiset.ext`: two bags are equal when every element has
the same number of copies in both. Placeholders: `{α : Type} [DecidableEq α] (S T : Multiset α)`.

| Before | After |
|---|---|
| `⊢ S = T` | `a : α ⊢ Multiset.count a S = Multiset.count a T` |

**R17 · `Multiset.count_add`, `Multiset.count_filter`** change the **goal**: UNION ALL adds copies, and WHERE keeps all copies
of a row or none. Name both in `simp only`: `Multiset.count_filter` is not one of `simp`'s default lemmas.
Placeholders: `{α : Type} [DecidableEq α] (p : α → Prop) [DecidablePred p] (S T : Multiset α) (a : α)`, and
`P : ℕ → Prop`.

| Before | After |
|---|---|
| `⊢ P (Multiset.count a (S + T))` | `⊢ P (Multiset.count a S + Multiset.count a T)` |
| `⊢ P (Multiset.count a (Multiset.filter p S))` | `⊢ P (if p a then Multiset.count a S else 0)` |

**R18 · `Bool.or_eq_true`** changes the **goal**: the Boolean "or" `||` becomes the `∨` of two propositions. Placeholders:
`(a b : Bool)`.

| Before | After |
|---|---|
| `⊢ P ((a \|\| b) = true)` | `⊢ P (a = true ∨ b = true)` |

**R19 · `by_cases h1 : A <;> by_cases h2 : B`** changes the **goal list and the context**: four goals, one per combination of
answers. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : A, h2 : B ⊢ G`, then `h1 : A, h2 : ¬B ⊢ G`, then `h1 : ¬A, h2 : B ⊢ G`, then `h1 : ¬A, h2 : ¬B ⊢ G` |

**R20 · `exact absurd ⟨h1, h2⟩ (hno a)`** **closes** any goal: `⟨h1, h2⟩` proves `A a ∧ B a`, and `hno a` says that this is
false. Placeholders: `{α : Type} (A B : α → Prop) (a : α) (G : Prop)`.

| Closes |
|---|
| `hno : ∀ (x : α), ¬(A x ∧ B x), h1 : A a, h2 : B a ⊢ G` |

**R21 · `simp [h1, h2]`** decides every `if` whose condition follows from `h1` and `h2`, and then **closes** a sum with zeros.
Placeholders: `(A B : Prop) [Decidable A] [Decidable B] (k : ℕ)`.

| Closes |
|---|
| `h1 : A, h2 : ¬B ⊢ (if A ∨ B then k else 0) = k + if B then k else 0` |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: a passive signal only carries its input value.** `Passive s → ∀ y ∈ val x s, y = x`, by `induction s with` (R1). In the
`inp` case the list is `List.replicate n x`, that is `n` copies of `x`, and the library lemma `List.eq_of_mem_replicate`
says that each of its elements equals `x`. In the `delay` case the goal computes to the goal for `s`, so `exact ih hs` is
enough. `gain` is excluded by `hs.elim`. In the `join` case `List.mem_append` turns `hy : y ∈ val x s ++ val x t` into an
`∨`, `rcases hy with hy | hy` makes one goal for each side, and `ihs hs.1` or `iht hs.2` closes it (R2). The exercise needs
none of these three list facts.

**W2: an amplifier breaks W1.** The signal `.gain 2 (.inp 1)` carries 10 when the input is 5 (R12, R13), and `simp [val] at h1`
(R14) finds the contradiction:

```lean-goal
⊢ ¬∀ (s : Sig 1), ∀ y ∈ val 5 s, y = 5
```

After R12 and R13 the context has `h1 : 10 ∈ val 5 (Sig.gain 2 (Sig.inp 1)) → 10 = 5`.

**W3: `S - T + T = S` is false for bags.** `{1} - {1, 2}` is empty, so adding `{1, 2}` back gives one row too many (R12, R13,
R15):

```lean-goal
⊢ ¬∀ (S T : Multiset ℕ), S - T + T = S
```

**W4: a WHERE goes through EXCEPT ALL.** `ext a` (R16), then `simp only [Multiset.count_sub, Multiset.count_filter]` (R17), then
`by_cases h1 : p a`, and `simp [h1]` in both cases (R21):

```lean-goal
⊢ Multiset.filter p (S - T) = Multiset.filter p S - Multiset.filter p T
⊢ Multiset.count a (Multiset.filter p (S - T)) = Multiset.count a (Multiset.filter p S - Multiset.filter p T)
⊢ (if p a then Multiset.count a S - Multiset.count a T else 0) = (if p a then Multiset.count a S else 0) - if p a then Multiset.count a T else 0
```

---

## Traps

- **Why the bans.** `induction q <;> aesop (add norm [evalBag, evalSet, supp, Positive])` proves Part 1, and so does
  `induction q <;> simp_all [evalBag, evalSet, supp, Positive] <;> grind`.
  `simp [evalBag, Multiset.filter_add_filter, hex]` proves Part 4. All three hide the reason.
- **Feed the IH.** `rw [ih]` instead of `rw [ih hq]` rewrites, but leaves the extra goal `Positive q`.
- `rw [ih hq]` in the `proj` case reports "Did not find an occurrence of the pattern `?t ∈ evalBag D q`", although you can see
  `a ∈ evalBag D q` in the goal. The `a` is bound by `∃`; use `simp only` (R10).
- Do not write `induction q generalizing t`. The type of `t` mentions `n`, so Lean generalizes it already and reports
  "Unnecessary `generalizing` argument".
- Without `eq_comm` the `prod` case stops with `Fin.append a a_1 = t` on one side and `t = Fin.append u v` on the other.
- `simp [evalBag, evalSet]` in the `diff` case leaves a goal that cannot be proved from the IHs. It is false in general: that is
  Part 2. Use `hq` (R2).
- A database takes the number of columns as its first argument, and must return a bag for **every** `n`. So write a row as
  `fun _ => 7`, which has any number of columns. `![7]` has exactly one, and
  `fun _ _ => {![7]}` fails with "failed to synthesize instance of type class `Singleton …`".
- `decide` works in Part 3 but not in Part 2, where it reports "failed to synthesize Decidable": membership in a `Set` is a
  proposition with no built-in test. Compute with `simp` (R14).
- `decide at h1` does not refute `h1`. It fails with "proved that the proposition False is false", because it works on the goal.
- In Part 4, `all_goals simp [h1, h2]` without the case of R20 stops at `t ∉ evalBag D q`: nothing tells `simp` that `h1` and
  `h2` contradict `hex`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a query with a shape condition | `induction q with \| c a ih => …` | R1 |
| the IH of a part | `ih hq`, `ih₁ hq.1`, `ih₂ hq.2` | R2 |
| a constructor that the condition excludes | `exact hq.elim` | R2 |
| both sides compute to the same thing | `rfl` | R3 |
| membership in a selection | `simp only [names, Multiset.mem_filter, Set.mem_setOf_eq]` | R4, R5 |
| membership in a union | `simp only [names, Multiset.mem_add, Set.mem_union]` | R4, R6 |
| membership in a projection | `simp only [names, Multiset.mem_map, Set.mem_image]` | R4, R7 |
| membership in a product | `simp only [names, Multiset.mem_bind, Multiset.mem_map, Set.mem_setOf_eq]` | R4, R5, R7, R8 |
| replace by an IH / also under `∃` | `rw [ih hq]` / `simp only [ih hq]` | R9, R10 |
| turn an equation around | `simp only [eq_comm]` | R11 |
| refute a `∀` | `intro h`, then `have h1 := h a b` | R12, R13 |
| compute a false hypothesis | `simp [names] at h1` | R14 |
| a false equation between concrete bags | `exact absurd h1 (by decide)` | R15 |
| `A = B` for bags → copies of one row | `ext t` | R16 |
| copies after UNION ALL and WHERE | `simp only [names, Multiset.count_add, Multiset.count_filter, Bool.or_eq_true]` | R17, R18 |
| four cases | `by_cases h1 : A <;> by_cases h2 : B` | R19 |
| the impossible case | `exact absurd ⟨h1, h2⟩ (hno a)` | R20 |
| decide the `if`s | `simp [h1, h2]` | R21 |
| see the state | infoview | |
