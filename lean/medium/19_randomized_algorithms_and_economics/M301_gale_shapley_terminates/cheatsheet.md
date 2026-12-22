# M301 · Gale–Shapley terminates within n² proposals: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** a state machine given by an inductive relation,
runs as `Relation.ReflTransGen`, sums over `Fin n` in which one term changes, and strong induction on a number
that drops at every step (a *variant*).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `G` alone is any goal: the step changes the context only.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Fintype α]` is a
  requirement on `α` (a *type class*): `[Fintype α]` says that `α` is finite, `[DecidableEq α]` that equality on
  `α` can be computed. `Fin n` meets both.
- The examples use three water tanks (`Tanks`, with fields `level : Fin 3 → ℕ` and `tap : Bool`; a step
  `Pour t t'` adds 2 litres to one tank) and a number that is halved (`Halve a b`; `Done a` means that no step
  is possible from `a`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.next m` | how many proposals man `m` has made in state `s` |
| `s.fiance w = some m` | woman `w` is engaged to man `m`; `none` means that she is free |
| `(P.mpref m) ⟨s.next m, hk⟩` | the woman in place `s.next m` on man `m`'s list; `hk` proves that the place is `< n` |
| `Fin n ≃ Fin n` | a bijection, here a ranking: every place is taken exactly once |
| `{ next := …, fiance := … }` | a state written out field by field; `{ … }.next i` is its counter for man `i` |
| `Function.update f i b` | the function `f` with its value at `i` replaced by `b` |
| `∑ x, f x`, `Finset.univ.sum f` | the sum of `f x` over all `x`; two ways to print the same term |
| `∑ x ∈ S, f x` | the sum over the finite set `S` |
| `Finset.univ` | the finite set of all elements of a finite type; here all men |
| `Finset.univ \ {m}`, `Finset.univ.erase m` | everyone except `m` |
| `S.card • b` | `b` added to itself `S.card` times; `S.card` is the number of elements of `S` |
| `Relation.ReflTransGen (Step P) (init n) s` | what `Reachable P s` unfolds to: a run of zero or more steps from the start to `s` |
| `b✝`, `c✝` | names Lean made up; you cannot type them, but the hypotheses that mention them are usable |

---

## Part 1 · `step_progress`

Statement: if `Step P s s'`, then `progress s' = progress s + 1`. One proposal raises one man's counter by one
and leaves the others alone, so compare the two sums after taking out that man's term.

All three proofs use only the counters `next` and the guard `next m < n`. The hypothesis `hfree : Free s m` and
the function `accepts` stay unused: they matter for the stability of the final matching (H176).

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

**R1 · `cases h with | rule a h₁ h₂ => …`** changes the **context and the goal**: a step can only come from a
rule of the relation, so you get that rule's data, and the new state is replaced by the one written in the rule.
You choose the names after the rule's name. Placeholders: `(t t' : Tanks) (h : Pour t t') (Q : Tanks → Prop)`;
the one rule of `Pour` is `fill`.

| Before | After `cases h with \| fill i hopen hlow` |
|---|---|
| `h : Pour t t' ⊢ Q t'` | `i : Fin 3, hopen : t.tap = true, hlow : t.level i < 10 ⊢ Q { level := Function.update t.level i (t.level i + 2), tap := t.tap }` |

**R2 · `simp only [D]`** changes the **goal**: a defined name is replaced by its body, and a field of a
written-out state by its value. Placeholders: `total`, defined by
`def total (t : Tanks) : ℕ := ∑ i, t.level i`, and `(f : Fin 3 → ℕ)`.

| Before | After |
|---|---|
| `⊢ P (total { level := f, tap := true })` | `⊢ P (∑ x, f x)` |

**R3 · `rw [Finset.sum_update_of_mem (Finset.mem_univ i)]`** changes the **goal**: the changed term leaves the
sum. The lemma is `i ∈ S → ∑ x ∈ S, Function.update f i b x = b + ∑ x ∈ S \ {i}, f x`, and `Finset.mem_univ i`
proves `i ∈ Finset.univ`. Placeholders: `{α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ) (i : α) (b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, Function.update f i b x)` | `⊢ P (b + ∑ x ∈ Finset.univ \ {i}, f x)` |

**R4 · `rw [Finset.sdiff_singleton_eq_erase]`** changes the **goal**: it writes "without `i`" the other way,
which is the form that R5 uses. Placeholders: `{α : Type} [DecidableEq α] (S : Finset α) (i : α)`, and here
`P : Finset α → Prop`.

| Before | After |
|---|---|
| `⊢ P (S \ {i})` | `⊢ P (S.erase i)` |

**R5 · `rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]`** changes the **goal**: one chosen term
leaves the sum. The lemma is `i ∈ S → f i + ∑ x ∈ S.erase i, f x = ∑ x ∈ S, f x`, and `←` uses it right to left.
Placeholders: as in R3.

| Before | After |
|---|---|
| `⊢ P (∑ x, f x)` | `⊢ P (f i + ∑ x ∈ Finset.univ.erase i, f x)` |

**R6 · `omega`** **closes** linear equations and inequalities over `ℕ` and `ℤ`, using the hypotheses in the
context. It treats a term it cannot read (`f i`, a sum, `n * n`) as an unknown number, and it knows that
subtraction on `ℕ` stops at 0. Placeholders: `(a b c N : ℕ)`.

| Before | After |
|---|---|
| `h1 : b = a + 1, h2 : b ≤ N, h3 : N - a = c ⊢ N - b < c` | no goals |

**W1: a sum with one changed term**, with R3, R4, R5; then R6 closes it. Here `f : Fin 4 → ℕ`:

```lean-goal
⊢ ∑ x, Function.update f k (f k + 5) x = ∑ x, f x + 5
⊢ f k + 5 + ∑ x ∈ Finset.univ \ {k}, f x = ∑ x, f x + 5
⊢ f k + 5 + ∑ x ∈ Finset.univ.erase k, f x = ∑ x, f x + 5
⊢ f k + 5 + ∑ x ∈ Finset.univ.erase k, f x = f k + ∑ x ∈ Finset.univ.erase k, f x + 5
```

---

## Part 2 · `reach_bound`

Statement: in every reachable state, `progress s ≤ n * n`. No man makes more than `n` proposals, because the rule
lets him propose only while his counter is below `n`. Prove that for each man by induction on the run, then add
up.

### An invariant of a run

**R7 · `induction hr with | refl => … | tail _ hstep ih => …`** changes the **goal list**: one goal per rule of
`Relation.ReflTransGen r a b`, which says that finitely many `r`-steps lead from `a` to `b`. `refl` is the run of
zero steps. `tail` is a run to `b✝` followed by one step to `c✝`; `ih` is the claim for `b✝`, and the goal is the
claim for `c✝`. It also works on `h : Reachable P s`. Placeholders:
`{α : Type} (r : α → α → Prop) (Q : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ Q b` | `⊢ Q a`, `hstep : r b✝ c✝, ih : Q b✝ ⊢ Q c✝` |

**R8 · `intro i hi`** changes the **goal and the context**: it fixes the variable of a `∀` and names the left
side of a `→`, as many as you list. Placeholders: `{α : Type} (Q R : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (i : α), Q i → R i` | `i : α, hi : Q i ⊢ R i` |

**R9 · `exact Nat.zero_le N`** **closes** `0 ≤ N`, also when the `0` is a value that Lean can compute from a
definition. Placeholders: `(N : ℕ) (i : Fin 3)` and `dry`, defined by
`def dry : Tanks := { level := fun _ => 0, tap := true }`.

| Before | After |
|---|---|
| `⊢ dry.level i ≤ N` | no goals |

**R10 · `simp only [Function.update_apply]`** changes the **goal**: the value of an updated function becomes an
`if`. The lemma is `Function.update f i b j = if j = i then b else f j`. Like R2, it also evaluates the field of
a written-out state. Placeholders: `{α : Type} [DecidableEq α] (f : α → ℕ) (i j : α) (b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f i b j)` | `⊢ P (if j = i then b else f j)` |

**R11 · `split_ifs with hc`** changes the **goal list**: one goal per branch of the `if`, with the condition or
its negation in the context. Placeholders: `(c : Prop) [Decidable c]` (`c` can be computed), `(x y N : ℕ)`.

| Before | After |
|---|---|
| `⊢ (if c then x else y) ≤ N` | `hc : c ⊢ x ≤ N`, `hc : ¬c ⊢ y ≤ N` |

On `ℕ`, `a < b` is defined as `a + 1 ≤ b`, so a hypothesis `h : a < b` closes the goal `a + 1 ≤ b` with `exact h`.

**W2: one step keeps a bound on every tank**, with R1, R8, R10, R11. The last two goals are the tank that was
filled and any other tank:

```lean-goal
⊢ ∀ (i : Fin 3), t'.level i ≤ 11
⊢ ∀ (i : Fin 3), { level := Function.update t.level k (t.level k + 2), tap := t.tap }.level i ≤ 11
⊢ { level := Function.update t.level k (t.level k + 2), tap := t.tap }.level i ≤ 11
⊢ (if i = k then t.level k + 2 else t.level i) ≤ 11
⊢ t.level k + 2 ≤ 11
⊢ t.level i ≤ 11
```

### From one bound per man to a bound on the sum

**R12 · `have h1 := Finset.sum_le_card_nsmul Finset.univ f b (fun i _ => hb i)`** changes the **context**: if
every term is at most `b`, the sum is at most (number of terms) `•` `b`. The last argument is a function that
takes `i` and a proof of `i ∈ Finset.univ` (not needed, so `_`). Placeholders:
`{α : Type} [Fintype α] (f : α → ℕ) (b : ℕ) (hb : ∀ i, f i ≤ b)`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : Finset.univ.sum f ≤ Finset.univ.card • b ⊢ G` |

**R13 · `rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]`** changes the **goal**, or a hypothesis with
`at h1`: `Finset.univ` of `Fin k` has `k` elements, and `•` on `ℕ` is `*`. Placeholders: `(k b : ℕ)`.

| Before | After `rw [Finset.card_univ]` | After `rw [Fintype.card_fin]` | After `rw [smul_eq_mul]` |
|---|---|---|---|
| `⊢ P (Finset.univ.card • b)` | `⊢ P (Fintype.card (Fin k) • b)` | `⊢ P (k • b)` | `⊢ P (k * b)` |

---

## Part 3 · `terminates`

Statement: some reachable state is stuck. Start anywhere in a run: if the state is not stuck, take a step. The
number of proposals still possible is a natural number, and Parts 1 and 2 say that it drops, so this ends.

**R14 · `induction d using Nat.strong_induction_on with | _ d ih => …`** changes the **context**: to prove the
claim for `d`, you may use it for every smaller number `m`, not only for `d - 1`. There is no separate case for
0. Placeholders: `(Q : ℕ → Prop) (d : ℕ)`. In your proof, `Q d` is a statement that begins with `∀ s`.

| Before | After |
|---|---|
| `⊢ Q d` | `ih : ∀ m < d, Q m ⊢ Q d` |

You use it as `ih m hm`, where `hm` proves `m < d`; `hm` can be `(by omega)`.

**R15 · `by_cases hA : A`** changes the **goal list**: the same goal twice, once assuming `A` and once assuming
`¬A`. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hA : A ⊢ G`, `hA : ¬A ⊢ G` |

**R16 · `simp only [D] at h`, then `push Not at h`** changes the **context**: unfold the definition, then move
`¬` inwards. "Not for all `b`, not `Halve a b`" becomes "there is a `b` with `Halve a b`". Placeholders:
`(a : ℕ)` and `Done`, defined by `def Done (a : ℕ) : Prop := ∀ b, ¬ Halve a b`.

| Before | After `simp only [Done] at h` | After `push Not at h` |
|---|---|---|
| `h : ¬Done a ⊢ G` | `h : ¬∀ (b : ℕ), ¬Halve a b ⊢ G` | `h : ∃ b, Halve a b ⊢ G` |

**R17 · `obtain ⟨x, hx⟩ := h`** changes the **context**: it names the object that an `∃` promises.
Placeholders: `{α : Type} (Q : α → Prop)`.

| Before | After |
|---|---|
| `h : ∃ x, Q x ⊢ G` | `x : α, hx : Q x ⊢ G` |

**R18 · `have hr' : … := hr.tail hstep`** changes the **context**: a run followed by one more step is a run.
Write out the type of `hr'` to give it the name you want to see (in the exercise, `Reachable P s'`).
Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b, hstep : r b c ⊢ G` | `hr' : Relation.ReflTransGen r a c ⊢ G` |

The run of zero steps is `Relation.ReflTransGen.refl`, or `.refl` where Lean knows the type. It **closes**:

| Before | After `exact .refl` |
|---|---|
| `⊢ Relation.ReflTransGen r a a` | no goals |

**W3: halve until nothing is left**, with R14, R8, R15, R16, R17, R18. From 100, some run of `Halve` ends in a
state with no further step. The number that drops is the state itself.

| After | State |
|---|---|
| R14 | `ih : ∀ m < a, Relation.ReflTransGen Halve 100 m → ∃ z, Relation.ReflTransGen Halve 100 z ∧ Done z ⊢ Relation.ReflTransGen Halve 100 a → ∃ z, Relation.ReflTransGen Halve 100 z ∧ Done z` |
| R8, R15 (second goal) | `ha : Relation.ReflTransGen Halve 100 a, hd : ¬Done a ⊢ ∃ z, Relation.ReflTransGen Halve 100 z ∧ Done z` |
| R16, R17 | `b : ℕ, hb : Halve a b ⊢ ∃ z, Relation.ReflTransGen Halve 100 z ∧ Done z` |
| R18, and `b < a` | `hb' : Relation.ReflTransGen Halve 100 b, hlt : b < a ⊢ ∃ z, Relation.ReflTransGen Halve 100 z ∧ Done z` |

Then `exact ih b hlt hb'` closes it.

**R19 · `exact rfl`** **closes** an equation whose two sides are the same. If a fact `k : ∀ d, f x = d → G` asks
for a number `d` and an equation, choose `d` to be `f x`; the equation is then `f x = f x`, so `k (f x) rfl`
proves `G`. Placeholders: `{α : Type} (f : α → ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ f x = f x` | no goals |
| `k : ∀ (d : ℕ), f x = d → G ⊢ G` | no goals, after `exact k (f x) rfl` |

**W4: strong induction on a number computed from the state**, with R8, R14, R6, R19. In the exercise the number
that drops is not the state but is computed from it. Here it is `f x`, for a state `x : α`, and the claim is
`Q x`. The assumption `g` says that `Q x` holds if `Q y` holds for every `y` with a smaller number:

| After | State |
|---|---|
| start | `⊢ ∀ (d : ℕ) (x : α), f x = d → Q x` |
| R8 for `d` only, R14 | `ih : ∀ m < d, ∀ (x : α), f x = m → Q x ⊢ ∀ (x : α), f x = d → Q x` |
| `intro x hx`, `apply g x`, `intro y hy` | `hx : f x = d, hy : f y < f x ⊢ Q y` |

Then `exact ih (f y) (by omega) y rfl` closes it: the smaller number, the proof that it is smaller, the state,
and `rfl` for `f y = f y`. If `key` is the statement just proved, `exact key (f a) a rfl` closes `Q a`:

| Before | After |
|---|---|
| `key : ∀ (d : ℕ) (x : α), f x = d → Q x, a : α ⊢ Q a` | no goals |

---

## Traps

- `rw` does not look inside a written-out state. `rw [Function.update_apply]` on
  `{ next := Function.update …, … }.next i ≤ n` fails with "Did not find an occurrence of the pattern";
  `simp only [Function.update_apply]` evaluates `.next` first (R10). R3 fails in the same way if `progress` is
  still folded, so do R2 before it.
- `omega` treats `∑ x ∈ Finset.univ \ {m}, …` and `∑ x ∈ Finset.univ.erase m, …` as two different unknowns.
  Without R4 it reports "omega could not prove the goal".
- `progress s ≤ n * n` cannot be proved directly by induction on the run: the total may go up by 1, and nothing
  says that it was below `n * n`. The guard `hk` is about one man, so the invariant has to be too.
- Subtraction on `ℕ` stops at 0, so `progress s' = progress s + 1` alone does not make `n * n - progress s'`
  smaller. `omega` also needs the bound for the **new** state `s'`.
- If you `intro s` before the induction on `d`, `ih` speaks only about that one `s`
  (`ih : ∀ m < d, Reachable P s → …`), and you cannot use it for `s'`. Introduce `d` only.
- `push Not at hst` before unfolding `Stuck` fails with "`push Not` made no progress at `hst`". Older texts write
  `push_neg`, which is deprecated.
- `grind` and `try?` are banned because `induction h <;> grind` with the right lemmas proves `step_progress` in
  one line. Taking one term out of a sum is the technique to learn here.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take a step apart | `cases h with \| propose m hfree hk => …` | R1 |
| unfold a definition | `simp only [progress]` | R2 |
| sum of an updated function → new term + rest | `rw [Finset.sum_update_of_mem (Finset.mem_univ i)]` | R3 |
| `S \ {i}` → `S.erase i` | `rw [Finset.sdiff_singleton_eq_erase]` | R4 |
| sum → one term + rest | `rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]` | R5 |
| linear arithmetic on `ℕ` | `omega` | R6 |
| a fact about every reachable state | `induction h with \| refl => … \| tail _ hstep ih => …` | R7 |
| fix a variable, name an assumption | `intro i hi` | R8 |
| `0 ≤ N` | `exact Nat.zero_le N` | R9 |
| value of an updated function | `simp only [Function.update_apply]` | R10 |
| cases of an `if` | `split_ifs with hi` | R11 |
| bound every term → bound the sum | `have h1 := Finset.sum_le_card_nsmul Finset.univ f b (fun i _ => hb i)` | R12 |
| `Finset.univ.card • b` → `k * b` | `rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1` | R13 |
| use the claim for all smaller numbers | `induction d using Nat.strong_induction_on with \| _ d ih => …` | R14 |
| `A` or not `A` | `by_cases hA : A` | R15 |
| "not stuck" → a step exists | `simp only [D] at h`, `push Not at h` | R16 |
| name the object of an `∃` | `obtain ⟨x, hx⟩ := h` | R17 |
| one more step / zero steps | `hr.tail hstep` / `.refl` | R18 |
| an equation `f x = d` when you choose `d` | `rfl` | R19 |
| see the state | infoview | |
