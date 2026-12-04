# H157 · Interval bounds for a deep ReLU network: sound, monotone, tight per layer: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `have`, `intro`, `constructor`, `<;>` and
the anonymous constructor `⟨h1, h2⟩`; list induction (E015); `induction … generalizing` (E085);
`obtain` (E005); `linarith` (E035); `dsimp only` (E052); `relu`, vectors and `*ᵥ` (E152); and
M269 (Interval bound propagation through one ReLU layer), whose definitions `mid`, `rad`, `outMid`,
`outRad`, `ibpLayer` this problem reuses word for word. Milestones 1–3 replay M269's argument; if you
solved it, adapt your proofs. **New here:** a network as a `List` of layers run with `List.foldl`;
induction over that list that generalizes the box and the input; the sub-box fact
`|mid' - mid| ≤ rad - rad'`; `Matrix.mulVec_sub`; definitions that `intro`, `exact` and `have … : T :=`
see through; and an existence proof with a function witness (`split_ifs`, `abs_of_nonneg`,
`abs_of_neg`, `Finset.sum_congr`, `Finset.sum_neg_distrib`).

Why it matters: certified-robustness tools (IBP in "certified training") bound every neuron of a deep
network over a whole input box by running the one-layer box map layer after layer. Part 4 (`ibp_sound`)
proves that the final box really contains the network's output for every input in the start box. Part 6
(`ibp_monotone`) proves that a smaller start box never gives a larger final box, so refining the input
region can only help. Part 8 (`affine_bounds_attained`) proves that inside one affine layer the bounds
are exact: some corner of the box reaches each one. Whatever looseness IBP has comes from composing
layers, not from the single-layer step.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only`, `have` or `exact`. It says what
changes (**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows
the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a hypothesis shows
  the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{p q : ℕ}` are sizes, `{ι : Type}` is any index type.
  Every entry works over `ℝ`.
- Guide objects and the roles they play: `M v d` stand for `W x b`; `k t` for the row and column
  indices `i j`; `lo hi` and `a b` for the box ends `l u`. `shiftBy M v d = M *ᵥ v + d` has the shape of
  `outMid` (R1). `AllPos v` is a predicate defined as a `∀`, like `InBox` (R12). `twice a = a + a` is a
  name that `have … : T :=` sees through, like `outRad` (R15). `capPair p q = (max p 1, max q 1)` is a pair
under a name that `exact` sees through, like `ibpLayer` with `relu` (R16). `drive cs y` runs `y ↦ max (y + c) 0` over a
  list with `List.foldl`, like `net` (R17, R18, W2). `widen cs (a, b)` carries a pair through a list,
  like `ibp` carries a box (W3). `img M v = M *ᵥ v` stands in for `outRad` in W4. The sign vector
  `if 0 ≤ a k then 1 else -1` stands in for the corner `if 0 ≤ W i j then u j else l j` (W5–W7).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n → ℝ` | a real vector with coordinates `x 0, …, x (n - 1)` |
| `Matrix (Fin n) (Fin n) ℝ` | an `n × n` real matrix; `W i j` is row `i`, column `j` |
| `W *ᵥ x` | the matrix-vector product, `(W *ᵥ x) i = ∑ j, W i j * x j` (needs `open Matrix`) |
| `W.map abs` | the matrix with entries `\|W i j\|` |
| `\|a\|` | the absolute value of the real `a` |
| `mid l u`, `rad l u` | the centre `(l j + u j) / 2` and the radius `(u j - l j) / 2` of the box |
| `outMid W b l u`, `outRad W l u` | `W *ᵥ mid l u + b` and `W.map abs *ᵥ rad l u`: centre and radius after the affine map |
| `(ibpLayer W b l u).1 i`, `.2 i` | the lower and upper bound of neuron `i` after the layer (relu applied) |
| `InBox l u x` | `∀ j, l j ≤ x j ∧ x j ≤ u j`: `x` lies in the box |
| `Layer n` | a pair `(W, b)`; for `Wb : Layer n`, `Wb.1` is the matrix and `Wb.2` the bias |
| `L.foldl f x` | `f (… (f (f x L₀) L₁) …) Lₖ`: run `f` over the list, first element first |
| `net L x`, `ibp L (l, u)` | the network's output, and the box IBP gives for it |
| `Wb :: L` | the list with first layer `Wb` and the rest `L` |
| `(l, u)`, `(ibp L (l, u)).1` | a pair of vectors (a box), and its first component |
| `(fun j => e j) t` | a function applied to `t`, not yet simplified to `e t` (R25) |
| `if 0 ≤ W i j then u j else l j` | `u j` when the weight is nonnegative, `l j` otherwise |
| `∑ j, f j` | the sum over all indices `j`; after a rewrite Lean may rename `j` to `x` |
| `case nil`, `case cons` | the two goals of an induction on a list |

---

## Part 1 · `affine_sub_outMid` (milestone 1)

Statement: `(W *ᵥ x + b) i - outMid W b l u i = ∑ j, W i j * (x j - mid l u j)`. Output `i` minus its
centre is a weighted sum of how far each input coordinate is from the box centre. This is M269's error
identity.

**R1 · `unfold D`** changes the **goal**: the defined name is replaced by its body. A body that is a
vector expression (no `fun`) stays applied to the coordinate: `(M *ᵥ v + d) k`. The same tactic opens
`outMid`, `outRad`, `mid` and `rad`. Placeholders: `{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
(v : Fin q → ℝ) (d : Fin p → ℝ) (k : Fin p)`, with the guide's `shiftBy M v d = M *ᵥ v + d`.

| Before | After |
|---|---|
| `⊢ P (shiftBy M v d k)` | `⊢ P ((M *ᵥ v + d) k)` |

**R2 · `rw [Pi.add_apply]`** changes the **goal**. The lemma is `(f + g) i = f i + g i`. One `rw` fixes
`f` and `g` at the first match, so `(W *ᵥ x + b) i` and `(W *ᵥ mid l u + b) i` need it twice.
Placeholders: `{ι : Type} (f g : ι → ℝ) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f + g) k)` | `⊢ P (f k + g k)` |

**R3 · `simp only [Matrix.mulVec, dotProduct]`** changes the **goal**: a coordinate of `M *ᵥ v` becomes
the sum it stands for. Placeholders: `{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ)
(k : Fin p)`.

| Before | After |
|---|---|
| `⊢ P ((M *ᵥ v) k)` | `⊢ P (∑ x, M k x * v x)` |

**R4 · `simp only [mul_sub]`** changes the **goal**. The lemma is `a * (b - c) = a * b - a * c`;
`simp only` applies it under `∑`, where `rw` cannot reach. Placeholders: `{q : ℕ} (a v w : Fin q → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ t, a t * (v t - w t))` | `⊢ P (∑ x, (a x * v x - a x * w x))` |

**R5 · `simp only [Finset.sum_sub_distrib]`** changes the **goal**. The lemma is
`∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x`. Placeholders: `{q : ℕ} (f g : Fin q → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ t, (f t - g t))` | `⊢ P (∑ x, f x - ∑ x, g x)` |

After R1–R5 the goal is an identity in the unknowns `∑ …` and `b i`, which `ring` closes
(TACTIC_STATES).

**W1: without an offset, the difference of two products is one sum** (R3, R4, then R5 makes both sides
identical and closes the goal). With the offset `b`, R2 comes first and `ring` cancels the `b i`.

```lean-goal
⊢ (M *ᵥ v) k - (M *ᵥ w) k = ∑ t, M k t * (v t - w t)
⊢ ∑ x, M k x * v x - ∑ x, M k x * w x = ∑ t, M k t * (v t - w t)
⊢ ∑ x, M k x * v x - ∑ x, M k x * w x = ∑ x, (M k x * v x - M k x * w x)
```

---

## Part 2 · `abs_weighted_sum_le` (milestone 2)

Statement: if `|d j| ≤ e j` for every `j`, then `|∑ j, W i j * d j| ≤ (W.map abs *ᵥ e) i`. One row of
`W` moves the output by at most `∑ j, |W i j| * e j` when each input moves by at most `e j`. Parts 3 and
5 both use it, with different `d` and `e`.

**R6 · `have h : |∑ t, f t| ≤ ∑ t, |f t| := Finset.abs_sum_le_sum_abs _ _`** changes the **context**.
The lemma is `Finset.abs_sum_le_sum_abs f s : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i|`, the triangle inequality
for a finite sum. With the type written out, `_ _` is found by itself. Placeholders:
`{q : ℕ} (f : Fin q → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : \|∑ t, f t\| ≤ ∑ t, \|f t\| ⊢ G` |

**R7 · `rw [abs_mul]`** changes the **goal**: `|a * b| = |a| * |b|`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P \|a * b\|` | `⊢ P (\|a\| * \|b\|)` |

**R8 · `exact mul_le_mul_of_nonneg_left h (abs_nonneg a)`** **closes** `|a| * b ≤ |a| * c`. The lemma is
`mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c`, and `abs_nonneg a : 0 ≤ |a|`.
Placeholders: `(a b c : ℝ) (h : b ≤ c)`.

| Before | After |
|---|---|
| `h : b ≤ c ⊢ \|a\| * b ≤ \|a\| * c` | no goals |

**R9 · `have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)`** changes the **context**: the
termwise bounds `hle t : f t ≤ g t` added up. The lemma is
`Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → s.sum f ≤ s.sum g`; the binder `(_ : t ∈ univ)` says which
finset. Placeholders: `{q : ℕ} (f g : Fin q → ℝ) (hle : ∀ t, f t ≤ g t)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ∑ i, f i ≤ ∑ i, g i ⊢ G` |

**R10 · `simp only [Matrix.map_apply]`** changes the **goal**: `M.map f i j = f (M i j)`, so an entry
of `M.map abs` becomes an absolute value. Use it right after R3 to turn `(W.map abs *ᵥ e) i` into
`∑ j, |W i j| * e j`. Placeholders: `{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (k : Fin p) (t : Fin q)`.

| Before | After |
|---|---|
| `⊢ P (M.map abs k t)` | `⊢ P \|M k t\|` |

**R11 · `linarith`** **closes** a linear (in)equality that follows from the hypotheses. Anything that is
not `+`, `-` or a number times a term (`|…|`, `∑ …`, `outRad W l u i`) is one unknown, and two unknowns
count as equal only when they are written the same way. It uses both halves of an `∧` hypothesis.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : a ≤ b ∧ b ≤ c / 2 ⊢ 2 * a ≤ c` | no goals |

---

## Part 3 · `layer_sound` (milestone 3)

Statement: if `InBox l u x`, then `InBox (ibpLayer W b l u).1 (ibpLayer W b l u).2
(fun i => relu ((W *ᵥ x + b) i))`. This is M269's soundness, stated with `InBox` so that it plugs into
the induction of Part 4.

**R12 · `intro k`** changes the **goal and the context** when the goal is a predicate defined as
`∀ k, …`. `intro` looks through the definition by itself, with no `unfold` first. The same goes for
using a hypothesis: `hx j` works for `hx : InBox l u x` (second row: `exact h k`). Placeholders: `{q : ℕ} (v : Fin q → ℝ)`, with
the guide's `AllPos v = ∀ k, 0 < v k`.

| Before | After |
|---|---|
| `⊢ AllPos v` | `k : Fin q ⊢ 0 < v k` |
| `h : AllPos v ⊢ 0 < v k` | no goals |

**R13 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction becomes its two halves. `h`
may be `hx j`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R14 · `rw [abs_le]`** changes the **goal**, or with `at h` the hypothesis `h`. The lemma is
`abs_le : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|a\| ≤ b` | `⊢ -b ≤ a ∧ a ≤ b` |
| `h : \|a\| ≤ b ⊢ False` | `h : -b ≤ a ∧ a ≤ b ⊢ False` |

**R15 · `have h : T := e`, where `e`'s type is `T` with definitions unfolded** changes the
**context**. Lean accepts `e` as soon as its type and `T` agree after unfolding definitions. Use it to
write a milestone's result with the names your goal uses: milestone 2 says `(W.map abs *ᵥ rad l u) i`,
the goal says `outRad W l u i`, and `linarith` (R11) only matches them once they are written the same
way. Placeholders: `(a : ℝ) (p : 0 ≤ a + a)`, with the guide's `twice a = a + a`.

| Before | After |
|---|---|
| `p : 0 ≤ a + a ⊢ G` | `h : 0 ≤ twice a ⊢ G` |

**R16 · `exact max_le_max h le_rfl`** **closes** `max a e ≤ max c e` from `h : a ≤ c`. The lemma is
`max_le_max : a ≤ c → b ≤ d → max a b ≤ max c d`, and `le_rfl : e ≤ e`. `exact` reads
`(ibpLayer W b l u).1 i`, `relu` and `(fun i => relu …) i` as their bodies, so the goal needs no
`unfold` first. The second row shows this with the guide's `capPair p q = (max p 1, max q 1)`, a pair
under a name like `ibpLayer`, and a `fun` applied to `s`. Placeholders: `(a c e : ℝ) (h : a ≤ c)`, and
`(p q s : ℝ) (h : p ≤ s)` for the second row.

| Before | After |
|---|---|
| `h : a ≤ c ⊢ max a e ≤ max c e` | no goals |
| `h : p ≤ s ⊢ (capPair p q).1 ≤ (fun t => max t 1) s` | no goals |

---

## Part 4 · `ibp_sound`

Statement: for every list of layers `L`, if `InBox l u x` then `InBox (ibp L (l, u)).1 (ibp L (l, u)).2
(net L x)`. Both `net` and `ibp` are `List.foldl` over the same list, so one induction on `L` follows
them layer by layer. After the first layer the box and the input are different, so the induction
hypothesis must hold for every box and every input: generalize `l u x`.

**R17 · `induction cs generalizing y with | nil => ?_ | cons c cs ih => ?_`** changes the **goal list
and the context**: two goals, the empty list and `c :: cs`. In `cons`, `ih` is about the tail `cs`, for
every start value `y`, because `generalizing y` took `y` out of the context before the induction.
Placeholders: `(cs : List ℝ) (y : ℝ)`, with the guide's `drive cs y`.

| Before | After |
|---|---|
| `hy : 0 ≤ y ⊢ 0 ≤ drive cs y` | `y : ℝ, hy : 0 ≤ y ⊢ 0 ≤ drive [] y` and `ih : ∀ (y : ℝ), 0 ≤ y → 0 ≤ drive cs y, hy : 0 ≤ y ⊢ 0 ≤ drive (c :: cs) y` |

**R18 · `exact` computes `List.foldl`** and **closes** the goal. By definition
`List.foldl f y [] = y` and `List.foldl f y (c :: cs) = List.foldl f (f y c) cs`, so `exact` accepts a
proof about the computed form with no `unfold` or `rw`. In the exercise: `ibp [] (l, u)` is `(l, u)` and
`net [] x` is `x`, so the `nil` goal is `hx`. `ibp (Wb :: L) (l, u)` is `ibp L` of the box after layer
`Wb`, and `net (Wb :: L) x` is `net L` of the layer's output. So in `cons`, `exact ih _ _ _ (…)` works
with underscores: Lean finds the new box and input by computing the step. Placeholders:
`(c y : ℝ) (cs : List ℝ)`.

| Before | After |
|---|---|
| `h : P y ⊢ P (drive [] y)` | no goals |
| `h : P (drive cs (max (y + c) 0)) ⊢ P (drive (c :: cs) y)` | no goals |

**W2: a fact that every step keeps survives the whole list** (R17, then R18 in both cases: `exact hy`,
then `ih` at the value after one step, with `le_max_right` for the step).

```lean-goal
⊢ 0 ≤ drive cs y
⊢ 0 ≤ drive [] y
⊢ 0 ≤ drive (c :: cs) y
```

**W3: a pair carried through the list.** `widen` moves both ends of an interval at each step, as `ibp`
moves both ends of a box. Generalize both ends, prove the one-step fact `hc`, and give `ih` the new pair.

```lean-goal
⊢ (widen cs (a, b)).1 ≤ (widen cs (a, b)).2
⊢ (widen [] (a, b)).1 ≤ (widen [] (a, b)).2
⊢ (widen (c :: cs) (a, b)).1 ≤ (widen (c :: cs) (a, b)).2
```

---

## Part 5 · `layer_monotone` (milestone 4)

Statement: if `l j ≤ l' j` and `u' j ≤ u j` for every `j` (the box `l' u'` sits inside `l u`), then
after one layer the IBP box of `l' u'` sits inside the IBP box of `l u`. The trap: comparing radii alone
is not enough, because the centre moves too. The right fact is
`|mid l' u' j - mid l u j| ≤ rad l u j - rad l' u' j`. With `p = l' j - l j ≥ 0` and `q = u j - u' j ≥ 0`
the left side is `|p - q| / 2` and the right side `(p + q) / 2`. Milestone 2 with `d = mid' - mid` and
`e = rad - rad'` then gives `|outMid' - outMid| ≤ outRad - outRad'`, which orders both ends.

**R19 · `rw [Pi.sub_apply]`** changes the **goal**. The lemma is `(f - g) i = f i - g i`. Use it on
`(rad l u - rad l' u') j` before `unfold mid rad`, so `linarith` sees two numbers instead of a vector
difference. Placeholders: `{ι : Type} (f g : ι → ℝ) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f - g) k)` | `⊢ P (f k - g k)` |

**R20 · `rw [Matrix.mulVec_sub] at h`** changes **`h`**. The lemma is
`Matrix.mulVec_sub : A *ᵥ (x - y) = A *ᵥ x - A *ᵥ y`. After it, R19 (`at h`) splits the coordinate.
Placeholders: `{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v w : Fin q → ℝ) (k : Fin p) (s : ℝ)`.

| Before | After |
|---|---|
| `h : s ≤ (M *ᵥ (v - w)) k ⊢ False` | `h : s ≤ (M *ᵥ v - M *ᵥ w) k ⊢ False` |

**W4: a bound on `M *ᵥ (v - w)`, restated with names** (R20, R19 `at h`, then R15). `img M v` is
`M *ᵥ v` under a name, as `outRad W l u` is `W.map abs *ᵥ rad l u`:

| After R20 | After R19 | After R15 |
|---|---|---|
| `h : s ≤ (M *ᵥ v - M *ᵥ w) k ⊢ s ≤ img M v k - img M w k` | `h : s ≤ (M *ᵥ v) k - (M *ᵥ w) k ⊢ s ≤ img M v k - img M w k` | `h' : s ≤ img M v k - img M w k ⊢ s ≤ img M v k - img M w k` |

The same R15 move states `key` in Part 5: milestone 1 at `x := mid l' u'` talks about
`(W *ᵥ mid l' u' + b) i`, which is `outMid W b l' u' i` by definition.

---

## Part 6 · `ibp_monotone`

Statement: for every `L`, a sub-box `l' u'` of `l u` gives `(ibp L (l, u)).1 j ≤ (ibp L (l', u')).1 j`
and `(ibp L (l', u')).2 j ≤ (ibp L (l, u)).2 j`. The same induction as Part 4, now carrying two boxes:
generalize `l u l' u'` (R17), close `nil` with `h` (R18), and feed `ih` with milestone 4 in `cons`
(R18). W3 is the one-pair version.

---

## Part 7 · `witness_terms` (milestone 5)

Statement: for a weight `w`, choosing `u j` when `0 ≤ w` and `l j` otherwise makes
`w * (choice - mid l u j) = |w| * rad l u j`, and the opposite choice gives `-(|w| * rad l u j)`.
Open `mid` and `rad` (R1); then the two cases on the sign of `w` are pure algebra.

**R21 · `split_ifs with hc`** changes the **goal list and the context**: every `if c then … else …` in
the goal is decided, giving one goal with `hc : c` and one with `hc : ¬c`. Both `if`s of milestone 5
test the same `0 ≤ w`, so one `split_ifs` gives two goals, not four. Placeholders:
`(c : Prop) [Decidable c] (a b : ℝ)`. `[Decidable c]` holds for `0 ≤ w` on `ℝ`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `hc : c ⊢ P a` and `hc : ¬c ⊢ P b` |

**R22 · `rw [abs_of_nonneg h]`** changes the **goal**. The lemma is `abs_of_nonneg : 0 ≤ a → |a| = a`.
Placeholders: `(a : ℝ) (h : 0 ≤ a)`.

| Before | After |
|---|---|
| `h : 0 ≤ a ⊢ P \|a\|` | `⊢ P a` |

**R23 · `rw [abs_of_neg (not_le.mp h)]`** changes the **goal**. The lemma is
`abs_of_neg : a < 0 → |a| = -a`. `split_ifs` gives `h : ¬0 ≤ a`, not `a < 0`; `not_le.mp : ¬a ≤ b → b < a`
converts it. Placeholders: `(a : ℝ) (h : ¬0 ≤ a)`.

| Before | After |
|---|---|
| `h : ¬0 ≤ a ⊢ P \|a\|` | `⊢ P (-a)` |

After R22 or R23 both conjuncts are ring identities: `constructor <;> ring` (TACTIC_STATES).

**W5: a sign attains `|a|`** (R21, then R22 / R23, then `ring`). The goals after `split_ifs`:

```lean-goal
⊢ (a * if 0 ≤ a then 1 else -1) = |a|
⊢ a * 1 = |a|
⊢ a * -1 = |a|
```

---

## Part 8 · `affine_bounds_attained`

Statement: if `l j ≤ u j` for every `j`, then for each neuron `i` there are inputs `x` and `x'` in the
box with `(W *ᵥ x + b) i = outMid W b l u i + outRad W l u i` and
`(W *ᵥ x' + b) i = outMid W b l u i - outRad W l u i`. The witnesses are corners of the box chosen by the
sign of each weight. By milestone 1, output `i` minus the centre is `∑ j, W i j * (x j - mid l u j)`, and
by milestone 5 every term of that sum is `|W i j| * rad l u j` (or its negative), which adds up to
`outRad W l u i`.

**R24 · `refine ⟨fun k => e k, ?_⟩`** changes the **goal**: the witness is filled in and the property
is left to prove. With a function as witness, each `v k` in the property shows up as
`(fun k => e k) k`. For two witnesses and four conjuncts write `⟨xU, xL, ?_, ?_, ?_, ?_⟩`.
Placeholders: `{q : ℕ} (e : Fin q → ℝ) (Q : (Fin q → ℝ) → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ v, Q v` | `⊢ Q fun k => e k` |

**R25 · `dsimp only`** changes the **goal**: it β-reduces, `(fun k => e k) t` becomes `e t`.
`split_ifs` (R21) does not see an `if` hidden under an unapplied `fun`, so run this first.
Placeholders: `{q : ℕ} (e : Fin q → ℝ) (t : Fin q)`.

| Before | After |
|---|---|
| `⊢ P ((fun k => e k) t)` | `⊢ P (e t)` |

**R26 · `exact Finset.sum_congr rfl (fun t _ => h t)`** **closes** `∑ t, f t = ∑ t, g t` from termwise
equalities. The lemma is `Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; the
`_` is the unused membership proof. Placeholders: `{q : ℕ} (f g : Fin q → ℝ)`, and for the second row
`{p : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) (k : Fin p)`.

| Before | After |
|---|---|
| `h : ∀ (t : Fin q), f t = g t ⊢ ∑ t, f t = ∑ t, g t` | no goals |
| `h : ∀ (t : Fin q), f t = M k t * v t ⊢ ∑ t, f t = img M v k` | no goals |

The second row: the right side is a name (`img M v = M *ᵥ v`) whose coordinate is the sum
`∑ t, M k t * v t`, and `exact` unfolds it by itself. That is how `exact` closes the upper `hs`, whose
right side `outRad W l u i` is `∑ j, |W i j| * rad l u j` by definition. The lower `hs` needs R27, a
`rw`, and `rw` sees only what is written, so there open `outRad` first (R1, R3; R10 is not needed:
`exact` still reads `W.map abs i j` as `|W i j|`).

**R27 · `rw [← Finset.sum_neg_distrib]`** changes the **goal**. The lemma is
`Finset.sum_neg_distrib : ∑ i ∈ s, -f i = -∑ i ∈ s, f i`; right to left it moves a minus sign inside the
sum, so the sums can be compared term by term (R26). Placeholders: `{q : ℕ} (f : Fin q → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (-∑ t, f t)` | `⊢ P (∑ x, -f x)` |

**W6: termwise into the sum** (R27, then R26 with the termwise fact `h`):

```lean-goal
⊢ (∑ t, a t * if 0 ≤ a t then -1 else 1) = -∑ t, |a t|
⊢ (∑ t, a t * if 0 ≤ a t then -1 else 1) = ∑ x, -|a x|
```

**W7: a function witness, coordinate by coordinate** (R24, `intro k`, R25, R21, then `norm_num` in
each case). This is the shape of the two `InBox` goals:

```lean-goal
⊢ ∃ v, ∀ (k : Fin q), -1 ≤ v k ∧ v k ≤ 1
⊢ ∀ (k : Fin q), -1 ≤ (fun k => if 0 ≤ a k then 1 else -1) k ∧ (fun k => if 0 ≤ a k then 1 else -1) k ≤ 1
⊢ -1 ≤ (fun k => if 0 ≤ a k then 1 else -1) k ∧ (fun k => if 0 ≤ a k then 1 else -1) k ≤ 1
⊢ (-1 ≤ if 0 ≤ a k then 1 else -1) ∧ (if 0 ≤ a k then 1 else -1) ≤ 1
⊢ -1 ≤ 1 ∧ 1 ≤ 1
⊢ -1 ≤ -1 ∧ -1 ≤ 1
```

---

## Traps

- Without `generalizing`, `ih` is about the original box and input only, and the `cons` case needs it
  at the box after the first layer. Generalize `l u x` (Part 4) and `l u l' u'` (Part 6), and do not
  `intro` anything before `induction`.
- `linarith` does not unfold definitions: `(W.map abs *ᵥ rad l u) i` and `outRad W l u i` are two
  unrelated unknowns to it. Restate the milestone with the goal's names (R15) or unfold the goal's side.
- `linarith` treats `|e|` as an unknown: turn `hle : |e| ≤ r` into two bounds with `rw [abs_le] at hle`
  first (R14).
- In Part 5 the radius alone is the wrong invariant: the sub-box's centre moves. Bound the centre's move
  by the radius lost, `|mid' - mid| ≤ rad - rad'`.
- `(rad l u - rad l' u') j` is a vector difference applied to `j`: `rw [Pi.sub_apply]` (R19) before
  `unfold mid rad`, or `linarith` sees one unknown.
- After `refine` with function witnesses, `split_ifs` fails with "no if-then-else conditions to split"
  until `dsimp only` (R25) reduces `(fun j => …) j`.
- `split_ifs` gives `¬0 ≤ w`, while `abs_of_neg` wants `w < 0`: convert with `not_le.mp` (R23).
- A milestone's statement is optional. If you change one, the SKELETON steps that use it change too.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold outMid` / `unfold mid rad` / `unfold outRad` | R1 |
| `(f + g) k` → `f k + g k` | `rw [Pi.add_apply]` | R2 |
| `(M *ᵥ v) k` → `∑ t, M k t * v t` | `simp only [Matrix.mulVec, dotProduct]` | R3 |
| `a * (b - c)` under `∑` | `simp only [mul_sub]` | R4 |
| `∑ (f - g)` → `∑ f - ∑ g` | `simp only [Finset.sum_sub_distrib]` | R5 |
| `\|∑ f\| ≤ ∑ \|f\|` | `have h : \|∑ t, f t\| ≤ ∑ t, \|f t\| := Finset.abs_sum_le_sum_abs _ _` | R6 |
| `\|a * b\|` → `\|a\| * \|b\|` | `rw [abs_mul]` | R7 |
| multiply a bound by `\|a\|` | `exact mul_le_mul_of_nonneg_left h (abs_nonneg a)` | R8 |
| termwise bound → sum bound | `have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)` | R9 |
| `M.map abs k t` → `\|M k t\|` | `simp only [Matrix.map_apply]` | R10 |
| finish a linear goal | `linarith` | R11 |
| goal `InBox l u x` | `intro j` | R12 |
| halves of `A ∧ B` | `obtain ⟨h1, h2⟩ := hx j` | R13 |
| `\|a\| ≤ b` ↔ two bounds | `rw [abs_le]`, `rw [abs_le] at h` | R14 |
| restate a result with your names | `have h : T := e` | R15 |
| `max a 0 ≤ max c 0` from `a ≤ c` | `exact max_le_max h le_rfl` | R16 |
| induction over the layers | `induction L generalizing l u x with \| nil => ?_ \| cons Wb L ih => ?_` | R17 |
| a step of `foldl` | `exact hx`, `exact ih _ _ _ (…)` | R18 |
| `(f - g) k` → `f k - g k` | `rw [Pi.sub_apply]` | R19 |
| `M *ᵥ (v - w)` | `rw [Matrix.mulVec_sub] at h` | R20 |
| case on an `if` | `split_ifs with hw` | R21 |
| `\|a\|` → `a` / `-a` | `rw [abs_of_nonneg h]` / `rw [abs_of_neg (not_le.mp h)]` | R22, R23 |
| give function witnesses | `refine ⟨fun j => …, fun j => …, ?_, ?_, ?_, ?_⟩` | R24 |
| `(fun j => e j) t` → `e t` | `dsimp only` | R25 |
| equal sums, termwise | `exact Finset.sum_congr rfl (fun t _ => h t)` | R26 |
| `-∑ f` → `∑ -f` | `rw [← Finset.sum_neg_distrib]` | R27 |
| identity in the unknowns | `ring`, `constructor <;> ring` | TACTIC_STATES |
