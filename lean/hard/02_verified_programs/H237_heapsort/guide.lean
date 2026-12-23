/- Guide for H237 (Heapsort on an array).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: `carry`, which moves one value
to the right along a line of cells, and `carryAll`, which calls it for several positions.
Assumed: Lean basics (E001–E033).
-/

namespace H237Guide

/-- Move the value in cell `i` to the right, below position `n`, while the next cell is smaller.
A recursion with a guard, a `let`, a test on two cells, one swap, and `a` returned otherwise. -/
def carry (n : Nat) (a : Array Int) (i : Nat) : Array Int :=
  if i + 1 < n then
    let c := i + 1
    if a[c]! < a[i]! then carry n (a.swapIfInBounds i c) c else a
  else a
termination_by n - i
decreasing_by grind

/-- Call `carry` for the positions `i - 1`, …, `0`. -/
def carryAll (i : Nat) (a : Array Int) : Array Int :=
  match i with
  | 0 => a
  | i + 1 => carryAll i (carry a.size a i)

/-! # Part R · Reference entries -/

/-! ## Cells of a swapped array -/

/-! ### R1. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example (p G : Prop) (g1 : p → G) (g2 : ¬p → G) : G := by
  by_cases h : p
  · exact g1 h
  · exact g2 h

/-! ### R2. `getElem!_pos`, `getElem!_neg` · goal: `xs[k]!` → `xs[k]` in bounds, → `default` out of bounds
`xs[k]!` needs no bound proof. For `Int` the `default` is `0`. `simp [hk]` uses these two facts by itself. -/
example (xs : Array Int) (k : Nat) (hk : k < xs.size) (P : Int → Prop) (h : P xs[k]) : P xs[k]! := by
  rw [getElem!_pos xs k hk]
  exact h

example (xs : Array Int) (k : Nat) (hk : ¬k < xs.size) (P : Int → Prop) (h : P default) :
    P xs[k]! := by
  rw [getElem!_neg xs k hk]
  exact h

/-! ### R3. `simp [Array.swapIfInBounds, hi, hj]` · goal: `swapIfInBounds` → `swap`, when both bounds are known
`xs.swapIfInBounds i j` tests both bounds and returns `xs` if one fails. `xs.swap i j` carries the two
bound proofs, printed `⋯`. -/
example (xs : Array Int) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) (P : Array Int → Prop)
    (h : P (xs.swap i j)) : P (xs.swapIfInBounds i j) := by
  simp only [Array.swapIfInBounds, hi, hj, dite_true]
  exact h

/-! ### R4. `Array.getElem_swap` · goal: a cell of a swapped array → a nested `if`
`(xs.swap i j hi hj)[k] = if k = i then xs[j] else if k = j then xs[i] else xs[k]` -/
example (xs : Array Int) (i j k : Nat) (hi : i < xs.size) (hj : j < xs.size)
    (hk : k < (xs.swap i j hi hj).size) (hk' : k < xs.size) (P : Int → Prop)
    (h : P (if k = i then xs[j] else if k = j then xs[i] else xs[k])) :
    P (xs.swap i j hi hj)[k] := by
  rw [Array.getElem_swap]
  exact h

/-! ### R5. `rw [if_pos h]`, `rw [if_neg h]` · goal: the first `if` whose condition is `h`'s → one branch
`(by omega)` can stand for `h`. The condition is then read off the FIRST `if` in the goal. -/
example (i j k : Nat) (x y z : Int) (P : Int → Prop) (h1 : ¬k = i) (h2 : k = j) (h : P y) :
    P (if k = i then x else if k = j then y else z) := by
  rw [if_neg h1]
  rw [if_pos h2]
  exact h

/-! With a hypothesis `h` by name, `rw` looks for the `if` with exactly that condition. It can stand
behind an `if` that is not decided yet. `(by omega)` would try the first `if`, `j = i`, and fail. -/
example (i j c p : Nat) (x y z : Int) (P : Int → Int → Prop) (h : ¬p = c)
    (g : P (if j = i then x else y) z) : P (if j = i then x else y) (if p = c then x else z) := by
  rw [if_neg h]
  exact g

/-! ### R6. `split` · goal list: `P (if c then x else y)` → `c ⊢ P x` and `¬c ⊢ P y`
Use it when you do not know which branch holds. `next h => …` names the new hypothesis. -/
example (c : Prop) [Decidable c] (x y : Int) (P : Int → Prop) (hx : c → P x) (hy : ¬c → P y) :
    P (if c then x else y) := by
  split
  · next h => exact hx h
  · next h => exact hy h

/-! ### R7. `have G := fun x => lemma … x …` · context: one lemma with its fixed arguments filled in, for every `x`
`cell` below stands for any lemma with premises. The premises `i < n` and `j < n` are proved here, once.
`rw [G]` then rewrites the first cell it finds, and all copies of that cell; `rw [G, G]` rewrites two
different cells; `rw [G k]` picks the cell. -/
example (f g : Nat → Int) (i j n k m : Nat) (P : Int → Int → Prop) (hj : j < n) (hij : i < j)
    (cell : ∀ i j x, i < n → j < n → f x = g x) (h : P (g k) (g m)) : P (f k) (f m) := by
  have G := fun x => cell i j x (by omega) (by omega)
  rw [G k]
  rw [G]
  exact h

/-! ### R8. `unfold Array.swapIfInBounds` · goal: the two bound tests become visible, as nested `if`s
Use it when the bounds are not known: then `split` (R6) gives the case with a swap and the cases without. -/
example (xs : Array Int) (i j : Nat) (P : Array Int → Prop) (hs : ∀ hi hj, P (xs.swap i j hi hj))
    (h : P xs) : P (xs.swapIfInBounds i j) := by
  unfold Array.swapIfInBounds
  split
  · split
    · exact hs _ _
    · exact h
  · exact h

/-! ## Permutations -/

/-! ### R9. `Array.swap_perm` · `(xs.swap i j hi hj).Perm xs` · closes the goal
`xs.Perm ys`: the same elements, each as often, in some order. -/
example (xs : Array Int) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).Perm xs := by
  exact Array.swap_perm _ _

/-! ### R10. `Array.Perm.trans` · `xs.Perm ys → ys.Perm zs → xs.Perm zs` · goal: `xs.Perm zs` → `ys.Perm zs`
`ih.trans h` is dot notation for `Array.Perm.trans ih h`. -/
example (xs ys zs : Array Int) (ih : xs.Perm ys) (h : ys.Perm zs) : xs.Perm zs := by
  apply Array.Perm.trans ih
  exact h

/-! ### R11. `Array.Perm.refl` · `xs.Perm xs` · closes the goal (`.refl xs` when the goal is known) -/
example (xs : Array Int) : xs.Perm xs := by
  exact .refl xs

/-! ### R12. `Array.Perm.size_eq` · `xs.Perm ys → xs.size = ys.size` · context: a permutation gives a size fact -/
example (xs ys : Array Int) (n : Nat) (hp : xs.Perm ys) (h : n ≤ ys.size) : n ≤ xs.size := by
  have hz : xs.size = ys.size := hp.size_eq
  omega

/-! ## Induction along the recursion -/

/-! ### R13. `fun_induction f x y z with` · goal list: one goal per branch of `f`
A hypothesis about the arguments (here `hn`) becomes a premise of `ih`, stated for the NEW arguments.
A `let` of the function becomes a variable with a value: `c : Nat := i + 1`. -/
example (a : Array Int) (n i : Nat) (hn : n ≤ a.size) : n ≤ (carry n a i).size := by
  fun_induction carry n a i
  case case1 a i hl c hlt ih => exact ih (by simpa using hn)
  case case2 a i hl c hlt => exact hn
  case case3 a i hl => exact hn

/-! ### R14. `apply ih` · goal list: `Q` → one goal per premise when `ih : A → B → Q` -/
example (A B Q : Prop) (ih : A → B → Q) (ha : A) (hb : B) : Q := by
  apply ih
  · exact ha
  · exact hb

/-! ### R15. `grind` · closes the goal; it uses the value of a `let` variable, case splits and linear arithmetic
`omega` reads the value of `c` too, but it does not split the `if` in it: over `Nat`, an `if` is one unknown number.
So state what you need about `c` once. -/
example (n : Nat) (x y : Int) (hn : 2 < n) :
    let c := if x < y then 2 else 1
    (c = 1 ∨ c = 2) ∧ c < n := by
  intro c
  grind

example (xs : Array Int) (j : Nat) (hj : j = 1 ∨ j = 2) :
    let c := if xs[1]! < xs[2]! then 2 else 1
    xs[j]! ≤ xs[c]! := by
  intro c
  grind

/-! ### R16. `omega` · closes linear arithmetic over `Nat`/`Int`, with division by a numeral such as `(j - 1) / 2`
`-` on `Nat` is truncated (`0 - 1 = 0`), and `/` rounds down; `omega` knows both. If the hypotheses
contradict each other, it closes ANY goal. -/
example (i j : Nat) (h0 : 0 < j) (h : (j - 1) / 2 = i) : j = 2 * i + 1 ∨ j = 2 * i + 2 := by
  omega

example (n j : Nat) (G : Prop) (h0 : 0 < j) (hj : j < n) (h : n / 2 ≤ (j - 1) / 2) : G := by
  omega

/-! ### R17. `subst h` · `h : j = i`, both variables: `i` is replaced by `j` everywhere, `h` disappears -/
example (i j : Nat) (P : Nat → Prop) (h : j = i) (hp : P j) : P i := by
  subst h
  exact hp

/-! ### R18. `rw [hp] at h` · context: rewrites a hypothesis; `rwa [hp] at h` also closes the goal with it -/
example (p i : Nat) (x : Int) (f : Nat → Int) (hp : p = i) (h : x ≤ f p) : x ≤ f i := by
  rw [hp] at h
  exact h

/-! ### R19. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → two hypotheses -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R20. `refine f _ ?_ (by omega)` · goal list: apply `f`; `_` is found by Lean, each `?_` is a new goal -/
example (n i : Nat) (Q R : Prop) (f : ∀ k, k ≤ n → R → i < n → Q) (hi : i < n) (r : R) : Q := by
  refine f 0 (by omega) ?_ hi
  exact r

/-! ### R21. `induction i generalizing a with` · goal list: `zero` and `succ`; `ih` holds for EVERY `a`
Needed when the recursive call gets another array. Without `generalizing a`, `ih` speaks of `a` only. A
hypothesis about `a` (here `h`) becomes a premise of `ih`. -/
example (Q : Array Int → Prop) (step : ∀ n a i, Q a → Q (carry n a i)) (i : Nat) (a : Array Int)
    (h : Q a) : Q (carryAll i a) := by
  induction i generalizing a
  case zero => exact h
  case succ i ih => exact ih _ (step a.size a i h)

/-! ### R22. `rw [← hz]` · goal: `n` → `m` when `hz : m = n`
Makes a size in the goal match the size in an induction hypothesis. -/
example (b a : Array Int) (Q : Array Int → Nat → Prop) (hz : b.size = a.size) (ih : Q b b.size) :
    Q b a.size := by
  rw [← hz]
  exact ih

/-! ## Order -/

/-! ### R23. `Int.le_trans`, `Int.le_refl`, `Int.le_of_lt` · `≤` on `Int` -/
example (x y z : Int) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  apply Int.le_trans h1
  exact h2

example (x : Int) : x ≤ x := by
  exact Int.le_refl x

example (x y : Int) (h : x < y) : x ≤ y := by
  exact Int.le_of_lt h

/-! ### R24. `induction j using Nat.strongRecOn with | ind j ih` · one goal; `ih` holds for every smaller number
Needed when the step goes from `j` to something other than `j - 1`, such as `j / 2`. -/
example (P : Nat → Prop) (step : ∀ j, (∀ m, m < j → P m) → P j) (j : Nat) : P j := by
  induction j using Nat.strongRecOn
  case ind j ih => exact step j ih

/-! ## From a list statement to cells -/

/-! ### R25. `List.pairwise_iff_getElem` · goal: `Pairwise` → a statement about two cells `i < j`
`l.Pairwise R`: `R x y` for every `x` that stands before `y` in `l`. -/
example (l : List Int) (h : ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j → l[i] ≤ l[j]) :
    l.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  exact h

/-! ### R26. `Array.length_toList` · `xs.toList.length = xs.size` · here in a hypothesis -/
example (xs : Array Int) (i : Nat) (G : Prop) (hi : i < xs.toList.length) (h : i < xs.size → G) : G := by
  rw [Array.length_toList] at hi
  exact h hi

/-! ### R27. `change T at h` · context: `h` is restated as `T`; both must be equal by unfolding definitions
Used to put a defined name back, so that later steps see the name and not its body. -/
def twice (a : Array Int) : Array Int := carry a.size (carry a.size a 0) 0
example (a : Array Int) (P : Int → Prop) (g : P (twice a)[0]! → P 7)
    (h : P (carry a.size (carry a.size a 0) 0)[0]!) : P 7 := by
  change P (twice a)[0]! at h
  exact g h

/-! ### R28. `simpa [hi] using h` · simplifies `h` and the goal the same way, then closes the goal with `h`
Here `xs.toList[i]` and `xs[i]!` both become `xs[i]`. -/
example (xs : Array Int) (i : Nat) (hi : i < xs.size) (h : 0 ≤ xs[i]!) :
    0 ≤ xs.toList[i]'(by simpa using hi) := by
  simpa [hi] using h

/-! # Part W · Worked combinations (`carry` and `carryAll`, not the exercise's functions) -/

/-! ### W1. A read-after-swap fact as a lemma: R1, R3 + R4 + R2 in one `simp`, R5 out of bounds
Only the first cell of a swap at `0` and `1`: the shape of the general fact. -/
theorem swap01 (a : Array Int) (k : Nat) (h : 1 < a.size) :
    (a.swapIfInBounds 0 1)[k]! = if k = 0 then a[1]! else if k = 1 then a[0]! else a[k]! := by
  by_cases hk : k < a.size
  · simp [Array.swapIfInBounds, h, hk, Array.getElem_swap, Nat.lt_of_succ_lt h]
  · rw [if_neg (by omega), if_neg (by omega)]
    simp [hk]

/-! ### W2. A fact about two neighbours after a swap: R7 with `rw`, then R1 and R5 cell by cell
Goal: after swapping cells 0 and 1, every cell from 2 on is still ≤ the cell before it. -/
example (a : Array Int) (j : Nat) (h : 1 < a.size) (hj : 2 ≤ j)
    (hs : ∀ j, 1 ≤ j → a[j]! ≤ a[0]!) (ho : ∀ j, 3 ≤ j → a[j]! ≤ a[j - 1]!) :
    (a.swapIfInBounds 0 1)[j]! ≤ (a.swapIfInBounds 0 1)[j - 1]! := by
  have G := fun x => swap01 a x h
  rw [G, G]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases e : j - 1 = 1
  · rw [if_pos e]
    exact hs j (by omega)
  · rw [if_neg e]
    exact ho j (by omega)

/-! ### W3. A size through both recursions: R13 for `carry`, R21 for `carryAll` -/
theorem carry_size (n : Nat) (a : Array Int) (i : Nat) : (carry n a i).size = a.size := by
  fun_induction carry n a i with
  | case1 a i hl c hlt ih => exact ih.trans (by simp)
  | case2 => rfl
  | case3 => rfl

example (i : Nat) (a : Array Int) : (carryAll i a).size = a.size := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => exact (ih _).trans (carry_size a.size a i)

/-! ### W4. Strong induction that halves: R24, R1, R17, R16 -/
example (f : Nat → Int) (h : ∀ j, 0 < j → f j ≤ f (j / 2)) : ∀ j, f j ≤ f 0 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h0 : j = 0
    · subst h0
      exact Int.le_refl _
    · exact Int.le_trans (h j (by omega)) (ih (j / 2) (by omega))

end H237Guide
