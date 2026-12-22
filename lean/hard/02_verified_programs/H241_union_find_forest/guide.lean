/- Guide for H241 (Union-find with ranks and path compression).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: `down`, which halves a number and
writes a table on the way back, and `Meter`, two arrays with a predicate `Ok` about them.
Assumed: Lean basics (E001–E033).
-/

namespace H241Guide

/-- Halve `k` until it is 0, at most `fuel` times, and count the steps. On the way back, write each count into
the table `t`. A recursion with fuel that returns a pair, and changes an array after the recursive call. -/
def down : (fuel : Nat) → (t : Array Nat) → (k : Nat) → Nat × Array Nat
  | 0, t, _ => (0, t)
  | f + 1, t, k =>
    if k = 0 then (0, t)
    else
      let q := down f t (k / 2)
      (q.1 + 1, q.2.set! k q.1)

/-- Two arrays: values and their limits. -/
structure Meter where
  val : Array Nat
  lim : Array Nat

/-- A predicate with several clauses. `top` is a function that occurs only in statements. -/
structure Ok (m : Meter) (top : Nat → Nat) : Prop where
  len : m.lim.size = m.val.size
  val_le : ∀ i, i < m.val.size → m.val[i]! ≤ m.lim[i]!
  lim_le : ∀ i, i < m.val.size → m.lim[i]! ≤ top i

/-! # Part R · Reference entries -/

/-! ## Arrays and predicates about them -/

/-! ### R1. `grind` on `set!` · closes a goal about one cell of `xs.set! i v`
`xs.set! i v` is `xs` with `v` in cell `i` (and `xs` itself if `i` is not a position). `grind` knows this. -/
example (xs : Array Nat) (i v : Nat) (hi : i < xs.size) : (xs.set! i v)[i]! = v := by
  grind

example (xs : Array Nat) (i v j : Nat) (hj : j ≠ i) : (xs.set! i v)[j]! = xs[j]! := by
  grind

/-! ### R2. `simp`, `simp [h]` · goal: the size after `set!`, and an `if` whose condition is known -/
example (xs : Array Nat) (i v : Nat) (P : Nat → Prop) (h : P xs.size) : P (xs.set! i v).size := by
  simp
  exact h

/-- On a cell, `simp` only gives `set!` its other name, `setIfInBounds`. -/
example (xs : Array Nat) (i j v : Nat) (P : Nat → Prop) (h : P (xs.set! i v)[j]!) :
    P (xs.set! i v)[j]! := by
  simp
  simpa using h

example (k i a b : Nat) (h : k = i) (hab : a ≠ b) :
    (if k = i then a else b) = if a = b then 0 else a := by
  simp [h, hab]

/-! ### R3. `have G := fun j => lemma … j …` · context: one lemma with its fixed arguments filled in, for every `j`
`cell` below stands for any lemma with a premise. The premise `i < n` is proved here, once. -/
example (f g : Nat → Nat) (i n k : Nat) (P : Nat → Prop) (hi : i < n)
    (cell : ∀ i j, i < n → f j = g j) (h : P (g k)) : P (f k) := by
  have G := fun j => cell i j hi
  rw [G]
  exact h

/-! ### R4. `obtain ⟨h1, h2, h3⟩ := h` · context: a conjunction, or a structure in `Prop` → its parts
`_` drops a part. It also takes a term: `obtain ⟨h1, _, h3⟩ := lemma a b`. -/
example (m : Meter) (top : Nat → Nat) (G : Prop) (hv : Ok m top)
    (g : m.lim.size = m.val.size → G) : G := by
  obtain ⟨h1, h2, h3⟩ := hv
  exact g h1

/-! ### R5. `hv.val_le x hx` · context: one clause of a structure, at the element `x` -/
example (m : Meter) (top : Nat → Nat) (x : Nat) (G : Prop) (hv : Ok m top) (hx : x < m.val.size)
    (g : m.val[x]! ≤ m.lim[x]! → G) : G := by
  have h := hv.val_le x hx
  exact g h

/-! ### R6. `constructor` · goal list: a structure in `Prop` → one goal per clause
The goals carry the names of the clauses (`case len`, `case val_le`, …). -/
example (m : Meter) (top : Nat → Nat) (h1 : m.lim.size = m.val.size)
    (h2 : ∀ i, i < m.val.size → m.val[i]! ≤ m.lim[i]!)
    (h3 : ∀ i, i < m.val.size → m.lim[i]! ≤ top i) : Ok m top := by
  constructor
  · exact h1
  · exact h2
  · exact h3

/-! ### R7. `grind` · closes a goal by using `∀` facts of the context, splitting `if`s, and equalities
`t1 <;> grind` runs it on every goal that `t1` leaves. -/
example (s : Nat → Nat) (x y a b : Nat) (h : s x = s a) (hy : s y = s b) :
    (if s x = s b then s a else s x) = if s y = s b then s a else s y := by
  grind

example (f g : Nat → Nat) (n i k v : Nat) (G : ∀ j, f j = if j = i then v else g j)
    (hv : v ≤ 9) (hg : ∀ j, j < n → g j ≤ 9) (hk : k < n) : f k ≤ 9 := by
  grind

/-! ## Recursion with fuel -/

/-! ### R8. `fun_induction f x y z` · goal list: one goal per branch of `f`, with an `ih` for a recursive call
`fun_induction f x y z <;> grind` tries `grind` on every branch. -/
example (f : Nat) (t : Array Nat) (k : Nat) : (down f t k).2.size = t.size := by
  fun_induction down f t k
  case case1 => rfl
  case case2 => rfl
  case case3 f t k hk q ih => simpa using ih

/-! ### R9. `induction f generalizing x with` · goal list: `zero` and `succ`; `ih` holds for EVERY `x`
A hypothesis about `x` (here `h`) becomes a premise of `ih`. -/
example (Q : Nat → Nat → Prop) (z : ∀ x, 0 < x → Q 0 x)
    (s : ∀ f x, Q f (x + 1) → Q (f + 1) x) (f x : Nat) (h : 0 < x) : Q f x := by
  induction f generalizing x
  case zero => exact z x h
  case succ f ih => exact s f x (ih (x + 1) (by omega))

/-! ### R10. `unfold f` · goal: one step of a recursive function, or the body of a definition -/
example (f k : Nat) (t : Array Nat) (P : Nat × Array Nat → Prop)
    (h : P (if k = 0 then (0, t)
            else ((down f t (k / 2)).1 + 1, (down f t (k / 2)).2.set! k (down f t (k / 2)).1))) :
    P (down (f + 1) t k) := by
  unfold down
  exact h

/-! ### R11. `split` · goal list: `P (if c then x else y)` → `c ⊢ P x` and `¬c ⊢ P y`
`next h => …` names the new hypothesis. -/
example (c : Prop) [Decidable c] (x y : Nat) (P : Nat → Prop) (hx : c → P x) (hy : ¬c → P y) :
    P (if c then x else y) := by
  split
  · next h => exact hx h
  · next h => exact hy h

/-! ### R12. `simp only [h]` · goal: `h : a = b` replaces EVERY `a`; `let`s and projections are reduced too
Write `simp only` with no list to reduce `let`s and `(x, y).1` only. -/
example (q : Nat × Nat) (b : Nat) (P : Nat → Nat → Prop) (h : q.1 = b) (hp : P b (b + q.2)) :
    P (q.1, 7).1 (q.1 + q.2) := by
  simp only [h]
  exact hp

example (n : Nat) (P : Nat → Prop) (h : P n) : let r := (n, 7); P r.1 := by
  simp only
  exact h

/-! ### R13. `refine ⟨trivial, by omega, ?_⟩` · goal list: close the easy parts now, keep the others
`trivial` proves `True`, which `simp only` leaves where both sides of `=` became the same. -/
example (a b : Nat) (Q : Prop) (h : a < b) (q : Q) : True ∧ a ≤ b ∧ Q := by
  refine ⟨trivial, by omega, ?_⟩
  exact q

/-! ### R14. `rw [if_pos h]`, `rw [if_neg h]` · goal: an `if` → its `then` branch, its `else` branch
`rfl` proves a condition such as `x = x`. -/
example (j i x y : Nat) (P : Nat → Prop) (hj : ¬j = i) (h : P y) : P (if j = i then x else y) := by
  rw [if_neg hj]
  exact h

example (i x y : Nat) (P : Nat → Prop) (h : P x) : P (if i = i then x else y) := by
  rw [if_pos rfl]
  exact h

/-! ### R15. `rw [e] at h` · context: rewrites a hypothesis; `rwa [e] at h` also closes the goal with it -/
example (f s : Nat → Nat) (a : Nat) (e : s a = a) (h : f (s a) = s a) : f a = a := by
  rw [e] at h
  exact h

/-! ## Cases, arithmetic, order -/

/-! ### R16. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example (i b : Nat) (G : Prop) (g1 : i = b → G) (g2 : ¬i = b → G) : G := by
  by_cases h : i = b
  · exact g1 h
  · exact g2 h

/-! ### R17. `omega` · closes linear arithmetic over `Nat`; cells and lengths count as unknown numbers
If the hypotheses contradict each other, it closes ANY goal. -/
example (l : List Nat) (n : Nat) (G : Prop) (h1 : l.length ≤ n) (hf : n < 0 + l.length) : G := by
  omega

example (r : Array Nat) (x y p : Nat) (h1 : r[y]! ≤ r[x]!) (h2 : r[x]! < r[p]!) : r[y]! ≤ r[p]! := by
  omega

/-! ## Lists without duplicates -/

/-! ### R18. `List.nodup_cons` · `(a :: l).Nodup ↔ a ∉ l ∧ l.Nodup` · goal; `.2` goes from right to left
`List.mem_cons_self : a ∈ a :: l` and `List.length_cons : (a :: l).length = l.length + 1` go with it. -/
example (a : Nat) (l : List Nat) (h1 : a ∉ l) (h2 : l.Nodup) : (a :: l).Nodup := by
  apply List.nodup_cons.2
  exact ⟨h1, h2⟩

example (a : Nat) (l : List Nat) : a ∈ a :: l := by
  exact List.mem_cons_self

example (a n : Nat) (l : List Nat) (h : n < l.length + 1) : n < (a :: l).length := by
  rw [List.length_cons]
  exact h

/-! ### R19. `intro` · goal `A → B` or `∀ x, …`: the premise goes to the context
`a ∉ l` is `a ∈ l → False`, and `a ≠ b` is `a = b → False`, so `intro` works on them too. -/
example (a : Nat) (l : List Nat) (h : a ∈ l → False) : a ∉ l := by
  intro hm
  exact h hm

/-! ### R20. `rcases List.mem_cons.1 hy with e | hy` · goal list: `y ∈ a :: l` → `y = a`, or `y ∈ l`
`List.mem_cons : y ∈ a :: l ↔ y = a ∨ y ∈ l`. For a list with one element, `List.mem_singleton.1 hy : y = a`. -/
example (y a : Nat) (l : List Nat) (G : Prop) (hy : y ∈ a :: l) (g1 : y = a → G) (g2 : y ∈ l → G) :
    G := by
  rcases List.mem_cons.1 hy with e | hy
  · exact g1 e
  · exact g2 hy

example (y a : Nat) (G : Prop) (hy : y ∈ [a]) (g : y = a → G) : G := by
  have e := List.mem_singleton.1 hy
  exact g e

/-! ### R21. `l.erase n`: the list without the first `n`
`hl.erase n : (l.erase n).Nodup`, and `hl.mem_erase_iff : x ∈ l.erase n ↔ x ≠ n ∧ x ∈ l`, both for
`hl : l.Nodup`. `grind` knows the length. -/
example (l : List Nat) (n : Nat) (hl : l.Nodup) : (l.erase n).Nodup := by
  exact hl.erase n

example (l : List Nat) (n x : Nat) (G : Prop) (hl : l.Nodup) (hx : x ∈ l.erase n)
    (g : x ≠ n ∧ x ∈ l → G) : G := by
  have h := hl.mem_erase_iff.1 hx
  exact g h

example (l : List Nat) (n : Nat) : l.length ≤ (l.erase n).length + 1 := by
  grind

/-! ### R22. `cases l with | nil => … | cons a l => …` · goal list: the empty list, and `a :: l`
`absurd h hn` proves any goal from `h : p` and `hn : ¬p`. -/
example (Q : List Nat → Prop) (l : List Nat) (h0 : Q []) (h1 : ∀ a l, Q (a :: l)) : Q l := by
  cases l
  case nil => exact h0
  case cons a l => exact h1 a l

example (a : Nat) (G : Prop) (h : a < 0) : G := by
  exact absurd h (by omega)

/-! ## Fitting facts and goals together -/

/-! ### R23. `rw [← e] at hx ⊢` · context and goal: with `e : m = n`, every `n` becomes `m`, in `hx` and in the goal -/
example (m n x : Nat) (P : Nat → Prop) (e : m = n) (hx : x < n) (g : x < m → P m) : P n := by
  rw [← e] at hx ⊢
  exact g hx

/-! ### R24. `all_goals` with a block · goal list: runs the block on every goal that is left -/
example (A B : Nat → Prop) (ha : ∀ i, i < 5 → A i) (hb : ∀ i, i < 5 → B i) :
    (∀ i, i < 5 → A i) ∧ (∀ i, i < 5 → B i) := by
  constructor
  all_goals
    intro i hi
  · exact ha i hi
  · exact hb i hi

/-! ### R25. Small terms for premises · `hab.symm`, `Nat.le_refl _`, `Nat.lt_of_lt_of_le`, `fun _ _ => rfl` -/
example (a b : Nat) (hab : a ≠ b) : b ≠ a := by
  exact hab.symm

example (x : Nat) : x ≤ x := by
  exact Nat.le_refl _

example (x y z : Nat) (h1 : x < y) (h2 : y ≤ z) : x < z := by
  exact Nat.lt_of_lt_of_le h1 h2

example (r : Array Nat) (a : Nat) : ∀ i, i ≠ a → r[i]! = r[i]! := by
  exact fun _ _ => rfl

/-! ### R26. `refine ⟨_, h, ?_⟩` · goal: `∃ t, A t ∧ B t` → `B t`, where Lean reads `t` off the type of `h`
Write the witness itself when no fact names it: `refine ⟨t, h, ?_⟩`. -/
example (A B : (Nat → Nat) → Prop) (s : Nat → Nat) (h : A (fun x => s x + 1))
    (hb : B (fun x => s x + 1)) : ∃ t, A t ∧ B t := by
  refine ⟨_, h, ?_⟩
  exact hb

/-! ### R27. `simpa only [hz] using hx` · closes the goal: rewrites `hx` and the goal with `hz`, then compares them
It also reduces projections: `{ val := a, lim := b }.val` is `a`. -/
example (m : Meter) (a : Array Nat) (x : Nat) (hz : a.size = m.val.size) (hx : x < m.val.size) :
    x < { m with val := a }.val.size := by
  simpa only [hz] using hx

/-! # Part W · Worked combinations (`down` and `Meter`, not the exercise's objects) -/

/-! ### W1. A bound on the result of a recursion with fuel: R9, R10, R11, R12
`rw`/`simp only` with a fact about the recursive call works after the `let` is gone. -/
example (t : Array Nat) (f k : Nat) : (down f t k).1 ≤ f := by
  induction f generalizing k with
  | zero => exact Nat.le_refl 0
  | succ f ih =>
    unfold down
    split
    · next h => exact Nat.zero_le _
    · next h =>
      have h1 := ih (k / 2)
      simp only
      omega

/-! ### W2. A path that grows by a node of larger weight: R5's style of facts, R19, R20, R18, R17
`w` is a weight; `x` has the largest weight on the path so far. The new node `y` is heavier. -/
example (w : Nat → Nat) (x y : Nat) (path : List Nat) (hn : path.Nodup)
    (hp : ∀ z ∈ path, w z ≤ w x) (hy : w x < w y) :
    (y :: path).Nodup ∧ ∀ z ∈ y :: path, w z ≤ w y := by
  have hnew : y ∉ path := by
    intro hm
    have h1 := hp y hm
    omega
  refine ⟨List.nodup_cons.2 ⟨hnew, hn⟩, ?_⟩
  intro z hz
  rcases List.mem_cons.1 hz with e | hz
  · rw [e]
    exact Nat.le_refl _
  · have h1 := hp z hz
    omega

/-! ### W3. A predicate survives a write: R4, R3, R2, R6, then R7; and the same clause by hand: R24, R12, R16
`cell` is the general form of R1: one equation for every cell. -/
theorem cell (xs : Array Nat) (i v : Nat) (hi : i < xs.size) :
    ∀ j, (xs.set! i v)[j]! = if j = i then v else xs[j]! := by
  grind

example (m : Meter) (top : Nat → Nat) (hv : Ok m top) (x v : Nat) (hx : x < m.val.size)
    (hl : v ≤ m.lim[x]!) : Ok { m with val := m.val.set! x v } top := by
  obtain ⟨h1, h2, h3⟩ := hv
  have G := cell m.val x v hx
  have hz : (m.val.set! x v).size = m.val.size := by simp
  constructor <;> grind

example (m : Meter) (top : Nat → Nat) (hv : Ok m top) (x v : Nat) (hx : x < m.val.size)
    (hl : v ≤ m.lim[x]!) : Ok { m with val := m.val.set! x v } top := by
  obtain ⟨h1, h2, h3⟩ := hv
  have G := cell m.val x v hx
  have hz : (m.val.set! x v).size = m.val.size := by simp
  constructor
  · simp only [hz, h1]
  all_goals
    intro i hi
    simp only [hz, G] at hi ⊢
  · by_cases h : i = x
    · rw [if_pos h, h]
      exact hl
    · rw [if_neg h]
      exact h2 i hi
  · exact h3 i hi

/-! ### W4. A new ghost function as the witness: R26 with the function written out, R19, R7
The class 5 is renamed to 0; every other class stays. -/
example (s : Nat → Nat) : ∃ t : Nat → Nat, ∀ x, t x = 0 ↔ s x = 0 ∨ s x = 5 := by
  refine ⟨fun x => if s x = 5 then 0 else s x, ?_⟩
  intro x
  grind

end H241Guide
