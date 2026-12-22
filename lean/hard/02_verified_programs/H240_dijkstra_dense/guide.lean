/- Guide for H240 (Dijkstra on a weight matrix).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: `top`, a scan for the element with the
largest key; `empty`, which removes that element until the fuel is used up; `Hop`, which counts steps.
Assumed: Lean basics (E001–E033).
-/

namespace H240Guide

/-- A scan: an element of the list with the largest `f`, or `none` for the empty list. -/
def top (f : Nat → Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match top f xs with
    | none => some x
    | some y => if f y < f x then some x else some y

/-- Remove the top element, again and again, at most `k` times. -/
def empty (f : Nat → Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs =>
    match top f xs with
    | none => xs
    | some y => empty f k (xs.erase y)

/-- `below x b`: a test on an optional number; `none` is below nothing. -/
def below : Option Nat → Nat → Bool
  | some a, b => a < b
  | none, _ => false

/-- `Hop r a y k`: `k` steps along `r` lead from `a` to `y`. -/
inductive Hop (r : Nat → Nat → Bool) (a : Nat) : Nat → Nat → Prop
  | here : Hop r a a 0
  | next {x y k : Nat} : Hop r a x k → r x y = true → Hop r a y (k + 1)

/-! # Part R · Reference entries -/

/-! ## Following the algorithm -/

/-! ### R1. `fun_induction f x` · goal list: one goal per way through the body of `f`
Each goal gets the results of the tests as hypotheses, and `ih` for a recursive call. A hypothesis
about the arguments that change (here `hk`) becomes a premise of `ih`. Name everything with
`| case2 x xs hp => …` after `with`, or with `case case2 x xs hp => …`. The order of the names: the variables
of the patterns, as the definition of `f` lists them (`k xs` for `empty`), then the results of the tests, then `ih`.
Lean accepts names in a wrong order; the error comes later, as a type mismatch. -/
example (f : Nat → Nat) (P : Option Nat → Prop) (h0 : P none) (h1 : ∀ x, P (some x)) (xs : List Nat) :
    P (top f xs) := by
  fun_induction top f xs
  case case1 => exact h0
  case case2 x xs hp ih => exact h1 x
  case case3 x xs y hp hlt ih => exact h1 x
  case case4 x xs y hp hlt ih => exact h1 y

example (f : Nat → Nat) (Q : List Nat → Prop) (k : Nat) (xs : List Nat) (hk : xs.length ≤ k)
    (h : ∀ xs, Q xs) : Q (empty f k xs) := by
  fun_induction empty f k xs
  case case1 xs => exact h xs
  case case2 k xs hp => exact h xs
  case case3 k xs y hp ih => exact h _

/-! ### R2. `simp only [hp] at ih` · context: a `match` on a known value → the branch it selects -/
example (f : Nat → Nat) (xs : List Nat) (y : Nat) (A G : Prop) (B : Nat → Prop) (hp : top f xs = some y)
    (ih : match top f xs with | none => A | some z => B z) (g : B y → G) : G := by
  simp only [hp] at ih
  exact g ih

/-! ### R3. `cases hv : e with` · goal list: `e : Option α` is `none` or `some a`; `hv` records which
`e` is replaced in the goal, but not in hypotheses you already have: rewrite those with `hv`. -/
example (e : Option Nat) (P : Option Nat → Prop) (h0 : e = none → P none)
    (h1 : ∀ a, e = some a → P (some a)) : P e := by
  cases hv : e
  case none => exact h0 hv
  case some a => exact h1 a hv

/-! ### R4. `obtain ⟨hu, d, hd, hmin⟩ := h` · context: `h : A ∧ ∃ d, B d ∧ C d` → its parts
One pattern takes nested `∧` and `∃` apart. `_` drops a part. -/
example (A G : Prop) (B C : Nat → Prop) (h : A ∧ ∃ d, B d ∧ C d) (g : ∀ d, A → B d → C d → G) : G := by
  obtain ⟨hu, d, hd, hmin⟩ := h
  exact g d hu hd hmin

/-! ### R5. `refine ⟨hu, d, hd, ?_⟩` · goal: give the parts you have; `?_` is the new goal
It also works while the goal is printed as `match some y with …`: Lean picks the branch by itself. -/
example (y d : Nat) (A : Prop) (B : Nat → Prop) (C D : Nat → Nat → Prop) (hu : B y) (hd : C y d)
    (h : D y d) : match some y with | none => A | some z => B z ∧ ∃ d, C z d ∧ D z d := by
  refine ⟨hu, d, hd, ?_⟩
  exact h

/-! ### R6. `simp only [f, hv, decide_eq_true_eq] at hc` · context: a `Bool` test → what it says
`decide_eq_true_eq : (decide p = true) = p`. If the test is false, use `simp [f, hv] at hc`: it turns `hc`
into `False`, which closes the goal. -/
example (x : Option Nat) (a b : Nat) (G : Prop) (hv : x = some a) (hc : below x b = true) (g : a < b → G) :
    G := by
  simp only [hv, below] at hc
  simp only [decide_eq_true_eq] at hc
  exact g hc

example (x : Option Nat) (b : Nat) (G : Prop) (hv : x = none) (hc : below x b = true) : G := by
  simp [hv, below] at hc

/-! ### R7. `List.mem_cons_self`, `List.mem_cons_of_mem` · members of `x :: xs` · close the goal -/
example (x : Nat) (xs : List Nat) : x ∈ x :: xs := by
  exact List.mem_cons_self

example (x y : Nat) (xs : List Nat) (h : y ∈ xs) : y ∈ x :: xs := by
  exact List.mem_cons_of_mem x h

/-! ### R8. `grind` · closes the goal
It uses facts with `∀`, splits `x ∈ v :: vs` and `if`s, knows that `some a = some b` means `a = b`, and does
linear arithmetic. It does not unfold your definitions, and it finds no induction. `grind [lem]` may also
use the theorem `lem`: see the last example of W2. -/
example (g : Nat → Option Nat) (v a d : Nat) (vs : List Nat) (hv : g v = some a) (hc : a < d)
    (hmin : ∀ x ∈ vs, ∀ e, g x = some e → d ≤ e) : ∀ x ∈ v :: vs, ∀ e, g x = some e → a ≤ e := by
  grind

/-! ### R9. `exact absurd h hn` · closes any goal from `h : p` and `hn : ¬p` -/
example (p G : Prop) (h : p) (hn : ¬p) : G := by
  exact absurd h hn

/-! ## Entries of a vector -/

/-! ### R10. `Fin.getElem_fin` · goal: index `v : Fin n` → index `↑v : Nat`
`xs[v]` and `xs[↑v]` are the same entry, but different text for `rw` and `simp only`. The library lemmas about
entries are stated for `Nat` indices. `at hd ⊢` rewrites in `hd` and in the goal. -/
example {n : Nat} (xs : Vector (Option Nat) n) (v : Fin n) (P : Option Nat → Prop) (h : P xs[v.val]) :
    P xs[v] := by
  simp only [Fin.getElem_fin]
  exact h

example {n : Nat} (xs : Vector (Option Nat) n) (v : Fin n) (d : Nat) (P : Option Nat → Prop)
    (hd : xs[v] = some d) (h : P (some d)) : P xs[v] := by
  simp only [Fin.getElem_fin] at hd ⊢
  simp only [hd]
  exact h

/-! ### R11. `Vector.getElem_ofFn`, `Fin.eta` · goal: entry `v` of `Vector.ofFn f` → `f v`
`Vector.ofFn f` is the vector whose entry at `v` is `f v`. `⟨↑v, ⋯⟩` is `v`, taken apart and put together. -/
example {n : Nat} (f : Fin n → Option Nat) (v : Fin n) (P : Option Nat → Prop) (h : P (f v)) :
    P (Vector.ofFn f)[v.val] := by
  simp only [Vector.getElem_ofFn]
  simp only [Fin.eta]
  exact h

/-! ## Facts for every entry -/

/-! ### R12. `have keep : ∀ x e, A x e → B x e` · goal list: first prove it, then use it for any `x` and `e`
Write `have keep : … := by`, then start the indented proof with `intro x e hx`. -/
example (A B : Nat → Nat → Prop) (G : Prop) (h : ∀ x e, A x e → B x e) (g : (∀ x e, A x e → B x e) → G) :
    G := by
  have keep : ∀ x e, A x e → B x e := by
    intro x e hx
    exact h x e hx
  exact g keep

/-! ### R13. `obtain ⟨e', h1, h2⟩ := (hrelax v).2.1 e hv` · context: use one part of `hrelax v : A ∧ B ∧ C`
`.1` is `A`, `.2.1` is `B`, `.2.2` is `C`. Then give the arguments of that part, in order. -/
example (A C : Nat → Prop) (B D : Nat → Nat → Prop) (G : Prop) (v e : Nat)
    (hrelax : ∀ v, A v ∧ (∀ e, B v e → ∃ e', D v e' ∧ e' ≤ e) ∧ C v) (hv : B v e)
    (g : ∀ e', D v e' → e' ≤ e → G) : G := by
  obtain ⟨e', h1, h2⟩ := (hrelax v).2.1 e hv
  exact g e' h1 h2

/-! ### R14. `List.mem_of_mem_erase` · `a ∈ l.erase b → a ∈ l` · context
`l.erase b` is `l` without the first `b`. -/
example {n : Nat} (l : List (Fin n)) (a b : Fin n) (G : Prop) (h : a ∈ l.erase b) (g : a ∈ l → G) : G := by
  have h' := List.mem_of_mem_erase h
  exact g h'

/-! ### R15. `by_cases hxu : x = u`, then `subst hxu` · goal list, then `u` is replaced by `x` everywhere -/
example {n : Nat} (x u : Fin n) (P : Fin n → Fin n → Prop) (h1 : P x x) (h2 : x ≠ u → P x u) : P x u := by
  by_cases hxu : x = u
  · subst hxu
    exact h1
  · exact h2 hxu

example {n : Nat} (x u : Fin n) (P : Fin n → Fin n → Prop) (h : P x x) (hxu : x = u) : P x u := by
  subst hxu
  exact h

/-! ### R16. `rw [List.mem_erase_of_ne hxu] at hx` · context: `x ∉ l.erase u` → `x ∉ l`, when `¬x = u` -/
example {n : Nat} (l : List (Fin n)) (x u : Fin n) (G : Prop) (hxu : ¬x = u) (hx : x ∉ l.erase u)
    (g : x ∉ l → G) : G := by
  rw [List.mem_erase_of_ne hxu] at hx
  exact g hx

/-! ### R17. `rcases h with h | ⟨c, hc, rfl⟩` · goal list: one goal per side of `∨`
`rfl` in the place of `e = d + c` replaces `e` by `d + c` everywhere. -/
example (A : Prop) (B P : Nat → Prop) (d e : Nat) (h : A ∨ ∃ c, B c ∧ e = d + c) (h1 : A → P e)
    (h2 : ∀ c, B c → P (d + c)) : P e := by
  rcases h with h | ⟨c, hc, rfl⟩
  · exact h1 h
  · exact h2 c hc

/-! ### R18. `exact .next p hr`, `exact .here` · closes a goal `Hop r a y k` with a constructor of `Hop` -/
example (r : Nat → Nat → Bool) (a x y k : Nat) (p : Hop r a x k) (hr : r x y = true) : Hop r a y (k + 1) := by
  exact .next p hr

example (r : Nat → Nat → Bool) (a : Nat) : Hop r a a 0 := by
  exact .here

/-! ### R19. `omega`, `Nat.le_trans` · close `≤`, `<`, `+` goals over `Nat` -/
example (d d' e e' c : Nat) (h1 : e' ≤ e) (h2 : e ≤ d + c) (h3 : d ≤ d') : e' ≤ d' + c := by
  omega

example (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  exact Nat.le_trans h1 h2

/-! ## The loop and its start -/

/-! ### R20. `apply ih hi` · goal list: one goal per premise that is still missing -/
example (A B Q : Prop) (ih : A → B → Q) (hi : A) (hb : B) : Q := by
  apply ih hi
  exact hb

/-! ### R21. `List.length_erase_of_mem` · `a ∈ l → (l.erase a).length = l.length - 1` · goal -/
example {n : Nat} (l : List (Fin n)) (a : Fin n) (P : Nat → Prop) (ha : a ∈ l) (h : P (l.length - 1)) :
    P (l.erase a).length := by
  rw [List.length_erase_of_mem ha]
  exact h

/-! ### R22. `Vector.getElem_set`, `Vector.getElem_replicate`, `Fin.ext_iff` · goal: an entry of a start vector
`xs.set i a` is `xs` with entry `i` replaced. `Vector.replicate n a` has `n` entries `a`.
`Fin.ext_iff : a = b ↔ ↑a = ↑b` turns an equation in `Fin n` into one in `Nat`. -/
example {n : Nat} (s v : Fin n) (a b : Nat) (P : Nat → Prop) (h : P (if s.val = v.val then a else b)) :
    P ((Vector.replicate n b).set s a)[v.val] := by
  simp only [Vector.getElem_set]
  simp only [Vector.getElem_replicate]
  exact h

example {n : Nat} (s v : Fin n) (P : Prop → Prop) (h : P (s.val = v.val)) : P (s = v) := by
  simp only [Fin.ext_iff]
  exact h

/-! ### R23. `List.mem_finRange v`, `List.length_finRange` · `List.finRange n` lists all of `Fin n` -/
example {n : Nat} (v : Fin n) : v ∈ List.finRange n := by
  exact List.mem_finRange v

example (n : Nat) (P : Nat → Prop) (h : P n) : P (List.finRange n).length := by
  simp only [List.length_finRange]
  exact h

/-! ### R24. `split at hd` · goal list: one goal per branch of the `if` in `hd` -/
example (c : Prop) [Decidable c] (x y z : Option Nat) (G : Prop) (hd : (if c then x else y) = z)
    (h1 : c → x = z → G) (h2 : ¬c → y = z → G) : G := by
  split at hd
  · next h => exact h1 h hd
  · next h => exact h2 h hd

/-! ## Paths, and the final theorems -/

/-! ### R25. `induction p with | here => … | @next x y k q hr ih => …` · goal list: one goal per constructor
`ih` speaks about the shorter path `q`. The `@` lets you name the implicit arguments `x y k` too. -/
example (r : Nat → Nat → Bool) (a y k : Nat) (P : Nat → Nat → Prop) (h0 : P a 0)
    (h1 : ∀ x y k, r x y = true → P x k → P y (k + 1)) (p : Hop r a y k) : P y k := by
  induction p
  case here => exact h0
  case next x y k q hr ih => exact h1 x y k hr ih

/-! ### R26. `rw [hd] at h`, then `cases h` · context: two values of one entry are the same
`cases h` on `h : some d = some e` replaces `e` by `d`. On `h : none = some e` it closes the goal. -/
example (x : Option Nat) (d e : Nat) (P : Nat → Prop) (hd : x = some d) (h : x = some e) (hp : P d) : P e := by
  rw [hd] at h
  cases h
  exact hp

example (x : Option Nat) (e : Nat) (G : Prop) (hv : x = none) (h : x = some e) : G := by
  rw [hv] at h
  cases h

/-! ### R27. `constructor` on `A ↔ B ∧ C` · goal list: `A → B ∧ C`, then `B ∧ C → A`
`intro ⟨p, hmin⟩` introduces a conjunction and takes it apart in one step. -/
example (A B C : Prop) (h1 : A → B ∧ C) (h2 : B → C → A) : A ↔ B ∧ C := by
  constructor
  · exact h1
  · intro ⟨p, hmin⟩
    exact h2 p hmin

example (A B C : Prop) (h2 : B → C → A) : B ∧ C → A := by
  intro ⟨p, hmin⟩
  exact h2 p hmin

/-! ### R28. `rw [Nat.le_antisymm h1 h2]` · `a ≤ b → b ≤ a → a = b` · goal: `a` → `b` -/
example (a b : Nat) (P : Nat → Prop) (h1 : a ≤ b) (h2 : b ≤ a) (h : P b) : P a := by
  rw [Nat.le_antisymm h1 h2]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about a scan, stated with a `match` on its result (R1, R2, R4, R5, R7, R8) -/
theorem top_spec (f : Nat → Nat) (xs : List Nat) :
    match top f xs with
    | none => xs = []
    | some y => y ∈ xs ∧ ∀ x ∈ xs, f x ≤ f y := by
  fun_induction top f xs
  case case1 => rfl
  case case2 x xs hp ih =>
    simp only [hp] at ih
    subst ih
    exact ⟨List.mem_cons_self, by grind⟩
  case case3 x xs y hp hlt ih =>
    simp only [hp] at ih
    obtain ⟨hy, hmax⟩ := ih
    refine ⟨List.mem_cons_self, ?_⟩
    grind
  case case4 x xs y hp hlt ih =>
    simp only [hp] at ih
    obtain ⟨hy, hmax⟩ := ih
    refine ⟨List.mem_cons_of_mem x hy, ?_⟩
    grind

/-! ### W2. A loop with fuel, which uses W1 in each round (R1, R2, R20, R21, R19) -/
example (f : Nat → Nat) (k : Nat) (xs : List Nat) (hk : xs.length ≤ k) : empty f k xs = [] := by
  fun_induction empty f k xs
  case case1 xs => grind
  case case2 k xs hp =>
    have h := top_spec f xs
    simp only [hp] at h
    exact h
  case case3 k xs y hp ih =>
    have h := top_spec f xs
    simp only [hp] at h
    apply ih
    rw [List.length_erase_of_mem h.1]
    omega

/-- The same in one line: with W1 by name, `grind` closes every case (R1, R8). -/
example (f : Nat → Nat) (k : Nat) (xs : List Nat) (hk : xs.length ≤ k) : empty f k xs = [] := by
  fun_induction empty f k xs <;> grind [top_spec]

/-! ### W3. A bound along a path: every step raises `g` by at most 1 (R25, R13, R19) -/
example (r : Nat → Nat → Bool) (g : Nat → Nat) (a y k : Nat) (h0 : g a = 0)
    (hr : ∀ x y, r x y = true → g y ≤ g x + 1) (p : Hop r a y k) : g y ≤ k := by
  induction p with
  | here => omega
  | @next x y k q hxy ih =>
    have h := hr x y hxy
    omega

end H240Guide
