/- Guide for H206 (A limit order book never crosses).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction l … with | nil => ?_ | cons x xs ih => ?_` (and the same for `cases`) so
that every case shows up as a goal in the infoview; in a proof you put the tactics right after `=>`.
The guide's own objects, which are NOT the exercise's:
  `Tally`, `spend`   spend a budget on costs in order, stopping at the first cost that does not fit;
  `Bin`, `dropEmpty`, `Bin.flip`   keyed bins, a filter that drops empty bins, a key negation;
  `Move`, `stepM`, `runM`   a counter driven by a list of moves (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), structures and `List`.
-/
import Mathlib

namespace H206Guide

/-- What `spend` returns: the amount used and the costs not reached. -/
structure Tally where
  used : ℕ
  rest : List ℕ

/-- Spend a budget `n` on the costs `cs` in order; stop at the first cost bigger than what is left. -/
def spend : ℕ → List ℕ → Tally
  | 0, cs => ⟨0, cs⟩
  | _ + 1, [] => ⟨0, []⟩
  | n + 1, c :: cs =>
      if n + 1 < c then ⟨0, c :: cs⟩
      else
        let t := spend (n + 1 - c) cs
        ⟨c + t.used, t.rest⟩

/-! # Part R · Reference entries -/

/-! ## Induction over a list, with a varying size, and splitting the size -/

/-! ### R1. `induction l generalizing n with | nil => ?_ | cons x xs ih => ?_` · goal list, context
Plain `induction l` keeps `n` fixed, so `ih` speaks about that one `n` only. `generalizing n` puts
`n` back into the goal, inducts, and re-introduces it in each case, so the induction hypothesis is
`ih : ∀ (n : ℕ), P n xs`: usable at the SMALLER size a recursive call passes to the tail. Without
anything that varies, write `induction l with …`. -/
example {α : Type} (P : ℕ → List α → Prop) (h0 : ∀ n, P n [])
    (h1 : ∀ x xs, (∀ n, P n xs) → ∀ n, P n (x :: xs)) (l : List α) (n : ℕ) : P n l := by
  induction l generalizing n with | nil => ?_ | cons x xs ih => ?_
  · exact h0 n
  · exact h1 x xs ih n

/- R1, with a hypothesis about `l`. `hq : Q l` mentions `l`, so `induction` puts it back into the
goal by itself (no need to list it after `generalizing`): each case gets its own `hq` (`Q []`,
`Q (x :: xs)`), and `ih` takes the tail's version as an extra argument,
`ih : ∀ (n : ℕ), Q xs → P n xs`. That is why the exercise's `ih (n + 1 - a.qty) hs hq` type-checks:
`hs`, `hq` are about the asks, so they are inside `ih`. -/
example {α : Type} (P : ℕ → List α → Prop) (Q : List α → Prop) (h0 : ∀ n, Q [] → P n [])
    (h1 : ∀ x xs, (∀ n, Q xs → P n xs) → ∀ n, Q (x :: xs) → P n (x :: xs)) (l : List α) (n : ℕ)
    (hq : Q l) : P n l := by
  induction l generalizing n with | nil => ?_ | cons x xs ih => ?_
  · exact h0 n hq
  · exact h1 x xs ih n hq

/-! ### R2. `cases n with | zero => ?_ | succ n => ?_` · goal list: `n` → `0`, and `n` → `n + 1`
A definition whose first pattern is on `0` and `n + 1` computes only once `n` has one of those
shapes. `cases n` gives both shapes; the new `n` in the second goal is the old one minus 1. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ m, P (m + 1)) (n : ℕ) : P n := by
  cases n with | zero => ?_ | succ n => ?_
  · exact h0
  · exact hs n

/-! ### R3. `simp [f]` · closes a goal once the arguments of the recursive `f` are constructors
`spend 0 cs` and `spend (n + 1) []` match an equation of `spend`, so `simp` computes them. On
`spend n []` with a variable `n` no equation matches: use R2 first, as `cases n <;> simp [f]`. -/
example (n : ℕ) (cs : List ℕ) : (spend 0 cs).used + (spend (n + 1) []).used = 0 := by
  simp [spend]

/-! ### R4. `simp only [f]` · goal: one equation of `f` unfolded, field reads done, `0 = 0` → `True`
`simp only` also reads a field off a record literal (`{ used := a, rest := r }.rest` becomes `r`)
and decides equations between numerals and successors: `0 = 0` becomes `True`, `n + 1 = 0`
becomes `False`. With no lemma at all, `simp only` does just these clean-ups. -/
example (cs : List ℕ) (P : List ℕ → Prop) (h : P cs ∧ True) :
    P (spend 0 cs).rest ∧ (spend 0 cs).used = 0 := by
  simp only [spend]
  exact h

/- R4 can also close the goal: when the two sides become the same term, `simp only` finishes by
`rfl`, and a tactic after it fails with "No goals to be solved". -/
example (c : ℕ) (cs : List ℕ) : (spend 0 (c :: cs)).rest = c :: cs := by
  simp only [spend]

/-! ### R5. `split_ifs with h1 h2` · goal list: one goal per branch of nested `if`s
`if c₁ then a else if c₂ then b else d` gives three goals: `h1 : c₁`; `h1 : ¬c₁, h2 : c₂`;
`h1 : ¬c₁, h2 : ¬c₂`. The names are handed out in order, one per condition met. -/
example {α : Type} (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] (a b d : α) (P : α → Prop)
    (ha : P a) (hb : P b) (hd : P d) : P (if c₁ then a else if c₂ then b else d) := by
  split_ifs with h1 h2
  · exact ha
  · exact hb
  · exact hd

/-! ## Sorted lists and "for every element" facts -/

/-! ### R6. `List.pairwise_cons` · `Pairwise R (a :: l) ↔ (∀ a' ∈ l, R a a') ∧ Pairwise R l`
`List.Pairwise R l`: `R x y` for every `x` that comes before `y` in `l`. With `R := (· < ·)` on a
key, it says the keys strictly ascend. `rw [List.pairwise_cons] at h` splits a hypothesis;
`simp only [List.pairwise_cons]` unfolds the goal. -/
example {α : Type} (R : α → α → Prop) (a : α) (l : List α)
    (h : List.Pairwise R (a :: l)) : List.Pairwise R (a :: l) := by
  rw [List.pairwise_cons] at h
  simp only [List.pairwise_cons]
  exact h

/-! ### R7. `List.forall_mem_cons` · `(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x` · context or goal
`simp only [List.forall_mem_cons]` unfolds every `∀ x ∈ _ :: _` in the goal, also a second cons
inside the result; `rw … at h` unfolds one. -/
example {α : Type} (p : α → Prop) (a : α) (l : List α) (h : ∀ x ∈ a :: l, p x) :
    ∀ x ∈ a :: l, p x := by
  rw [List.forall_mem_cons] at h
  simp only [List.forall_mem_cons]
  exact h

/-- A predicate defined as a conjunction, like the exercise's `Inv`. -/
def Both (A B C : Prop) : Prop := A ∧ B ∧ C

/-! ### R8. `obtain ⟨ha, hb, hc⟩ := h` · context: `h : A ∧ B ∧ C` replaced by its three parts
`obtain` unfolds a definition to find the `∧`s, so it also takes `h : Both A B C` apart. -/
example (A B C G : Prop) (h : Both A B C) (hg : A → B → C → G) : G := by
  obtain ⟨ha, hb, hc⟩ := h
  exact hg ha hb hc

/-! ### R9. `exact ⟨⟨e₁, e₂⟩, e₃, Or.inl trivial⟩` · closes nested `∧`, with `∨` parts
`⟨…⟩` builds an `∧` (nested `⟨⟩` for a parenthesised `∧`); `Or.inl e` proves `A ∨ B` from
`e : A`, `Or.inr e` from `e : B`; `trivial` proves `True`. Like `obtain`, `⟨…⟩` and
`refine ⟨…, ?_⟩` see through a definition such as `Both`. -/
example (A B C D : Prop) (ha : A) (hb : B) (hc : C) : ((A ∧ B) ∧ C ∧ (True ∨ D)) ∧ Both A B C := by
  exact ⟨⟨⟨ha, hb⟩, hc, Or.inl trivial⟩, ⟨ha, hb, hc⟩⟩

/-! ### R10. `lt_trans` · `a < b → b < c → a < c` -/
example (a b c : ℤ) (h1 : a < b) (h2 : b < c) : a < c := by
  exact lt_trans h1 h2

/-! ### R11. `omega` · closes linear arithmetic over `ℕ` and `ℤ`, with ℕ subtraction
`a - k` on `ℕ` is `0` when `k > a` (truncated); `omega` knows this and uses `h : k < a`. Anything
else is one unknown (an *atom*), matched as written: a field read such as
`{ used := c + u, rest := r }.used` that is not yet done is an atom, not `c + u`, so let
`simp only` (R4) do it first. (A pair read `(-g.1, g.2).1` is one `omega` does by itself.) -/
example (a k : ℕ) (x y : ℤ) (h : k < a) (hxy : -x < -y) : 0 < a - k ∧ y < x := by
  omega

/-! ### R12. `ih m h₁` and `obtain ⟨i₁, i₂⟩ := L x h₁` · use a hypothesis or lemma at your values
`ih : ∀ n, Q n → R n` applied as `ih m hq` is a proof of `R m`. A lemma whose conclusion is an
`∧` is taken apart right away with `obtain`. -/
example (Q R S : ℕ → Prop) (ih : ∀ n, Q n → R n ∧ S n) (m : ℕ) (hq : Q (m + 1)) : S (m + 1) := by
  obtain ⟨i1, i2⟩ := ih (m + 1) hq
  exact i2

/-! ### R13. `subst h` · context: `h : e = x` with `x` a variable is used up; `x` becomes `e` everywhere -/
example (e x : ℤ) (P : ℤ → Prop) (h : e = x) (hp : P e) : P x := by
  subst h
  exact hp

/-! ## Mapped lists -/

/-! ### R14. `List.pairwise_map` · `Pairwise R (l.map f) ↔ Pairwise (fun a b => R (f a) (f b)) l` -/
example {α β : Type} (f : α → β) (R : β → β → Prop) (l : List α)
    (h : List.Pairwise (fun a b => R (f a) (f b)) l) : List.Pairwise R (l.map f) := by
  rw [List.pairwise_map]
  exact h

/-! ### R15. `List.forall_mem_map` · `(∀ y ∈ l.map f, p y) ↔ ∀ x ∈ l, p (f x)` -/
example {α β : Type} (f : α → β) (p : β → Prop) (l : List α) (h : ∀ x ∈ l, p (f x)) :
    ∀ y ∈ l.map f, p y := by
  rw [List.forall_mem_map]
  exact h

/-! ### R16. `List.Pairwise.imp` · `(∀ {a b}, R a b → S a b) → Pairwise R l → Pairwise S l`
Written `h.imp (fun hr => …)`: from `hr : R a b`, prove `S a b`; `by omega` often does it. -/
example (l : List ℤ) (h : List.Pairwise (fun a b => a < b) l) :
    List.Pairwise (fun a b => -a > -b) l := by
  exact h.imp (fun hr => by omega)

/-! ## Small logical steps -/

/-! ### R17. `Nat.pos_of_ne_zero` · `n ≠ 0 → 0 < n` -/
example (n : ℕ) (h : ¬n = 0) : 0 < n := by
  exact Nat.pos_of_ne_zero h

/-! ### R18. `Or.resolve_left` · `A ∨ B → ¬A → B`, written `h.resolve_left hna` -/
example (A B : Prop) (h : A ∨ B) (hna : ¬A) : B := by
  exact h.resolve_left hna

/-- A wrapper defined from another function, like the exercise's sell side. -/
def twice (l : List ℕ) : List ℕ := (l.map (2 * ·)).reverse

/-! ### R19. `exact` sees through definitions · a goal about `g x` is closed by a fact about its body
`twice l` is by definition `(l.map (2 * ·)).reverse`, so a fact stated for the body proves the goal
stated for `twice l`, with no `unfold`. The same holds for `List.foldl f b (x :: xs)`, which is by
definition `List.foldl f (f b x) xs`. -/
example (Q : List ℕ → Prop) (L : ∀ m : List ℕ, Q m.reverse) (l : List ℕ) : Q (twice l) := by
  exact L (l.map (2 * ·))

/-- Moves of a counter (Part W). -/
inductive Move where
  | up (k : ℕ)
  | down (k : ℕ)

/-! ### R20. `cases o with | up k => ?_ | down k => ?_` · goal list: one goal per constructor -/
example (P : Move → Prop) (hu : ∀ k, P (.up k)) (hd : ∀ k, P (.down k)) (o : Move) : P o := by
  cases o with | up k => ?_ | down k => ?_
  · exact hu k
  · exact hd k

/-! ### R21. `List.mem_map` · `b ∈ l.map f ↔ ∃ a ∈ l, f a = b` · context -/
example {α β : Type} (f : α → β) (l : List α) (b : β) (G : Prop) (h : b ∈ l.map f)
    (hg : (∃ a ∈ l, f a = b) → G) : G := by
  rw [List.mem_map] at h
  exact hg h

/-! ### R22. `obtain ⟨a, ha, rfl⟩ := h` · context: the witness `a` comes out and `b` is replaced by `f a`
The pattern `rfl` on an equation `f a = b` with a variable `b` substitutes `b` everywhere. -/
example {α β : Type} (f : α → β) (l : List α) (b : β) (P : β → Prop) (h : ∃ a ∈ l, f a = b)
    (hp : ∀ a ∈ l, P (f a)) : P b := by
  obtain ⟨a, ha, rfl⟩ := h
  exact hp a ha

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A bound by induction with a varying size: R1, R2, R3; in `cons` R2, R4, R5, then
R11 in the stop branch, R12 then R11 in the other. -/
example (n : ℕ) (cs : List ℕ) : (spend n cs).used ≤ n := by
  induction cs generalizing n with | nil => ?_ | cons c cs ih => ?_
  · cases n <;> simp [spend]
  cases n with | zero => ?_ | succ n => ?_
  · simp [spend]
  simp only [spend]
  split_ifs with h
  · simp only
    omega
  · have h2 := ih (n + 1 - c)
    simp only
    omega

/-- A bin: a key and a count. -/
structure Bin where
  key : ℤ
  cnt : ℕ

/-- Drop the empty bins. -/
def dropEmpty : List Bin → List Bin
  | [] => []
  | b :: bs => if b.cnt = 0 then dropEmpty bs else b :: dropEmpty bs

/-! ### W2. Sortedness through a filter, with a bound carried along: R1; R6, R7, R8, R12; R4,
R5; R9, and the bound part of `ih` for the kept head. -/
theorem dropEmpty_sorted (bs : List Bin) (hs : bs.Pairwise (fun x y => x.key < y.key)) :
    (dropEmpty bs).Pairwise (fun x y => x.key < y.key) ∧
      ∀ c, (∀ x ∈ bs, c < x.key) → ∀ x ∈ dropEmpty bs, c < x.key := by
  induction bs with | nil => ?_ | cons b bs ih => ?_
  · simp [dropEmpty]
  rw [List.pairwise_cons] at hs
  obtain ⟨hb, hs⟩ := hs
  obtain ⟨ih1, ih2⟩ := ih hs
  simp only [dropEmpty]
  split_ifs with h
  · refine ⟨ih1, ?_⟩
    intro c hc
    rw [List.forall_mem_cons] at hc
    exact ih2 c hc.2
  · refine ⟨?_, ?_⟩
    · simp only [List.pairwise_cons]
      exact ⟨ih2 b.key hb, ih1⟩
    · intro c hc
      rw [List.forall_mem_cons] at hc
      simp only [List.forall_mem_cons]
      exact ⟨hc.1, ih2 c hc.2⟩

/-- A bin with its key negated. -/
def Bin.flip (b : Bin) : Bin := ⟨-b.key, b.cnt⟩

/-! ### W3. Negating the keys turns ascending into descending: R14, R16, R11 -/
example (bs : List Bin) (hs : bs.Pairwise (fun x y => x.key < y.key)) :
    (bs.map Bin.flip).Pairwise (fun x y => x.key > y.key) := by
  simp only [List.pairwise_map, Bin.flip]
  exact hs.imp (fun h => by omega)

/-- One move of a counter capped at 10. -/
def stepM (x : ℕ) : Move → ℕ
  | .up k => min (x + k) 10
  | .down k => x - k

/-- Run a list of moves, in list order. -/
def runM (x : ℕ) (ms : List Move) : ℕ := ms.foldl stepM x

/-! ### W4. An invariant over a fold: R20 for one step, then R1 (letting the start vary) and R19 -/
theorem stepM_le (x : ℕ) (o : Move) (h : x ≤ 10) : stepM x o ≤ 10 := by
  cases o with | up k => ?_ | down k => ?_
  · simp only [stepM]
    omega
  · simp only [stepM]
    omega

example (ms : List Move) (x : ℕ) (h : x ≤ 10) : runM x ms ≤ 10 := by
  induction ms generalizing x with | nil => ?_ | cons o ms ih => ?_
  · exact h
  · exact ih (stepM x o) (stepM_le x o h)

/-! ### W5. A bound on the images of a map: R21, R22, then R4 and R11 -/
example (l : List (ℤ × ℕ)) (q : ℤ) (h : ∀ g ∈ l, g.1 ≤ q) :
    ∀ f ∈ l.map (fun g => (-g.1, g.2)), -q ≤ f.1 := by
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  have := h g hg
  simp only
  omega

end H206Guide
