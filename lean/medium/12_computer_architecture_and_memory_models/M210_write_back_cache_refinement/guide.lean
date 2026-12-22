/- Guide for M210 (A write-back cache refines flat memory).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a mirrored index, a one-word buffer).
Assumed: Lean basics.
-/
import Mathlib.Logic.Function.Basic

namespace M210Guide

/-! # Part R · Reference entries -/

/-! ## Address arithmetic -/

/-! ### R1. `rw [Fin.ext_iff]` · goal: `i = j` in `Fin n` → `↑i = ↑j` in `Nat` -/
example (n : Nat) (i j : Fin n) (P : Prop → Prop) (k : P (i.val = j.val)) : P (i = j) := by
  rw [Fin.ext_iff]
  exact k

/-! ### R2. `simp only [f]` · goal: a defined name → its body, and `↑⟨m, _⟩` → `m`
`mir i` is the index `i` of 3 counted from the other end. -/
def mir (i : Fin 3) : Fin 3 := ⟨2 - i, by omega⟩
example (i : Fin 3) (P : Nat → Prop) (k : P (2 - i)) : P (mir i) := by
  simp only [mir]
  exact k

/-! ### R3. `omega` · closes linear facts about `Nat` and `Int`, with `/` and `%` by numerals
It knows the bound `↑i < n` of every `i : Fin n`, as the second example shows. -/
example (a t : Nat) : a = t * 10 + a % 10 ↔ a / 10 = t := by omega
example (t : Nat) (i : Fin 10) : (t * 10 + i) / 10 = t := by omega

/-! ## `if` and case splits -/

/-! ### R4. `unfold f` · goal: a defined name → its body
`Buf` is a one-word write buffer in front of a disk; `look` reads through it, `sync` is the disk
after the buffered word is written out. -/
structure Buf where
  full : Bool
  loc : Nat
  val : Nat
  disk : Nat → Nat

def look (b : Buf) (l : Nat) : Nat := if b.full = true ∧ b.loc = l then b.val else b.disk l

def sync (b : Buf) : Nat → Nat := if b.full = true then Function.update b.disk b.loc b.val else b.disk

example (b : Buf) (l : Nat) (P : Nat → Prop)
    (k : P (if b.full = true ∧ b.loc = l then b.val else b.disk l)) : P (look b l) := by
  unfold look
  exact k

/-! ### R5. `by_cases h : p` · goal → the same goal twice, with `h : p`, then with `h : ¬p` -/
example (p G : Prop) (k1 : p → G) (k2 : ¬p → G) : G := by
  by_cases h : p
  · exact k1 h
  · exact k2 h

/-! ### R6. `rw [if_pos h]`, `rw [if_neg h]` · goal: an `if` → its `then` part, or its `else` part -/
example (p : Prop) [Decidable p] (x y : Nat) (P : Nat → Prop) (h : p) (k : P x) :
    P (if p then x else y) := by
  rw [if_pos h]
  exact k
example (p : Prop) [Decidable p] (x y : Nat) (P : Nat → Prop) (h : ¬p) (k : P y) :
    P (if p then x else y) := by
  rw [if_neg h]
  exact k

/-! ### R7. `split`, then `next h => …` · goal with an `if` → one goal per branch; `next` names the condition -/
example (p : Prop) [Decidable p] (x y : Nat) (P : Nat → Prop) (k1 : p → P x) (k2 : ¬p → P y) :
    P (if p then x else y) := by
  split
  next h => exact k1 h
  next h => exact k2 h

/-! ### R8. `rw [h.2]` for `h : p ∧ a = b` · goal: `a` → `b`. `h.1` is the first part, `h.2` the second -/
example (p : Prop) (a b : Nat) (P : Nat → Prop) (h : p ∧ a = b) (k : P b) : P a := by
  rw [h.2]
  exact k

/-! ## Reading an updated function -/

/-! ### R9. `rw [Function.update_self]` · goal: `f` updated at `a`, read at `a` → the new value -/
example (f : Nat → Nat) (a v : Nat) (P : Nat → Prop) (k : P v) : P (Function.update f a v a) := by
  rw [Function.update_self]
  exact k

/-! ### R10. `rw [Function.update_of_ne]` · goal: `f` updated at `a`, read at `b` → `f b`, plus side goal `b ≠ a`
Write `rw [Function.update_of_ne h]` with `h : b ≠ a` if you have it. The side goal comes second. -/
example (f : Nat → Nat) (a b v : Nat) (P : Nat → Prop) (k : P (f b)) (h : b ≠ a) :
    P (Function.update f a v b) := by
  rw [Function.update_of_ne]
  · exact k
  · exact h

/-! ## Facts from facts -/

/-! ### R11. `intro e` on `a ≠ b` · context gains `e : a = b`; goal → `False` -/
example (a b : Nat) (k : a = b → False) : a ≠ b := by
  intro e
  exact k e

/-! ### R12. `h.mp`, `h.mpr` for `h : p ↔ q` · `h.mp` turns a proof of `p` into one of `q`, `h.mpr` the reverse -/
example (p q : Prop) (h : p ↔ q) (hp : p) (G : Prop) (k : q → G) : G := by
  have hq := h.mp hp
  exact k hq

/-! ### R13. `simpa [h] using k` · closes the goal if it equals `k` after both are simplified with `h` -/
example (x y : Bool) (h : x = true) (k : ¬(x = true ∧ y = true)) : y = false := by
  simpa [h] using k

/-! ## Using a theorem that is already proved -/

/-! ### R14. `obtain ⟨x, y, z⟩ := e` · context gains one hypothesis per part of `e : A ∧ B ∧ C` -/
example (A B C G : Prop) (e : A ∧ B ∧ C) (k : A → B → C → G) : G := by
  obtain ⟨x, y, z⟩ := e
  exact k x y z

/-! ## Functions and invariants, one point at a time -/

/-! ### R15. `funext b` · goal: `f = g` → `f b = g b` for a new `b` -/
example (f g : Nat → Nat) (k : ∀ b, f b = g b) : f = g := by
  funext b
  exact k b

/-! ### R16. `intro i hv` · goal `Q`, defined as a `∀ … → …`: context gains the variables and hypotheses
`Small f` stands for any invariant; `intro` unfolds it without being asked. -/
def Small (f : Nat → Nat) : Prop := ∀ i, i < 8 → f i < 100
example (f : Nat → Nat) (k : ∀ i, i < 8 → f i < 100) : Small f := by
  intro i hv
  exact k i hv

/-! ### R17. `subst h` for `h : i = e` · the variable `i` becomes `e` everywhere, and `i` and `h` are gone -/
example (e : Nat) (P : Nat → Prop) (k : P (e + 1)) (i : Nat) (h : i = e + 1) : P i := by
  subst h
  exact k

/-! ### R18. `simp [h] at k ⊢` · simplifies the hypothesis `k` and the goal (`⊢`) with `h`
Here `h : ¬i = a` makes `simp` read past the update at `a`. -/
example (f : Nat → Nat) (a v i : Nat) (h : ¬i = a) (k : Function.update f a v i < 5) :
    Function.update f a v i < 9 := by
  simp [h] at k ⊢
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An equation in `Fin 3` as arithmetic: R1, R2, R3 -/
example (i j : Fin 3) : mir i = j ↔ i.val + j.val = 2 := by
  rw [Fin.ext_iff]
  simp only [mir]
  omega

/-! ### W2. Writing the buffer out gives the memory that `look` shows
First the case where the buffer holds location `l`: R4, R6 (twice), R8, R9. -/
theorem sync_hit (b : Buf) (l : Nat) (h : b.full = true ∧ b.loc = l) : sync b l = look b l := by
  unfold sync look
  rw [if_pos h, if_pos h.1, h.2]
  rw [Function.update_self]

/-! Then the case where the buffer is full, but with another location: R4, R6 (twice), R10, R11. -/
theorem sync_other (b : Buf) (l : Nat) (h : ¬(b.full = true ∧ b.loc = l)) (hf : b.full = true) :
    sync b l = look b l := by
  unfold sync look
  rw [if_neg h, if_pos hf]
  rw [Function.update_of_ne]
  intro e
  exact h ⟨hf, e.symm⟩

/-! All cases together: R5 for the first question, R7 for the `if` that is left. -/
example (b : Buf) (l : Nat) : sync b l = look b l := by
  by_cases h : b.full = true ∧ b.loc = l
  · exact sync_hit b l h
  · unfold sync look
    rw [if_neg h]
    split
    next hf =>
      rw [Function.update_of_ne]
      intro e
      exact h ⟨hf, e.symm⟩
    next hf => rfl

/-! ### W3. A new word enters the buffer after the old one is written out
First at another location `x`: R10, then `simp` with the inequality turned round. -/
def post (b : Buf) (l v : Nat) : Buf := { full := true, loc := l, val := v, disk := sync b }
theorem look_post_other (b : Buf) (l v x : Nat) (hx : ¬x = l) :
    look (post b l v) x = Function.update (sync b) l v x := by
  rw [Function.update_of_ne hx]
  have hn : ¬l = x := fun e => hx e.symm
  simp [look, post, hn]

/-! Then at every location: R15, R5, R17. -/
example (b : Buf) (l v : Nat) : look (post b l v) = Function.update (sync b) l v := by
  funext x
  by_cases hx : x = l
  · subst hx
    simp [look, post]
  · exact look_post_other b l v x hx

end M210Guide
