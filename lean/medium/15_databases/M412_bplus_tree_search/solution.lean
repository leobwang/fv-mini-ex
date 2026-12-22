/- M412 | B+-tree search agrees with the flattened leaves | 15-20 min | nested inductive type, mutual theorems, match on two lists, split, Or.resolve_left, List.mem_append, Option, B+-tree index [R40]
GOAL
  A B+-tree is a database index: a search tree whose (key, value) pairs all sit in its leaves. For a tree
  t, `flat t` is the list of all its pairs, `Bounded t lo hi` says that t is ordered and has its keys in
  [lo, hi), and `search t k` looks for the key k, entering one child per level. Prove, for a Bounded tree:
  `search t k` is `some v` exactly when (k, v) is in `flat t` (together with a twin, `searchL_iff`, about a
  list of children), and `none` exactly when no pair of `flat t` has the key k. Then give a tree on which
  `search` misses a key that is there. By the first part, that tree is not Bounded, for any lo and hi.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M412

-- BEGIN SPEC
-- V is the type of the values; keys are natural numbers. An inner node has a list `kids` of children, of
-- any length, and a list `seps` of separators: keys that only steer a search. For example, keys below
-- 10 are under the first child here, all others under the second:
--     inner [10] [leaf [(1, a), (3, b)], leaf [(10, c), (12, d)]]
inductive Node (V : Type) where
  | leaf (kvs : List (Nat × V))
  | inner (seps : List Nat) (kids : List (Node V))

variable {V : Type}

-- All pairs, leaf by leaf from left to right: the table that the tree stands for. `flat` works on a node,
-- `flatL` on a list of children.
mutual
def flat : Node V → List (Nat × V)
  | .leaf kvs => kvs
  | .inner _ kids => flatL kids
def flatL : List (Node V) → List (Nat × V)
  | [] => []
  | t :: ts => flat t ++ flatL ts
end

-- The ordering part of the B+-tree invariant. (The other part, leaves at equal depth and nodes at least
-- half full, makes a search fast; it is not needed for a correct answer.) In a leaf the keys strictly
-- increase and lie in [lo, hi). The last child has no separator after it; every other child t is followed
-- by a separator s, and holds keys in [lo, s), while the children after it hold keys in [s, hi).
mutual
def Bounded : Node V → Nat → Nat → Prop
  | .leaf kvs, lo, hi => kvs.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ kvs, lo ≤ p.1 ∧ p.1 < hi
  | .inner seps kids, lo, hi => BoundedL kids seps lo hi
def BoundedL : List (Node V) → List Nat → Nat → Nat → Prop
  | [t], [], lo, hi => Bounded t lo hi
  | t :: ts, s :: ss, lo, hi => lo < s ∧ s < hi ∧ Bounded t lo s ∧ BoundedL ts ss s hi
  | _, _, _, _ => False
end

-- At each inner node, enter the first child whose separator is above k, or else the last child.
-- `kvs.lookup k` is the value of the first pair in `kvs` with key k, if there is one.
mutual
def search : Node V → Nat → Option V
  | .leaf kvs, k => kvs.lookup k
  | .inner seps kids, k => searchL kids seps k
def searchL : List (Node V) → List Nat → Nat → Option V
  | [], _, _ => none
  | t :: _, [], k => search t k
  | t :: ts, s :: ss, k => if k < s then search t k else searchL ts ss k
end

-- GIVEN: on one leaf, `lookup` is right.
theorem lookup_iff (k : Nat) (v : V) (kvs : List (Nat × V))
    (h : kvs.Pairwise (fun p q => p.1 < q.1)) : kvs.lookup k = some v ↔ (k, v) ∈ kvs := by
  induction kvs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨k', v'⟩ := p
    rw [List.pairwise_cons] at h
    have ih := ih h.2
    by_cases hk : k = k'
    · subst hk
      have : ∀ w, (k, w) ∉ ps := fun w hm => absurd (h.1 (k, w) hm) (Nat.lt_irrefl k)
      simp [this, eq_comm]
    · have : (k == k') = false := by simp [hk]
      rw [List.lookup_cons, this]
      simp [ih, hk]

-- GIVEN: every key of a Bounded node, or list of children, lies in [lo, hi).
mutual
theorem keys_in (t : Node V) (lo hi : Nat) (h : Bounded t lo hi) :
    ∀ p ∈ flat t, lo ≤ p.1 ∧ p.1 < hi := by
  cases t with
  | leaf kvs => simpa [flat] using h.2
  | inner seps kids =>
    simp only [Bounded] at h
    simpa only [flat] using keysL_in kids seps lo hi h
theorem keysL_in (ts : List (Node V)) (ss : List Nat) (lo hi : Nat) (h : BoundedL ts ss lo hi) :
    ∀ p ∈ flatL ts, lo ≤ p.1 ∧ p.1 < hi := by
  match ts, ss with
  | [], _ => simp [flatL]
  | [t], [] =>
    simp only [BoundedL] at h
    simpa [flatL] using keys_in t lo hi h
  | _ :: _ :: _, [] => simp [BoundedL] at h
  | t :: ts, s :: ss =>
    simp only [BoundedL] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro p hp
    simp only [flatL, List.mem_append] at hp
    rcases hp with hp | hp
    · have := keys_in t lo s h3 p hp; omega
    · have := keysL_in ts ss s hi h4 p hp; omega
end
-- END SPEC

/- SKELETON · search_iff
  `search` and `searchL` call each other, so `search_iff` and `searchL_iff` are proved together, inside
  one `mutual … end`: each proof may use both theorems, on a smaller node or list.     R1
  The given pair `keys_in` / `keysL_in` has the same shape: read it as a model.
  1. One case per constructor:                                                         R2
  2. In both, unfold the definitions in `h` and in the goal:                           R4, R3
     leaf:   the given `lookup_iff`; it needs only the first half of `h`
       checkpoint   ⊢ List.lookup k kvs = some v ↔ (k, v) ∈ kvs
     inner:  `searchL_iff`, on the list of children
       checkpoint   h : BoundedL kids seps lo hi
                    ⊢ searchL kids seps k = some v ↔ (k, v) ∈ flatL kids
-/
-- BEGIN SPEC
mutual
theorem search_iff (t : Node V) (lo hi k : Nat) (v : V) (h : Bounded t lo hi) :
    search t k = some v ↔ (k, v) ∈ flat t :=
-- END SPEC
  by
    cases t with
    | leaf kvs =>
      simp only [Bounded] at h
      simp only [search, flat]
      exact lookup_iff k v kvs h.1
    | inner seps kids =>
      simp only [Bounded] at h
      simp only [search, flat]
      exact searchL_iff kids seps lo hi k v h

/- SKELETON · searchL_iff
  1. Match on `ts` and `ss` together, in four arms:                                    R5
  2. `[], _` and `_ :: _ :: _, []`: `BoundedL` is `False` there:                       R6
  3. `[t], []`: unfold; `flat t ++ []` is `flat t` (List.append_nil):                  R4, R3
       checkpoint   h : Bounded t lo hi ⊢ search t k = some v ↔ (k, v) ∈ flat t
     which is `search_iff` for t.
  4. `t :: ts, s :: ss`: open `h`, unfold the goal, turn `++` into `∨`:                R4 → R7, R3, R8
       checkpoint   h3 : Bounded t lo s, h4 : BoundedL ts ss s hi
                    ⊢ (if k < s then search t k else searchL ts ss k) = some v ↔
                        (k, v) ∈ flat t ∨ (k, v) ∈ flatL ts
     One goal per branch of the `if`:                                                  R9
     k < s:
       replace `search t k = some v`, by `search_iff` at t's OWN range:                R10
         checkpoint   ⊢ (k, v) ∈ flat t ↔ (k, v) ∈ flat t ∨ (k, v) ∈ flatL ts
       → is `Or.inl`. For ←, the pair is not in the skipped children:                  R11, R12
         checkpoint   hr : (k, v) ∈ flatL ts ⊢ False
       their keys are ≥ s, by `keysL_in` at THEIR range:                               R13
         checkpoint   this : s ≤ (k, v).fst ∧ (k, v).fst < hi ⊢ False
     ¬k < s: the mirror image, with `searchL_iff` on `ts`, `Or.inr` and `keys_in`:     R10–R13
         checkpoint   ⊢ (k, v) ∈ flatL ts ↔ (k, v) ∈ flat t ∨ (k, v) ∈ flatL ts
-/
-- BEGIN SPEC
theorem searchL_iff (ts : List (Node V)) (ss : List Nat) (lo hi k : Nat) (v : V)
    (h : BoundedL ts ss lo hi) : searchL ts ss k = some v ↔ (k, v) ∈ flatL ts :=
-- END SPEC
  by
    match ts, ss with
    | [], _ => simp [BoundedL] at h
    | [t], [] =>
      simp only [BoundedL] at h
      simp only [searchL, flatL, List.append_nil]
      exact search_iff t lo hi k v h
    | _ :: _ :: _, [] => simp [BoundedL] at h
    | t :: ts, s :: ss =>
      simp only [BoundedL] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [searchL, flatL, List.mem_append]
      split
      · rw [search_iff t lo s k v h3]
        constructor
        · exact Or.inl
        · intro hm
          -- WHY: the pair cannot be further right: keys there are ≥ s, and k < s.
          refine hm.resolve_right fun hr => ?_
          have := keysL_in ts ss s hi h4 _ hr
          omega
      · rw [searchL_iff ts ss s hi k v h4]
        constructor
        · exact Or.inr
        · intro hm
          refine hm.resolve_left fun hl => ?_
          have := keys_in t lo s h3 _ hl
          omega

-- BEGIN SPEC
end
-- END SPEC

/- SKELETON · search_none
  1. Say `none` in terms of `some`:                                                    R14
     checkpoint   ⊢ (∀ (a : V), search t k ≠ some a) ↔ ∀ (v : V), ¬(k, v) ∈ flat t
  2. Both sides are now about every value. Use `search_iff` from right to left, under the ∀; the two
     sides become the same:                                                            R15
-/
-- BEGIN SPEC
theorem search_none (t : Node V) (lo hi k : Nat) (h : Bounded t lo hi) :
    search t k = none ↔ ∀ v, (k, v) ∉ flat t :=
-- END SPEC
  by
    rw [Option.eq_none_iff_forall_ne_some]
    simp only [← search_iff t lo hi k _ h]

/- SKELETON · needs_bounds
  1. Choose a small tree in which a key sits in the wrong child: a key that is not below the
     separator, in the child on its left. `search` then goes right and misses it.
  2. Give the tree, the key and the value:                                             R16
     checkpoint   two goals, `⊢ (…, …) ∈ flat (…)` and `⊢ search (…) … = none`
  3. Both goals have no variables left; let Lean compute them:                         R16
-/
-- BEGIN SPEC
theorem needs_bounds : ∃ (t : Node Nat) (k v : Nat), (k, v) ∈ flat t ∧ search t k = none :=
-- END SPEC
  by
    refine ⟨.inner [3] [.leaf [(5, 0)], .leaf []], 5, 0, ?_, ?_⟩
    · decide
    · decide

end M412

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `search` enters one child and never looks at the others. Why is that safe? Because a pair with key
    k cannot be in a skipped child: `keys_in` and `keysL_in` give the range of its keys, and k is
    outside. The rest is recursion on the tree, in two theorems that use each other (R1).
H2. In the arm `t :: ts, s :: ss`, `split` (R9) gives `k < s` and `¬k < s`. In each goal `rw` with the
    theorem for the part that is searched (R10): `search_iff` at the range lo, s, or `searchL_iff`
    at the range s, hi. Then `A ↔ A ∨ B`: one direction is `Or.inl`, the other needs `¬B` (R12, R13).
    `search_none`: R14, then `search_iff` backwards (R15). `needs_bounds`: one separator, two leaves.
H3. The goal with `k < s`, after `split`: `rw [search_iff t lo s k v h3]`, `constructor`,
    `exact Or.inl`, `intro hm`, `refine hm.resolve_right fun hr => ?_`,
    `have := keysL_in ts ss s hi h4 _ hr`, `omega`. The other goal: `rw [searchL_iff ts ss s hi k v h4]`,
    `Or.inr`, `hm.resolve_left`, `keys_in t lo s h3 _ hl`.
    `search_none`: `rw [Option.eq_none_iff_forall_ne_some]`, `simp only [← search_iff t lo hi k _ h]`.
    `needs_bounds`: the tree `.inner [3] [.leaf [(5, 0)], .leaf []]` with the key 5.
-/
