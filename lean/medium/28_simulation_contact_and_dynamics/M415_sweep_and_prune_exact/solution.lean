/- M415 | Sweep-and-prune finds exactly the overlapping pairs | 15-20 min | List.Pairwise, induction under a sortedness hypothesis, early stop, split, List.mem_toFinset, ext, decide witness, collision detection, mathlib [R63]
GOAL
  A physics engine first lists the pairs of boxes that may touch. A `Box` is the closed rectangle
  `[minx, maxx] × [miny, maxy]`, and `Overlap` means that two boxes share a point. `sap bs` labels each box with its
  position in `bs`. The row of box `a` goes through the later boxes, reports those that overlap `a` on y, and stops at
  the first one that starts beyond the right edge of `a`. Prove: if `bs` is sorted by `minx` and its boxes are
  well-formed (`WF`: min ≤ max on both axes), `sap bs` lists `allPairs bs`, the overlapping pairs `(i, j)` with `i < j`,
  each once (`Nodup`: no duplicates). On an unsorted list it can miss such a pair.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M415

-- BEGIN SPEC
structure Box where
  minx : ℤ
  maxx : ℤ
  miny : ℤ
  maxy : ℤ

def WF (b : Box) : Prop := b.minx ≤ b.maxx ∧ b.miny ≤ b.maxy

abbrev OverlapY (a b : Box) : Prop := a.miny ≤ b.maxy ∧ b.miny ≤ a.maxy
abbrev Overlap (a b : Box) : Prop := a.minx ≤ b.maxx ∧ b.minx ≤ a.maxx ∧ OverlapY a b

/-- Row of the labelled box `a`: the pairs it reports, walking right until a box starts beyond `a`. -/
def scan (a : Box × ℕ) : List (Box × ℕ) → List (ℕ × ℕ)
  | [] => []
  | b :: ps =>
      if a.1.maxx < b.1.minx then []
      else if OverlapY a.1 b.1 then (a.2, b.2) :: scan a ps
      else scan a ps

/-- One row per box, each against the boxes after it. -/
def sweep : List (Box × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: ps => scan a ps ++ sweep ps

/-- Label every box with its index, then sweep. -/
def sap (bs : List Box) : List (ℕ × ℕ) := sweep bs.zipIdx

/-- Boxes `i` and `j` of the list exist and overlap. -/
def overlapAt (bs : List Box) (i j : ℕ) : Prop :=
  ∃ a ∈ bs[i]?, ∃ b ∈ bs[j]?, Overlap a b

instance decOverlapAt (bs : List Box) (i j : ℕ) : Decidable (overlapAt bs i j) := by
  unfold overlapAt; infer_instance

/-- The brute-force answer: test every pair of indices `i < j`. -/
def allPairs (bs : List Box) : Finset (ℕ × ℕ) :=
  (Finset.range bs.length ×ˢ Finset.range bs.length).filter
    (fun p => p.1 < p.2 ∧ overlapAt bs p.1 p.2)

/-- GIVEN: labels follow the list order, so a sorted list stays sorted after labelling. -/
theorem labels_sorted {bs : List Box} (hs : bs.Pairwise (fun a b => a.minx ≤ b.minx)) :
    bs.zipIdx.Pairwise (fun p q => p.1.minx ≤ q.1.minx ∧ p.2 < q.2) := by
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro i j hi hj hij
  simp only [List.length_zipIdx] at hi hj
  simp only [List.getElem_zipIdx]
  exact ⟨hs i j hi hj hij, by omega⟩

/-- GIVEN: the brute-force answer, read through the labelled list. -/
theorem mem_allPairs {bs : List Box} {x y : ℕ} :
    (x, y) ∈ allPairs bs ↔
      x < y ∧ ∃ a b, (a, x) ∈ bs.zipIdx ∧ (b, y) ∈ bs.zipIdx ∧ Overlap a b := by
  simp only [allPairs, overlapAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    List.mem_zipIdx_iff_getElem?, Option.mem_def]
  constructor
  · rintro ⟨-, h, a, ha, b, hb, hab⟩
    exact ⟨h, a, b, ha, hb, hab⟩
  · rintro ⟨h, a, b, ha, hb, hab⟩
    exact ⟨⟨(List.getElem?_eq_some_iff.mp ha).1, (List.getElem?_eq_some_iff.mp hb).1⟩,
      h, a, ha, b, hb, hab⟩

/-- GIVEN: with increasing labels, the sweep reports no pair twice. -/
theorem sweep_nodup {ps : List (Box × ℕ)} (hs : ps.Pairwise (fun p q => p.2 < q.2)) :
    (sweep ps).Nodup := by
  have labels : ∀ (a : Box × ℕ) (qs : List (Box × ℕ)) (p : ℕ × ℕ), p ∈ scan a qs →
      p.1 = a.2 ∧ ∃ b ∈ qs, p.2 = b.2 := by
    intro a qs p hp
    induction qs with
    | nil => simp [scan] at hp
    | cons b qs ih =>
      rw [scan] at hp
      split_ifs at hp
      · simp at hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨rfl, b, by simp, rfl⟩
        · obtain ⟨h1, c, hc, h2⟩ := ih hp
          exact ⟨h1, c, by simp [hc], h2⟩
      · obtain ⟨h1, c, hc, h2⟩ := ih hp
        exact ⟨h1, c, by simp [hc], h2⟩
  have row : ∀ (a : Box × ℕ) (qs : List (Box × ℕ)), qs.Pairwise (fun p q => p.2 < q.2) →
      (scan a qs).Nodup := by
    intro a qs hq
    induction qs with
    | nil => simp [scan]
    | cons b qs ih =>
      rw [List.pairwise_cons] at hq
      rw [scan]
      split_ifs
      · exact List.nodup_nil
      · refine List.nodup_cons.mpr ⟨fun h => ?_, ih hq.2⟩
        obtain ⟨-, c, hc, h2⟩ := labels a qs _ h
        exact absurd h2 (hq.1 c hc).ne
      · exact ih hq.2
  have first : ∀ (qs : List (Box × ℕ)) (p : ℕ × ℕ), p ∈ sweep qs → ∃ a ∈ qs, p.1 = a.2 := by
    intro qs p hp
    induction qs with
    | nil => simp [sweep] at hp
    | cons b qs ih =>
      rw [sweep, List.mem_append] at hp
      rcases hp with hp | hp
      · exact ⟨b, by simp, (labels b qs p hp).1⟩
      · obtain ⟨c, hc, h⟩ := ih hp
        exact ⟨c, by simp [hc], h⟩
  induction ps with
  | nil => simp [sweep]
  | cons a ps ih =>
    rw [List.pairwise_cons] at hs
    rw [sweep, List.nodup_append]
    refine ⟨row a ps hs.2, ih hs.2, fun p hp q hq hpq => ?_⟩
    obtain ⟨c, hc, h⟩ := first ps q hq
    have h1 := (labels a ps p hp).1
    have h2 := hs.1 c hc
    rw [hpq] at h1
    omega
-- END SPEC

/-- One row: the partners of `a` in `ps`. -/
theorem mem_scan (a : Box × ℕ) (x y : ℕ) (ps : List (Box × ℕ))
    (hs : ps.Pairwise (fun p q => p.1.minx ≤ q.1.minx ∧ p.2 < q.2))
    (hge : ∀ q ∈ ps, a.1.minx ≤ q.1.minx) (hwf : ∀ q ∈ ps, WF q.1) :
    (x, y) ∈ scan a ps ↔ x = a.2 ∧ ∃ b, (b, y) ∈ ps ∧ Overlap a.1 b := by
  induction ps with
  | nil => simp [scan]
  | cons c ps ih =>
    rw [List.pairwise_cons] at hs
    rw [List.forall_mem_cons] at hge hwf
    have ih := ih hs.2 hge.2 hwf.2
    rw [scan]
    split
    · next h =>
      -- WHY: the row stops at `c`, so completeness needs this for the boxes it never looks at.
      have far : ∀ q ∈ c :: ps, a.1.maxx < q.1.minx := by
        rw [List.forall_mem_cons]
        exact ⟨h, fun q hq => lt_of_lt_of_le h (hs.1 q hq).1⟩
      refine ⟨fun hx => by simp at hx, ?_⟩
      rintro ⟨-, b, hb, hab⟩
      exact absurd hab.2.1 (not_le.mpr (far _ hb))
    · -- WHY: `scan` never tests this comparison; it follows from the order and `WF c.1`.
      have hx : a.1.minx ≤ c.1.maxx := le_trans hge.1 hwf.1.1
      split
      · rw [List.mem_cons, ih]
        grind
      · rw [ih]
        grind

/-- All rows: the overlapping pairs of `ps`, smaller label first. -/
theorem mem_sweep (x y : ℕ) (ps : List (Box × ℕ))
    (hs : ps.Pairwise (fun p q => p.1.minx ≤ q.1.minx ∧ p.2 < q.2))
    (hwf : ∀ q ∈ ps, WF q.1) :
    (x, y) ∈ sweep ps ↔ x < y ∧ ∃ a b, (a, x) ∈ ps ∧ (b, y) ∈ ps ∧ Overlap a b := by
  induction ps with
  | nil => simp [sweep]
  | cons c ps ih =>
    rw [List.pairwise_cons] at hs
    rw [List.forall_mem_cons] at hwf
    rw [sweep, List.mem_append, ih hs.2 hwf.2,
      mem_scan c x y ps hs.2 (fun q hq => (hs.1 q hq).1) hwf.2]
    grind

/- SKELETON · sap_exact
  1. ROW LEMMA (your own, above the theorem). State what one row reports, as an `↔`: for a labelled box `a` and any
     list `ps` of labelled boxes, `(x, y) ∈ scan a ps` holds exactly when `x` is the label of `a`, and `y` is the
     label of a box in `ps` that overlaps `a`. It is true under three hypotheses on `ps`:
       `ps` is ordered as in the conclusion of `labels_sorted`;
       no box of `ps` starts before the left edge of `a`; all are `WF`.
     Induction on `ps`:                                                     R1
       empty list:                                                          R2
       `c :: ps`: split each hypothesis into head and tail:                 R3, R4
         give the tails to the induction hypothesis; open `scan`:           R5, R6
         one case per `if`:                                                 R7
           the row stops at `c`. The case reads
             h : a.1.maxx < c.1.minx ⊢ (x, y) ∈ [] ↔ …
             first show that EVERY box of `c :: ps` starts beyond the right
             edge of `a`:                                                   R4 (on the goal) → R8
             then refute both directions:                                   R2, R9 → R10
           the row goes on: prove the x comparison that `scan` never tests,
             a.1.minx ≤ c.1.maxx                                            R8
             then rewrite with the induction hypothesis and finish:         R11 → R12
  2. SWEEP LEMMA (your own). The same for `sweep ps`, with labels `x < y` of two boxes of `ps` that overlap. Two of
     the three hypotheses are enough. Induction on `ps`:                    R1, R2
       split the hypotheses, open `sweep`:                                  R3, R4, R6
       rewrite each part of the `++` with its lemma, then finish:           R11 → R12
  3. The theorem. Get the order of `bs.zipIdx` from `labels_sorted`, then split the `∧`.
       no duplicates: `sweep_nodup`, from the label half of that order:     R13
       equal sets: one pair at a time, then `mem_allPairs`:                 R14
         With `sap` opened (R6) the goal is
           (x, y) ∈ sweep bs.zipIdx ↔ x < y ∧ ∃ a b, (a, x) ∈ bs.zipIdx ∧ (b, y) ∈ bs.zipIdx ∧ Overlap a b
         Your sweep lemma closes it. Its `WF` hypothesis is about labelled boxes:  R15
-/
-- BEGIN SPEC
theorem sap_exact {bs : List Box} (hs : bs.Pairwise (fun a b => a.minx ≤ b.minx))
    (hwf : ∀ b ∈ bs, WF b) :
    (sap bs).Nodup ∧ (sap bs).toFinset = allPairs bs :=
-- END SPEC
  by
    have hl := labels_sorted hs
    constructor
    · exact sweep_nodup (hl.imp (fun h => h.2))
    · ext ⟨x, y⟩
      rw [List.mem_toFinset, mem_allPairs, sap]
      exact mem_sweep x y _ hl (fun q hq => hwf _ (List.fst_mem_of_mem_zipIdx hq))

/- SKELETON · unsorted_misses
  1. Choose the list, and the pair of labels that is missed. Three boxes are enough: the row of box 0 must stop at a
     box that starts far to the right, although a later box overlaps box 0.   refine ⟨…, ?_, …, ?_, ?_⟩
  2. The boxes are well-formed:                                             R2 (with `WF`)
  3. The pair is in `allPairs`, and not in `sap`. Both are computed:        decide
-/
-- BEGIN SPEC
theorem unsorted_misses :
    ∃ bs, (∀ b ∈ bs, WF b) ∧ ∃ p ∈ allPairs bs, p ∉ sap bs :=
-- END SPEC
  by
    refine ⟨[⟨0, 4, 0, 1⟩, ⟨7, 9, 0, 1⟩, ⟨2, 5, 0, 1⟩], ?_, (0, 2), ?_, ?_⟩
    · simp [WF]
    · decide
    · decide

end M415

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `sap_exact` itself has no induction. Prove what a row reports, then what a sweep reports, each for ANY suitable
    list, not only `bs.zipIdx`. In the stopping case the pruned boxes matter: sortedness carries "starts
    beyond the right edge of `a`" from `c` to all of them. For the counterexample, put a far box between two boxes that
    overlap.
H2. The conclusions of the two lemmas:
      (x, y) ∈ scan a ps ↔ x = a.2 ∧ ∃ b, (b, y) ∈ ps ∧ Overlap a.1 b
      (x, y) ∈ sweep ps ↔ x < y ∧ ∃ a b, (a, x) ∈ ps ∧ (b, y) ∈ ps ∧ Overlap a b
    Both assume `hs : ps.Pairwise (fun p q => p.1.minx ≤ q.1.minx ∧ p.2 < q.2)` (R3) and `hwf : ∀ q ∈ ps, WF q.1`
    (R4). The row lemma also assumes `hge : ∀ q ∈ ps, a.1.minx ≤ q.1.minx`.
H3. Row, after `rw [List.pairwise_cons] at hs`, `rw [List.forall_mem_cons] at hge hwf` and `rw [scan]; split`:
      stop:  have far : ∀ q ∈ c :: ps, a.1.maxx < q.1.minx := by
               rw [List.forall_mem_cons]; exact ⟨h, fun q hq => lt_of_lt_of_le h (hs.1 q hq).1⟩
      go on: have hx : a.1.minx ≤ c.1.maxx := le_trans hge.1 hwf.1.1, then `split`; end with `grind`.
      Short of time? `grind` can also do the pruning step. The whole row lemma is
        induction ps <;> simp_all [scan, WF]
        grind [WF]
    Sweep: rw [sweep, List.mem_append, ih hs.2 hwf.2, <row lemma for c and ps>]; grind
    Theorem: `(labels_sorted hs).imp (fun h => h.2)` for `sweep_nodup`; `ext ⟨x, y⟩` for the sets.
    Counterexample: x-ranges [0, 4], [7, 9], [2, 5], all with y-range [0, 1]; the missed pair is (0, 2).
-/
