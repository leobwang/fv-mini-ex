/- M413 | A BPE merge pass preserves the decoded text | 15-20 min | tokenizer, fun_induction, List.flatMap, List.IsInfix, List.foldl [R32]
GOAL
  Byte-pair encoding (BPE) turns a text, a list of bytes, into token ids (`Nat`). `vocab t` is the byte
  string of token `t`, and `decode vocab ids` joins the byte strings of `ids` in order. A merge rule
  (`a`, `b`, `m`) replaces the pair `a, b` by the merged id `m`: `applyMerge a b m ids` is one
  left-to-right pass without overlaps. `encode rules text` starts from the raw bytes and runs one pass
  per rule, in list order. Model: no regex pre-splitting, no special tokens.
  Prove: (1) if `m`'s bytes are `a`'s followed by `b`'s, a pass keeps the decoded text; (2) if `m` is
  neither `a` nor `b`, no adjacent pair `a, b` is left after a pass (`s <:+: l` says that `s` is a
  contiguous sublist of `l`); (3) decoding an encoded text gives the text back.
  `decode_bytes` (the case of no rules) is given.
BANNED: grind, try?

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M413

-- BEGIN SPEC
/-- The bytes of all ids, in order. -/
def decode (vocab : Nat → List UInt8) (ids : List Nat) : List UInt8 := ids.flatMap vocab

/-- One pass: replace each pair `a, b` by `m`, from left to right. A replaced pair is used up. -/
def applyMerge (a b m : Nat) : List Nat → List Nat
  | x :: y :: t =>
    if x = a ∧ y = b then m :: applyMerge a b m t else x :: applyMerge a b m (y :: t)
  | [x] => [x]
  | [] => []

/-- The merge rule "the pair `a, b` becomes `m`". -/
structure Rule where
  a : Nat
  b : Nat
  m : Nat

/-- Raw bytes first (byte `c` is id `c.toNat`), then one pass per rule, first rule first. -/
def encode (rules : List Rule) (text : List UInt8) : List Nat :=
  rules.foldl (fun ids r => applyMerge r.a r.b r.m ids) (text.map UInt8.toNat)

/-- Given: decoding the raw bytes gives the text back. -/
theorem decode_bytes (vocab : Nat → List UInt8) (hbyte : ∀ c : UInt8, vocab c.toNat = [c])
    (text : List UInt8) : decode vocab (text.map UInt8.toNat) = text := by
  induction text with
  | nil => rfl
  | cons c cs ih =>
    simp only [decode, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih, hbyte]; rfl
-- END SPEC

/- SKELETON · merge_preserves_decode
  1. Unfold `decode` on both sides, so the IHs below speak about `flatMap`:    R1
  2. Induct along applyMerge's own equations. There are four cases: merge
     (`h : x = a ∧ y = b`), keep x (`h : ¬(…)`), one id, no id:                R2
  3. Merge case: replace a, b by x, y; open every `flatMap` of a `::`; then
     use the IH and `hm`; regroup the `++`:            R3 → R4 → rw [ih, hm] → R5
       goal before R5:
         vocab x ++ vocab y ++ List.flatMap vocab t
           = vocab x ++ (vocab y ++ List.flatMap vocab t)
  4. Keep case: open every `flatMap` of a `::` and use the IH, in one
     `simp only`:                                                              R4
  5. One id, no id: both sides are the same text:                              rfl
-/
-- BEGIN SPEC
theorem merge_preserves_decode (vocab : Nat → List UInt8) (a b m : Nat)
    (hm : vocab m = vocab a ++ vocab b) (ids : List Nat) :
    decode vocab (applyMerge a b m ids) = decode vocab ids :=
-- END SPEC
  by
    unfold decode
    fun_induction applyMerge a b m ids with
    | case1 x y t h ih =>
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.flatMap_cons]
      rw [ih, hm, List.append_assoc]
    | case2 x y t h ih => simp only [List.flatMap_cons, ih]
    | case3 x => rfl
    | case4 => rfl

/- SKELETON · no_pair_left
  1. The same induction as in merge_preserves_decode:                          R2
  2. Merge case and keep case: the output is `z :: rest` (z is m or x). An
     infix of it starts at z or lies inside `rest`; split that first
     possibility into its two parts:                                           R6 → R7
       goal (merge case):
         ¬(a = m ∧ [b] <+: applyMerge a b m t ∨ [a, b] <:+: applyMerge a b m t)
     then assume it and split the `∨`; the right half contradicts the IH:      R8, R9
  3. Merge case, left half: `a = m` contradicts `ha`:                          R9
  4. Keep case, left half: `a = x`, and the rest of the output starts with b.
       h2 : [b] <+: applyMerge a b m (y :: t)
     What does the rest start with? applyMerge looks at two ids, so split t,
     then open applyMerge in h2:                                               R10 → R11
       t = []      : it starts with y, so y = b, against `h`                   R7, R9
       t = z :: u  : h2 now holds an `if`; split it:                           R12
                     it starts with m (against `hb`) or y (against `h`)        R7, R9
  5. One id, no id: `[a, b]` does not fit; `simp` closes both (for one id it
     needs the lemma of R6):                                                   R13
-/
-- BEGIN SPEC
theorem no_pair_left (a b m : Nat) (ha : m ≠ a) (hb : m ≠ b) (ids : List Nat) :
    ¬ [a, b] <:+: applyMerge a b m ids :=
-- END SPEC
  by
    fun_induction applyMerge a b m ids with
    | case1 x y t h ih =>
      rw [List.infix_cons_iff, List.cons_prefix_cons]
      rintro (⟨h1, _⟩ | h2)
      · exact ha h1.symm
      · exact ih h2
    | case2 x y t h ih =>
      rw [List.infix_cons_iff, List.cons_prefix_cons]
      rintro (⟨h1, h2⟩ | h2)
      · -- WHY: applyMerge reads two ids, so it only unfolds on `y :: t` once `t` is split.
        cases t with
        | nil =>
          rw [applyMerge, List.cons_prefix_cons] at h2
          exact h ⟨h1.symm, h2.1.symm⟩
        | cons z u =>
          rw [applyMerge] at h2
          split at h2 <;> rw [List.cons_prefix_cons] at h2
          · exact hb h2.1.symm
          · exact h ⟨h1.symm, h2.1.symm⟩
      · exact ih h2
    | case3 x => simp [List.infix_cons_iff]
    | case4 => simp

/- SKELETON · encode_round_trip
  Use the two theorems `merge_preserves_decode` and `decode_bytes`.
  1. An induction on `rules` for the statement as it stands gets stuck: after
     one pass the start list is no longer `text.map UInt8.toNat`. So first
     prove, with `have key`, that the whole fold keeps `decode` for EVERY
     start list `ids`:                                                         R14
       []       : introduce ids; both sides are the same text                  rfl
       r :: rs  : introduce ids; run the first pass                            R15
                    goal: decode vocab (List.foldl (fun …) (applyMerge r.a r.b r.m ids) rs)
                            = decode vocab ids
                  use the IH; it wants the rules in rs to be good              R16
                    goal: decode vocab (applyMerge r.a r.b r.m ids) = decode vocab ids
                  then merge_preserves_decode; it wants r to be good           R16
  2. Unfold `encode`, rewrite with key, finish with `decode_bytes`:            R1, rw [key]
-/
-- BEGIN SPEC
theorem encode_round_trip (vocab : Nat → List UInt8) (rules : List Rule)
    (hbyte : ∀ c : UInt8, vocab c.toNat = [c])
    (hrules : ∀ r ∈ rules, vocab r.m = vocab r.a ++ vocab r.b) (text : List UInt8) :
    decode vocab (encode rules text) = text :=
-- END SPEC
  by
    have key : ∀ ids, decode vocab (rules.foldl (fun ids r => applyMerge r.a r.b r.m ids) ids)
        = decode vocab ids := by
      induction rules with
      | nil => intro ids; rfl
      | cons r rs ih =>
        intro ids
        rw [List.foldl_cons, ih (fun r' h => hrules r' (List.mem_cons_of_mem _ h))]
        exact merge_preserves_decode vocab _ _ _ (hrules r List.mem_cons_self) ids
    unfold encode
    rw [key, decode_bytes vocab hbyte]

end M413

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1), (2): induct with `fun_induction applyMerge a b m ids` (R2), not `induction ids`: its IH is about
    the list each recursive call really gets. (2), keep case: the id after `x` in the output is `y` or
    `m`, never anything else. (3): a fold needs a statement about every start list (R14).
H2. (1): in the merge case `obtain ⟨rfl, rfl⟩ := h`, then `simp only [List.flatMap_cons]` (R3, R4).
    (2): in both `::` cases `rw [List.infix_cons_iff, List.cons_prefix_cons]` (R6, R7), then
    `rintro (⟨h1, h2⟩ | h2)` (R8). In the keep case `cases t` (R10), then `rw [applyMerge] at h2` (R11).
    (3): `have key : ∀ ids, decode vocab (rules.foldl (fun ids r => applyMerge r.a r.b r.m ids) ids)
    = decode vocab ids`, by `induction rules`.
H3. (1): merge case ends with `rw [ih, hm, List.append_assoc]`; keep case is
    `simp only [List.flatMap_cons, ih]`.
    (2): keep case, `t = []`: `rw [applyMerge, List.cons_prefix_cons] at h2`; then `h2.1 : b = y` gives
    `exact h ⟨h1.symm, h2.1.symm⟩`. `t = z :: u`: `rw [applyMerge] at h2`, then
    `split at h2 <;> rw [List.cons_prefix_cons] at h2`; the first half has `h2.1 : b = m`, so
    `exact hb h2.1.symm`; the second has `h2.1 : b = y`, so it ends like `t = []`.
    Last two cases: `simp [List.infix_cons_iff]`, `simp`.
    (3): in `r :: rs`, `rw [List.foldl_cons, ih (fun r' h => hrules r' (List.mem_cons_of_mem _ h))]`, then
    `exact merge_preserves_decode vocab _ _ _ (hrules r List.mem_cons_self) ids`.
-/
