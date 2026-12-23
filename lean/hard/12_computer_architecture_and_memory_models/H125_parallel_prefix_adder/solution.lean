/- H125 | Parallel-prefix (Sklansky) carry network | 1-1.5 h | computer architecture, BitVec, BitVec.carry, prefix scan, associativity, well-founded recursion, functional induction, List.getLast?, List.getElem?, List.map_map, ofFnLE, milestones, batteries [R34]
GOAL
  `sk op xs` finds all prefixes of a list (`op` over the elements `0..k`, for every `k`) by halving it, `iscan` from left
  to right. Prove `sk op xs = iscan op xs` for associative `op`. Prove that the carry cell `gpOp` is associative, that
  `sk` with `gpOp` as `op` gives the carries `BitVec.carry i x y false` (`i ≤ w`) of `w`-bit words `x`, `y`, and that the
  adder `skSum x y` is `x + y`.
BANNED: bv_decide, grind, try?, adc, adc_spec, add_eq_adc
  (`adc` is the library's own ripple-carry adder; `adc_spec` and `add_eq_adc` are its correctness lemmas. The first
  three are automation that would do the steps for you.)

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Batteries.Data.BitVec

namespace H125

-- BEGIN SPEC
/-- Bit `i` generates a carry: both input bits are 1. `x.getLsbD i` is bit `i` of `x`; bit 0 is the least
significant, and bits at `i ≥ w` are `false`. -/
def g {w : Nat} (x y : BitVec w) (i : Nat) : Bool := x.getLsbD i && y.getLsbD i

/-- Bit `i` propagates the carry it receives: exactly one input bit is 1 (`^^` is xor). -/
def p {w : Nat} (x y : BitVec w) (i : Nat) : Bool := x.getLsbD i ^^ y.getLsbD i

/-- The sequential scan: element `k` of the result combines the elements `0, …, k` of the input with `op`.
For example `iscan op [a, b, c] = [a, op a b, op a (op b c)]`. -/
def iscan {α : Type} (op : α → α → α) : List α → List α
  | [] => []
  | a :: as => a :: (iscan op as).map (op a)

/-- One row of the network. `lo` and `hi` are the finished prefixes of the low and the high half. The last
prefix `t` of `lo` covers the whole low half: one `op` cell per element of `hi` puts it in front. -/
def joinHalves {α : Type} (op : α → α → α) (lo hi : List α) : List α :=
  match lo.getLast? with
  | none => hi
  | some t => lo ++ hi.map (op t)

/-- The Sklansky network: cut `xs` in the middle, solve both halves (in hardware, at the same time), then
join them with one row of cells. A list of length 0 or 1 is its own scan. -/
def sk {α : Type} (op : α → α → α) (xs : List α) : List α :=
  if _h : xs.length ≤ 1 then xs
  else joinHalves op (sk op (xs.take (xs.length / 2))) (sk op (xs.drop (xs.length / 2)))
termination_by xs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- The carry cell: `lo` and `hi` are the (generate, propagate) pairs of two neighbouring blocks of bits. The
joined block generates a carry when `hi` does, or when `lo` does and `hi` passes it on. It propagates a carry
when both blocks do. -/
def gpOp (lo hi : Bool × Bool) : Bool × Bool := (hi.1 || hi.2 && lo.1, hi.2 && lo.2)

/-- The input of the network: the pair (`g`, `p`) of every bit, bit 0 first. -/
def gpList {w : Nat} (x y : BitVec w) : List (Bool × Bool) :=
  (List.range w).map fun i => (g x y i, p x y i)

/-- The adder's carry into bit `i`. There is no carry in, so it is `false` at bit 0. At bit `i + 1` it is the
generate bit of the block `0..i`, read off the network's output (`getD` returns `(false, false)` past the end). -/
def skCarry {w : Nat} (x y : BitVec w) : Nat → Bool
  | 0 => false
  | i + 1 => ((sk gpOp (gpList x y)).getD i (false, false)).1

/-- The adder's sum word: `BitVec.ofFnLE f` is the word whose bit `i` is `f i`. -/
def skSum {w : Nat} (x y : BitVec w) : BitVec w :=
  BitVec.ofFnLE fun i => p x y i ^^ skCarry x y i
-- END SPEC

/- SKELETON · joinHalves_iscan   (milestone 1: used by `sk_eq_iscan`)
  One row of cells joins two finished scans. This is the only place where the network needs associativity.
  1. Induction on the low half `l`; `r` stays fixed. The empty case is `rfl`:                  R1
  2. Case cons. Move the `++` inside, unfold the scan of `a :: …` on both sides:              R2, R3 twice
     Then use the induction hypothesis from right to left: rw [← ih]
     Checkpoint: ⊢ joinHalves op (a :: List.map (op a) (iscan op as)) (iscan op r) =
                     a :: List.map (op a) (joinHalves op (iscan op as) (iscan op r))
  3. `joinHalves` asks for the last element of its first list. Split on `(iscan op as).getLast?`
     and keep the equation `h`:                                                               R4
       none     the scan of `as` is `[]`. Put that in the goal; both sides are then equal by `rfl`:   R5
       some t   the longer list ends in `op a t`. Prove this fact first:                      R6
                  hl : (a :: (iscan op as).map (op a)).getLast? = some (op a t)
                unfold `joinHalves` on both sides and let each `match` take its branch:       R7 (rw with hl, h)
                push the outer `map` through `++`, merge two `map`s into one:                 R2, R8
                Checkpoint: the sides differ in one place only, `op (op a t)` against `op a ∘ op t`.
                Prove that these two functions are equal, then rewrite with it:               R9
-/
-- MILESTONE (optional: change or delete)
theorem joinHalves_iscan {α : Type} (op : α → α → α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (l r : List α) :
    joinHalves op (iscan op l) (iscan op r) = iscan op (l ++ r) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, iscan, iscan]
    rw [← ih]
    cases h : (iscan op as).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      rw [h]
      rfl
    | some t =>
      have hl : (a :: (iscan op as).map (op a)).getLast? = some (op a t) := by
        rw [List.getLast?_cons, List.getLast?_map, h]
        rfl
      rw [joinHalves, joinHalves, hl, h]
      dsimp only
      rw [List.cons_append, List.map_append, List.map_map]
      -- WHY: `rw [assoc]` finds nothing here: `op (op a t)` has no second argument yet.
      have hf : op (op a t) = op a ∘ op t := by
        funext x
        exact assoc a t x
      rw [hf]

/- SKELETON · sk_eq_iscan
  `sk` does not recurse on the tail of the list but on its two halves, so `induction xs` gives the wrong
  hypothesis. Use the induction principle that Lean made from the recursion of `sk`:
  1. One case per branch of `sk`:                                                             R10
  2. case1, `h : xs.length ≤ 1`. Unfold `sk` once, take the `then` branch:                    R11
     Checkpoint: ⊢ xs = iscan op xs
     Split `xs` twice. `[]` and `[a]` are `rfl`; `a :: b :: bs` is too long:                  R12
  3. case2, `h : ¬xs.length ≤ 1`, with one hypothesis per half. Unfold, take the `else` branch,
     then use both hypotheses:                                                                R11, rw [ih1, ih2]
     Checkpoint: ⊢ joinHalves op (iscan op (List.take (xs.length / 2) xs))
                     (iscan op (List.drop (xs.length / 2) xs)) = iscan op xs
     Milestone 1, then glue the two halves together:                                          R13
-/
-- BEGIN SPEC
theorem sk_eq_iscan {α : Type} (op : α → α → α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (xs : List α) : sk op xs = iscan op xs :=
-- END SPEC
  by
    induction xs using sk.induct with
    | case1 xs h =>
      rw [sk, dif_pos h]
      cases xs with
      | nil => rfl
      | cons a as =>
        cases as with
        | nil => rfl
        | cons b bs =>
          rw [List.length_cons, List.length_cons] at h
          omega
    | case2 xs h ih1 ih2 =>
      rw [sk, dif_neg h, ih1, ih2]
      rw [joinHalves_iscan op assoc, List.take_append_drop]

/- SKELETON · gpOp_assoc   (used by milestone 4 and by `skCarry_eq`)
  Three pairs of Bools are six Bools. There are only 64 cases.
  1. Take the three pairs apart:                                                              R14 three times
  2. Check all cases:                                                                         R15
-/
-- BEGIN SPEC
theorem gpOp_assoc (a b c : Bool × Bool) : gpOp (gpOp a b) c = gpOp a (gpOp b c) :=
-- END SPEC
  by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    decide +revert

/- SKELETON · iscan_succ   (milestone 2: used by milestone 4)
  `iscan` is defined from the front, but a carry grows at the end. This milestone reads the scan from left to
  right: the next prefix is the current prefix `a` combined with the next input `b`.
  `xs[i]?` is `some` element `i`, or `none` past the end.
  1. Induction on `xs`, for all `i` and `a` at once:                                          R16
  2. Case nil: `hb` says that the empty list has an element:                                  R17
  3. Case cons, list `c :: cs`. Unfold the scan in `ha` and in the goal, step over `c` in `hb` and in
     the goal, then take the `map` out of the goal's `[·]?`:                                  R3, R18, R19
     Checkpoint: ha : (c :: List.map (op c) (iscan op cs))[i]? = some a,  hb : cs[i]? = some b
                 ⊢ Option.map (op c) (iscan op cs)[i]? = some (op a b)
     Split on `i`: cases i with
  4.   zero: `ha` says that `a` is `c`:                                                         R18, R17
         Split `cs`. For `[]`, `hb` is impossible. For `d :: ds`, `hb` says that `d` is `b`:    R12, R17; R18, R17
           Checkpoint: ⊢ Option.map (op c) (iscan op (b :: ds))[0]? = some (op c b)
         Both sides compute to the same value: `rfl`.
  5.   succ i: turn `ha` into a statement about the scan of `cs`:                             R18, R19, R20
           Checkpoint: h1 : (iscan op cs)[i]? = some a',  h2 : op c a' = a
         `ih` at `i` and `a'`, evaluate the `Option.map`, replace `a`, regroup:               R21, assoc
-/
-- MILESTONE (optional: change or delete)
theorem iscan_succ {α : Type} (op : α → α → α) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (xs : List α) (i : Nat) (a b : α) (ha : (iscan op xs)[i]? = some a) (hb : xs[i + 1]? = some b) :
    (iscan op xs)[i + 1]? = some (op a b) := by
  induction xs generalizing i a with
  | nil => cases hb
  | cons c cs ih =>
    rw [iscan] at ha ⊢
    rw [List.getElem?_cons_succ] at hb ⊢
    rw [List.getElem?_map]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero] at ha
      cases ha
      cases cs with
      | nil => cases hb
      | cons d ds =>
        rw [List.getElem?_cons_zero] at hb
        cases hb
        rfl
    | succ i =>
      rw [List.getElem?_cons_succ, List.getElem?_map] at ha
      rw [Option.map_eq_some_iff] at ha
      obtain ⟨a', h1, h2⟩ := ha
      rw [ih i a' h1 hb, Option.map_some, ← h2, assoc]

/- SKELETON · gpList_get   (milestone 3: used by milestone 4)
  1. Unfold `gpList`, take the `map` out of the `[·]?`, read element `i` of the range:         R3, R19, R22
     Checkpoint: ⊢ Option.map (fun i => (g x y i, p x y i)) (some i) = some (g x y i, p x y i)
     Finish with `rfl`.
-/
-- MILESTONE (optional: change or delete)
theorem gpList_get {w : Nat} (x y : BitVec w) (i : Nat) (h : i < w) :
    (gpList x y)[i]? = some (g x y i, p x y i) := by
  rw [gpList, List.getElem?_map, List.getElem?_range h]
  rfl

/- SKELETON · iscan_gp_carry   (milestone 4: used by `skCarry_eq`)
  Prefix `i` of the scan is the pair of the block `0..i`. Its generate bit is the carry into bit `i + 1`. Its
  propagate bit `q` does not matter, so the statement only says that there is one.
  1. BEFORE the induction, bring the library's carry into the form of the cell `gpOp`:
       hc : ∀ j, BitVec.carry (j + 1) x y false = (g x y j || p x y j && BitVec.carry j x y false)
     proof: the library's carry at `j + 1`, unfold `g` and `p`, split on both input bits:      R23, R3, R24 twice
  2. Induction on `i`. `h : i < w` moves into `ih` by itself:                                 induction i with
  3. Case zero. The first element of a scan is the first element of its input. Prove it first:  R25
       h0 : (iscan gpOp (gpList x y))[0]? = (gpList x y)[0]?
     Then rw [h0], milestone 3, `hc`, and evaluate the carry into bit 0:                      R26
     Checkpoint: ⊢ ∃ q, some (g x y 0, p x y 0) = some (g x y 0, q)
     Give the `q`:                                                                            R27
  4. Case succ. Take `q` and its equation out of `ih`:                                        R28
     Milestone 2 (with `gpOp_assoc` and milestone 3) gives element `i + 1`; then use `hc` at `i + 1`.
     Checkpoint: ⊢ ∃ q_1, some (gpOp (BitVec.carry (i + 1) x y false, q) (g x y (i + 1), p x y (i + 1))) =
                     some (g x y (i + 1) || p x y (i + 1) && BitVec.carry (i + 1) x y false, q_1)
     (Lean calls the bound variable `q_1` because `q` is taken.) Once `gpOp` is computed, both sides have
     the same first component; `rfl` does that. The value of `q_1` can be left to Lean, `_`:  R27
-/
-- MILESTONE (optional: change or delete)
theorem iscan_gp_carry {w : Nat} (x y : BitVec w) (i : Nat) (h : i < w) :
    ∃ q, (iscan gpOp (gpList x y))[i]? = some (BitVec.carry (i + 1) x y false, q) := by
  have hc : ∀ j, BitVec.carry (j + 1) x y false = (g x y j || p x y j && BitVec.carry j x y false) := by
    intro j
    rw [BitVec.carry_succ, g, p]
    cases x.getLsbD j <;> cases y.getLsbD j <;> simp
  induction i with
  | zero =>
    have h0 : (iscan gpOp (gpList x y))[0]? = (gpList x y)[0]? := by
      cases gpList x y <;> rfl
    rw [h0, gpList_get x y 0 h, hc, BitVec.carry_zero, Bool.and_false, Bool.or_false]
    exact ⟨p x y 0, rfl⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    rw [iscan_succ gpOp gpOp_assoc _ i _ _ hq (gpList_get x y (i + 1) h), hc (i + 1)]
    exact ⟨_, rfl⟩

/- SKELETON · skCarry_eq
  No induction: split on `i` (cases i with).
  1. zero: unfold `skCarry`; both sides are `false`:                                          R3, R26
  2. succ i: here `h : i + 1 ≤ w`, which Lean accepts as a proof of `i < w`.
     Take `q` and its equation `hq` out of milestone 4:                                       R28
     Unfold `skCarry`, replace the network by the scan (first theorem, with `gpOp_assoc`), and
     write `getD` with `[·]?`:                                                                R3, R29
     Checkpoint: ⊢ ((iscan gpOp (gpList x y))[i]?.getD (false, false)).fst = BitVec.carry (i + 1) x y false
     Rewrite with `hq`. `rw` does not close what is left; write `rfl` on its own line:
     Checkpoint: ⊢ ((some (BitVec.carry (i + 1) x y false, q)).getD (false, false)).fst =
                     BitVec.carry (i + 1) x y false
-/
-- BEGIN SPEC
theorem skCarry_eq {w : Nat} (x y : BitVec w) (i : Nat) (h : i ≤ w) :
    skCarry x y i = BitVec.carry i x y false :=
-- END SPEC
  by
    cases i with
    | zero => rw [skCarry, BitVec.carry_zero]
    | succ i =>
      obtain ⟨q, hq⟩ := iscan_gp_carry x y i h
      rw [skCarry, sk_eq_iscan gpOp gpOp_assoc, List.getD_eq_getElem?_getD]
      rw [hq]
      rfl

/- SKELETON · skSum_eq_add
  1. Equal words → equal bits below `w`; name the index and its bound:                        R30
  2. Left side: unfold `skSum`, read bit `i` of `ofFnLE`, drop the `if`:                      R3, R31, R11
     Checkpoint: ⊢ (p x y ↑⟨i, hi⟩ ^^ skCarry x y ↑⟨i, hi⟩) = (x + y).getLsbD i
     `↑⟨i, hi⟩` is `i`. `rw` sees through it, so leave it.
  3. Replace `skCarry` by the library's carry (`skCarry_eq`; it wants `i ≤ w`: `Nat.le_of_lt hi`).
     Right side: bit `i` of a sum. Then unfold `p`:                                           R32, R3
  4. Both sides are the same three-way xor, grouped differently:                              R33
-/
-- BEGIN SPEC
theorem skSum_eq_add {w : Nat} (x y : BitVec w) : skSum x y = x + y :=
-- END SPEC
  by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [skSum, BitVec.getLsbD_ofFnLE, dif_pos hi]
    rw [skCarry_eq x y i (Nat.le_of_lt hi), BitVec.getLsbD_add hi, p]
    rw [Bool.xor_assoc]

end H125

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The network and the scan apply `op` to the same elements in the same order, only grouped differently: that
    is what associativity is for. So first show that one row of cells joins two scans (milestone 1), then
    follow the recursion of `sk`. For the carries, forget the network: work with the scan, and show that its
    prefix `i + 1` comes from prefix `i` by one `gpOp`, as the carry into `i + 2` comes from the carry into `i + 1`.
H2. Milestone 1: induction on `l`, then R4 on `(iscan op as).getLast?`; the last step is
    `op (op a t) = op a ∘ op t` (R9). `sk_eq_iscan`: `induction xs using sk.induct with` (R10); case2 is one
    `rw` that ends with milestone 1 and R13. Milestone 2: `induction xs generalizing i a with` (R16); in the
    succ case, R20 on `ha` gives the prefix `a'` of the shorter list that `ih` wants. Milestone 4: with `hc`
    proved first, the succ case is `iscan_succ` applied to `hq` and to `gpList_get`. `skCarry_eq`: milestone 4
    speaks about the scan, so replace `sk` by `iscan` before you use it.
H3. Milestone 1, case some, after `hl`: `rw [joinHalves, joinHalves, hl, h]`, `dsimp only`,
    `rw [List.cons_append, List.map_append, List.map_map]`, then `hf : op (op a t) = op a ∘ op t` by
    `funext x; exact assoc a t x`. `sk_eq_iscan`, case2:
    `rw [sk, dif_neg h, ih1, ih2, joinHalves_iscan op assoc, List.take_append_drop]`.
    Milestone 2, end of succ: `rw [ih i a' h1 hb, Option.map_some, ← h2, assoc]`.
    Milestone 4, succ: `rw [iscan_succ gpOp gpOp_assoc _ i _ _ hq (gpList_get x y (i + 1) h), hc (i + 1)]`,
    then `exact ⟨_, rfl⟩`. `skCarry_eq`, succ:
    `rw [skCarry, sk_eq_iscan gpOp gpOp_assoc, List.getD_eq_getElem?_getD, hq]`, then `rfl`.
    `skSum_eq_add`: `rw [skSum, BitVec.getLsbD_ofFnLE, dif_pos hi, skCarry_eq x y i (Nat.le_of_lt hi),
    BitVec.getLsbD_add hi, p, Bool.xor_assoc]`.
-/
