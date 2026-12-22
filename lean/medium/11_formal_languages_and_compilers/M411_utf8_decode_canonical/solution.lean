/- M411 | UTF-8: the decoder accepts only shortest forms | 15-20 min | UInt8, Option, nested if and match, repeat' split, injEq, omega with / and %, UInt8.toNat [R30]
GOAL
  UTF-8 (RFC 3629) writes a Unicode *scalar value*, a number up to 0x10FFFF outside the *surrogate* range
  0xD800–0xDFFF, as 1 to 4 bytes. `encode` writes the shortest form; `decode` reads one character from the
  front of a byte list by the RFC's byte table and returns the number and how many bytes it read, or `none`
  (malformed input). Prove that whatever `decode` accepts is the shortest form of a scalar value, and that
  `decode` reads back every encoded scalar value, whatever bytes follow it.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M411

-- BEGIN SPEC
/-- `cp` is a Unicode scalar value: in range, and not a surrogate. -/
def IsScalar (cp : Nat) : Prop := cp ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)

/-- The shortest form of `cp`. The first byte carries the high bits of `cp`, and each later byte
6 more bits on top of 0x80. -/
def encode (cp : Nat) : List UInt8 :=
  if cp < 0x80 then [.ofNat cp]
  else if cp < 0x800 then [.ofNat (0xC0 + cp / 64), .ofNat (0x80 + cp % 64)]
  else if cp < 0x10000 then
    [.ofNat (0xE0 + cp / 4096), .ofNat (0x80 + cp / 64 % 64), .ofNat (0x80 + cp % 64)]
  else
    [.ofNat (0xF0 + cp / 262144), .ofNat (0x80 + cp / 4096 % 64), .ofNat (0x80 + cp / 64 % 64),
     .ofNat (0x80 + cp % 64)]

/-- `x` is a continuation byte: any byte of a character after the first. -/
abbrev Cont (x : UInt8) : Prop := 0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF

/-- `x` may be the second byte after the first byte `lead`. Four lead bytes narrow the range. -/
abbrev SecondOk (lead x : UInt8) : Prop :=
  Cont x ∧ (lead.toNat = 0xE0 → 0xA0 ≤ x.toNat) ∧ (lead.toNat = 0xED → x.toNat ≤ 0x9F) ∧
  (lead.toNat = 0xF0 → 0x90 ≤ x.toNat) ∧ (lead.toNat = 0xF4 → x.toNat ≤ 0x8F)

/-- Read one character from the front: `some (code point, number of bytes read)`, or `none`. -/
def decode : List UInt8 → Option (Nat × Nat)
  | [] => none
  | a :: t =>
    if a.toNat ≤ 0x7F then some (a.toNat, 1)
    else if 0xC2 ≤ a.toNat ∧ a.toNat ≤ 0xDF then
      match t with
      | b :: _ => if Cont b then some ((a.toNat - 0xC0) * 64 + (b.toNat - 0x80), 2) else none
      | _ => none
    else if 0xE0 ≤ a.toNat ∧ a.toNat ≤ 0xEF then
      match t with
      | b :: c :: _ =>
        if SecondOk a b ∧ Cont c then
          some ((a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80), 3)
        else none
      | _ => none
    else if 0xF0 ≤ a.toNat ∧ a.toNat ≤ 0xF4 then
      match t with
      | b :: c :: d :: _ =>
        if SecondOk a b ∧ Cont c ∧ Cont d then
          some ((a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 + (c.toNat - 0x80) * 64
            + (d.toNat - 0x80), 4)
        else none
      | _ => none
    else none
-- END SPEC

/- SKELETON · decode_sound
  Run every step on all goals at once (`all_goals`): no case needs a proof of its own.
  1. Open `decode` in `h` and follow every branch. You get 12 goals:                   R1 → R3
  2. Read `h` in each goal. In 8 goals it says `none = some _`, and they close.
     4 goals are left, one per number of bytes; `h` gives `cp` and `n`:                R4
  3. Put those values in place of `cp` and `n` everywhere:                             R5
  4. Prove the first two conjuncts on the spot (open `IsScalar` for the first):        R6 with R1, R14
  5. The third conjunct. Left side: compute `take`:                                    R7
     Right side: open `encode` and follow every branch. You get 16 goals, 4 for each
     number of bytes, and 3 of those 4 have hypotheses that contradict each other:     R1 → R3
  6. Equation of byte lists → equations of bytes → equations of numbers:               R8 → R12 → R13
  7. The byte ranges of the table decide every goal, the impossible ones too:          R14
-/
-- BEGIN SPEC
theorem decode_sound (bs : List UInt8) (cp n : Nat) (h : decode bs = some (cp, n)) :
    IsScalar cp ∧ n ≤ bs.length ∧ bs.take n = encode cp :=
-- END SPEC
  by
    unfold decode at h
    repeat' split at h
    all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals refine ⟨by unfold IsScalar; omega, by simp, ?_⟩
    all_goals simp only [List.take_succ_cons, List.take_zero]
    all_goals unfold encode
    all_goals repeat' split
    all_goals simp only [List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat', and_true]
    all_goals omega

/- SKELETON · decode_encode
  Again every step runs on all goals.
  1. Open `IsScalar` in `h`: the arithmetic at the end needs its bounds:               R1
  2. Which function do you open first? `decode` needs to see the first bytes of its
     input, and so far they are hidden in `encode cp`. Open that one and follow its
     branches. You get 4 goals:                                                        R1 → R3
  3. Bring the bytes to the front of the input, and compute the length:                R9, R10
  4. Now `decode` can run on the visible bytes. In the same `simp only`, turn each
     `(UInt8.ofNat _).toNat` into a number. Some of them sit inside `Cont` and
     `SecondOk`; what must the `simp only` list contain to reach them?                 R11 with R13 (W3)
  5. Follow the branches of `decode`. Most of the 38 goals are impossible:             R3
  6. Equation of results → equations of numbers. Use the goal form of R4, which also
     has `and_true`. 22 goals become `False`; keep them for the last step:             R4 on the goal
  7. Arithmetic, or conditions that contradict each other:                             R14
-/
-- BEGIN SPEC
theorem decode_encode (cp : Nat) (h : IsScalar cp) (rest : List UInt8) :
    decode (encode cp ++ rest) = some (cp, (encode cp).length) :=
-- END SPEC
  by
    unfold IsScalar at h
    unfold encode
    repeat' split
    all_goals simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    all_goals simp only [decode, Cont, SecondOk, UInt8.toNat_ofNat']
    all_goals repeat' split
    all_goals simp only [Option.some.injEq, Prod.mk.injEq, and_true, reduceCtorEq]
    all_goals omega

end M411

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing here is recursive, so there is no induction. Follow every branch of both functions; each branch
    leaves only statements about a few numbers with known bounds.
H2. Soundness: `unfold decode at h`, `repeat' split at h` (R1, R3), read `h` (R4, R5), and only then open
    `encode` in the goal and split again. Completeness: open and split `encode` first, then compute `decode`
    on the visible bytes (R9, R11). Do not try to pick the right branch by hand: let `omega` (R14) close
    the impossible ones.
H3. Soundness, last conjunct, once both sides are explicit lists:
      `all_goals simp only [List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat', and_true]`, then `omega`.
    Completeness, once the bytes are at the front:
      `all_goals simp only [decode, Cont, SecondOk, UInt8.toNat_ofNat']`, then `all_goals repeat' split`.
    Last: `all_goals simp only [Option.some.injEq, Prod.mk.injEq, and_true, reduceCtorEq]`, then `omega`.
-/
