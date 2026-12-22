/- M410 | LEB128 varint codec | 15-20 min | UInt8, List, Option, well-founded recursion, div, mod, fun_induction, generalizing, omega [R31]
GOAL
  Unsigned LEB128 (the variable-length integers of WebAssembly, DWARF and protobuf) writes a number in
  base 128, lowest digit first, one digit per byte. A byte is a number from 0 to 255 (`UInt8`). The last
  byte is its digit; every earlier byte is its digit + 128 (the +128 says "more bytes follow").
  `encode x` writes `x`. `decode s` reads one number from the front of `s`: `some (x, n)` is the number
  and how many bytes it took, `none` is a rejected input. Prove that `decode` reads back what `encode`
  wrote, whatever follows it, and that `decode` accepts nothing else: no padding, no cut-off input.
  (This is the strict, or canonical, decoder: real decoders of these formats often accept some padding.)
BANNED: grind, try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M410

-- BEGIN SPEC
/-- The bytes of `x`: base-128 digits, lowest first, with 128 added to every byte but the last. -/
def encode (x : Nat) : List UInt8 :=
  if x < 128 then [UInt8.ofNat x] else UInt8.ofNat (x % 128 + 128) :: encode (x / 128)
termination_by x

/-- Read one number from the front: its value and the number of bytes read, or `none`. -/
def decode : List UInt8 → Option (Nat × Nat)
  | [] => none                                    -- the input ends inside a number
  | b :: s =>
    if b < 128 then some (b.toNat, 1)             -- the last byte
    else match decode s with                      -- the higher digits
      | some (x, n) => if x = 0 then none         -- padding: `b` should have been the last byte
                       else some (b.toNat - 128 + 128 * x, n + 1)
      | none => none

theorem encode_300 : encode 300 = [0xAC, 0x02] := by simp [encode]
theorem decode_padded : decode [0x80, 0x00] = none := by decide
theorem decode_cut_off : decode [0x80] = none := by decide
-- END SPEC

/- SKELETON · decode_encode
  1. Induction that follows the recursion of `encode x`: two cases, one per branch of its `if`.    R1
  2. case1 (`h : x < 128`, one byte):
       hv : (UInt8.ofNat x).toNat = x             the byte holds `x` unchanged                     R2, omega
       hb : UInt8.ofNat x < 128                   so `decode` stops at this byte                   R3 → rw [hv] → R4, h
       run `decode` on the first byte with `hb` and `hv`; count the bytes written                  R5, R6, R14
  3. case2 (`h : ¬x < 128`, a byte with +128, then `encode (x / 128)`):
       hv, hb : the same two facts about the byte `UInt8.ofNat (x % 128 + 128)`; now `hb` is a `¬`  as in 2
       h0 : x / 128 ≠ 0                           so `decode` sees no padding                      omega
       run `decode` on the first byte, with `ih` for its call on the rest                          R5, R6, R14
       the value left in the goal is the lowest digit plus 128 times the rest: it is `x`           R7
-/
-- BEGIN SPEC
theorem decode_encode (x : Nat) (rest : List UInt8) :
    decode (encode x ++ rest) = some (x, (encode x).length) :=
-- END SPEC
  by
    fun_induction encode x with
    | case1 x h =>
      have hv : (UInt8.ofNat x).toNat = x := by rw [UInt8.toNat_ofNat']; omega
      have hb : UInt8.ofNat x < 128 := by rw [UInt8.lt_iff_toNat_lt, hv]; simp [h]
      simp only [List.cons_append, decode, if_pos hb, hv, List.length_singleton]
    | case2 x h ih =>
      have hv : (UInt8.ofNat (x % 128 + 128)).toNat = x % 128 + 128 := by
        rw [UInt8.toNat_ofNat']; omega
      have hb : ¬UInt8.ofNat (x % 128 + 128) < 128 := by rw [UInt8.lt_iff_toNat_lt, hv]; simp
      have h0 : ¬x / 128 = 0 := by omega
      simp only [List.cons_append, decode, if_neg hb, ih, if_neg h0, hv, List.length_cons]
      have e : x % 128 + 128 - 128 + 128 * (x / 128) = x := by omega
      rw [e]

/- SKELETON · decode_sound
  1. Induction that follows the recursion of `decode s`. The recursive call returns another number and
     another count than `x` and `n`, so the hypothesis must hold for all of them. Five cases.         R8
  2. case1, case3, case5 (`decode` returned `none`): `h` is impossible.                               R9
  3. case2 (the last byte) and case4 (a byte with +128): read `x` and `n` off `h`, substitute.        R9 → R10
     Turn `hb`, the test on the byte, into a fact about the number `b.toNat`.                         R3, R4
  4. case2: one unfolding of `encode`; `simp` then closes both halves.                                R11 → simp
  5. case4, where the recursive call returned `(y, m)`:
       the hypothesis at `y` and `m`: what `encode y` is                                              R10
       b.toNat < 2 ^ 8                                                                                R13
       with v := b.toNat - 128 + 128 * y, three facts about `v`:                                      R7
         ¬v < 128          `encode v` has more than one byte (this needs `¬y = 0`)
         v / 128 = y       its later bytes are those of `encode y`
         v % 128 + 128 = b.toNat      its first byte is `b`
       one unfolding of `encode`, then these facts                                                    R11, rw, R12
       take the first byte out of `take` and `length`, and use the hypothesis                         R14, rw
       both halves of the `∧` are now `a = a`; `rw` does not close an `∧`                             R10 (`exact`)
-/
-- BEGIN SPEC
theorem decode_sound (s : List UInt8) (x n : Nat) (h : decode s = some (x, n)) :
    s.take n = encode x ∧ n = (encode x).length :=
-- END SPEC
  by
    fun_induction decode s generalizing x n with
    | case1 | case3 | case5 => simp at h
    | case2 b s hb =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      rw [UInt8.lt_iff_toNat_lt] at hb
      simp at hb
      rw [encode, if_pos hb]
      simp
    | case4 b s hb y m hd hy ih =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih y m hd
      rw [UInt8.lt_iff_toNat_lt] at hb
      simp at hb
      have hlt := b.toNat_lt
      -- WHY: `hy : ¬y = 0`, the padding test, is what makes the value at least 128.
      have e1 : ¬b.toNat - 128 + 128 * y < 128 := by omega
      have e2 : (b.toNat - 128 + 128 * y) / 128 = y := by omega
      have e3 : (b.toNat - 128 + 128 * y) % 128 + 128 = b.toNat := by omega
      rw [encode, if_neg e1, e2, e3, UInt8.ofNat_toNat]
      rw [List.take_succ_cons, List.length_cons, h1, ← h2]
      exact ⟨rfl, rfl⟩

end M410

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both proofs follow a recursion: `encode` in the first (R1), `decode` in the second (R8). `omega` does
    all the arithmetic, but it knows nothing about `UInt8`: first turn every fact about a byte into one
    about its `toNat` (R2, R3, R4, R13).
H2. decode_encode: before you unfold `decode`, prove which way each of its two tests goes: `byte < 128`
    and, in case2, `x / 128 = 0`. Then one `simp only` with those facts and `ih` runs it (R6).
    decode_sound: never give `encode` to `simp` (it loops); `rw [encode, if_neg …]` unfolds it once (R11).
    In case4, `b.toNat` is between 128 and 255 and `y` is not 0; that is all `omega` needs (R7).
H3. decode_encode, case2: `have hv : (UInt8.ofNat (x % 128 + 128)).toNat = x % 128 + 128`, then
    `simp only [List.cons_append, decode, if_neg hb, ih, if_neg h0, hv, List.length_cons]`, then
    `have e : x % 128 + 128 - 128 + 128 * (x / 128) = x := by omega`.
    decode_sound: `fun_induction decode s generalizing x n`; in case4 `obtain ⟨h1, h2⟩ := ih y m hd`, the
    three facts e1, e2, e3 by `omega`, then `rw [encode, if_neg e1, e2, e3, UInt8.ofNat_toNat]` and
    `rw [List.take_succ_cons, List.length_cons, h1, ← h2]`. Both halves are now `rfl`: `exact ⟨rfl, rfl⟩`.
-/
