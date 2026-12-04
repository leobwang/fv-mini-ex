// M119 | Instruction decode round trip | 15-20 min | bv16 shift and mask, bit-field extraction, Option datatype, datatype construction from fields, per-constructor lemmas, out of resource, computer architecture
// GOAL
//   A toy 16-bit ISA (not a subset of a real ISA such as RV32I: four instructions, sixteen
//   registers) packs an instruction into a word w (a bv16, a 16-bit bitvector). Bits [15:12] hold the opcode (1 Add,
//   2 Sub, 3 Addi, 4 Beq), [11:8] rd (for Beq: the branch offset off), [7:4] rs1, and [3:0] rs2
//   (for Addi: the immediate imm). Fields are bv16 values. WF(i) ("well formed") says every field
//   of i is below 16, so it fits in its 4 bits. Encode is frozen and ghost (code cannot call it).
//   Implement Decode: Some(instruction) for opcodes 1-4, None for opcode 0 and 5-15. Then prove
//   RoundTrip (decoding the encoding of a WF instruction gives it back) and NoJunk (a word that
//   decodes to i is exactly Encode(i), and i is WF). Together they say that Decode accepts
//   exactly the encodings. `as` is banned outside the spec: fields come from shifts and masks.
// BANNED: as
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Instr =
  | Add(rd: bv16, rs1: bv16, rs2: bv16)
  | Sub(rd: bv16, rs1: bv16, rs2: bv16)
  | Addi(rd: bv16, rs1: bv16, imm: bv16)
  | Beq(rs1: bv16, rs2: bv16, off: bv16)

ghost predicate WF(i: Instr) {
  match i
  case Add(rd, rs1, rs2) => rd < 16 && rs1 < 16 && rs2 < 16
  case Sub(rd, rs1, rs2) => rd < 16 && rs1 < 16 && rs2 < 16
  case Addi(rd, rs1, imm) => rd < 16 && rs1 < 16 && imm < 16
  case Beq(rs1, rs2, off) => rs1 < 16 && rs2 < 16 && off < 16
}

ghost function Encode(i: Instr): bv16 {
  match i
  case Add(rd, rs1, rs2) => (1 << 12) | (rd << 8) | (rs1 << 4) | rs2
  case Sub(rd, rs1, rs2) => (2 << 12) | (rd << 8) | (rs1 << 4) | rs2
  case Addi(rd, rs1, imm) => (3 << 12) | (rd << 8) | (rs1 << 4) | imm
  case Beq(rs1, rs2, off) => (4 << 12) | (off << 8) | (rs1 << 4) | rs2
}
// END SPEC

/* SKELETON · Decode
  1. Cut w into its four fields. The opcode is the top 4 bits: shift them down, and nothing is
     left above them. Every other field is a shift down, then a mask that keeps 4 bits.
     Parenthesise every shift.                                                                 R1
  2. For opcodes 1–4, build the instruction from the fields, in the order of the constructor's
     parameters. Check each field's bit position against Encode, arm by arm: a constructor's
     parameter order is not always the order of its fields in the word.                       R1, R2
  3. Every other opcode decodes to None.
  Checkpoints. Decode is tested only through the two lemmas, and a wrong Decode already shows
  while their bodies are still empty. The stub's None: "a postcondition could not be proved on
  this return path" at RoundTrip's ensures. Beq built from the fields in bit order: the same
  error at RoundTrip and at NoJunk. Opcodes 5–15 also accepted: the same error at NoJunk. Such
  an error is a real counterexample: fix Decode. Only a correct Decode leaves both empty lemmas
  "Verification out of resource" (the cue to split them, below); out of resource on its own
  says nothing about Decode, right or wrong. With the split lemmas in place the errors move to
  the helpers. Decode still None: four errors, one at the ensures of each RoundTrip helper. The
  4-bit field [11:8] taken without its mask: every helper of both lemmas (8 errors). One arm with
  its fields in the wrong parameter order: the two helpers of that opcode only. Opcodes 5–15
  also accepted: one error, at the NoJunk helper of the opcode they decode to. A shift without
  parentheses, `w >> 8 & 0xF`: rejected before verification with two errors, "first argument to
  & must be of a bitvector type (instead got int)" and "second argument to & must be of a
  bitvector type (instead got int)". Try each one on a copy with `tools/check-file <copy>`.
*/

// BEGIN SPEC
function Decode(w: bv16): Option<Instr>
// END SPEC
{
  var op, a, b, c := w >> 12, (w >> 8) & 0xF, (w >> 4) & 0xF, w & 0xF;
  if op == 1 then Some(Add(a, b, c))
  else if op == 2 then Some(Sub(a, b, c))
  else if op == 3 then Some(Addi(a, b, c))
  // WHY: Beq keeps its offset in the rd slot [11:8], but off is its LAST parameter.
  else if op == 4 then Some(Beq(b, c, a))
  else None
}

/* SKELETON · RoundTrip
  1. An empty body is out of resource: one query holds all four opcodes, each with three 16-bit
     fields. Split it by constructor: `match i`, one arm per instruction.                     R3
  2. Per opcode, a helper lemma stated over the three field values (not over i): its requires
     are that opcode's bounds from WF, its ensures is RoundTrip's ensures with the constructor
     written out, Decode(Encode(C(..))) == Some(C(..)). Its body stays empty: one opcode with
     plain bitvector variables is a small query.                                              R2, R3
  3. Each arm of the match calls its helper.                                                  R3
  Checkpoints (with Decode right). Empty body: "Verification out of resource (RoundTrip)". The
  match with empty arms (no helper calls): the same. Only the Beq arm left empty: the same. A helper whose requires lacks one bound (no rd < 16): "a
  postcondition could not be proved on this return path" at that helper's ensures.
*/

// BEGIN SPEC
lemma RoundTrip(i: Instr)
  requires WF(i)
  ensures Decode(Encode(i)) == Some(i)
// END SPEC
{
  match i
  case Add(rd, rs1, rs2) => RoundTripAdd(rd, rs1, rs2);
  case Sub(rd, rs1, rs2) => RoundTripSub(rd, rs1, rs2);
  case Addi(rd, rs1, imm) => RoundTripAddi(rd, rs1, imm);
  case Beq(rs1, rs2, off) => RoundTripBeq(rs1, rs2, off);
}

lemma RoundTripAdd(rd: bv16, rs1: bv16, rs2: bv16)
  requires rd < 16 && rs1 < 16 && rs2 < 16
  ensures Decode(Encode(Add(rd, rs1, rs2))) == Some(Add(rd, rs1, rs2))
{
}

lemma RoundTripSub(rd: bv16, rs1: bv16, rs2: bv16)
  requires rd < 16 && rs1 < 16 && rs2 < 16
  ensures Decode(Encode(Sub(rd, rs1, rs2))) == Some(Sub(rd, rs1, rs2))
{
}

lemma RoundTripAddi(rd: bv16, rs1: bv16, imm: bv16)
  requires rd < 16 && rs1 < 16 && imm < 16
  ensures Decode(Encode(Addi(rd, rs1, imm))) == Some(Addi(rd, rs1, imm))
{
}

lemma RoundTripBeq(rs1: bv16, rs2: bv16, off: bv16)
  requires rs1 < 16 && rs2 < 16 && off < 16
  ensures Decode(Encode(Beq(rs1, rs2, off))) == Some(Beq(rs1, rs2, off))
{
}

/* SKELETON · NoJunk
  1. The same split as RoundTrip's, in the other direction: `match i`.                        R3
  2. Per opcode, a helper lemma over w and the three field values. Its requires is NoJunk's
     requires with the constructor written out, so that the decode result names the fields
     (R4); its ensures is NoJunk's ensures, also with the constructor written out. Empty body.  R3, R4, W1
  3. Each arm of the match calls its helper with w.                                           R3
  Checkpoints (with Decode right). Empty body: "Verification out of resource (NoJunk)". The
  match with empty arms (no helper calls): the same.
*/

// BEGIN SPEC
lemma NoJunk(w: bv16, i: Instr)
  requires Decode(w) == Some(i)
  ensures WF(i) && Encode(i) == w
// END SPEC
{
  match i
  case Add(rd, rs1, rs2) => NoJunkAdd(w, rd, rs1, rs2);
  case Sub(rd, rs1, rs2) => NoJunkSub(w, rd, rs1, rs2);
  case Addi(rd, rs1, imm) => NoJunkAddi(w, rd, rs1, imm);
  case Beq(rs1, rs2, off) => NoJunkBeq(w, rs1, rs2, off);
}

lemma NoJunkAdd(w: bv16, rd: bv16, rs1: bv16, rs2: bv16)
  requires Decode(w) == Some(Add(rd, rs1, rs2))
  ensures WF(Add(rd, rs1, rs2)) && Encode(Add(rd, rs1, rs2)) == w
{
}

lemma NoJunkSub(w: bv16, rd: bv16, rs1: bv16, rs2: bv16)
  requires Decode(w) == Some(Sub(rd, rs1, rs2))
  ensures WF(Sub(rd, rs1, rs2)) && Encode(Sub(rd, rs1, rs2)) == w
{
}

lemma NoJunkAddi(w: bv16, rd: bv16, rs1: bv16, imm: bv16)
  requires Decode(w) == Some(Addi(rd, rs1, imm))
  ensures WF(Addi(rd, rs1, imm)) && Encode(Addi(rd, rs1, imm)) == w
{
}

lemma NoJunkBeq(w: bv16, rs1: bv16, rs2: bv16, off: bv16)
  requires Decode(w) == Some(Beq(rs1, rs2, off))
  ensures WF(Beq(rs1, rs2, off)) && Encode(Beq(rs1, rs2, off)) == w
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Decode: one shift and mask per field (R1), then compare each arm's fields with Encode,
    above all Beq's. The lemmas: an empty body runs out of resource; split them by constructor,
    as R3 does for the guide's 32-bit Mem format.
H2. RoundTrip: `match i`, and per opcode a lemma over the three fields with WF's bounds as
    requires (like R3_LdBack). NoJunk: the same match, and per opcode a lemma whose requires is
    Decode(w) == Some(C(..)) with the fields named (R4), and whose ensures says WF and Encode == w.
H3. var op, a, b, c := w >> 12, (w >> 8) & 0xF, (w >> 4) & 0xF, w & 0xF;  then op == 4 gives
    Some(Beq(b, c, a)) (off is the field at [11:8]). Helpers for Add (the others alike):
      lemma RoundTripAdd(rd: bv16, rs1: bv16, rs2: bv16) requires rd < 16 && rs1 < 16 && rs2 < 16
        ensures Decode(Encode(Add(rd, rs1, rs2))) == Some(Add(rd, rs1, rs2)) { }
      lemma NoJunkAdd(w: bv16, rd: bv16, rs1: bv16, rs2: bv16) requires Decode(w) == Some(Add(rd, rs1, rs2))
        ensures WF(Add(rd, rs1, rs2)) && Encode(Add(rd, rs1, rs2)) == w { }
    and in RoundTrip: match i case Add(rd, rs1, rs2) => RoundTripAdd(rd, rs1, rs2); case …
*/
