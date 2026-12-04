// M086 | UTF-8: the decoder accepts only shortest forms | 15-20 min | byte newtype, Option of a tuple, div/mod helper lemma, out of resource [R30]
// GOAL
//   UTF-8 (RFC 3629, sections 3-4) writes a Unicode scalar value as 1 to 4 bytes. A scalar
//   (IsScalar(cp)) is an int cp in 0 .. 0x10FFFF outside the surrogates 0xD800 .. 0xDFFF; a byte
//   is an int in 0 .. 255. EncodeCp(cp) is the shortest form: 1 byte below 0x80, 2 below 0x800,
//   3 below 0x10000, else 4. The lead byte holds the high bits of cp, and each continuation byte
//   (Cont: 0x80 .. 0xBF) 6 more bits. DecodeOne(b) reads one character from the front of b by
//   the RFC's table of well-formed sequences (SecondOk narrows the second byte after the lead
//   bytes E0, ED, F0, F4) and returns Some((cp, n)), n the number of bytes read, or None. Both
//   are frozen. Prove two lemmas:
//     Canonical: whatever DecodeOne accepts is a scalar, and its n bytes are exactly
//       EncodeCp(cp). So the table alone rejects overlong forms, surrogates, values above
//       0x10FFFF, bad continuation bytes and truncated input.
//     Complete: EncodeCp(cp) followed by any bytes decodes to cp and reads |EncodeCp(cp)| bytes.
//   Nothing here is recursive. Both lemmas are arithmetic with / and %, where the verifier runs
//   out of resource unless you hand it the right facts. Banned: the attributes `resource_limit`,
//   `rlimit` and `timeLimitMultiplier`, because each raises the verifier's budget, and a helper
//   with Complete's statement, an empty body and a bigger budget would skip the lesson.
// BANNED: resource_limit, rlimit, timeLimitMultiplier
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment. R2 and R3: toggle the step, see the
//   error it fixes. R1 has probes only: what it changes is what is known inside a branch, which
//   has no step to toggle.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Canonical
  0. Outside the spec regions, write a helper lemma: for h >= 0 and 0 <= l < 64, dividing
     h * 64 + l by 64 gives h, with remainder l. Its body stays empty: the divisor is a
     literal, so the verifier proves it alone.                                                R2
  1. Branch on the number of bytes read, DecodeOne(b).value.1. Inside the branch for k bytes,
     DecodeOne's case for k bytes is the one that fired: b has k bytes, and that case's range
     tests hold.                                                                             R1
  2. The 4-byte case. Name the four digits of cp: the lead byte minus 0xF0, and each
     continuation byte minus 0x80. DecodeOne adds them up with the weights 262144, 4096, 64, 1;
     write that sum as layers instead, one layer per digit, each layer the previous one times
     64 plus the next digit. Call the helper once per layer.                                   R2
  3. Optional: the 3-byte case the same way, with three digits (lead byte minus 0xE0). The
     verifier manages it without the calls, which only make the proof cheaper. The 1- and
     2-byte cases need nothing.
  Checkpoints. An empty body: "Verification out of resource (Canonical)" at the lemma's name.
  The message never says which case or which ensures is too hard. Steps 0-3 without the
  4-byte calls: the same message. The 4-byte digits and calls written before the if: three
  "index out of range", at b[1], b[2] and b[3] (only b[0] is known to exist there), and "a
  precondition for this call could not be proved" at the first call (no digit is known to be
  below 64 there).
*/

// BEGIN SPEC
newtype byte = x: int | 0 <= x < 256

datatype Option<T> = None | Some(value: T)

predicate IsScalar(cp: int) { 0 <= cp <= 0x10FFFF && !(0xD800 <= cp <= 0xDFFF) }

predicate Cont(x: byte) { 0x80 <= x <= 0xBF }

predicate SecondOk(lead: byte, x: byte)
{
  if lead == 0xE0 then 0xA0 <= x <= 0xBF
  else if lead == 0xED then 0x80 <= x <= 0x9F
  else if lead == 0xF0 then 0x90 <= x <= 0xBF
  else if lead == 0xF4 then 0x80 <= x <= 0x8F
  else Cont(x)
}

function EncodeCp(cp: int): seq<byte>
  requires IsScalar(cp)
{
  if cp < 0x80 then [cp as byte]
  else if cp < 0x800 then [(0xC0 + cp / 64) as byte, (0x80 + cp % 64) as byte]
  else if cp < 0x10000 then
    [(0xE0 + cp / 4096) as byte, (0x80 + cp / 64 % 64) as byte, (0x80 + cp % 64) as byte]
  else
    [(0xF0 + cp / 262144) as byte, (0x80 + cp / 4096 % 64) as byte,
     (0x80 + cp / 64 % 64) as byte, (0x80 + cp % 64) as byte]
}

function DecodeOne(b: seq<byte>): Option<(int, nat)>
{
  if |b| == 0 then None
  else if b[0] <= 0x7F then Some((b[0] as int, 1))
  else if 0xC2 <= b[0] <= 0xDF && |b| >= 2 && Cont(b[1]) then
    Some(((b[0] as int - 0xC0) * 64 + (b[1] as int - 0x80), 2))
  else if 0xE0 <= b[0] <= 0xEF && |b| >= 3 && SecondOk(b[0], b[1]) && Cont(b[2]) then
    Some(((b[0] as int - 0xE0) * 4096 + (b[1] as int - 0x80) * 64 + (b[2] as int - 0x80), 3))
  else if 0xF0 <= b[0] <= 0xF4 && |b| >= 4 && SecondOk(b[0], b[1]) && Cont(b[2]) && Cont(b[3]) then
    Some(((b[0] as int - 0xF0) * 262144 + (b[1] as int - 0x80) * 4096
          + (b[2] as int - 0x80) * 64 + (b[3] as int - 0x80), 4))
  else None
}

lemma Canonical(b: seq<byte>)
  requires DecodeOne(b).Some?
  ensures IsScalar(DecodeOne(b).value.0)
  ensures 1 <= DecodeOne(b).value.1 <= |b|
  ensures b[..DecodeOne(b).value.1] == EncodeCp(DecodeOne(b).value.0)
// END SPEC
{
  if DecodeOne(b).value.1 == 4 {
    var h, m1, m2, l := b[0] as int - 0xF0, b[1] as int - 0x80, b[2] as int - 0x80, b[3] as int - 0x80;
    DM((h * 64 + m1) * 64 + m2, l);
    DM(h * 64 + m1, m2);
    DM(h, m1);
  } else if DecodeOne(b).value.1 == 3 {   // optional: the proof is about 2.5 times cheaper with it
    var h, m, l := b[0] as int - 0xE0, b[1] as int - 0x80, b[2] as int - 0x80;
    DM(h * 64 + m, l);
    DM(h, m);
  }
}

// The quotient helper of SKELETON · Canonical step 0 (a literal divisor, so its body is empty).
lemma DM(h: int, l: int)
  requires h >= 0 && 0 <= l < 64
  ensures (h * 64 + l) / 64 == h && (h * 64 + l) % 64 == l
{
}

/* SKELETON · Complete
  1. EncodeCp divides cp by 64, by 4096 (= 64 * 64) and by 262144 (= 64 * 64 * 64). The
     verifier handles one division by 64 well, but it does not see by itself that a quotient
     by 4096 is two quotients by 64 in a row, nor the same for 262144. State those two facts,
     one assert each, at the top of the body.                                                  R3
  2. No case split and no helper call: both facts hold for every cp >= 0, and DecodeOne then
     rebuilds cp from the digits with no more help.
  Checkpoints. An empty body: "Verification out of resource (Complete)" at the lemma's name.
  With only one of the two asserts it still verifies under ./check, but it costs 4 to 10 times
  as much as with both (the / 4096 one alone uses half of the limit). Keep both. A four-way if
  on cp's ranges with empty branches, and no asserts, also verifies under ./check, at three
  quarters of the limit; it fails at half of it, so it is not a proof to keep (Traps).
*/

// BEGIN SPEC
lemma Complete(cp: int, rest: seq<byte>)
  requires IsScalar(cp)
  ensures DecodeOne(EncodeCp(cp) + rest) == Some((cp, |EncodeCp(cp)|))
// END SPEC
{
  assert cp / 4096 == cp / 64 / 64;
  assert cp / 262144 == cp / 4096 / 64;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every fact here is true: an out-of-resource error means the verifier gave up on / and %.
    Canonical needs a helper lemma about / 64 (R2), called inside the branch for 4 bytes (R1).
    Complete needs the big quotients written as quotients by 64 in a row (R3).
H2. Canonical: if DecodeOne(b).value.1 == 4, name h, m1, m2, l (b[0] - 0xF0, then b[1], b[2],
    b[3] each minus 0x80) and call the helper at the three layers of ((h * 64 + m1) * 64 + m2) * 64
    + l; the 3-byte case likewise, with two layers. Complete: two asserts, one for / 4096 and one
    for / 262144.
H3. lemma DM(h: int, l: int)
      requires h >= 0 && 0 <= l < 64
      ensures (h * 64 + l) / 64 == h && (h * 64 + l) % 64 == l
    { }
    Canonical, 4 bytes:  DM((h * 64 + m1) * 64 + m2, l);  DM(h * 64 + m1, m2);  DM(h, m1);
               3 bytes:  DM(h * 64 + m, l);  DM(h, m);
    Complete:  assert cp / 4096 == cp / 64 / 64;  assert cp / 262144 == cp / 4096 / 64;
*/
