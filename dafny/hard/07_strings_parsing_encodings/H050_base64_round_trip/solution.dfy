// H050 | Base64 with padding | 60-120 min | string, byte newtype, base64, / and % by literals, quotient lemmas, arithmetic on bare ints, Option match, round trip, induction four characters per step, milestones
// GOAL
//   Base64 here is RFC 4648 section 4: the standard alphabet, '=' padding, no line breaks or
//   whitespace, and the strict decoding that section 3.5 allows: the unused bits in front of
//   the padding must be zero. Text is a Dafny string (seq<char>), ASCII only. A byte is an int
//   in 0 .. 255 (newtype byte). Sym(v) is the symbol for a 6-bit value 0 <= v < 64 ('A' .. 'Z'
//   for 0 .. 25, 'a' .. 'z' for 26 .. 51, '0' .. '9' for 52 .. 61, '+' for 62, '/' for 63),
//   and Val(c) is its inverse: Some(v) for a symbol, None for any other character.
//   Encode writes three bytes x, y, z at a time as four symbols (Enc3): n = x * 65536 +
//   y * 256 + z is a 24-bit number, and the symbols are its four base-64 digits ("sextets")
//   n / 262144, n / 4096 % 64, n / 64 % 64 and n % 64. One or two leftover bytes are padded
//   with zero bits to whole sextets, and '=' fills the group to four characters (Enc1: two
//   symbols and "==", Enc2: three symbols and "="). Decode reads four characters at a time: a
//   group of four symbols (Dec4), or, as the last group only, "xx==" or "xxx=" whose padding
//   bits are zero (DecPad); anything else gives None.
//   Prove Complete, Decode(Encode(bs)) == Some(bs), and Sound, Decode(s) == Some(bs) ==>
//   Encode(bs) == s: Decode accepts exactly the encodings, one string per byte sequence. Their
//   opening { is frozen with the statement, so the proof goes inside the body and no clause can
//   be added to the signature. Both carry {:induction false}: Dafny's automatic induction would
//   supply the induction hypothesis by itself, so here it is a call you write. Review rule
//   (./check cannot enforce it): every lemma you add carries {:induction false} too, and no
//   other {:induction ...} attribute appears; otherwise a copy of Complete without the
//   attribute verifies with no induction call, and the hole is skipped.
//   The GIVEN lemmas below the spec are proved: Q4 .. Q262144 fix a quotient and a remainder
//   by a literal divisor, and SymVal and ValSym say that Sym and Val undo each other. A
//   missing arithmetic step usually shows as "Verification out of resource (L)", not as an
//   error at a line: it does not mean the statement is false.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas at the end each have a SKELETON: the order in which those entries are used.
//   Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

newtype byte = x: int | 0 <= x < 256

function Sym(v: int): char
  requires 0 <= v < 64
{
  if v < 26 then ('A' as int + v) as char
  else if v < 52 then ('a' as int + (v - 26)) as char
  else if v < 62 then ('0' as int + (v - 52)) as char
  else if v == 62 then '+'
  else '/'
}

function Val(c: char): Option<int>
{
  if 'A' <= c <= 'Z' then Some(c as int - 'A' as int)
  else if 'a' <= c <= 'z' then Some(c as int - 'a' as int + 26)
  else if '0' <= c <= '9' then Some(c as int - '0' as int + 52)
  else if c == '+' then Some(62)
  else if c == '/' then Some(63)
  else None
}

function Enc3(x: byte, y: byte, z: byte): string
{
  var n := x as int * 65536 + y as int * 256 + z as int;
  [Sym(n / 262144), Sym(n / 4096 % 64), Sym(n / 64 % 64), Sym(n % 64)]
}

function Enc2(x: byte, y: byte): string
{
  var n := (x as int * 256 + y as int) * 4;
  [Sym(n / 4096), Sym(n / 64 % 64), Sym(n % 64), '=']
}

function Enc1(x: byte): string
{
  var n := x as int * 16;
  [Sym(n / 64), Sym(n % 64), '=', '=']
}

function Encode(bs: seq<byte>): string
{
  if |bs| == 0 then ""
  else if |bs| == 1 then Enc1(bs[0])
  else if |bs| == 2 then Enc2(bs[0], bs[1])
  else Enc3(bs[0], bs[1], bs[2]) + Encode(bs[3..])
}

function Dec4(g: string): Option<seq<byte>>
  requires |g| == 4
{
  match (Val(g[0]), Val(g[1]), Val(g[2]), Val(g[3]))
  case (Some(a), Some(b), Some(c), Some(d)) =>
    var n := a * 262144 + b * 4096 + c * 64 + d;
    Some([(n / 65536) as byte, (n / 256 % 256) as byte, (n % 256) as byte])
  case _ => None
}

function DecPad(g: string): Option<seq<byte>>
  requires |g| == 4 && g[3] == '='
{
  if g[2] == '=' then
    match (Val(g[0]), Val(g[1]))
    case (Some(a), Some(b)) =>
      if b % 16 == 0 then Some([(a * 4 + b / 16) as byte]) else None
    case _ => None
  else
    match (Val(g[0]), Val(g[1]), Val(g[2]))
    case (Some(a), Some(b), Some(c)) =>
      if c % 4 == 0 then
        var n := a * 4096 + b * 64 + c;
        Some([(n / 1024) as byte, (n / 4 % 256) as byte])
      else None
    case _ => None
}

function Decode(s: string): Option<seq<byte>>
{
  if |s| == 0 then Some([])
  else if |s| < 4 then None
  else if |s| == 4 && s[3] == '=' then DecPad(s)
  else
    match (Dec4(s[..4]), Decode(s[4..]))
    case (Some(g), Some(rest)) => Some(g + rest)
    case _ => None
}
// END SPEC

// GIVEN (Dafny proves each with an empty body: the divisor is a literal)
// Qk(n, q, r): if n is q times k plus a remainder r below k, then n / k == q and n % k == r.
lemma {:induction false} Q4(n: int, q: int, r: int)
  requires n == q * 4 + r && 0 <= r < 4
  ensures n / 4 == q && n % 4 == r
{
}

lemma {:induction false} Q64(n: int, q: int, r: int)
  requires n == q * 64 + r && 0 <= r < 64
  ensures n / 64 == q && n % 64 == r
{
}

lemma {:induction false} Q256(n: int, q: int, r: int)
  requires n == q * 256 + r && 0 <= r < 256
  ensures n / 256 == q && n % 256 == r
{
}

lemma {:induction false} Q1024(n: int, q: int, r: int)
  requires n == q * 1024 + r && 0 <= r < 1024
  ensures n / 1024 == q && n % 1024 == r
{
}

lemma {:induction false} Q4096(n: int, q: int, r: int)
  requires n == q * 4096 + r && 0 <= r < 4096
  ensures n / 4096 == q && n % 4096 == r
{
}

lemma {:induction false} Q65536(n: int, q: int, r: int)
  requires n == q * 65536 + r && 0 <= r < 65536
  ensures n / 65536 == q && n % 65536 == r
{
}

lemma {:induction false} Q262144(n: int, q: int, r: int)
  requires n == q * 262144 + r && 0 <= r < 262144
  ensures n / 262144 == q && n % 262144 == r
{
}

// GIVEN (Dafny proves both with an empty body). Calling them saves the verifier a case split
// through Sym's and Val's if-chains for every symbol.
lemma {:induction false} SymVal(v: int)
  requires 0 <= v < 64
  ensures Val(Sym(v)) == Some(v)
{
}

lemma {:induction false} ValSym(c: char)
  requires Val(c).Some?
  ensures 0 <= Val(c).value < 64 && Sym(Val(c).value) == c
{
}

// MILESTONE (optional: change or delete)
// One number, two ways to write it: bytes x y z in base 256, sextets a b c d in base 64. Then
// each digit is the matching quotient-and-remainder of n, in both bases.
/* SKELETON · Digits3 (milestone)
  1. Name n. Then one Q call per quotient in the ensures, each with q and r written from the
     digits (never as n / k). A nested quotient such as n / 256 % 256 takes two calls: one
     for n / 256, then one on that q for its % 256. Eight calls in all, three for the bytes
     and five for the sextets.                                                                   R1
  2. Each call's requires is linear arithmetic over the digits and the requires above: no
     step.
  Checkpoints. An empty body, or without the five base-64 calls: "Verification out of
  resource (Digits3)". Any one call alone, or the three base-256 calls, can go: the others
  cover them. A q or r that does not fit: "a precondition for this call could not be
  proved", related location the Q lemma's requires.
*/
lemma {:induction false} Digits3(x: int, y: int, z: int, a: int, b: int, c: int, d: int)
  requires 0 <= x < 256 && 0 <= y < 256 && 0 <= z < 256
  requires 0 <= a < 64 && 0 <= b < 64 && 0 <= c < 64 && 0 <= d < 64
  requires x * 65536 + y * 256 + z == a * 262144 + b * 4096 + c * 64 + d
  ensures var n := x * 65536 + y * 256 + z;
          n / 65536 == x && n / 256 % 256 == y && n % 256 == z &&
          n / 262144 == a && n / 4096 % 64 == b && n / 64 % 64 == c && n % 64 == d
{
  var n := x * 65536 + y * 256 + z;
  Q65536(n, x, y * 256 + z);
  Q256(n, x * 256 + y, z);
  Q256(x * 256 + y, x, y);
  Q262144(n, a, b * 4096 + c * 64 + d);
  Q4096(n, a * 64 + b, c * 64 + d);
  Q64(a * 64 + b, a, b);
  Q64(n, a * 4096 + b * 64 + c, d);
  Q64(a * 4096 + b * 64 + c, a * 64 + b, c);
}

// MILESTONE (optional: change or delete)
// A full group decodes back to its three bytes.
/* SKELETON · Group3 (milestone)
  1. Call Digits3 with the bytes and the sextets computed from the bytes by bits: a is x's top
     6 bits, b is x's low 2 bits then y's top 4, c is y's low 4 bits then z's top 2, d is z's
     low 6 bits (each a / or % of one byte by a literal). Its requires then holds by itself.     R2
  2. Call SymVal on the four sextets of Enc3 (written as Enc3 writes them, from n).
  Checkpoints. An empty body, or without the Digits3 call: "Verification out of resource
  (Group3)". A wrong sextet: "a precondition for this call could not be proved" at the Digits3
  call, related locations the requires it breaks (a digit bound, the equation of the two
  bases). Without the SymVal calls the cost grows about tenfold, close to ./check's limit.
*/
lemma {:induction false} Group3(x: byte, y: byte, z: byte)
  ensures Dec4(Enc3(x, y, z)) == Some([x, y, z])
{
  var i, j, k := x as int, y as int, z as int;
  Digits3(i, j, k, i / 4, i % 4 * 16 + j / 16, j % 16 * 4 + k / 64, k % 64);
  var n := i * 65536 + j * 256 + k;
  SymVal(n / 262144); SymVal(n / 4096 % 64); SymVal(n / 64 % 64); SymVal(n % 64);
}

// MILESTONE (optional: change or delete)
// A group that decodes re-encodes to itself.
/* SKELETON · Ungroup4 (milestone)
  1. Call ValSym on the four characters: each is the symbol of its value.
  2. Name the four values a, b, c, d (Val(g[k]).value) and call Digits3 the other way round:
     the bytes computed from the sextets by bits (x is a and b's top 2 bits, and so on).         R2
  Checkpoints. An empty body, or without the Digits3 call: "Verification out of resource
  (Ungroup4)". Without the ValSym calls it still verifies, at about 2.5 times the cost.
*/
lemma {:induction false} Ungroup4(g: string, t: seq<byte>)
  requires |g| == 4 && Dec4(g) == Some(t)
  ensures |t| == 3 && Enc3(t[0], t[1], t[2]) == g
{
  ValSym(g[0]); ValSym(g[1]); ValSym(g[2]); ValSym(g[3]);
  var a, b, c, d := Val(g[0]).value, Val(g[1]).value, Val(g[2]).value, Val(g[3]).value;
  Digits3(a * 4 + b / 16, b % 16 * 16 + c / 4, c % 4 * 64 + d, a, b, c, d);
}

// Two bytes, 16 bits, times 4 (two zero bits) are three sextets.
lemma {:induction false} Digits2(x: int, y: int, a: int, b: int, c: int)
  requires 0 <= x < 256 && 0 <= y < 256
  requires 0 <= a < 64 && 0 <= b < 64 && 0 <= c < 64
  requires (x * 256 + y) * 4 == a * 4096 + b * 64 + c
  ensures var n := (x * 256 + y) * 4;
          n / 1024 == x && n / 4 % 256 == y &&
          n / 4096 == a && n / 64 % 64 == b && n % 64 == c
{
  var n := (x * 256 + y) * 4;
  Q1024(n, x, y * 4);
  Q4(n, x * 256 + y, 0);
  Q256(x * 256 + y, x, y);
  Q4096(n, a, b * 64 + c);
  Q64(n, a * 64 + b, c);
  Q64(a * 64 + b, a, b);
}

// MILESTONE (optional: change or delete)
// The two-byte tail decodes back. (The one-byte tail needs no lemma: Dafny does it alone.)
/* SKELETON · Pad2 (milestone)
  1. First a lemma of your own like Digits3, for the 18-bit number (x * 256 + y) * 4 and its
     three sextets. Its statement, to copy above Pad2 (dividing by 4 drops the padding bits):
       lemma {:induction false} Digits2(x: int, y: int, a: int, b: int, c: int)
         requires 0 <= x < 256 && 0 <= y < 256
         requires 0 <= a < 64 && 0 <= b < 64 && 0 <= c < 64
         requires (x * 256 + y) * 4 == a * 4096 + b * 64 + c
         ensures var n := (x * 256 + y) * 4;
                 n / 1024 == x && n / 4 % 256 == y &&
                 n / 4096 == a && n / 64 % 64 == b && n % 64 == c
     Its body: Digits3's Q calls for the sextets, with one sextet fewer. Calls for the byte
     side (Q1024, Q4) are optional: measured, it finds those alone, as Digits3 does.             R1
  2. Call it as in Group3, with the sextets from the bits (the last one ends in two zero
     bits), then SymVal on Enc2's three sextets.                                                 R2
  Checkpoints. An empty body, or without the call of step 2: "Verification out of resource
  (Pad2)".
*/
lemma {:induction false} Pad2(x: byte, y: byte)
  ensures DecPad(Enc2(x, y)) == Some([x, y])
{
  var i, j := x as int, y as int;
  Digits2(i, j, i / 4, i % 4 * 16 + j / 16, j % 16 * 4);
  var n := (i * 256 + j) * 4;
  SymVal(n / 4096); SymVal(n / 64 % 64); SymVal(n % 64);
}

// MILESTONE (optional: change or delete)
// A padded last group that decodes re-encodes to itself. This is where the strict decoding
// matters: the zero padding bits are what make the re-encoding equal g.
/* SKELETON · Unpad (milestone)
  1. Case "xx==" (g[2] == '='): nothing to write; Dafny does the 12-bit arithmetic alone.
  2. Case "xxx=": ValSym on its three symbols. Name the three values a, b, c and call Digits2
     (Pad2's step 1) the other way round, with the bytes computed from the sextets by bits: x
     is a, then b's top 2 bits; y is b's low 4 bits, then c's top 4 (c / 4). Why that cut
     fits Digits2's equation: with x = a * 4 + b / 16 and y = b % 16 * 16 + c / 4,
     (x * 256 + y) * 4 == a * 4096 + b * 64 + c - c % 4, and DecPad's test c % 4 == 0 is
     exactly what removes the last term.                                                         R2
  Checkpoints. An empty body, or without the call of step 2: "Verification out of resource
  (Unpad)". Without the ValSym calls it still verifies, at about 1.3 times the cost. Two
  experiments for a scratch copy only (they change spec text): without DecPad's c % 4 == 0
  test, the call of step 2 fails, "a precondition for this call could not be proved", related
  location the equation of the two bases; without its b % 16 == 0 test, "a postcondition could
  not be proved on this return path" at the if. A nonzero padding bit re-encodes as zero:
  "AB==" would decode to the byte of "AA==".
*/
lemma {:induction false} Unpad(g: string, t: seq<byte>)
  requires |g| == 4 && g[3] == '=' && DecPad(g) == Some(t)
  ensures Encode(t) == g
{
  if g[2] != '=' {
    ValSym(g[0]); ValSym(g[1]); ValSym(g[2]);
    var a, b, c := Val(g[0]).value, Val(g[1]).value, Val(g[2]).value;
    Digits2(a * 4 + b / 16, b % 16 * 16 + c / 4, a, b, c);
  }
}

/* SKELETON · Complete
  1. An if-chain on |bs|, the cases of Encode. Empty: nothing to write.
  2. One or two bytes: Encode gives one padded group, and Decode reads it with DecPad. One byte
     needs no lemma; two bytes call Pad2. What is left in both is Some(u) == Some(bs), with u
     the sequence built from bs's elements ([bs[0]] for one byte, [bs[0], bs[1]] for two):
     R3's assert, with u on the left and bs on the right.                                        R3
  3. Three or more bytes: Group3 for the first group, then the induction hypothesis on
     bs[3..] (R4). Decode's unfolding finds the first group and the rest of the string by
     itself. Then the extensionality step: bs is its first three bytes in front of bs[3..].  R3, R4
  Milestones: Group3, Pad2.
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location the ensures. Without the step of a one- or two-byte case, without the
  recursive call, or without the extensionality step of step 3: the same error, at that
  branch. Without the Pad2 call or the Group3 call: "Verification out of resource (Complete)".
*/

// BEGIN SPEC
lemma {:induction false} Complete(bs: seq<byte>)
  ensures Decode(Encode(bs)) == Some(bs)
{
// END SPEC
  if |bs| == 1 {
    assert [bs[0]] == bs;
  } else if |bs| == 2 {
    Pad2(bs[0], bs[1]);
    assert [bs[0], bs[1]] == bs;
  } else if |bs| >= 3 {
    Group3(bs[0], bs[1], bs[2]);
    Complete(bs[3..]);
    assert [bs[0], bs[1], bs[2]] + bs[3..] == bs;
  }
}

/* SKELETON · Sound
  1. Follow Decode's cases. Empty s: nothing to write. A padded last group (|s| == 4 and
     s[3] == '='): Unpad.
  2. Otherwise Decode(s) == Some(bs) unfolds: the first four characters decode (Dec4) and so
     does the rest s[4..]. Ungroup4 on the first group, then the induction hypothesis on
     s[4..], with the bytes the rest decodes to as its second argument: their name is the
     .value of Decode(s[4..]), allowed because the unfolding knows it is a Some (bs[3..]
     works too).                                                                                 R5
  3. Nothing else: Encode(bs) unfolds into the re-encoded first group and the encoding of the
     rest by itself.
  Milestones: Ungroup4, Unpad.
  Checkpoints. An empty body: "Verification out of resource (Sound)". Without the Unpad call
  or the Ungroup4 call: the same. Without the recursive call: "a postcondition could not be
  proved on this return path", related location the ensures.
*/

// BEGIN SPEC
lemma {:induction false} Sound(s: string, bs: seq<byte>)
  requires Decode(s) == Some(bs)
  ensures Encode(bs) == s
{
// END SPEC
  if |s| == 4 && s[3] == '=' {
    Unpad(s, bs);
  } else if |s| > 0 {
    Ungroup4(s[..4], Dec4(s[..4]).value);
    Sound(s[4..], Decode(s[4..]).value);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the arithmetic away from Sym and Val: prove it on bare ints, one Q call per quotient
    (R1, Digits3), and call that lemma from the lemmas about groups (R2). The inductions
    follow Encode (Complete, R4) and Decode (Sound, R5); Some(…) == Some(bs) needs the
    extensionality step (R3).
H2. Digits3 says: if x y z in base 256 and a b c d in base 64 are the same number, each digit
    is that number's quotient and remainder. Group3 calls it with the sextets from the bytes,
    Ungroup4 with the bytes from the sextets. The tails need the 18-bit version (Digits2, for
    (x * 256 + y) * 4 and three sextets). Complete: cases 1, 2, >= 3 bytes; Sound: the padded
    case, then the group case.
H3. Digits3, three of its quotients (n / 64 % 64 and n % 64 go the same way):
              Q262144(n, a, b * 4096 + c * 64 + d);
              Q4096(n, a * 64 + b, c * 64 + d); Q64(a * 64 + b, a, b);
    Group3:   var i, j, k := x as int, y as int, z as int;   (Digits3 takes ints, not bytes)
              Digits3(i, j, k, i / 4, i % 4 * 16 + j / 16, j % 16 * 4 + k / 64, k % 64);
    Ungroup4: Digits3(a * 4 + b / 16, b % 16 * 16 + c / 4, c % 4 * 64 + d, a, b, c, d);
    Digits2:  Digits3's base-64 calls with one sextet fewer (Q4096 for a, then the n / 64 % 64
              and n % 64 pair); the byte side it finds alone, as in Digits3.
    Pad2:     Digits2(i, j, i / 4, i % 4 * 16 + j / 16, j % 16 * 4);   (i, j as in Group3)
    Unpad, "xxx=":  Digits2(a * 4 + b / 16, b % 16 * 16 + c / 4, a, b, c);
    Complete, three or more bytes (the tails end with the same assert on [bs[0]], [bs[0], bs[1]]):
              Group3(bs[0], bs[1], bs[2]); Complete(bs[3..]);
              assert [bs[0], bs[1], bs[2]] + bs[3..] == bs;
    Sound, the unpadded case:
              Ungroup4(s[..4], Dec4(s[..4]).value); Sound(s[4..], Decode(s[4..]).value);
*/
