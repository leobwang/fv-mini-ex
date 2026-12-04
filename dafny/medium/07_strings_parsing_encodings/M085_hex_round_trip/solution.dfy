// M085 | Hex encoding round trip | 15-20 min | string, byte newtype, as byte, nibble arithmetic, Option match, round trip, induction two characters per step
// GOAL
//   Hex here is a canonical lowercase variant of RFC 4648 section 8 base16 (the RFC's alphabet
//   is uppercase and its decoding is case-insensitive). It writes a byte b (newtype byte: an int
//   in 0 .. 255) as two characters: HexDigit(b / 16), the high nibble, then HexDigit(b % 16),
//   the low nibble. HexDigit(v) is '0' .. '9' for v < 10 and 'a' .. 'f' for 10 .. 15, and
//   IsHex(c) says c is one of those 16 characters. HexEncode writes every byte of a sequence,
//   in order.
//   Write HexVal(c), the value of one hex digit (the inverse of HexDigit), and HexDecode(s),
//   which gives Some(bytes) or None when s is not an encoding (odd length, or a character
//   outside IsHex). Prove Complete (decoding an encoding gives the bytes back) and Sound
//   (whatever HexDecode accepts encodes back to the same string): together, HexDecode accepts
//   exactly the encodings. Both lemmas carry {:induction false}: Dafny's automatic induction
//   would prove Sound with an empty body, so here the induction hypothesis is a call you write.
//   Review rule (./check does not test it): every lemma you add carries {:induction false}, no
//   other {:induction ...} attribute appears, no function you add has an ensures, and nothing
//   is written between a // END SPEC line and the body's { (no requires, ensures, reads or
//   modifies added to any function or lemma, the frozen ones included).
//   Otherwise automatic induction proves a copy of Sound with an empty body, an ensures on
//   HexDecode or on a decoder helper proves Sound, or a requires false skips a hole.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step or uncomment
//   a probe, see what the verifier says).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The functions and lemmas below each have a SKELETON: the order in which those entries are used.

/* SKELETON · HexVal
  1. Two cases, as IsHex has two ranges: a decimal digit or a letter 'a' .. 'f'.               R1
  2. In each case the value is the character's code minus the code of the first character of
     its range; a letter adds 10 on top. The frozen ensures then holds by itself: HexDigit
     undoes the subtraction (as R1_Low and Up undo each other).                               R1
  Checkpoints. The stub 0: "a postcondition could not be proved on this return path", related
  location the HexDigit(HexVal(c)) == c half of the ensures. Every character computed as in
  the digit case: the same error, related location the 0 <= HexVal(c) < 16 half ('f' would be
  54). The letter case without the 10: the same error as the stub.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

newtype byte = x: int | 0 <= x < 256

predicate IsHex(c: char) { '0' <= c <= '9' || 'a' <= c <= 'f' }

function HexDigit(v: int): char
  requires 0 <= v < 16
{
  if v < 10 then ('0' as int + v) as char else ('a' as int + (v - 10)) as char
}

function HexEncode(bs: seq<byte>): string
{
  if |bs| == 0 then ""
  else [HexDigit(bs[0] as int / 16), HexDigit(bs[0] as int % 16)] + HexEncode(bs[1..])
}

function HexVal(c: char): int
  requires IsHex(c)
  ensures 0 <= HexVal(c) < 16 && HexDigit(HexVal(c)) == c
// END SPEC
{
  if c <= '9' then c as int - '0' as int else c as int - 'a' as int + 10
}

/* SKELETON · HexDecode
  1. One if-then-else chain. The empty string decodes to the empty byte sequence.
  2. Then the ways to fail, before anything is read: fewer than two characters left (an odd
     length), or one of the next two characters not a hex digit.                               R3
  3. Otherwise decode the rest after those two characters, and match on the result: None
     stays None; Some(rest) gets one byte in front of rest. That byte is 16 times the high
     nibble plus the low nibble, computed in int and converted with as byte. HexVal's ensures
     bounds both nibbles, so the conversion's range goal holds by itself.                  R2, R3
  Checkpoints. Without the length test: "index out of range" at the second character (and, with
  the solution's Sound, "lower bound out of range" at its slice of s). Without the hex tests:
  two "function precondition could not be proved" at the HexVal calls, related location
  requires IsHex(c). The rest read with .value instead of a match: "destructor 'value' can only
  be applied to datatype values constructed by 'Some'" (and, with the solution's Sound, "a
  precondition for this call could not be proved", related location requires HexDecode(s) ==
  Some(bs)). The byte without as byte: two type errors before verification, "type of right
  argument to + (seq<byte>) must agree with the result type (seq<int>) (covariant type
  parameter would require byte <: int)" and "incorrect argument type for datatype constructor
  parameter 'value' (expected seq<byte>, found seq<int>)". The two nibbles swapped: HexDecode
  verifies, and Complete and Sound fail with "a postcondition could not be proved on this return
  path". A one-character string
  accepted as Some([]): HexDecode verifies, and the solution's Sound fails with "lower bound
  out of range" at its slice of s.
*/

// BEGIN SPEC
function HexDecode(s: string): Option<seq<byte>>
// END SPEC
{
  if |s| == 0 then Some([])
  else if |s| < 2 || !IsHex(s[0]) || !IsHex(s[1]) then None
  else match HexDecode(s[2..])
    case None => None
    case Some(rest) => Some([(16 * HexVal(s[0]) + HexVal(s[1])) as byte] + rest)
}

/* SKELETON · Complete
  1. Induction on bs, one byte per step: an if on bs being non-empty. The empty case unfolds
     by itself.                                                                                R5
  2. The induction hypothesis: Complete on the bytes after the first. HexEncode(bs) is two
     characters followed by the encoding of those bytes, and HexDecode reads exactly two
     characters and decodes the rest: Dafny lines the two up by itself, the nibble arithmetic
     (16 * (b / 16) + b % 16 == b) included.                                                   R5
  3. What is left is Some(a sequence) == Some(bs), where the sequence is bs's first byte in
     front of the rest of bs. Inside Some the verifier does not compare sequences element by
     element: one assert on the two sequences, after the call.                                R4
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location ensures HexDecode(HexEncode(bs)) == Some(bs). The call without the step 3
  assert: the same error.
*/

// BEGIN SPEC
lemma {:induction false} Complete(bs: seq<byte>)
  ensures HexDecode(HexEncode(bs)) == Some(bs)
// END SPEC
{
  if |bs| > 0 {
    Complete(bs[1..]);
    // WHY: Some(u) == Some(bs) is not proved element by element; u == bs alone is.
    assert [bs[0]] + bs[1..] == bs;
  }
}

/* SKELETON · Sound
  1. Induction on s, two characters per step, while bs shrinks by one byte: the two arguments
     shrink at different rates (as in W1). An if on s being non-empty; the empty case unfolds
     by itself.                                                                                W1
  2. When s is non-empty, HexDecode(s) == Some(bs) unfolds: s has at least two characters,
     both hex digits, and the rest decodes to the bytes of bs after the first. So the call on
     the two rests meets its requires. Nothing else: HexVal's ensures turns each nibble back
     into its character, and (16 * h + l) / 16 == h is arithmetic Dafny knows.            R3, W1
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location ensures HexEncode(bs) == s. The call with no if around it: "lower bound out
  of range" at the slice of s. Stepping s by one character: "a precondition for this call could
  not be proved", related location requires HexDecode(s) == Some(bs), plus the postcondition
  error. Passing all of bs: the same precondition error.
*/

// BEGIN SPEC
lemma {:induction false} Sound(s: string, bs: seq<byte>)
  requires HexDecode(s) == Some(bs)
  ensures HexEncode(bs) == s
// END SPEC
{
  if |s| > 0 {
    Sound(s[2..], bs[1..]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. HexVal is char-code arithmetic, the inverse of HexDigit (R1). HexDecode reads two
    characters per step, tests before it reads, and matches on the decoded rest (R3), with
    as byte for the new byte (R2). Complete is an induction on bs (R5) that ends with one
    sequence step inside Some (R4); Sound is an induction on s and bs together (W1).
H2. HexVal: one if on the digit range, subtracting the first code of each range. HexDecode:
    the empty case, the failure tests (fewer than two characters, a non-hex character), then a
    match on the decoded rest. Complete: one if, one recursive call, one assert that bs is its
    first byte in front of its rest. Sound: one if, one recursive call on the rest of s after
    two characters and the rest of bs after one byte.
H3. HexVal:     if c <= '9' then c as int - '0' as int else c as int - 'a' as int + 10
    HexDecode:  if |s| == 0 then Some([])
                else if |s| < 2 || !IsHex(s[0]) || !IsHex(s[1]) then None
                else match HexDecode(s[2..])
                  case None => None
                  case Some(rest) => Some([(16 * HexVal(s[0]) + HexVal(s[1])) as byte] + rest)
    Complete:   if |bs| > 0 { Complete(bs[1..]); assert [bs[0]] + bs[1..] == bs; }
    Sound:      if |s| > 0 { Sound(s[2..], bs[1..]); }
*/
