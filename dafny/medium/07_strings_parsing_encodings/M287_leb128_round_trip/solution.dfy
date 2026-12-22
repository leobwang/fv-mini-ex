// M287 | LEB128 varint round trip | 15-20 min | recursive decoder, Option of a tuple, u64 newtype, range test, canonical form, induction on x / 128, extensionality, round trip [R31]
// GOAL
//   Unsigned LEB128 ("little-endian base 128", the varint of DWARF, WebAssembly and protobuf)
//   writes a number in base 128, lowest digit first, one digit per byte. A byte is an int in
//   0 .. 255 (newtype byte); a digit, called a group here, is an int in 0 .. 127 (7 bits). The
//   last byte is its group as it is; every earlier byte is its group + 128 (the continuation bit
//   0x80 is set: more bytes follow). So 300 = 2 * 128 + 44 is [44 + 128, 2] = [0xAC, 0x02].
//   Encode(x) is the frozen encoder; EncodeCheck pins it on three numbers. It is canonical: it
//   never writes a group 0 last, except for x = 0 itself.
//   Write Decode(s), which reads one encoding from the front of s and ignores what follows it.
//   Some((x, n)) means: the first n bytes of s are the encoding of x, a u64 (an int in
//   0 .. 2^64 - 1). n counts the bytes read; the unread rest is not returned. Everything else is
//   None: s ends before the last byte of an encoding (truncated), the encoding is not the one
//   Encode writes ([0x80, 0x00] for 0), or the value does not fit in a u64. The second reason is
//   this exercise's choice, stricter than those three formats: their decoders also accept an
//   encoding padded with zero groups (WebAssembly up to a maximum length).
//   Prove Complete (an encoding followed by any bytes rest decodes to its number and length) and
//   Sound (whatever Decode accepts starts with the encoding of the answer). Both lemmas carry
//   {:induction false}: the induction hypothesis is a call you write.
//   Review rule (./check does not test it): no function you add or fill has an ensures, no
//   function you add restates Encode, every lemma you add carries {:induction false}, and nothing
//   is written between a // END SPEC line and the body's {. Otherwise an ensures on Decode proves
//   Sound, a requires false skips a hole, or Decode can just compare s with a copy of Encode.
//
// GUIDE
//   Entries R1–R5, W1 and W2: one per construct, each an experiment (toggle its step or uncomment
//   a probe, see what the verifier says).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Decode
  1. One if-then-else chain. First the case with nothing to read, before any s[0]. Then the
     case where the first byte is already the last one: its group is the value.                R1
  2. Otherwise decode the rest after the first byte, and match on the result: None stays None;
     Some((y, k)) gives y, the number written by the later groups, and k, the bytes they took. R1
  3. The value is y shifted up by one group, plus the first byte's group (the byte without its
     continuation bit). Compute it in int: it may be too big for a u64.                    R2, R3
  4. Two reasons to answer None even now. The value does not fit in a u64: test it before the
     conversion. Or the first byte promised more than there was: ask which y Encode never
     continues with (R3's last probe).                                                     R2, R3
  Checkpoints (with the solution's two lemmas). Without the case for the empty s: "index out of
  range" at s[0] in Decode, and again in Sound. The rest read with .value instead of a match:
  "destructor 'value' can only be applied to datatype values constructed by 'Some'" (and two
  errors at Sound's recursive call). The value computed in u64, or no range test: "result of
  operation might violate newtype constraint for 'u64'". Without the other test of step 4:
  Decode and Complete verify, and Sound fails with "a postcondition could not be proved on this
  return path", related location s[..n] == Encode(x as nat). The continuation bit left in the
  value: Decode verifies, Complete fails with the postcondition error, and Sound's recursive
  call with "a precondition for this call could not be proved".
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

newtype byte = x: int | 0 <= x < 256

newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000

ghost function Encode(x: nat): seq<byte>
{
  if x < 128 then [x as byte] else [(x % 128 + 128) as byte] + Encode(x / 128)
}

lemma EncodeCheck()
  ensures Encode(0) == [0] && Encode(300) == [0xAC, 0x02]
  ensures |Encode(0xFFFF_FFFF_FFFF_FFFF)| == 10
{
}

function Decode(s: seq<byte>): Option<(u64, nat)>
// END SPEC
{
  if |s| == 0 then None
  else if s[0] < 128 then Some((s[0] as u64, 1))
  else match Decode(s[1..])
    case None => None
    case Some((y, k)) =>
      var x := y as int * 128 + (s[0] as int - 128);
      // WHY: y == 0 would be a last group 0, which Encode never writes after another group.
      if y == 0 || x >= 0x1_0000_0000_0000_0000 then None else Some((x as u64, k + 1))
}

/* SKELETON · Complete
  1. Induction on x, one group per step, with rest unchanged: an if on x having more than one
     group. The one-group case unfolds by itself.                                              R5
  2. The induction hypothesis: Complete at the number without its lowest group.            R5, W1
  3. Decode(Encode(x) + rest) recurses on that sequence without its first byte. Say in one
     assert which concatenation that is, so that the hypothesis applies to it.             R4, W1
  Checkpoints. An empty body, the call without the assert, the assert without the call, or the
  call with [] for rest: "a postcondition could not be proved on this return path", related
  location the ensures. No if around the two steps: "cannot prove termination; try supplying a
  decreases clause" at the call, and "assertion might not hold".
*/

// BEGIN SPEC
lemma {:induction false} Complete(x: u64, rest: seq<byte>)
  ensures Decode(Encode(x as nat) + rest) == Some((x, |Encode(x as nat)|))
// END SPEC
{
  if x >= 128 {
    Complete(x / 128, rest);
    assert (Encode(x as nat) + rest)[1..] == Encode(x as nat / 128) + rest;
  }
}

/* SKELETON · Sound
  1. Induction that follows Decode: an if on the first byte having its continuation bit. The
     one-byte case unfolds by itself.                                                          W2
  2. In the if, Decode(s) == Some((x, n)) unfolds: s without its first byte decodes too. The
     recursive call needs that answer, written with x and n: which number, how many bytes?
     R3's first two probes undo step 3 of Decode.                                          R3, W2
  Nothing else: the slice s[..n] needs no assert here.
  Checkpoints. An empty body: "a postcondition could not be proved on this return path", twice
  (once for each half of the ensures). The call with no if around it, or with x or n passed on
  unchanged: "a precondition for this call could not be proved", related location requires
  Decode(s) == Some((x, n)).
*/

// BEGIN SPEC
lemma {:induction false} Sound(s: seq<byte>, x: u64, n: nat)
  requires Decode(s) == Some((x, n))
  ensures n <= |s| && s[..n] == Encode(x as nat)
// END SPEC
{
  if s[0] >= 128 {
    Sound(s[1..], x / 128, n - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Decode reads one byte, then matches on its own answer for the rest (R1). It computes in int
    and tests before it converts (R2). If Sound fails, Decode accepts something Encode never
    writes (R3). Complete is an induction on x (R5) with one sequence step (R4); Sound is an
    induction that follows Decode (W2).
H2. Decode: the value is 128 * y plus the first byte minus 128. Reject it when it is 2^64 or
    more, and when y == 0: then the first byte should have been the last one. Complete: one if,
    one recursive call at x / 128 with the same rest, one assert about (Encode(x as nat) +
    rest)[1..]. Sound: one if, one recursive call on s[1..].
H3. Decode:    if |s| == 0 then None
               else if s[0] < 128 then Some((s[0] as u64, 1))
               else match Decode(s[1..])
                 case None => None
                 case Some((y, k)) =>
                   var x := y as int * 128 + (s[0] as int - 128);
                   if y == 0 || x >= 0x1_0000_0000_0000_0000 then None else …
    Complete:  if x >= 128 { Complete(x / 128, rest);
                 assert (Encode(x as nat) + rest)[1..] == Encode(x as nat / 128) + rest; }
    Sound:     if s[0] >= 128 { Sound(s[1..], x / 128, …); }
*/
