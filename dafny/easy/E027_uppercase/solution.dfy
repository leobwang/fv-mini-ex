// E027 | Uppercase string | 2-3 min | string, char, as
// GOAL
//   Write UpChar (lowercase ASCII letter -> uppercase, anything else unchanged) and Upper,
//   which applies it to every character of a string.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions below each have a SKELETON: the order in which those entries are used.

/* SKELETON · UpChar
  1. The body is one conditional expression: is c a lowercase letter? Test it with a chained
     comparison on chars, as both ensures do.                                                 R1
  2. Then-arm: go through int. Take c's code, subtract the distance from 'a' to 'A' (the codes
     are 97 and 65), and convert the result back with `as char`. That conversion is a goal of
     its own (the value must be a valid char); the guard, known in this arm, proves it.     R1, R2
  3. Else-arm: c unchanged.
  Checkpoints. No conditional, only the then-arm's expression: two errors, "value to be
  converted might not fit in char" on the `as char`, and "a postcondition could not be proved
  on this return path" with the related location `!('a' <= c <= 'z') ==> UpChar(c) == c`. The
  then-arm just c: one error, that postcondition message on the first ensures.
*/

// BEGIN SPEC
function UpChar(c: char): char
  ensures 'a' <= c <= 'z' ==> UpChar(c) as int == c as int - 32
  ensures !('a' <= c <= 'z') ==> UpChar(c) == c
// END SPEC
{
  if 'a' <= c <= 'z' then (c as int - 32) as char else c
}

/* SKELETON · Upper
  1. Recursion over the string, as in R3: the empty string "" is the base case.                R3
  2. Otherwise: the first character, put through UpChar, in front of Upper of the rest
     (`[x] + t`, `s[1..]`). At the recursive call the verifier knows both ensures of Upper for
     s[1..]: its length, and each of its characters. That is all the proof needs.             R3
  Checkpoints. No base case, only the else-arm: one error, "index out of range", on s[0]. The
  character appended at the end instead, Upper(s[1..]) + [UpChar(s[0])]: "a postcondition could
  not be proved on this return path", related location the forall ensures. No recursion,
  [UpChar(s[0])] + s[1..]: the same error.
*/

// BEGIN SPEC
function Upper(s: string): string
  ensures |Upper(s)| == |s|
  ensures forall i :: 0 <= i < |s| ==> Upper(s)[i] == UpChar(s[i])
// END SPEC
{
  if |s| == 0 then "" else [UpChar(s[0])] + Upper(s[1..])
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. UpChar: a conditional expression whose then-arm goes through int and back (R1, R2).
    Upper: a recursion over the string like R3's, peeling off the first character.
H2. 'a' as int - 'A' as int == 32, and in the then-arm the guard makes `as char` fit (R2).
    Upper: base case "", otherwise UpChar of s[0] in front of the recursive call on s[1..]; the
    call's ensures (length, then each index) do the rest (R3).
H3. then-arm (c as int - 32) as char       else-arm of Upper [UpChar(s[0])] + Upper(s[1..])
*/
