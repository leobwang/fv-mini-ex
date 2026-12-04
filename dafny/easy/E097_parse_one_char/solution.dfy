// E097 | Parse one character | 1-3 min | Option, tuple, prefix parser, parser contract, sequence prefix
// GOAL
//   A prefix parser reads a string (string = seq<char>) from the front and returns
//   Option<(T, string)>: None when it cannot start here, or Some((v, rest)) with the value v it read
//   and the unconsumed rest. Write ParseChar(c, s), which reads exactly the character c: on success
//   v is c and s == [c] + rest, where [c] is the one-character string. It may say None only when
//   s does not start with c ([c] <= s is Dafny's "is a prefix of"). Every later parser in this
//   topic follows this contract.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · ParseChar
  1. One if-then-else chain, one guard line per way to fail, then the success case (as in W1).
  2. Empty s: None. There is nothing to read, and s[0] would be out of range.                R2
  3. s[0] is not c: None. The test comes before anything is consumed.                       R3, R4
  4. Otherwise: Some of the pair (c, rest), written with double parentheses. The rest is
     everything after the one character read.                                               R1, R3
  Checkpoints. Without step 2: one error, "index out of range", at s[0] in step 3. Without
  step 3: "a postcondition could not be proved on this return path" at the Some, related
  location the first ensures (the Some? clause; Dafny marks its && and does not say which half
  failed). Returning s itself as the rest: the same error at the same places. The stub None:
  the same error at None, related location the second ensures, !([c] <= s).
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

function ParseChar(c: char, s: string): Option<(char, string)>
  ensures ParseChar(c, s).Some? ==> ParseChar(c, s).value.0 == c && s == [c] + ParseChar(c, s).value.1
  ensures ParseChar(c, s).None? ==> !([c] <= s)
// END SPEC
{
  if |s| == 0 then None
  else if s[0] != c then None
  else Some((c, s[1..]))
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. List the ways ParseChar can fail before it succeeds: the input is empty (R2), or its first
    character is not c (R3). Everywhere else it must succeed, or the None clause breaks (R4).
H2. A chain if … then None else if … then None else Some(…), as in W1. The pair needs double
    parentheses (R1), and the rest is the slice after the first character (R3).
H3. if |s| == 0 then None else if s[0] != c then None else Some((c, s[1..]))
*/
