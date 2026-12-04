// M081 | Split on a separator | 10-15 min | seq<string>, !in on strings, back-recursive Join, closed + open field invariant
// GOAL
//   Join(parts, sep) glues a non-empty list of strings back together with the character sep
//   between neighbours: Join([p], sep) == p, and a list with one more string p at the back gives
//   Join of the rest, then sep, then p. Write Split: cut s at every sep, so that joining the
//   fields gives s back and no field contains sep. Empty fields are kept, as in CSV without
//   quoting: Split("", ',') == [""], Split(",", ',') == ["", ""], Split("a,,b", ',') ==
//   ["a", "", "b"]. The two ensures fix the result completely, so the work is the loop's
//   invariants: the verifier does every step between them by itself. This is one direction of
//   the round trip, Join(Split(s, sep), sep) == s; the other, Split(Join(ps, sep), sep) == ps for
//   a non-empty ps with no sep in any field, follows from that uniqueness and is not asked here.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Split
  1. Two variables besides the result: the closed fields go into parts (start []); the open
     field cur holds the characters read since the last sep (start ""). One loop over s,
     for i := 0 to |s|.                                                                    R2, R4
  2. Three invariants, by role:
       the part read so far, s[..i], is what Join makes of all the fields, the open one
         included. Join needs a non-empty list, and an open field always exists.          R3, R4
       no closed field contains sep                                                        R2
       the open field does not contain sep                                                 R1
  3. In the body, a separator closes the open field and starts an empty one; any other
     character extends the open field. No assert is needed: Join unfolds one level by itself
     at a list with one more string at the back.                                          R1, R3
  4. After the loop, close the open field once more, even when it is empty: s may end with
     sep, and then its last field is "".                                                      R4
  Checkpoints. Without the first invariant: "a postcondition could not be proved on this
  return path", related location the == of Join(parts, sep) == s. Without the closed-fields
  invariant: the same error, related location the second ensures. Without the open-field
  invariant: that error, plus "this invariant could not be proved to be maintained by the
  loop" on the closed-fields invariant. Without the final close, or closing it only when it is
  non-empty: two postcondition errors on the first ensures, one at |parts| > 0 and one at the
  ==. An invariant that applies Join to parts alone (Join(parts, sep) + …): "function
  precondition could not be proved", related location Join's requires |parts| > 0 (parts is
  [] before the loop), and "this loop invariant could not be proved on entry".
*/

// BEGIN SPEC
function Join(parts: seq<string>, sep: char): string
  requires |parts| > 0
{
  if |parts| == 1 then parts[0] else Join(parts[..|parts| - 1], sep) + [sep] + parts[|parts| - 1]
}

method Split(s: string, sep: char) returns (parts: seq<string>)
  ensures |parts| > 0 && Join(parts, sep) == s
  ensures forall i :: 0 <= i < |parts| ==> sep !in parts[i]
// END SPEC
{
  parts := [];
  var cur := "";
  for i := 0 to |s|
    invariant Join(parts + [cur], sep) == s[..i]
    invariant forall k :: 0 <= k < |parts| ==> sep !in parts[k]
    invariant sep !in cur
  {
    if s[i] == sep {
      parts := parts + [cur];
      cur := "";
    } else {
      cur := cur + [s[i]];
    }
  }
  // WHY: close the open field even when it is empty: "a," has the fields "a" and "".
  parts := parts + [cur];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the closed fields in parts and the open field in cur, as R4 keeps its closed pieces
    and its open piece. Close cur at every sep, and once more after the loop, even when empty.
H2. Three invariants. The text read so far is Join of the closed fields followed by the open
    one: put cur into the list you give Join, so that the list is never empty (R3, R4). Every
    closed field is free of sep (R2), and so is cur (R1).
H3. invariant Join(parts + [cur], sep) == s[..i]
    invariant forall k :: 0 <= k < |parts| ==> sep !in parts[k]
    invariant sep !in cur
    body:       if s[i] == sep { parts := parts + [cur]; cur := ""; } else { cur := cur + [s[i]]; }
    after loop: parts := parts + [cur];
*/
