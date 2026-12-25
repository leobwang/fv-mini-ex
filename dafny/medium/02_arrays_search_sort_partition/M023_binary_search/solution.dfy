// M023 | Binary search | 10-15 min | sorted precondition, half-open interval [R09]
// GOAL
//   Find key in a sorted array in O(log n) steps: an index holding key, or -1 if absent.
//   The such-that operator `:|` is banned: `if key in a[..] { idx :| … }` would pick an index
//   with no search at all. The check does not see the number of steps: a linear scan passes too.
// BANNED: :|
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · BinarySearch
  1. The sorted precondition is in the all-pairs form: one comparison with a[mid] settles a
     whole side of the array.                                                                 R1
  2. A window lo, hi := 0, a.Length, half-open: [lo, hi) is what is still in play. One loop,
     while lo < hi, with the bounds invariant 0 <= lo <= hi <= a.Length.                      R2
  3. Two more invariants, one per side of the window (as in W1):
       key is not left of the window:   forall i :: 0 <= i < lo ==> …                        R2
       key is not from hi on:           forall i :: hi <= i < a.Length ==> …                 R2
       (the exact comparisons are H3)
  4. In the body: mid := lo + (hi - lo) / 2, inside the window because lo < hi.               R3
     Compare a[mid] with key three ways: too small, move lo past mid; too big, move hi down
     to mid; equal, return mid at once. Each move keeps its side's invariant (R1) and makes
     the window smaller, so the measure hi - lo that Dafny guesses decreases.          R1, R4, R5
  5. After the loop lo == hi, so the two sides cover the array: return -1. key !in a[..]
     follows from them with no extra step (as in W2).                                         R2
  Checkpoints. Without the bounds invariant: three errors "index out of range", in both side
  invariants and at a[mid]. Without either side invariant: "a postcondition could not be proved
  on this return path" at return -1 (related location: the ensures with key !in a[..]).
  lo := mid instead of mid + 1, or no return mid: "cannot prove termination; try supplying a
  decreases clause for the loop" at the while. hi := mid - 1: "this invariant could not be
  proved to be maintained by the loop" on the bounds invariant and the right-side invariant.
*/

// BEGIN SPEC
method BinarySearch(a: array<int>, key: int) returns (idx: int)
  requires forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]
  ensures -1 <= idx < a.Length
  ensures idx >= 0 ==> a[idx] == key
  ensures idx == -1 ==> key !in a[..]
// END SPEC
{
  var lo, hi := 0, a.Length;
  while lo < hi
    invariant 0 <= lo <= hi <= a.Length
    invariant forall i :: 0 <= i < lo ==> a[i] < key
    invariant forall i :: hi <= i < a.Length ==> a[i] > key
  {
    var mid := lo + (hi - lo) / 2;
    if a[mid] < key {
      lo := mid + 1;
    } else if a[mid] > key {
      hi := mid;
    } else {
      return mid;
    }
  }
  return -1;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep a window [lo, hi) outside of which key provably is not (R2), and look at its midpoint
    (R3): W1 is the same loop on a boolean array.
H2. Invariants: the bounds (R2); everything left of lo is < key; everything from hi on is > key.
    The all-pairs sorted precondition (R1) lets one comparison at mid discard a whole half; a hit
    returns at once (R5). Each move must shrink the window (R3, R4).
H3. invariant 0 <= lo <= hi <= a.Length
    invariant forall i :: 0 <= i < lo ==> a[i] < key
    invariant forall i :: hi <= i < a.Length ==> a[i] > key
    (moves: a[mid] < key: lo := mid + 1;  a[mid] > key: hi := mid;  else return mid;)
*/
