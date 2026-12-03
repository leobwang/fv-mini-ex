// M027 | Dedup a sorted sequence | 10-15 min | strictly increasing, element sets [R16]
// GOAL
//   Remove duplicates from a sorted sequence: the result is strictly increasing and has
//   exactly the same elements.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Dedup
  1. Start with r := [] and one loop: for i := 0 to |a|.                                    R2
  2. Four invariants:
       r is strictly increasing:       forall p, q :: 0 <= p < q < |r| ==> r[p] < r[q]       R4
       r has exactly the elements
       scanned so far:                 forall x :: x in r <==> x in a[..i]                   R2
       what r's last element is, in two parts (the exact form is H3):                        R3
         start: nothing appended yet;
         afterwards: r is nonempty, and its last element is the element scanned last.
  3. In the body: append a[i] only when r is empty or a[i] differs from r's last element.   R1
     Why this keeps r strictly increasing: a is sorted, so a[i] is at least the element
     scanned last, which the R3 invariant says is r's last element; "differs" then means
     "is larger" (the R4 probe shows that "differs" alone is not enough).                  R3, R4
     When a[i] is skipped, it equals r's last element, so it is already in r.               R2
  4. After the loop (i = |a|) the invariants give the postconditions; the verifier sees
     a[..|a|] == a by itself (R2 probe).                                                    R2
  Checkpoints. Steps 1–3 without the start part of the R3 invariant, or without its afterwards
  part, or without both: one error, "this invariant could not be proved to be maintained by the
  loop", on the strictly-increasing invariant. Without the strictly-increasing invariant: "a
  postcondition could not be proved on this return path" on the first ensures; without the
  element-set invariant, the same error on the second ensures.
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method Dedup(a: seq<int>) returns (r: seq<int>)
  requires Sorted(a)
  ensures forall i, j :: 0 <= i < j < |r| ==> r[i] < r[j]
  ensures forall x :: x in r <==> x in a
// END SPEC
{
  r := [];
  for i := 0 to |a|
    invariant forall p, q :: 0 <= p < q < |r| ==> r[p] < r[q]
    invariant forall x :: x in r <==> x in a[..i]
    invariant i == 0 ==> |r| == 0
    invariant i > 0 ==> |r| > 0 && r[|r| - 1] == a[i - 1]
  {
    if |r| == 0 || r[|r| - 1] != a[i] {
      r := r + [a[i]];
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Append a[i] only when r is empty or a[i] differs from r's last element (R1). Besides one
    invariant per postcondition (R4, R2), the loop needs one that remembers r's last element (R3).
H2. Because a is sorted, a[i] >= a[i - 1], and the R3 invariant says a[i - 1] is r's last element;
    so "differs" means "is larger", which keeps r strictly increasing (R4). The R3 invariant needs
    its start part (i == 0) as well: the element-set invariant implies that r is empty at i = 0,
    but the verifier does not derive |r| == 0 from "nothing is in r", so without the start part
    the first pass breaks the strictly-increasing invariant.
H3. invariant forall x :: x in r <==> x in a[..i]
    invariant i == 0 ==> |r| == 0
    invariant i > 0 ==> |r| > 0 && r[|r| - 1] == a[i - 1]
*/
