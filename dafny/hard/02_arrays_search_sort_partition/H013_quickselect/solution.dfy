// H013 | Quickselect | 40-75 min | quickselect, Lomuto partition, while true with early return, fence invariants, ghost snapshot in a loop, multiset of slices, milestones
// GOAL
//   Rearrange the int array a in place so that a[k] holds the value it would hold if a were
//   sorted: every element before position k is <= a[k], every element after it is >= a[k], and
//   multiset(a[..]) == multiset(old(a[..])) (a holds the same elements as before, each with its
//   number of copies: a permutation). Partition(a, lo, hi) is H012's Lomuto partition, now
//   frozen; its body is yours too. It rearranges only the window a[lo], …, a[hi - 1] and returns
//   a position p in it with every element of [lo, p) <= a[p] and every element of (p, hi) > a[p].
//   QuickSelect keeps a window [lo, hi) that contains k, partitions it, and keeps only the side
//   that holds k: a loop, no recursion. Values are unbounded int. The milestones are one
//   decomposition; change or delete them.
//
// GUIDE
//   Entries R1–R4, W1 and W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Partition
  H012's Partition milestone, unchanged, with H012's Swap as a milestone below. If you did
  H012, paste both bodies; it is the loop shape of H012's W1, with H012's R3.
  1. Swap (milestone below): one simultaneous assignment a[i], a[j] := a[j], a[i]; for two
     cells the verifier proves the range multiset by itself.                                H012
  2. pivot := a[hi - 1], a boundary i := lo, one loop for j := lo to hi - 1. The upper bound
     is exclusive (j runs lo, …, hi - 2), so the pivot cell is never scanned; the requires
     gives lo <= hi - 1, which a for loop needs.                                            H012
  3. Six invariants, the boundary FIRST: the left-region invariant reads a[k] for k < i, and
     only the boundary bounds i (i <= j < hi).
       the boundary:                      lo <= i <= j
       the cells left of i:               forall k :: lo <= k < i ==> …
       the scanned cells from i on:       forall k :: i <= k < j ==> …
       the pivot cell is untouched:       a[hi - 1] == …
       range permuted, outside unchanged: the last two ensures, verbatim.                   H012
  4. Body: when a[j] <= pivot, Swap(a, i, j, lo, hi) and move i on. After the loop:
     Swap(a, i, hi - 1, lo, hi); p := i.                                                    H012
  Checkpoints. With the boundary invariant after the left-region one: one error, "index out
  of range", on a[k] in the left-region invariant. Without the pivot-cell invariant: "a
  postcondition could not be proved on this return path", on both region ensures (k < p and
  p < k). Without the multiset invariant: the same error on the multiset ensures. Without the
  final Swap: the same error on the (p, hi) ensures only.
*/

// BEGIN SPEC
method Partition(a: array<int>, lo: int, hi: int) returns (p: int)
  requires 0 <= lo < hi <= a.Length
  modifies a
  ensures lo <= p < hi
  ensures forall k :: lo <= k < p ==> a[k] <= a[p]
  ensures forall k :: p < k < hi ==> a[k] > a[p]
  ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
  ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])
// END SPEC
{
  var pivot := a[hi - 1];
  var i := lo;
  for j := lo to hi - 1
    invariant lo <= i <= j
    invariant forall k :: lo <= k < i ==> a[k] <= pivot
    invariant forall k :: i <= k < j ==> a[k] > pivot
    invariant a[hi - 1] == pivot
    invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
    invariant forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])
  {
    if a[j] <= pivot {
      Swap(a, i, j, lo, hi);
      i := i + 1;
    }
  }
  Swap(a, i, hi - 1, lo, hi);
  p := i;
}

// MILESTONE (optional: change or delete)
method Swap(a: array<int>, i: int, j: int, ghost lo: int, ghost hi: int)
  requires 0 <= lo <= i < hi <= a.Length && lo <= j < hi
  modifies a
  ensures a[i] == old(a[j]) && a[j] == old(a[i])
  ensures forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k])
  ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))
{
  a[i], a[j] := a[j], a[i];
}

/* SKELETON · QuickSelect
  1. A window lo, hi := 0, a.Length that always contains k, and one loop: while true, with
     decreases hi - lo. The only way out is a return; hi := p and lo := p + 1 both shrink the
     window, since lo <= p < hi.                                                              R1
  2. Three invariants (any order: Fenced has no requires, and no invariant reads a[i]):
       the window holds k:               0 <= lo <= k < hi <= …
       a fence at lo and a fence at hi:  Fenced(a[..], lo) && …
       a is still a permutation:         multiset(a[..]) == …
     Fenced(s, m) (the milestone below) says every element left of m is <= every element
     from m on. At lo = 0 and hi = a.Length both fences hold with nothing to prove.
  3. FIRST in the body, snapshot the array: ghost var before := a[..];. old(a[..]) means the
     method's start, not this pass's start.                                                   R4
  4. var p := Partition(a, lo, hi);. Afterwards only Partition's ensures are known about a:
     the fences and the whole-array multiset are forgotten. Restore them from the snapshot
     with three milestone calls right after it, each given before and a[..]: KeepFence
     with m = lo, KeepFence with m = hi, and WindowPerm.                              R2, R3, W2
  5. p == k: return. k < p: hi := p. Otherwise lo := p + 1. Each new fence follows from the
     two old ones and Partition's two order ensures with no step: this is the narrowing.
  The milestones, after QuickSelect's body:
     KeepFence is W1 with BOTH cases: a forall statement over i, j; if lo <= j < hi (t[j]
     is in the window, possible only when m <= lo) assert t[j] is in the window's old
     multiset, else if lo <= i < hi (possible only when hi <= m) the same for t[i].       R2, W1
     WindowPerm is R3 with three pieces instead of two: split s and t at lo AND hi, then
     equate the two outer pieces (t[..lo] with s[..lo], t[hi..] with s[hi..]).                R3
  Checkpoints. Without decreases: "cannot prove termination; try supplying a decreases clause
  for the loop", at while true. Without the KeepFence call at lo: "this invariant could not be
  proved to be maintained by the loop", on Fenced(a[..], lo), plus "a postcondition could not
  be proved on this return path" at return, on the i < k ensures. Without the call at hi: the
  "maintained" error on both fences, plus the postcondition error on the k < i ensures. Without
  the WindowPerm call: the "maintained" error on the multiset invariant, plus the postcondition
  error on the multiset ensures. In KeepFence without either assert: "possible violation of
  postcondition of forall statement". In WindowPerm without any one of its four asserts: the
  postcondition error on its ensures.
*/

// BEGIN SPEC
method QuickSelect(a: array<int>, k: int)
  requires 0 <= k < a.Length
  modifies a
  ensures forall i :: 0 <= i < k ==> a[i] <= a[k]
  ensures forall i :: k < i < a.Length ==> a[k] <= a[i]
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  var lo, hi := 0, a.Length;
  while true
    invariant 0 <= lo <= k < hi <= a.Length
    invariant Fenced(a[..], lo) && Fenced(a[..], hi)
    invariant multiset(a[..]) == multiset(old(a[..]))
    decreases hi - lo
  {
    // WHY: old(a[..]) is the method's start; the lemmas need this pass's start.
    ghost var before := a[..];
    var p := Partition(a, lo, hi);
    // WHY: Partition's ensures speak of the window only; these carry the fences and the
    // whole-array multiset across the call.
    KeepFence(before, a[..], lo, hi, lo);
    KeepFence(before, a[..], lo, hi, hi);
    WindowPerm(before, a[..], lo, hi);
    if p == k {
      return;
    } else if k < p {
      hi := p;
    } else {
      lo := p + 1;
    }
  }
}

// MILESTONE (optional: change or delete; KeepFence uses Fenced)
// A fence at m: every element left of m is <= every element from m on.
ghost predicate Fenced(s: seq<int>, m: int)
{
  forall i, j :: 0 <= i < m <= j < |s| ==> s[i] <= s[j]
}

// MILESTONE (optional: change or delete)
// Permuting the window [lo, hi) and nothing else keeps a fence at m when m is not inside the
// window (m <= lo or hi <= m).
lemma KeepFence(s: seq<int>, t: seq<int>, lo: int, hi: int, m: int)
  requires 0 <= lo <= hi <= |s| == |t|
  requires m <= lo || hi <= m
  requires multiset(t[lo..hi]) == multiset(s[lo..hi])
  requires forall k :: 0 <= k < lo || hi <= k < |s| ==> t[k] == s[k]
  requires Fenced(s, m)
  ensures Fenced(t, m)
{
  forall i, j | 0 <= i < m <= j < |t| ensures t[i] <= t[j] {
    if lo <= j < hi {
      // WHY: names t[j] as some element of the old window, which lies right of m.
      assert t[j] in multiset(s[lo..hi]);
    } else if lo <= i < hi {
      assert t[i] in multiset(s[lo..hi]);
    }
  }
}

// MILESTONE (optional: change or delete)
// Permuting the window [lo, hi) and nothing else permutes the whole sequence.
lemma WindowPerm(s: seq<int>, t: seq<int>, lo: int, hi: int)
  requires 0 <= lo <= hi <= |s| == |t|
  requires multiset(t[lo..hi]) == multiset(s[lo..hi])
  requires forall k :: 0 <= k < lo || hi <= k < |s| ==> t[k] == s[k]
  ensures multiset(t) == multiset(s)
{
  // WHY: multiset(u + v) splits only on a written +; the outer pieces are equal pointwise.
  assert s == s[..lo] + s[lo..hi] + s[hi..];
  assert t == t[..lo] + t[lo..hi] + t[hi..];
  assert t[..lo] == s[..lo];
  assert t[hi..] == s[hi..];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Partition is H012's. QuickSelect: after Partition(a, lo, hi), where does k lie compared to
    p, and why can you then forget the other side for good? Write that "for good" as two
    fences around the window (milestone Fenced), and a loop that ends only by return (R1).
H2. Invariants: k in the window, Fenced(a[..], lo) && Fenced(a[..], hi), and the whole
    multiset. Partition's call forgets the last two: snapshot a[..] before it (R4) and restore
    them with KeepFence at lo and at hi (W1 with both cases, R2) and WindowPerm (R3 with three
    pieces). The narrowing itself needs no step. The loop is W2 with a window [lo, hi).
H3. invariant 0 <= lo <= k < hi <= a.Length
    invariant Fenced(a[..], lo) && Fenced(a[..], hi)
    invariant multiset(a[..]) == multiset(old(a[..]))
    decreases hi - lo
    body: ghost var before := a[..]; var p := Partition(a, lo, hi);
          KeepFence(before, a[..], lo, hi, lo); KeepFence(before, a[..], lo, hi, hi);
          WindowPerm(before, a[..], lo, hi); then return, hi := p or lo := p + 1.
    KeepFence: forall i, j | 0 <= i < m <= j < |t| ensures t[i] <= t[j] { if lo <= j < hi
      { assert t[j] in multiset(s[lo..hi]); } else if lo <= i < hi { …the same for t[i]… } }
    Partition: H012's H3.
*/
