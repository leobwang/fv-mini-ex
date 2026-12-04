// M156 | LSM merge of two sorted runs with shadowing | 20 min | datatypes, tuples, two-pointer loop, decreases, lemma, induction, sequence append, LSM tree, compaction, storage engines
// GOAL
//   An LSM tree (log-structured merge tree) keeps an int-keyed map as sorted runs, newest first.
//   A run is a seq of (key, Entry) pairs with strictly increasing keys (StrictlySorted). Entry is
//   Put(v) (written with value v) or Del (a tombstone: deleted); Option<T> is None or Some(value).
//   Find(r, k) looks k up in run r from the front. Visible(newer, older, k) is what a read sees:
//   newer's entry if newer holds k (a Del included: it shadows older's), else older's.
//   Write Merge(newer, older), a compaction: a sorted run out with Find(out, k) ==
//   Visible(newer, older, k) for every k. A key in both runs keeps only its newer entry, and
//   tombstones stay (runs below may still hold the key). StrictlySorted, Find and Visible are
//   ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Merge
  1. Two pointers, i into newer and j into older, both from 0; out starts empty. Loop while
     either run has pairs left: `while i < |newer| || j < |older|`. With `||` in the guard Dafny
     guesses no measure, so give `decreases` yourself, with the bound invariants.            R4
  2. Invariants (each in words; W1 shows the same shapes on one list):
       bounds:                      i <= |newer| && j <= |older|                           R4
       out is a run:                StrictlySorted(out)
       every key in out is below newer's head (when i < |newer|), and below older's head
       (when j < |older|):          forall t :: 0 <= t < |out| && i < |newer| ==> …     W1
       out, then the rest: for every k, Visible(newer, older, k) is Find(out, k) when that
       is Some, and otherwise Visible of the unread rests newer[i..] and older[j..].   R1, W1
  3. The body: three cases on the heads' keys (a run that is used up loses every comparison).
       newer's key smaller (or older used up):  append newer[i]; i + 1
       older's key smaller (or newer used up):  append older[j]; j + 1
       equal keys:                              append newer[i] ONLY; i + 1 and j + 1
  4. Two lemmas of your own, below Merge (outside the spec):
       append:      Find(r + [p], k) is Find(r, k) when that is Some, else Some(p.1) when
                    p.0 == k, else None. Dafny does the induction by itself; it needs one
                    extensionality assert (sequences equal element by element are equal):
                    the tail of r + [p] is r[1..] + [p].                                     R2
       below head:  in a StrictlySorted nonempty r, a key k < r[0].0 is not found: None.
                    Dafny proves it with an empty body. Its requires is not the guide's
                    R3_AllAbove (k below EVERY key of r): it asks for r nonempty.            R3
     Call the append lemma before each append. Call the below-head lemma only in the case
     "older's key smaller", on newer[i..], and only when i < |newer|: older's key is then not
     in newer's rest, so nothing there shadows it.                                           R3
  No step is needed for: moving the rest invariant from newer[i..] to newer[i + 1..] (R1);
  StrictlySorted(out + [p]) once every key in out is below p's key; the postconditions after
  the loop, where both rests are empty.
  Checkpoints. Without the decreases: "cannot prove termination; try supplying a decreases
  clause for the loop" at the while. Without the bound invariant: "lower bound out of range" on
  newer[i..] and older[j..] in the rest invariant, "index out of range" on newer[i] or older[j]
  in the comparisons, and a postcondition error. Without either head invariant: "this
  invariant could not be proved to be maintained by the loop" on StrictlySorted(out). Without
  the below-head call, or appending older[j] on equal keys, or skipping Del entries: that error
  on the rest invariant. Appending both pairs on equal keys: that error on StrictlySorted(out).
  The below-head call without the i < |newer| test: "a precondition for this call could not be
  proved", related location the lemma's requires. An empty append-lemma body: "a postcondition
  could not be proved on this return path" at the lemma.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)
datatype Entry = Put(v: int) | Del

ghost predicate StrictlySorted(r: seq<(int, Entry)>) {
  forall i, j :: 0 <= i < j < |r| ==> r[i].0 < r[j].0
}

ghost function Find(r: seq<(int, Entry)>, k: int): Option<Entry> {
  if |r| == 0 then None else if r[0].0 == k then Some(r[0].1) else Find(r[1..], k)
}

ghost function Visible(newer: seq<(int, Entry)>, older: seq<(int, Entry)>, k: int): Option<Entry> {
  if Find(newer, k).Some? then Find(newer, k) else Find(older, k)
}

method Merge(newer: seq<(int, Entry)>, older: seq<(int, Entry)>) returns (out: seq<(int, Entry)>)
  requires StrictlySorted(newer) && StrictlySorted(older)
  ensures StrictlySorted(out)
  ensures forall k :: Find(out, k) == Visible(newer, older, k)
// END SPEC
{
  out := [];
  var i, j := 0, 0;
  while i < |newer| || j < |older|
    invariant i <= |newer| && j <= |older|
    invariant StrictlySorted(out)
    invariant forall t :: 0 <= t < |out| && i < |newer| ==> out[t].0 < newer[i].0
    invariant forall t :: 0 <= t < |out| && j < |older| ==> out[t].0 < older[j].0
    invariant forall k :: Visible(newer, older, k) == if Find(out, k).Some? then Find(out, k) else Visible(newer[i..], older[j..], k)
    decreases |newer| - i + |older| - j
  {
    if j == |older| || (i < |newer| && newer[i].0 < older[j].0) {
      FindAppend(out, newer[i]);
      out := out + [newer[i]];
      i := i + 1;
    } else if i == |newer| || older[j].0 < newer[i].0 {
      // WHY: newer's rest is not empty and starts above older[j]'s key, so it does not shadow it.
      if i < |newer| { BelowHead(newer[i..], older[j].0); }
      FindAppend(out, older[j]);
      out := out + [older[j]];
      j := j + 1;
    } else {
      FindAppend(out, newer[i]);
      out := out + [newer[i]];
      i, j := i + 1, j + 1;
    }
  }
}

lemma FindAppend(r: seq<(int, Entry)>, p: (int, Entry))
  ensures forall k :: Find(r + [p], k) == if Find(r, k).Some? then Find(r, k) else if p.0 == k then Some(p.1) else None
{
  if |r| > 0 {
    assert (r + [p])[1..] == r[1..] + [p];
  }
}

lemma BelowHead(r: seq<(int, Entry)>, k: int)
  requires StrictlySorted(r) && |r| > 0 && k < r[0].0
  ensures Find(r, k) == None
{}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. This is a sorted merge (two pointers, append at the back) with one twist: on equal keys only
    the newer pair goes out, and both pointers move. Del pairs are copied like Put pairs.
H2. Invariants: bounds (R4), out sorted with every out key below both heads, and "out, then the
    rest" over newer[i..] and older[j..] (W1 on one list). Find reads from the front while out
    grows at the back, so prove the append lemma (R2) and call it before every append; the
    older-smaller case also needs the below-head lemma on newer[i..] (R3). decreases: R4.
H3. invariant forall k :: Visible(newer, older, k) ==
                if Find(out, k).Some? then Find(out, k) else Visible(newer[i..], older[j..], k)
    decreases |newer| - i + |older| - j
    lemma FindAppend(r: seq<(int, Entry)>, p: (int, Entry))
      ensures forall k :: Find(r + [p], k) == if Find(r, k).Some? then Find(r, k)
                                              else if p.0 == k then Some(p.1) else None
    (body: if |r| > 0 { assert (r + [p])[1..] == r[1..] + [p]; })
*/
