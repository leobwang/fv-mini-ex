/* Guide for M027 (Dedup a sorted sequence).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M027_dedup_sorted/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M027` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorted input, no dedup).
Assumed: Dafny basics (methods, `requires`/`ensures`, loops with invariants, sequences and slices).
*/
module M027Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Every entry builds an output sequence `out` by appending, one pass of a loop at a time:
  //   R2 keeps the positive elements of s,   R3 records i / 2 for every even i below n,
  //   R4 keeps the running records of s (each element larger than every one before it),
  //   W1 lists the positions where a new run of equal elements starts in s.

  // k is a position of s where a new run of equal elements starts (W1).
  predicate RunStart(s: seq<int>, k: int) { 0 <= k < |s| && (k == 0 || s[k] != s[k - 1]) }

  // ==== Part R ===============================================================================

  // R1 · `t := t + [v];` (append) changes the CONTEXT: afterwards |t| is one larger, its last
  // element t[|t| - 1] is v, every earlier element is unchanged, and x in t holds exactly when x
  // was in t before or x == v. Reading the last element s[|s| - 1] needs |s| > 0.
  method R1_append(s: seq<int>, v: int) returns (t: seq<int>)
    ensures |t| == |s| + 1 && t[|t| - 1] == v
  {
    // ? var last := s[|s| - 1];
    t := s;
    t := t + [v];                   // ◀ R1
    // ? assert forall k :: 0 <= k < |s| ==> t[k] == s[k];
    // ? assert forall x :: x in t <==> x in s || x == v;
  }

  // R2 · an element-set invariant `forall x :: x in out <==> (x in s[..i] && P(x))` changes the
  // GOAL LIST: "out holds exactly the wanted elements of the part already scanned". Both
  // directions of <==> matter: nothing is missing, nothing extra. One pass keeps it with no help:
  // the verifier splits x in s[..i + 1] into x in s[..i] || x == s[i] by itself. After the loop,
  // s[..|s|] is s, which it also sees by itself here.
  method R2_positives(s: seq<int>) returns (out: seq<int>)
    ensures forall x :: x in out <==> x in s && x > 0
  {
    out := [];
    for i := 0 to |s|
      invariant forall x :: x in out <==> x in s[..i] && x > 0   // ◀ R2
    {
      // ? assert forall x :: x in s[..i + 1] <==> x in s[..i] || x == s[i];
      if s[i] > 0 { out := out + [s[i]]; }
    }
    // ? assert s[..|s|] == s;
  }

  // R3 · a last-element invariant changes the GOAL LIST: it remembers what the last element of
  // out is, in terms of the pass before. It has two parts, and each is needed:
  //   start:      i == 0 ==> |out| == 0                  (nothing appended yet)
  //   afterwards: i > 0 ==> |out| > 0 && out[|out| - 1] == (the value of pass i - 1)
  // The loop forgets everything about out that is not in an invariant, even that out is still
  // empty when the loop runs zero times: here no other invariant says anything about out at i = 0.
  method R3_halves(n: nat) returns (out: seq<int>)
    ensures n == 0 ==> |out| == 0
    ensures n > 0 ==> |out| > 0 && out[|out| - 1] == (n - 1) / 2
  {
    out := [];
    for i := 0 to n
      invariant i == 0 ==> |out| == 0                                   // ◀ R3
      invariant i > 0 ==> |out| > 0 && out[|out| - 1] == (i - 1) / 2    // ◀ R3
    {
      // ? assert i % 2 == 1 ==> (i - 1) / 2 == i / 2;
      if i % 2 == 0 { out := out + [i / 2]; }
    }
  }

  // R4 · a strictly-increasing invariant `forall p, q :: 0 <= p < q < |out| ==> out[p] < out[q]`
  // changes the GOAL LIST. Appending v keeps it exactly when v is larger than the last element
  // (or out is empty): the verifier chains out[p] < out[|out| - 1] < v by itself. Appending a v
  // that only DIFFERS from the last element does not keep it.
  method R4_records(s: seq<int>) returns (out: seq<int>)
    ensures forall p, q :: 0 <= p < q < |out| ==> out[p] < out[q]
  {
    out := [];
    for i := 0 to |s|
      invariant forall p, q :: 0 <= p < q < |out| ==> out[p] < out[q]   // ◀ R4
    {
      // ? if |out| > 0 && s[i] != out[|out| - 1] { out := out + [s[i]]; }
      if |out| == 0 || s[i] > out[|out| - 1] {
        // ? assert forall p :: 0 <= p < |out| ==> out[p] < s[i];
        out := out + [s[i]];
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: the positions where a new run of equal elements starts in s
  // (RunStart: position 0, and every k with s[k] != s[k - 1]).
  //   out is strictly increasing (R4);
  //   out holds exactly the run starts among the positions already scanned (R2);
  //   the last element of out is below i (R3, as a bound instead of an equation): appending i
  //   then keeps out strictly increasing.
  method W1_run_starts(s: seq<int>) returns (out: seq<int>)
    ensures forall p, q :: 0 <= p < q < |out| ==> out[p] < out[q]
    ensures forall k :: k in out <==> RunStart(s, k)
  {
    out := [];
    for i := 0 to |s|
      invariant forall p, q :: 0 <= p < q < |out| ==> out[p] < out[q]   // ◀ W1
      invariant forall k :: k in out <==> k < i && RunStart(s, k)       // ◀ W1
      invariant |out| > 0 ==> out[|out| - 1] < i                        // ◀ W1
    {
      if RunStart(s, i) { out := out + [i]; }   // R1
    }
  }
}
