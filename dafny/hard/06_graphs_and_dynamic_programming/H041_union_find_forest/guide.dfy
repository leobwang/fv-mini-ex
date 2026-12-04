/* Guide for H041 (Union-find with ranks and path compression).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H041_union_find_forest/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H041` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects: a sum of a
sequence, a hill-climbing table, and arrays of small numbers.
Part W: entries combined, on the same objects: no forest, no parent or rank arrays, no roots.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `modifies`, loops with invariants,
arrays, sequences, `a[..]`, `old`), and M075's union-find model.
*/
module H041Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s) is the sum of a sequence of naturals. It peels off the LAST element, like M020's Sum.
  ghost function Total(s: seq<nat>): nat
  {
    if |s| == 0 then 0 else Total(s[..|s| - 1]) + s[|s| - 1]
  }

  // A hill-climbing table: from position i you move to up[i], which is strictly higher in h,
  // unless up[i] == i (i is a peak). The heights h exist only for the proof.
  ghost predicate Climbs(up: seq<nat>, h: seq<nat>)
  {
    |h| == |up| && forall i :: 0 <= i < |up| ==> up[i] < |up| && (up[i] != i ==> h[up[i]] > h[i])
  }

  // Every entry of s is below n.
  ghost predicate AllBelow(s: seq<nat>, n: nat)
  {
    forall i :: 0 <= i < |s| ==> s[i] < n
  }

  // ==== Part R ===============================================================================

  // R1 · a ghost parameter `ghost s` and a ghost out-parameter `ghost t` change the GOAL LIST:
  // the caller passes s and gets t, but neither exists at run time. Specs and ghost code may read
  // them; compiled code may not (`v := s[j];` is rejected before verification). Assigning t is
  // ghost code, and ghost code may read compiled values such as v. A ghost out-parameter must
  // be assigned like any other; here it starts as a copy of s.
  method R1_ghost(a: array<nat>, ghost s: seq<nat>, j: nat) returns (v: nat, ghost t: seq<nat>)
    requires s == a[..] && j < a.Length
    ensures v == s[j] && t == s + [v]
  {
    v := a[j];
    // ? assert v == s[j];
    t := s;
    t := t + [v];   // ◀ R1
  }

  // R2 · `seq(n, i requires R(i) => e)` changes the CONTEXT: afterwards the length is n and
  // element i is e, for every i below n. The lambda is checked on its own, so an index s[i]
  // inside it needs the `requires`; the requires must then hold for every i below n.
  method R2_seq(ghost s: seq<nat>, u: nat, v: nat) returns (ghost t: seq<nat>)
    ensures |t| == |s|
    ensures forall i :: 0 <= i < |s| ==> t[i] == (if s[i] == u then v else s[i])
  {
    t := seq(|s|, i
      requires 0 <= i < |s|   // ◀ R2
      => if s[i] == u then v else s[i]);
    // ? assert forall i :: 0 <= i < |s| && s[i] != u ==> t[i] == s[i];
  }

  // R3 · a bound for every element, by induction. `{:induction false}` turns off Dafny's own
  // induction, so the recursive call on s without its last element is the induction hypothesis:
  // it changes the CONTEXT to "every element of the prefix is <= Total(prefix)". The verifier
  // unfolds Total(s) one level and does the rest.
  lemma {:induction false} R3_below_total(s: seq<nat>)
    ensures forall i :: 0 <= i < |s| ==> s[i] <= Total(s)
    decreases |s|
  {
    if |s| > 0 {
      R3_below_total(s[..|s| - 1]);   // ◀ R3
      // ? assert Total(s) == Total(s[..|s| - 1]) + s[|s| - 1];
    }
  }

  // R4 · `decreases B - h[k]` changes the GOAL LIST of a loop: every pass must make it smaller and
  // keep it >= 0. A guard such as `up[k] != k` is not a comparison, so Dafny guesses no measure.
  // Here h[k] grows on every move, and B = Total(h) is a ghost upper bound: the R3 lemma, called
  // once before the loop, says h[k] <= Total(h) for every k, which keeps the measure >= 0.
  method R4_to_peak(up: seq<nat>, ghost h: seq<nat>, x: nat) returns (k: nat)
    requires Climbs(up, h) && x < |up|
    ensures k < |up| && up[k] == k
  {
    R3_below_total(h);   // ◀ R4
    k := x;
    while up[k] != k
      invariant k < |up|
      decreases Total(h) - h[k]   // ◀ R4
    {
      // ? assert h[up[k]] > h[k];
      k := up[k];
    }
  }

  // R5 · a call to a method that modifies an array changes the CONTEXT: afterwards the caller
  // knows the callee's ensures and nothing else about that array, not even cells it did not
  // write. Values outside the heap (locals, ghost values) keep everything known about them.
  // Inside the callee, writing one cell changes a[..] to old(a[..]) with that cell replaced, and
  // a predicate over a[..] is re-proved from that.
  method Clear(a: array<nat>, j: nat)
    requires AllBelow(a[..], a.Length) && j < a.Length
    modifies a
    ensures AllBelow(a[..], a.Length)   // ◀ R5
    ensures a[j] == 0
  {
    a[j] := 0;
    // ? assert a[..] == old(a[..])[j := 0];
  }

  method R5_two_calls(a: array<nat>, j: nat, k: nat)
    requires AllBelow(a[..], a.Length) && j < a.Length && k < a.Length
    modifies a
    ensures AllBelow(a[..], a.Length)
  {
    Clear(a, j);
    var w := a[j];
    Clear(a, k);
    // ? assert w == 0;
    // ? assert a[j] == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: climb to a peak and say how high it is. The peak is the start itself, or
  // strictly higher than the start; the invariant has the same shape. `h[k] >= h[x]` would hold
  // too, but it cannot tell "moved" from "stayed".
  method W1_climb(up: seq<nat>, ghost h: seq<nat>, x: nat) returns (k: nat)
    requires Climbs(up, h) && x < |up|
    ensures k < |up| && up[k] == k
    ensures k == x || h[k] > h[x]
  {
    R3_below_total(h);
    k := x;
    while up[k] != k
      invariant k < |up|
      invariant k == x || h[k] > h[x]   // ◀ W1
      decreases Total(h) - h[k]
    {
      k := up[k];
    }
    // ? assert h[k] > h[x];
  }

  // W2 · R1 + R2: compiled code changes ONE cell, ghost code changes a whole view. Every entry
  // of the ghost view s that equals x's old value is renamed to y's old value, while the array
  // only gets b[x] := (y's value). The old values are read into compiled locals first; the ghost
  // line may read them.
  method W2_rename(b: array<nat>, ghost s: seq<nat>, x: nat, y: nat) returns (ghost t: seq<nat>)
    requires s == b[..] && x < b.Length && y < b.Length
    modifies b
    ensures b[x] == old(b[y])
    ensures |t| == |s| && forall i :: 0 <= i < |s| ==> t[i] == (if s[i] == s[x] then s[y] else s[i])
  {
    var u, v := b[x], b[y];
    // ? assert u == s[x];
    b[x] := v;
    t := s;
    t := seq(|s|, i requires 0 <= i < |s| => if s[i] == u then v else s[i]);   // ◀ W2
    // ? assert t[x] == b[x];
  }
}
