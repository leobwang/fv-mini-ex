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

  // t follows the table: each entry but the last is a position, and the next entry is its move.
  ghost predicate Follows(up: seq<nat>, t: seq<nat>)
  {
    forall j :: 0 <= j < |t| - 1 ==> t[j] < |up| && up[t[j]] == t[j + 1]
  }

  // ==== Part R ===============================================================================

  // R1 · a ghost parameter `ghost s` and a ghost out-parameter `ghost t` change the GOAL LIST:
  // the caller passes s and gets t, but neither exists at run time. Specs and ghost code may read
  // them; compiled code may not. At the call, every out-parameter gets a name (or `_`); a name
  // bound to a ghost out-parameter is a ghost local. The caller knows about t only what the
  // callee's ensures say.
  method Pick(a: array<nat>, ghost s: seq<nat>, j: nat) returns (v: nat, ghost t: seq<nat>)
    requires s == a[..] && j < a.Length
    ensures v == s[j]
    ensures t == s + [v]   // ◀ R1
  {
    v := a[j];
    t := s + [v];
  }

  method R1_ghost(a: array<nat>, j: nat) returns (w: nat, ghost u: seq<nat>)
    requires j < a.Length
    ensures |u| == a.Length + 1 && u[a.Length] == w
  {
    w, u := Pick(a, a[..], j);
    // ? var w2, _ := Pick(a, a[..], j);
    // ? assert w == a[j];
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

  // R5 · the same measure on a recursive lemma changes its GOAL LIST: the recursive call must make
  // `B - h[i]` smaller and keep it >= 0. The lemma below walks to the peak by recursion instead of
  // a loop, and returns it (a lemma's out-parameter is ghost). Its ensures has the shape "the
  // start itself, or strictly higher": a recursive call on up[i] gives it for up[i], and one more
  // step up gives it for i.
  lemma {:induction false} R5_peak(up: seq<nat>, h: seq<nat>, i: nat) returns (k: nat)
    requires Climbs(up, h) && i < |up|
    ensures k < |up| && up[k] == k && (k == i || h[k] > h[i])
    decreases Total(h) - h[i]   // ◀ R5
  {
    if up[i] == i {
      k := i;
    } else {
      R3_below_total(h);   // ◀ R5
      k := R5_peak(up, h, up[i]);
      // ? assert h[k] > h[up[i]];
      // ? assert h[k] > h[i];
    }
  }

  // R6 · a call to a method that modifies an array changes the CONTEXT: afterwards the caller
  // knows the callee's ensures and nothing else about that array, not even cells it did not
  // write. Values outside the heap (locals, ghost values) keep everything known about them.
  // Inside the callee, writing one cell changes a[..] to old(a[..]) with that cell replaced, and
  // a predicate over a[..] is re-proved from that.
  method Clear(a: array<nat>, j: nat)
    requires AllBelow(a[..], a.Length) && j < a.Length
    modifies a
    ensures AllBelow(a[..], a.Length)   // ◀ R6
    ensures a[j] == 0
  {
    a[j] := 0;
    // ? assert a[..] == old(a[..])[j := 0];
  }

  method R6_two_calls(a: array<nat>, j: nat, k: nat)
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

  // R7 · a declared type `var j: nat := x;` changes the CONTEXT: `j >= 0` is known at every
  // point, the loop head included. Without the type, Dafny infers one from ALL the uses of j,
  // and a comparison with |up| (an int) or a walk j := up[j] makes j an int, even though x and
  // every value assigned are naturals. A loop forgets j's value, so inside it nothing says
  // j >= 0, and up[j] is "index out of range" although the invariant says j < |up|.
  // (The step is the `: nat` line alone; commented out, the declaration reads `var j := x;`.)
  method R7_steps(up: seq<nat>, x: nat, n: nat) returns (v: nat)
    requires x < |up| && AllBelow(up, |up|)
    ensures v < |up|
  {
    var j
      : nat   // ◀ R7
      := x;
    for t := 0 to n
      invariant j < |up|
    {
      // ? assert 0 <= j;
      j := up[j];
    }
    v := up[j];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4 + R6: walk to a peak, mark every position passed on the way in the array seen,
  // and return the ghost trail t of the walk. The loop writes an array, so it forgets that
  // array's old contents: one invariant says which cells are marked, and a FRAME invariant says
  // that every cell off the trail still has its old value. The trail is extended by a ghost line.
  method W1_mark(up: seq<nat>, ghost h: seq<nat>, seen: array<bool>, x: nat) returns (k: nat, ghost t: seq<nat>)
    requires Climbs(up, h) && x < |up| && seen.Length == |up|
    modifies seen
    ensures |t| >= 1 && t[0] == x && t[|t| - 1] == k && k < |up| && up[k] == k && Follows(up, t)
    ensures forall j :: 0 <= j < |t| - 1 ==> seen[t[j]]
    ensures forall i :: 0 <= i < seen.Length && i !in t ==> seen[i] == old(seen[i])
  {
    R3_below_total(h);
    k := x;
    t := [x];
    while up[k] != k
      invariant k < |up| && |t| >= 1 && t[0] == x && t[|t| - 1] == k && Follows(up, t)
      invariant forall j :: 0 <= j < |t| - 1 ==> seen[t[j]]   // ◀ W1
      invariant forall i :: 0 <= i < seen.Length && i !in t ==> seen[i] == old(seen[i])   // ◀ W1
      decreases Total(h) - h[k]
    {
      seen[k] := true;
      k := up[k];
      t := t + [k];
    }
    // ? assert seen[x];
    // ? assert x == k || seen[x];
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
