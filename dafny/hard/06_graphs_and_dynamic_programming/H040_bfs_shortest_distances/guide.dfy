/* Guide for H040 (BFS shortest distances).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H040_bfs_shortest_distances/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H040` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers and halving: no
graphs, no adjacency lists, no walks, no distances).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` and `while` loops with invariants,
arrays, sequences, sets, ghost variables), M068 (nested loops restate the outer invariants),
M070 (walk induction) and M072 (CardBelow: a set below n has at most n members; Size below is
a range version of it).
*/
module H040Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Up(s): s never goes down from one position to the next (a fact about neighbours only).
  ghost predicate Up(s: seq<int>) {
    forall i :: 0 <= i < |s| - 1 ==> s[i] <= s[i + 1]
  }

  // UpFar: Up gives every pair i <= j, by induction on the gap j - i.
  lemma {:induction false} UpFar(s: seq<int>, i: nat, j: nat)
    requires Up(s) && i <= j < |s|
    ensures s[i] <= s[j]
    decreases j - i
  {
    if i < j { UpFar(s, i, j - 1); }
  }

  // Size: a set whose members all lie in lo .. hi - 1 has at most hi - lo members (a range
  // version of M072's CardBelow, which is Size with lo == 0).
  lemma {:induction false} Size(S: set<nat>, lo: nat, hi: nat)
    requires lo <= hi
    requires forall z :: z in S ==> lo <= z < hi
    ensures |S| <= hi - lo
    decreases hi - lo
  {
    if lo < hi { Size(S - {lo}, lo + 1, hi); }
  }

  // Halve(x, k): x halved k times (rounding down).
  function Halve(x: nat, k: nat): nat {
    if k == 0 then x else Halve(x, k - 1) / 2
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases n - head` on a worklist loop changes the GOAL LIST. The loop runs while
  // head < |w|, but the body may append to w, so the end moves. Dafny guesses the measure
  // |w| - head from the guard, and an append in the same pass as head + 1 leaves it unchanged.
  // The measure that works counts what is left up to a fixed cap: n - head, kept >= 0 by the
  // invariant |w| <= n.
  method R1_grow(n: nat) returns (w: seq<nat>)
    requires n > 0
  {
    w := [0];
    var head := 0;
    while head < |w|
      invariant head <= |w| <= n                        // ◀ R1
      decreases n - head                                // ◀ R1
    {
      // ? assert head < |w| <= n;
      if |w| < n { w := w + [|w|]; }
      head := head + 1;
    }
  }

  // R2 · a ghost set that counts what a sequence holds changes the CONTEXT. The invariant
  // |b| <= n survives an append only if |b| < n before it, and nothing in the loop says how
  // long b is. Keep a ghost set S of the values appended, with |S| == |b|; adding a value not
  // in S grows it by exactly one (known with no step). The bound |S| <= n comes from the size
  // lemma, called on S + {x}: then |S| + 1 <= n, so |b| < n.
  method R2_distinct(a: seq<nat>, n: nat) returns (b: seq<nat>)
    requires forall i :: 0 <= i < |a| ==> a[i] < n
    ensures |b| <= n
  {
    b := [];
    var seen := seq(n, _ => false);
    ghost var S: set<nat> := {};
    for i := 0 to |a|
      invariant |b| <= n && |seen| == n
      invariant forall x :: x in S ==> x < n
      invariant forall x :: 0 <= x < n ==> (x in S <==> seen[x])
      invariant |S| == |b|                              // ◀ R2
    {
      var x := a[i];
      if !seen[x] {
        // ? assert |S + {x}| == |S| + 1;
        // ? assert |b| < n;
        Size(S + {x}, 0, n);                            // ◀ R2
        b := b + [x];
        seen := seen[x := true];
        S := S + {x};
      }
    }
  }

  // R3 · a ghost position index pos changes the CONTEXT: pos[x] is where the value x sits in the
  // list w, so w[pos[x]] == x. A loop over positions h then says what it has done for VALUES:
  // "x is done once its position is < h". When the pass handles w[h], the value x with
  // pos[x] == h is w[h] itself, which is what the verifier needs to keep that invariant.
  method R3_pos(w: seq<nat>, n: nat, S: set<nat>, pos: seq<nat>) returns (ok: seq<bool>)
    requires forall k :: 0 <= k < |w| ==> w[k] < n
    requires |pos| == n
    requires forall x :: x in S ==> x < n && pos[x] < |w|
    requires forall x :: x in S ==> w[pos[x]] == x      // ◀ R3
    ensures |ok| == n
    ensures forall x :: x in S ==> ok[x]
  {
    ok := seq(n, _ => false);
    for h := 0 to |w|
      invariant |ok| == n
      invariant forall x :: x in S && pos[x] < h ==> ok[x]   // ◀ R3
    {
      ok := ok[w[h] := true];
    }
    // ? assert forall x :: x in S ==> x in w;
  }

  // R4 · `forall i, j | R(i, j) ensures Q(i, j) { L(…); }` changes the CONTEXT: the body proves
  // Q for one arbitrary pair, here by a lemma call, and afterwards Q is known for every pair. A
  // lemma about sequences applies to an array's contents through a[..], and a[..][i] is a[i].
  method R4_forall(a: array<int>)
    requires Up(a[..])
    ensures forall i, j :: 0 <= i <= j < a.Length ==> a[i] <= a[j]
  {
    // ? assert forall i, j :: 0 <= i <= j < a.Length ==> a[i] <= a[j];
    forall i, j | 0 <= i <= j < a.Length
      ensures a[i] <= a[j]
    {
      // ? assert a[..][i] == a[i];
      UpFar(a[..], i, j);                               // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the values reached from x0 by halving, collected in a queue. The queue is
  // a sequence b with head (next to handle); b[head..] waits. A value is appended the first
  // time it is seen. Invariants: the counting set (R2) keeps |b| <= n, so the measure n - head
  // works (R1); pos (R3) turns "handled" into a fact about values: every seen value whose
  // position is < head has its half seen too. When head == |b|, that is every seen value.
  method W1_halving(n: nat, x0: nat) returns (seen: seq<bool>)
    requires x0 < n
    ensures |seen| == n && seen[x0]
    ensures forall x :: 0 <= x < n && seen[x] ==> seen[x / 2]
  {
    var b: seq<nat> := [x0];
    var head := 0;
    seen := seq(n, y => y == x0);
    ghost var S: set<nat> := {x0};
    ghost var pos: seq<nat> := seq(n, _ => 0);
    while head < |b|
      invariant 0 <= head <= |b| <= n && |seen| == n && |pos| == n
      invariant seen[x0]
      invariant forall k :: 0 <= k < |b| ==> b[k] < n
      invariant forall x :: x in S ==> x < n
      invariant forall x :: 0 <= x < n ==> (x in S <==> seen[x])
      invariant |S| == |b|                                                          // ◀ W1
      invariant forall x :: 0 <= x < n && seen[x] ==> pos[x] < |b| && b[pos[x]] == x // ◀ W1
      invariant forall x :: 0 <= x < n && seen[x] && pos[x] < head ==> seen[x / 2]    // ◀ W1
      decreases n - head
    {
      var y := b[head] / 2;
      if !seen[y] {
        Size(S + {y}, 0, n);                                                        // ◀ W1
        pos := pos[y := |b|];
        b := b + [y];
        seen := seen[y := true];
        S := S + {y};
      }
      head := head + 1;
    }
  }

  // W2 · R4 + an induction: a set closed under halving holds every iterate Halve(x, k) of its
  // members. The lemma inducts on k, calling itself on k - 1 (M070's walk induction, on a
  // count); the method turns it into a fact for every k with a forall statement (R4).
  lemma {:induction false} W2_iter(seen: seq<bool>, x: nat, k: nat)
    requires forall y :: 0 <= y < |seen| && seen[y] ==> seen[y / 2]
    requires x < |seen| && seen[x]
    ensures Halve(x, k) < |seen| && seen[Halve(x, k)]
    decreases k
  {
    if k > 0 { W2_iter(seen, x, k - 1); }                // ◀ W2
  }

  method W2_all(seen: seq<bool>, x: nat)
    requires forall y :: 0 <= y < |seen| && seen[y] ==> seen[y / 2]
    requires x < |seen| && seen[x]
    ensures forall k: nat :: Halve(x, k) < |seen| && seen[Halve(x, k)]
  {
    forall k: nat
      ensures Halve(x, k) < |seen| && seen[Halve(x, k)]
    {
      W2_iter(seen, x, k);                               // ◀ W2
    }
  }
}
