// H041 | Union-find with ranks and path compression | 60-120 min | union-find, ghost parameters, ghost out-parameter, termination measure from a ghost bound, induction lemma, path compression, partition-join spec [R28]
// GOAL
//   Union-find on the elements 0..n-1 as a forest stored in two arrays of length n:
//   parent[x] is x's parent (x is a root when parent[x] == x), and rank[x] is a number that
//   grows strictly from a child to its parent. root is a ghost sequence (specs and ghost code
//   may use it, compiled code may not): root[x] is the root of x's tree, so x and y are in the
//   same class exactly when root[x] == root[y]. Valid(parent, rank, root) ties the three
//   together: every entry of parent and root is < n; a node has its parent's root
//   (root[parent[i]] == root[i]); root[i] is itself a root (parent[root[i]] == root[i]), and a
//   node that is its own parent is its own root; and rank[parent[i]] > rank[i] whenever
//   parent[i] != i. Join(s, t, a, b) is M075's partition join: the classes of t are the classes
//   of s with a's and b's merged. MakeSets(n) starts with n one-element classes. Find(.., x)
//   returns x's root, keeps root, and compresses: afterwards parent[x] is that root.
//   Union(.., a, b) merges the classes of a and b and returns the new ghost map root'. It should
//   link by rank (the root of lower rank goes under the other, which keeps trees shallow), but
//   the spec checks only Valid and Join: keeping to that policy is up to you.
//   No signature has decreases *, so the loop that walks up to a root must be proved to stop.
//   The milestone MaxRankBound carries {:induction false}: Dafny's automatic induction is off,
//   so its induction hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used. Each
//   MILESTONE has its own short plan.

/* SKELETON · MakeSets
  1. Allocate parent with an initializer lambda that makes every element its own parent, and
     rank with any start values (a forest of roots has no parent-child pair to order).        R2
  2. The ghost out-parameter root: a sequence built with seq(n, …), each element its own
     root. It is ghost, so this line is ghost code and costs nothing at run time.         R1, R2
  3. Two separate new expressions give fresh(parent), fresh(rank) and parent != rank; Valid
     then follows with no step.
  Checkpoints. Allocating parent without the initializer (new nat[n]): "a postcondition could
  not be proved on this return path" on the Valid ensures. Allocating rank without one: still
  verifies. Leaving root unassigned: three such errors on the Valid ensures, plus "out-parameter
  'root', which is subject to definite-assignment rules, might be uninitialized at this return
  point".
*/

// BEGIN SPEC
ghost predicate Valid(parent: seq<nat>, rank: seq<nat>, root: seq<nat>)
{
  |rank| == |parent| && |root| == |parent| &&
  forall i :: 0 <= i < |parent| ==>
    parent[i] < |parent| && root[i] < |parent| &&
    root[parent[i]] == root[i] && parent[root[i]] == root[i] &&
    (parent[i] == i ==> root[i] == i) &&
    (parent[i] != i ==> rank[parent[i]] > rank[i])
}

ghost predicate Join(s: seq<nat>, t: seq<nat>, a: nat, b: nat)
  requires |t| == |s| && a < |s| && b < |s|
{
  forall x, y :: 0 <= x < |s| && 0 <= y < |s| ==>
    (t[x] == t[y] <==> s[x] == s[y] || (s[x] == s[a] && s[y] == s[b]) || (s[x] == s[b] && s[y] == s[a]))
}

method MakeSets(n: nat) returns (parent: array<nat>, rank: array<nat>, ghost root: seq<nat>)
  ensures fresh(parent) && fresh(rank) && parent != rank && parent.Length == n
  ensures Valid(parent[..], rank[..], root)
  ensures forall i :: 0 <= i < n ==> root[i] == i
// END SPEC
{
  parent := new nat[n](i => i);
  rank := new nat[n](i => 0);
  root := seq(n, i => i);
}

// MILESTONE (optional: change or delete)
// The largest entry of s (0 for the empty sequence). Ghost: it is only used in a decreases
// clause. Peel off the last element, like M020's Sum.
ghost function MaxRank(s: seq<nat>): nat
{
  if |s| == 0 then 0
  else if s[|s| - 1] > MaxRank(s[..|s| - 1]) then s[|s| - 1]
  else MaxRank(s[..|s| - 1])
}

// MILESTONE (optional: change or delete)
// Every entry is at most MaxRank. Plan: an induction on |s| that follows MaxRank's recursion:
// when s is nonempty, the recursive call on s without its last element is the induction
// hypothesis, and the verifier does the rest (R3).
// Keep {:induction false}: without it Dafny makes the recursive call for you, and R3 is never
// practiced.
// Checkpoint. Without the recursive call: "a postcondition could not be proved on this return
// path", on the ensures.
lemma {:induction false} MaxRankBound(s: seq<nat>)
  ensures forall i :: 0 <= i < |s| ==> s[i] <= MaxRank(s)
  decreases |s|
{
  if |s| > 0 {
    MaxRankBound(s[..|s| - 1]);
  }
}

// MILESTONE (optional: change or delete)
// Walk from x up to its root, without changing anything. The second ensures is what path
// compression needs: the root is x itself, or strictly above x in rank.
// Plan: r starts at x and moves to parent[r] while r is not a root. Termination: rank[r]
// grows on every step and never passes MaxRank(rank[..]), so their difference is the measure;
// the bound lemma, called once before the loop, keeps it >= 0 (R4). Invariants: r is in range
// and in x's class; r is x or strictly above x in rank (W1).
// Checkpoints: see the SKELETON of Find.
method Climb(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, x: nat) returns (r: nat)
  requires Valid(parent[..], rank[..], root) && x < parent.Length
  ensures r == root[x] && (r == x || rank[r] > rank[x])
{
  MaxRankBound(rank[..]);
  r := x;
  while parent[r] != r
    invariant r < parent.Length && root[r] == root[x]
    invariant r == x || rank[r] > rank[x]  // WHY: rank[r] >= rank[x] is too weak for Find's compression
    decreases MaxRank(rank[..]) - rank[r]
  {
    r := parent[r];
  }
}

/* SKELETON · Find
  1. MaxRank and MaxRankBound (milestones): a ghost upper bound for every rank, proved by an
     induction that follows MaxRank's recursion.                                             R3
  2. Climb (milestone): walk r := parent[r] until parent[r] == r. The guard is not a
     comparison, so Dafny guesses no measure: write a decreases clause, the ghost bound minus
     rank[r], and call the bound lemma once before the loop so that it stays >= 0.           R4
  3. Climb's invariants: r is in range and has x's root; r is x itself or strictly above x in
     rank. The loop writes nothing, so Valid and every array cell stay known with no
     invariant.                                                                               W1
  4. Find itself: r := Climb(…), then compress, parent[x] := r. The verifier re-proves Valid
     for the updated parent[..] by itself (R5's first probe), using Climb's rank fact for the
     one changed parent; rank is not written, since parent != rank.                          R5
  Checkpoints. Without the decreases clause: "cannot prove termination; try supplying a
  decreases clause for the loop". Without the bound lemma call: "decreases expression must be
  bounded below by 0 at end of loop iteration", on the decreases line. With the measure
  rank[root[x]] - rank[r] instead: that error plus "result of operation might violate subset
  type constraint for 'nat'". With the weaker invariant rank[r] >= rank[x]: "a postcondition
  could not be proved on this return path" on Climb's second ensures. With that ensures left
  out of Climb instead: the same error in Find, on its Valid ensures. Without the compression
  write: the same error on parent[x] == r.
*/

// BEGIN SPEC
method Find(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, x: nat) returns (r: nat)
  requires parent != rank && Valid(parent[..], rank[..], root) && x < parent.Length
  modifies parent
  ensures Valid(parent[..], rank[..], root)
  ensures r == root[x] && parent[x] == r
// END SPEC
{
  r := Climb(parent, rank, root, x);
  parent[x] := r;
}

// MILESTONE (optional: change or delete)
// Link two different roots: the root of lower rank goes under the other one, whose rank goes
// up by 1 when the two ranks are equal. root' redirects every element of the lower root's
// class to the higher root.
// Plan: order the two roots by rank with a simultaneous assignment (lo, hi), write
// parent[lo] := hi, bump rank[hi] on a tie, and build root' with seq(|root|, i requires … =>
// …) (R1, R2, W2). Valid and Join then need no step.
// Checkpoints: see the SKELETON of Union.
method Link(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, ra: nat, rb: nat) returns (ghost root': seq<nat>)
  requires parent != rank && Valid(parent[..], rank[..], root)
  requires ra < parent.Length && rb < parent.Length && ra != rb
  requires root[ra] == ra && root[rb] == rb
  modifies parent, rank
  ensures |root'| == |root| && Valid(parent[..], rank[..], root')
  ensures Join(root, root', ra, rb)
{
  var lo, hi := ra, rb;
  if rank[lo] > rank[hi] {
    lo, hi := hi, lo;
  }
  parent[lo] := hi;
  if rank[lo] == rank[hi] {
    rank[hi] := rank[hi] + 1;  // WHY: on a tie, hi must end strictly above its new child lo
  }
  root' := seq(|root|, i requires 0 <= i < |root| => if root[i] == lo then hi else root[i]);
}

/* SKELETON · Union
  1. Find both roots: ra := Find(…, a); rb := Find(…, b). Each call keeps Valid and the
     same ghost root (its ensures). After the second call ra == root[a] is still known (ra is
     a local and root a ghost value, neither in the heap); parent[a] == ra is not.            R5
  2. Same root: a and b are already in one class. root' := root, and Join holds with no step.
  3. Different roots: Link them (milestone). Compiled code reads only parent and rank; the
     new root' is ghost code that may read the compiled locals ra and rb.                 R1, W2
  4. Link: order the roots by rank, parent[lo] := hi, bump rank[hi] on a tie, and build root'
     with seq(|root|, i requires … => if root[i] == lo then hi else root[i]).             R2, W2
     Link's Join speaks of ra and rb; Union's of a and b. The verifier connects them by itself
     (root[a] == ra, root[ra] == ra).
  Checkpoints. Without the same-root case (calling Link when ra == rb): "a precondition for
  this call could not be proved" at the Link call, on ra != rb. Without the rank bump in Link:
  "a postcondition could not be proved on this return path" on Link's Valid ensures. Without
  the order step (always parent[ra] := rb): the same error. With root' := root in Link: the
  same error again; the failed Valid is assumed afterwards, and Join is not reported. Without
  the lambda's requires: "index out of range" at root[i].
*/

// BEGIN SPEC
method Union(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, a: nat, b: nat) returns (ghost root': seq<nat>)
  requires parent != rank && Valid(parent[..], rank[..], root) && a < parent.Length && b < parent.Length
  modifies parent, rank
  ensures |root'| == |root| && Valid(parent[..], rank[..], root')
  ensures Join(root, root', a, b)
// END SPEC
{
  var ra := Find(parent, rank, root, a);
  var rb := Find(parent, rank, root, b);
  if ra == rb {
    root' := root;
  } else {
    root' := Link(parent, rank, root, ra, rb);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The loop up to the root has no natural measure: the guard parent[r] != r is not a
    comparison. Ranks grow along every parent pointer, so a ghost upper bound on all ranks
    gives one (R3 + R4, W1 on a hill-climbing table). Union is two Finds and a link; the new
    ghost root' is built in one line with seq(…) (R1, R2, W2).
H2. MaxRank(s): the larger of the last element and MaxRank of the rest; MaxRankBound by
    induction on |s|. Climb: call MaxRankBound(rank[..]) once, then loop with
    decreases MaxRank(rank[..]) - rank[r] and two invariants (in x's class; x itself or
    strictly higher). Find: Climb, then parent[x] := r. Link: lower rank under higher, bump on
    a tie, root' redirects lo's class to hi. Union: if the two roots are equal, root' := root.
H3. Climb:  invariant r < parent.Length && root[r] == root[x]
            invariant r == x || rank[r] > rank[x]
            decreases MaxRank(rank[..]) - rank[r]
    Link:   var lo, hi := ra, rb;  if rank[lo] > rank[hi] { lo, hi := hi, lo; }
            parent[lo] := hi;  if rank[lo] == rank[hi] { rank[hi] := rank[hi] + 1; }
            root' := seq(|root|, i requires 0 <= i < |root| => if root[i] == lo then hi else root[i]);
*/
