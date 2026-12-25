// H041 | Union-find with ranks and path compression | 60-120 min | union-find, ghost parameters, ghost out-parameters, termination measure from a ghost bound, induction along a path, full path compression, frame invariant, union by rank, partition-join spec [R28]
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
//   of s with a's and b's merged. MakeSets(n) starts with n one-element classes.
//   Find(.., x) returns x's root r and compresses the WHOLE path. It also returns a ghost
//   sequence path, and PathUp(P, path, x, r) says that path is the walk x, P[x], P[P[x]], …, r
//   in P, the parent array before the call. Afterwards every node of path points at r, and
//   every other entry of parent is unchanged.
//   Union(.., a, b) merges the classes of a and b, returns the new ghost map root', and links
//   by rank. ByRank(r0, r1, A, B), for the ranks r0 before and r1 after and the two old roots
//   A and B, says that a rank changes only when A != B and their ranks were equal, and then
//   only at A or B, by exactly 1. Every entry of parent that Union changes points at the
//   element's old root (a compression) or its new root (the link).
//   No signature has decreases *, so every walk up to a root must be proved to stop.
//   The milestone MaxRankBound carries {:induction false}: Dafny's automatic induction is off,
//   so its induction hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R7 and W1–W2: one per construct, each an experiment (toggle its step, see the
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

// MILESTONE (optional: change or delete; MaxRankBound uses MaxRank)
// The largest entry of s (0 for the empty sequence). Ghost: it is only used in decreases
// clauses. Peel off the last element, like M020's Sum.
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
// Walk from x up to its root, without changing anything.
// Plan: r starts at x and moves to parent[r] while r is not a root. Termination: rank[r]
// grows on every step and never passes MaxRank(rank[..]), so their difference is the measure;
// the bound lemma, called once before the loop, keeps it >= 0 (R4). Invariant: r is in range
// and in x's class.
// Checkpoints: see the SKELETON of Find.
method Climb(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, x: nat) returns (r: nat)
  requires Valid(parent[..], rank[..], root) && x < parent.Length
  ensures r == root[x]
{
  MaxRankBound(rank[..]);
  r := x;
  while parent[r] != r
    invariant r < parent.Length && root[r] == root[x]
    decreases MaxRank(rank[..]) - rank[r]
  {
    r := parent[r];
  }
}

// MILESTONE (optional: change or delete)
// A node that is not a root has a strictly smaller rank than its root. Valid says this only
// for a node and its parent; the root may be many steps up.
// Plan: an induction along the path up, as a recursive lemma call on parent[i]. The path has
// no length to shrink, so give the lemma Climb's measure as a decreases clause, and call the
// bound lemma before the recursive call (R5).
lemma RankBelowRoot(parent: seq<nat>, rank: seq<nat>, root: seq<nat>, i: nat)
  requires Valid(parent, rank, root) && i < |parent|
  ensures i == root[i] || rank[i] < rank[root[i]]
  decreases MaxRank(rank) - rank[i]
{
  if parent[i] != i {
    MaxRankBound(rank);  // WHY: keeps the measure of the recursive call >= 0
    RankBelowRoot(parent, rank, root, parent[i]);
  }
}

/* SKELETON · Find
  1. MaxRank and MaxRankBound (milestones): a ghost upper bound for every rank, proved by an
     induction that follows MaxRank's recursion.                                             R3
  2. Climb (milestone): walk r := parent[r] until parent[r] == r. The guard is not a
     comparison, so Dafny guesses no measure: write a decreases clause, the ghost bound minus
     rank[r], and call the bound lemma once before the loop so that it stays >= 0. The loop
     writes nothing, so Valid stays known with no invariant.                                 R4
  3. RankBelowRoot (milestone): the same measure, now on a recursive lemma.                  R5
  4. Find: r := Climb(…). Then a second walk from x, declared with its type,
     var y: nat := x; (without `: nat` Dafny infers int for y, so y >= 0 is unknown in the
     loop: R7), and the ghost path := [x]. Each pass calls RankBelowRoot on y, saves
     next := parent[y], compresses parent[y] := r, appends next to path and moves y := next;
     it stops when y == r. Same measure as Climb, and the bound lemma once before the loop.
     Seven invariants, in this order:
       Valid still holds (this loop writes the array it walks);
       y is in range and root[y] == r;
       PathUp(old(parent[..]), path, x, y): the path so far, in the old array;
       every path node before y points at r;
       every path node has rank <= rank[y], so next is not on the path yet;
       every node off the path keeps its old parent (a frame invariant);
       y itself still has its old parent.                                     R1, R6, R7, W1
     The ghost path is built by ghost lines; compiled code never reads it.
  Checkpoints. In Climb: without the decreases clause, "cannot prove termination; try
  supplying a decreases clause for the loop"; without the bound lemma call, "decreases
  expression must be bounded below by 0 at end of loop iteration", on the decreases line; with
  the measure rank[root[x]] - rank[r] instead, that error plus "result of operation might
  violate subset type constraint for 'nat'". In RankBelowRoot: without the decreases clause,
  "cannot prove termination; try supplying a decreases clause" at the recursive call; without
  the bound lemma call, "decreases expression must be bounded below by 0" there. In Find, with
  the invariants in the order above (another order can change which error you see): without
  the RankBelowRoot call, "this invariant could not be proved to be maintained by the loop" on
  Valid; without the rank invariant, the same error on parent[y] == old(parent[y]); without
  "every path node before y points at r", "a postcondition could not be proved on this return
  path" on the ensures parent[path[k]] == r; without the frame invariant, "Verification out of
  resource (Find)". Declaring var y := x; with no type: "index out of range" at root[y] in the
  invariant y < parent.Length && root[y] == r (the same error with the two halves on separate
  lines; with the PathUp invariant moved above root[y] == r, "value does not satisfy the subset
  constraints of 'nat'" on PathUp instead). Without the type, a first invariant 0 <= y on its
  own line also verifies; folded in as 0 <= y < parent.Length it gives "Verification out of
  resource (Find)". Compressing x alone (RankBelowRoot on x, parent[x] := r, path := [x, r], no
  second loop): the postcondition error on the PathUp ensures, since the old parent of x need
  not be r.
*/

// BEGIN SPEC
ghost predicate PathUp(P: seq<nat>, p: seq<nat>, x: nat, r: nat)
{
  |p| >= 1 && p[0] == x && p[|p| - 1] == r &&
  (forall k :: 0 <= k < |p| ==> p[k] < |P|) &&
  (forall k :: 0 <= k < |p| - 1 ==> P[p[k]] == p[k + 1])
}

method Find(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, x: nat) returns (r: nat, ghost path: seq<nat>)
  requires parent != rank && Valid(parent[..], rank[..], root) && x < parent.Length
  modifies parent
  ensures Valid(parent[..], rank[..], root)
  ensures r == root[x] && PathUp(old(parent[..]), path, x, r)
  ensures forall k :: 0 <= k < |path| ==> parent[path[k]] == r
  ensures forall i :: 0 <= i < parent.Length && i !in path ==> parent[i] == old(parent[i])
// END SPEC
{
  r := Climb(parent, rank, root, x);
  MaxRankBound(rank[..]);
  var y: nat := x;
  path := [x];
  while y != r
    invariant Valid(parent[..], rank[..], root)
    invariant y < parent.Length && root[y] == r
    invariant PathUp(old(parent[..]), path, x, y)
    invariant forall k :: 0 <= k < |path| - 1 ==> parent[path[k]] == r
    invariant forall k :: 0 <= k < |path| ==> rank[path[k]] <= rank[y]  // WHY: next is above y, so not on the path
    invariant forall i :: 0 <= i < parent.Length && i !in path ==> parent[i] == old(parent[i])
    invariant parent[y] == old(parent[y])
    decreases MaxRank(rank[..]) - rank[y]
  {
    RankBelowRoot(parent[..], rank[..], root, y);  // WHY: rank[r] > rank[y], so parent[y] := r keeps Valid
    var next := parent[y];
    parent[y] := r;
    path := path + [next];
    y := next;
  }
}

// MILESTONE (optional: change or delete)
// Link two different roots: the root of lower rank goes under the other one, whose rank goes
// up by 1 when the two ranks are equal. root' redirects every element of the lower root's
// class to the higher root.
// Plan: order the two roots by rank with a simultaneous assignment (lo, hi), write
// parent[lo] := hi, bump rank[hi] on a tie, and build root' with seq(|root|, i requires … =>
// …) (R2, W2). Every ensures then holds with no step.
// Checkpoints: see the SKELETON of Union.
method Link(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, ra: nat, rb: nat) returns (ghost root': seq<nat>)
  requires parent != rank && Valid(parent[..], rank[..], root)
  requires ra < parent.Length && rb < parent.Length && ra != rb
  requires root[ra] == ra && root[rb] == rb
  modifies parent, rank
  ensures |root'| == |root| && Valid(parent[..], rank[..], root')
  ensures Join(root, root', ra, rb)
  ensures ByRank(old(rank[..]), rank[..], ra, rb)
  ensures forall i :: 0 <= i < parent.Length ==> parent[i] == old(parent[i]) || parent[i] == root'[i]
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
  1. Find both roots: ra, _ := Find(…, a); rb, _ := Find(…, b). Find has two out-parameters,
     so the call binds two names; `_` drops the ghost path.                                  R1
     Each call keeps Valid (with the same root) only because Find's ensures restates it.
     After the second call ra == root[a] is still known with no step: ra is a local and root
     a ghost value, and neither is in the heap.                                              R6
  2. Same root: a and b are already in one class. root' := root, and every ensures holds with
     no step.
  3. Different roots: Link them (milestone). Compiled code reads only parent and rank; the
     new root' is ghost code that may read the compiled locals ra and rb.                 R1, W2
  4. Link: order the roots by rank, parent[lo] := hi, bump rank[hi] on a tie, and build root'
     with seq(|root|, i requires … => if root[i] == lo then hi else root[i]).             R2, W2
     Link's ensures speak of ra and rb; Union's of a and b. The verifier connects them by
     itself (root[a] == ra, root[ra] == ra), and Find's ensures cover the compressions.
  Checkpoints. Without the same-root case (calling Link when ra == rb): "a precondition for
  this call could not be proved" at the Link call, on ra != rb. Without the rank bump in Link:
  "a postcondition could not be proved on this return path" on Link's Valid ensures. Without
  the order step (always parent[ra] := rb): the same error. Linking by another policy (the
  new parent's rank set to the child's + 1): the same error on Link's ByRank ensures. With
  root' := root in Link: the same error on Valid. Without the lambda's requires: "index out of
  range" at root[i]. With root' := root in Union for both cases: "Verification out of
  resource (Union)"; with it only in the else branch: the postcondition error on Join.
*/

// BEGIN SPEC
ghost predicate ByRank(r0: seq<nat>, r1: seq<nat>, A: nat, B: nat)
{
  |r1| == |r0| &&
  forall i :: 0 <= i < |r0| && r1[i] != r0[i] ==>
    (i == A || i == B) && A != B && A < |r0| && B < |r0| && r0[A] == r0[B] && r1[i] == r0[i] + 1
}

method Union(parent: array<nat>, rank: array<nat>, ghost root: seq<nat>, a: nat, b: nat) returns (ghost root': seq<nat>)
  requires parent != rank && Valid(parent[..], rank[..], root) && a < parent.Length && b < parent.Length
  modifies parent, rank
  ensures |root'| == |root| && Valid(parent[..], rank[..], root')
  ensures Join(root, root', a, b)
  ensures ByRank(old(rank[..]), rank[..], root[a], root[b])
  ensures forall i :: 0 <= i < parent.Length ==> parent[i] == old(parent[i]) || parent[i] == root[i] || parent[i] == root'[i]
// END SPEC
{
  var ra, _ := Find(parent, rank, root, a);
  var rb, _ := Find(parent, rank, root, b);
  if ra == rb {
    root' := root;
  } else {
    root' := Link(parent, rank, root, ra, rb);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The walks up to the root have no natural measure: the guard parent[r] != r is not a
    comparison. Ranks grow along every parent pointer, so a ghost upper bound on all ranks
    gives one, for a loop (R3 + R4) and for a recursive lemma (R5). Find walks twice: once to
    learn the root, once to compress, building the ghost path as it goes (W1). Union is two
    Finds and a link; the new ghost root' is built in one line with seq(…) (R1, R2, W2).
H2. MaxRank(s): the larger of the last element and MaxRank of the rest; MaxRankBound by
    induction on |s|. Climb: call MaxRankBound(rank[..]) once, then loop with
    decreases MaxRank(rank[..]) - rank[r]. RankBelowRoot: recurse on parent[i] with the same
    measure. Find's second loop needs RankBelowRoot(parent[..], rank[..], root, y) in each
    pass, and a frame invariant for the nodes off the path. Link: lower rank under higher,
    bump on a tie, root' redirects lo's class to hi. Union: if the two roots are equal,
    root' := root.
H3. RankBelowRoot:  decreases MaxRank(rank) - rank[i]
                    if parent[i] != i { MaxRankBound(rank); RankBelowRoot(parent, rank, root, parent[i]); }
    Find's second loop (var y: nat := x; path := [x]; the `: nat` matters, R7):
      invariant PathUp(old(parent[..]), path, x, y)
      invariant forall k :: 0 <= k < |path| - 1 ==> parent[path[k]] == r
      invariant forall k :: 0 <= k < |path| ==> rank[path[k]] <= rank[y]
      invariant forall i :: 0 <= i < parent.Length && i !in path ==> parent[i] == old(parent[i])
      invariant parent[y] == old(parent[y])
      plus Valid, y < parent.Length && root[y] == r, and Climb's decreases with y for r.
    Link:   var lo, hi := ra, rb;  if rank[lo] > rank[hi] { lo, hi := hi, lo; }
            parent[lo] := hi;  if rank[lo] == rank[hi] { rank[hi] := rank[hi] + 1; }
*/
