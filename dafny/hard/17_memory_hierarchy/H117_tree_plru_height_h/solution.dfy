// H117 | Tree-PLRU protects the last h accesses | 60-100 min | recursive datatype, automatic induction, {:induction false}, induction over a fold, filter function, projection lemma, sequence extensionality, stepping stones, existential witness, milestones, memory hierarchy
// GOAL
//   M199's tree-PLRU for a set of 2^h ways, for every height h. A set-associative cache keeps a
//   line in one set, in any of the set's WAYS (slots); when the set is full, the replacement
//   policy picks a VICTIM way, whose line is evicted. Tree-PLRU (pseudo-LRU) keeps one bit at
//   every inner node of a binary tree whose leaves are the ways: Tree is Leaf | Node(b, l, r),
//   and Complete(t, h) says every path from the root down to a Leaf has length h (the HEIGHT).
//   A way is its path from the root, w: seq<bool> with |w| == h (false: go to l, true: go to r).
//   A bit b sends the victim search to l when false and to r when true; Victim(t) follows the
//   bits. Access(t, w), a hit or fill of way w, sets every bit on w's path to point AWAY from w
//   and leaves the other bits alone. AccessAll(t, ws) applies Access for ws[0], ws[1], ... in
//   that order, so the LAST element is the most recent access; it peels the last element, like
//   M020's Sum. No timing and no addresses: this is the replacement state of one set.
//   1. VictimIsWay: from a complete tree, after accesses to ways of length h, the victim is a
//      way (a path of length h).
//   2. ProtectsLastH: after at most h accesses (any ways, repeats allowed), the victim is none of
//      them. True LRU over 2^h ways never evicts one of the last 2^h - 1 different ways;
//      tree-PLRU guarantees only h (M199 proved h = 2 by unfolding).
//   3. NotLRU: for h = 3 the guarantee stops at h: some complete tree and four DIFFERENT ways
//      make the victim the oldest of the four, ws[0].
//   VictimIsWay, ProtectsLastH and the lemma milestones carry {:induction false}: Dafny's own
//   induction is off there, so every induction hypothesis is a lemma call you write.
//
// GUIDE
//   Entries R1–R5 (one per construct) and W1 (R1 + R2), each an experiment (toggle its step,
//   see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   VictimIsWay, ProtectsLastH and NotLRU below each have a SKELETON: the order in which those
//   entries are used.

// BEGIN SPEC
datatype Tree = Leaf | Node(b: bool, l: Tree, r: Tree)

ghost predicate Complete(t: Tree, h: nat)
{
  if h == 0 then t.Leaf? else t.Node? && Complete(t.l, h - 1) && Complete(t.r, h - 1)
}

// Every bit on w's path points away from w: going left sets the bit to true (victim right).
function Access(t: Tree, w: seq<bool>): Tree
{
  match t
  case Leaf => Leaf
  case Node(b, l, r) =>
    if |w| == 0 then t
    else if !w[0] then Node(true, Access(l, w[1..]), r)
    else Node(false, l, Access(r, w[1..]))
}

// Follow the bits from the root: false goes left.
function Victim(t: Tree): seq<bool>
{
  match t
  case Leaf => []
  case Node(b, l, r) => if !b then [false] + Victim(l) else [true] + Victim(r)
}

// Access ws[0], then ws[1], ..., then the last element (the most recent access).
function AccessAll(t: Tree, ws: seq<seq<bool>>): Tree
  decreases |ws|
{
  if |ws| == 0 then t else Access(AccessAll(t, ws[..|ws| - 1]), ws[|ws| - 1])
}
// END SPEC

/* SKELETON · VictimIsWay
  1. Two helper lemmas of your own, with NO attribute: Dafny proves each by its own induction,
     with an empty body. Write each requires as ONE clause, as shown; the checkpoints below
     name these clauses.                                                                     R1
       Access keeps a tree complete, (t: Tree, h: nat, w: seq<bool>):
         requires Complete(t, h) && |w| == h     ensures Complete(Access(t, w), h)
       a complete tree's victim is a way, (t: Tree, h: nat):
         requires Complete(t, h)                 ensures |Victim(t)| == h
  2. The milestone AccessAllComplete: an induction on ws along AccessAll's own recursion. For
     |ws| > 0, two calls: the hypothesis at the prefix ws[..|ws| - 1], then the first helper
     at the tree that prefix produced and the last way.                                  R2, W1
  3. VictimIsWay: the milestone at (t, h, ws), then the second helper at AccessAll(t, ws).   W1
  Checkpoints. In AccessAllComplete without the hypothesis call: four errors "a precondition
  for this call could not be proved" at the helper call, related location the helper's
  requires `Complete(t, h) && |w| == h` and, one per error, a part of Complete's body:
  `t.Leaf?`, `t.Node?`, `Complete(t.l, h - 1)`, `Complete(t.r, h - 1)`.
  Without the helper call: two errors "a postcondition could not be proved on this return
  path" at `if |ws| > 0 {`, related locations `ensures Complete(AccessAll(t, ws), h)` and
  Complete's `Complete(t.l, h - 1)` and `Complete(t.r, h - 1)`. The "Access keeps Complete"
  helper written with {:induction false}: the same two errors at that helper's opening `{`,
  related locations its `ensures Complete(Access(t, w), h)` and the same two conjuncts. In
  VictimIsWay without the second helper call: "a postcondition could not be proved on this
  return path" at its opening `{`, related location `ensures |Victim(AccessAll(t, ws))| == h`.
  Without the milestone call: four errors "a precondition for this call could not be proved"
  at the second helper's call, related location its `requires Complete(t, h)` and, one per
  error, the same four parts of Complete's body: completeness after the accesses comes from no
  call.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} VictimIsWay(t: Tree, h: nat, ws: seq<seq<bool>>)
  requires Complete(t, h)
  requires forall i :: 0 <= i < |ws| ==> |ws[i]| == h
  ensures |Victim(AccessAll(t, ws))| == h
// END SPEC
{
  AccessAllComplete(t, h, ws);
  VictimLen(AccessAll(t, ws), h);
}

// WHY: no attribute, so Dafny proves these two by its own induction on t.
lemma AccessComplete(t: Tree, h: nat, w: seq<bool>)
  requires Complete(t, h) && |w| == h
  ensures Complete(Access(t, w), h)
{
}

lemma VictimLen(t: Tree, h: nat)
  requires Complete(t, h)
  ensures |Victim(t)| == h
{
}

// MILESTONE (optional: change or delete)
// Accesses to ways of length h keep the tree complete.
lemma {:induction false} AccessAllComplete(t: Tree, h: nat, ws: seq<seq<bool>>)
  requires Complete(t, h)
  requires forall i :: 0 <= i < |ws| ==> |ws[i]| == h
  ensures Complete(AccessAll(t, ws), h)
  decreases |ws|
{
  if |ws| > 0 {
    AccessAllComplete(t, h, ws[..|ws| - 1]);
    AccessComplete(AccessAll(t, ws[..|ws| - 1]), h, ws[|ws| - 1]);
  }
}

/* SKELETON · ProtectsLastH
  1. The milestone Side(ws, d): the tails w[1..] of the ways w in ws that start with d
     (w[0] == d), in order; ways of length 0 are dropped. A filter like the guide's Pick: peel
     the LAST element, as AccessAll does, so the two unfold in step.                         R3
  2. The milestone Project: an induction on ws (R2). The left child of AccessAll(t, ws) is the
     left subtree after the accesses that went left, and the same on the right. After the
     hypothesis call at the prefix, the last access goes down one side; that side's Side gains
     one tail and unfolds by itself. The other side needs an assert. Which side that is depends
     on the last way's first bit: either ONE assert with the side computed from that bit, or
     an if/else on the bit with one assert per branch. Find what to assert from the error:
     what does the verifier see in place of the unchanged Side?                             R3
  3. The milestone SideFacts: one hypothesis call at the prefix. The three ensures (at most
     |ws| tails, each of length h, every way that starts with d has its tail there) follow.  R2
  4. ProtectsLastH, case |ws| > 0. The last access set the root to point away from it, to the
     side d := !last[0], so the victim is d followed by the victim of the final tree's child
     on side d. By Project, that child is t's ORIGINAL subtree on side d after Side(ws, d).
     The accesses that went to side d are all in the prefix: there are at most h - 1 of them.
     Name t's subtree on side d with an if-expression (on t, not on the final tree), and use
     the lemma's own statement there (at h - 1, with Side(ws, d) for ws): it holds for every
     list, not only for ws.                                                                  R4
     Three calls in all: Project, SideFacts at the prefix (not at ws), then that hypothesis.
     No R3 assert here: the facts SideFacts gives about Side(prefix, d) carry over to
     Side(ws, d) = Side(prefix, d) + [] by themselves (length and membership), and Victim and
     AccessAll are applied to the same term Side(ws, d) in Project's ensures and in the
     hypothesis, so nothing is rewritten under a function.
  Checkpoints. In Project without the assert: two errors "a postcondition could not be proved
  on this return path" at `if |ws| > 0 {`, related locations the two child ensures (`.l` and
  `.r`). With the if/else but an empty branch: one such error at that branch's opening brace,
  related location the ensures of the side that branch left unchanged (the true branch: `.l`;
  the false branch: `.r`). In SideFacts without its call: that error three times, one per ensures. In
  ProtectsLastH without the Project call, or without the hypothesis call: one error, "a
  postcondition could not be proved on this return path" at `if |ws| > 0 {`, related location
  `ensures Victim(AccessAll(t, ws)) !in ws`. SideFacts called at ws instead of the prefix:
  "a precondition for this call could not be proved" at the hypothesis call, related location
  `requires |ws| <= h`. Without the SideFacts call: that error, a second one on
  `requires forall i :: 0 <= i < |ws| ==> |ws[i]| == h`, and the postcondition error.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} ProtectsLastH(t: Tree, h: nat, ws: seq<seq<bool>>)
  requires Complete(t, h)
  requires forall i :: 0 <= i < |ws| ==> |ws[i]| == h
  requires |ws| <= h
  ensures Victim(AccessAll(t, ws)) !in ws
// END SPEC
{
  if |ws| > 0 {
    // WHY: the last access points the root away from itself, to side d.
    var d := !ws[|ws| - 1][0];
    Project(t, ws);
    SideFacts(ws[..|ws| - 1], d, h - 1);
    var sub := if d then t.r else t.l;
    ProtectsLastH(sub, h - 1, Side(ws, d));
  }
}

// MILESTONE (optional: change or delete; Project and SideFacts use Side)
// The tails of the ways in ws that start with d, in order.
function Side(ws: seq<seq<bool>>, d: bool): seq<seq<bool>>
  decreases |ws|
{
  if |ws| == 0 then []
  else
    var last := ws[|ws| - 1];
    Side(ws[..|ws| - 1], d) + (if |last| > 0 && last[0] == d then [last[1..]] else [])
}

// MILESTONE (optional: change or delete)
// Each child of the tree after ws is that child after the accesses that went its way.
lemma {:induction false} Project(t: Tree, ws: seq<seq<bool>>)
  requires t.Node?
  requires forall i :: 0 <= i < |ws| ==> |ws[i]| > 0
  ensures AccessAll(t, ws).Node?
  ensures AccessAll(t, ws).l == AccessAll(t.l, Side(ws, false))
  ensures AccessAll(t, ws).r == AccessAll(t.r, Side(ws, true))
  decreases |ws|
{
  if |ws| > 0 {
    var pre := ws[..|ws| - 1];
    var last := ws[|ws| - 1];
    Project(t, pre);
    // WHY: the side last did not take is Side(pre, ·) + []: equal only by extensionality.
    assert Side(ws, !last[0]) == Side(pre, !last[0]);
  }
}

// MILESTONE (optional: change or delete)
// Side(ws, d) is no longer than ws, its tails have length h, and it holds every such tail.
lemma {:induction false} SideFacts(ws: seq<seq<bool>>, d: bool, h: nat)
  requires forall i :: 0 <= i < |ws| ==> |ws[i]| == h + 1
  ensures |Side(ws, d)| <= |ws|
  ensures forall i :: 0 <= i < |Side(ws, d)| ==> |Side(ws, d)[i]| == h
  ensures forall v :: [d] + v in ws ==> v in Side(ws, d)
  decreases |ws|
{
  if |ws| > 0 {
    SideFacts(ws[..|ws| - 1], d, h);
  }
}

/* SKELETON · NotLRU
  1. The witnesses. t: any complete tree of height 3; name it with var (all bits false is
     fine). ws: four different ways. Work out by hand where each access leaves the bits, as in
     M199's NotLRU: put ws[0] and ws[1] in the same pair of leaves, ws[2] in the other pair
     of that half, and ws[3] in the other half. Then follow the bits from the root.
  2. One assert of the exists body's last conjunct at your witnesses (witness, M199 R3); the
     Complete, length and distinctness conjuncts are checked on the literals by themselves.
     AccessAll on a 4-element list does not unfold that far by itself: before it, stepping
     stones, one prefix fact per level ws[..k + 1][..k] == ws[..k] for k = 2, 1, and the tree
     after the first access, AccessAll(t, ws[..1]) == Access(t, ws[0]).                      R5
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location `ensures exists t: Tree, ws: seq<seq<bool>> ::`. With the final assert
  but without any one stepping stone: "assertion might not hold" at that assert (the verifier
  then assumes it, so the ensures shows no error).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NotLRU()
  ensures exists t: Tree, ws: seq<seq<bool>> ::
    Complete(t, 3) && |ws| == 4 && (forall i :: 0 <= i < 4 ==> |ws[i]| == 3) &&
    (forall i, j :: 0 <= i < j < 4 ==> ws[i] != ws[j]) &&
    Victim(AccessAll(t, ws)) == ws[0]
// END SPEC
{
  var q := Node(false, Leaf, Leaf);
  var t := Node(false, Node(false, q, q), Node(false, q, q));
  var ws := [[false, false, false], [false, false, true], [false, true, false], [true, false, false]];
  // WHY: stepping stones; AccessAll unfolds only about two levels by itself.
  assert ws[..3][..2] == ws[..2];
  assert ws[..2][..1] == ws[..1];
  assert AccessAll(t, ws[..1]) == Access(t, ws[0]);
  assert Victim(AccessAll(t, ws)) == ws[0];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The lemma milestones and ProtectsLastH are inductions you write: on ws, peeling the last
    access, for the three lemma milestones (R2, W1); on the tree, one level down, for
    ProtectsLastH (R4). VictimIsWay is two calls, NotLRU a witness, and your two one-tree
    helpers are Dafny's own induction (R1). The fact behind ProtectsLastH: the last access
    points the root away from itself, so the victim is in the other subtree, and fewer than h
    of the accesses went there.
H2. AccessAllComplete: hypothesis at the prefix, then "Access keeps Complete" at the prefix's
    tree (W1). Project: hypothesis at the prefix, then assert that Side on the side the last
    access did not take equals Side of the prefix (R3). ProtectsLastH: d := !last[0];
    Project(t, ws); SideFacts at the prefix; hypothesis at the subtree on side d with
    Side(ws, d). NotLRU: from the all-false tree, ways [F,F,F], [F,F,T], [F,T,F], [T,F,F].
H3. Side: if |ws| == 0 then [] else var last := ws[|ws| - 1];
          Side(ws[..|ws| - 1], d) + (if |last| > 0 && last[0] == d then [last[1..]] else [])
    Project, |ws| > 0: Project(t, pre); assert Side(ws, !last[0]) == Side(pre, !last[0]);
    ProtectsLastH, |ws| > 0:
      var d := !ws[|ws| - 1][0];  Project(t, ws);  SideFacts(ws[..|ws| - 1], d, h - 1);
      var sub := if d then t.r else t.l;  ProtectsLastH(sub, h - 1, Side(ws, d));
    NotLRU: assert ws[..3][..2] == ws[..2]; assert ws[..2][..1] == ws[..1];
            assert AccessAll(t, ws[..1]) == Access(t, ws[0]);
            assert Victim(AccessAll(t, ws)) == ws[0];
*/
