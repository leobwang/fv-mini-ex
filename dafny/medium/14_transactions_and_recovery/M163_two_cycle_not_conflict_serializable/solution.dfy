// M163 | A two-cycle rules out conflict serializability | 10-15 min | datatypes, tuples, set comprehension, assign such that, set equality, proof by contradiction, literals, precedence graph, conflict serializability
// GOAL
//   A history h is a seq of operations, run one at a time in order (an operation's index is its
//   time). An operation is Read(t, k) or Write(t, k, v): transaction t reads or writes key k (t and
//   k are nat ids; v is the int written). Two operations CONFLICT when they belong to different
//   transactions, touch the same key, and at least one is a Write. PrecEdges(h), the precedence
//   graph (M161), has an edge (Ti, Tj) when an operation of Ti comes before a conflicting operation
//   of Tj. COrd(h) is the same order on whole operations: the pairs (h[i], h[j]) with i < j that
//   conflict. A history s is SERIAL when each transaction's operations are contiguous: no operation
//   of another transaction sits between two of them. h and s are CONFLICT-EQUIVALENT when they
//   hold the same operations (the same multiset) and put every conflicting pair in the same order
//   (COrd(h) == COrd(s)); h is CONFLICT-SERIALIZABLE when some serial s is conflict-equivalent
//   to it. COrd compares operation values, not positions, so when h repeats an operation it is
//   coarser than the textbook position-by-position match; the textbook condition implies it, so
//   lemma (1) below is at least as strong as the textbook claim. Prove two lemmas:
//   (1) TwoCycle: if the graph of h has both edges (a, b) and (b, a), no serial s is
//       conflict-equivalent to h.
//   (2) ClassicNotConflictSerializable: no serial s is conflict-equivalent to the classic history
//       Classic = R1(x) W2(x) W1(x) W3(x). Here Ri(x) is Read(i, 0) and Wi(x) is Write(i, 0, v):
//       key x is 0, and the written values v are 2, 1, 3, which makes the four operations
//       distinct. Two histories are VIEW-EQUIVALENT when every read reads the value of the same
//       write (or the initial value) in both, and each key's last write is the same in both; a
//       history is VIEW-SERIALIZABLE when some serial history is view-equivalent to it. Classic is
//       view-serializable: in the serial order T1 T2 T3 the one read still sees the initial value
//       and W3(x) is still the last write. So Classic is the textbook gap between the two notions
//       (stated here, not proved: it is not part of the spec).
//   Both holes are lemma bodies, so all your code is ghost (proof only).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes;
//   R1 has probes only).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · TwoCycle
  1. Each half of the first `requires` is a membership in PrecEdges(h), a set comprehension over
     positions: it says that positions i < j of h exist whose operations conflict and carry the
     transactions (a, b). Name them with `var i, j :| …`, copying the comprehension's range and
     test and saying the edge is (a, b). The same for (b, a), with two more names.          R1
  2. The goal is `!ConflictEquiv(h, s)`. The verifier proves it by contradiction on its own: it
     assumes ConflictEquiv(h, s) and looks for a contradiction, so no `if` is needed. But the
     equality COrd(h) == COrd(s) is used only at members that are mentioned. Mention each named
     pair of operations as a member of COrd(h), one assert per pair (W1 has the shape).  R2, W1
  3. Nothing else: with both pairs in COrd(s), the verifier finds their positions in s, and
     Serial(s) at one of two triples of positions gives the contradiction (a != b because the
     pairs conflict).                                                                        R3
  Checkpoints. Without the two asserts of step 2: "a postcondition could not be proved on this
  return path" on `ensures !ConflictEquiv(h, s)`. With only one of them (either one): the same
  postcondition error, since the contradiction needs the positions of both pairs in s. The
  asserts written about COrd(s) instead of COrd(h): "assertion might not hold" on each of them.
  A `:|` that leaves out the test Conflict(h[i], h[j]), or swaps the positions (0 <= j < i):
  "assertion might not hold" on the step-2 assert about that pair, since the pair need not be in
  COrd(h). Both `:|` naming the same edge (a, b): the postcondition error again. Try a
  checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int)

predicate Conflict(a: Op, b: Op) {
  a.t != b.t && a.k == b.k && (a.Write? || b.Write?)
}

ghost function PrecEdges(h: seq<Op>): set<(nat, nat)> {
  set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)
}

ghost function COrd(h: seq<Op>): set<(Op, Op)> {
  set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i], h[j])
}

ghost predicate Serial(s: seq<Op>) {
  forall i, j, l :: 0 <= i < j < l < |s| && s[i].t == s[l].t ==> s[j].t == s[i].t
}

ghost predicate ConflictEquiv(h: seq<Op>, s: seq<Op>) {
  multiset(h) == multiset(s) && COrd(h) == COrd(s)
}

lemma TwoCycle(h: seq<Op>, s: seq<Op>, a: nat, b: nat)
  requires (a, b) in PrecEdges(h) && (b, a) in PrecEdges(h)
  requires Serial(s)
  ensures !ConflictEquiv(h, s)
// END SPEC
{
  // the edge (a, b): positions i < j of h
  var i, j :| 0 <= i < j < |h| && Conflict(h[i], h[j]) && (h[i].t, h[j].t) == (a, b);
  // the edge (b, a): positions i2 < j2 of h
  var i2, j2 :| 0 <= i2 < j2 < |h| && Conflict(h[i2], h[j2]) && (h[i2].t, h[j2].t) == (b, a);
  // WHY: COrd(h) == COrd(s) is used only at mentioned members; these two put the pairs in COrd(s).
  assert (h[i], h[j]) in COrd(h);
  assert (h[i2], h[j2]) in COrd(h);
}

/* SKELETON · ClassicNotConflictSerializable
  1. Find the two-cycle in the precedence graph of Classic: two transactions with an edge each
     way. Call TwoCycle on Classic and s at those two transactions. Its `requires` become goals
     at the call: the two edges as memberships in PrecEdges(Classic).                     W2
  2. Before the call, mention the positions the cycle uses, as for a literal (R4). What counts
     is that each of Classic[0], Classic[1] and Classic[2] appears in some fact, not which fact:
     one assert per edge, the test of PrecEdges at its two positions, is the natural way, but
     any facts that mention those three positions work.                                 R4, W2
  Checkpoints. Without both asserts: "a precondition for this call could not be proved", twice,
  on the two halves of TwoCycle's first `requires`. With only the assert for the edge (1, 2),
  at positions 0 and 1: the same error once, on the half (b, a) for the edge left out. With only
  the one for (2, 1), at positions 1 and 2: once, on the half (a, b). Without the call: "a postcondition could not be proved on
  this return path" on `ensures !ConflictEquiv(Classic, s)`. Asserting the edge itself,
  `(…, …) in PrecEdges(Classic)`, instead of a fact at its positions: "assertion might not hold"
  on that assert. Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
const Classic: seq<Op> := [Read(1, 0), Write(2, 0, 2), Write(1, 0, 1), Write(3, 0, 3)]

lemma ClassicNotConflictSerializable(s: seq<Op>)
  requires Serial(s)
  ensures !ConflictEquiv(Classic, s)
// END SPEC
{
  // WHY: membership in PrecEdges(Classic) needs the positions of each edge mentioned.
  assert Conflict(Classic[0], Classic[1]);  // the edge (1, 2)
  assert Conflict(Classic[1], Classic[2]);  // the edge (2, 1)
  TwoCycle(Classic, s, 1, 2);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. TwoCycle needs no case analysis and no `if`: the verifier does the contradiction with
    Serial(s) (R3). Your work is to give it the right terms: names for the positions behind each
    edge (R1), and a mention of each pair of operations in COrd (R2, W1).
H2. TwoCycle: two `:|` lines, one per edge, each copying the range and test of PrecEdges and
    saying which edge the positions produce; then two asserts, each a membership of a named pair
    in COrd(h) (not COrd(s)). ClassicNotConflictSerializable: T1 and T2 form the cycle. Mention
    the positions of both edges with a fact at each (R4), then call TwoCycle (W2).
H3. var i, j :| 0 <= i < j < |h| && Conflict(h[i], h[j]) && (h[i].t, h[j].t) == (a, b);
    assert (h[i], h[j]) in COrd(h);
    In Classic, the edge (1, 2) is R1(x) at 0 then W2(x) at 1, so its fact is
    Conflict(Classic[0], Classic[1]); the edge (2, 1) is W2(x) at 1 then W1(x) at 2.
*/
