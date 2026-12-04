// M050 | Node pool: ownership transfer | 12-18 min | dynamic frames, ownership transfer, fresh or owned, set extensionality, set cardinality
// GOAL
//   Implement a free-list node pool. The pool OWNS the nodes on its free list `free`: its ghost
//   footprint Repr (a set<object>) is the pool itself plus Elems(free), the set of nodes that
//   occur in free, and Distinct(free) says no node occurs twice; Valid() states both. Alloc()
//   hands out a node n and moves it OUT of Repr. It must reuse a free node when there is one
//   (old(Repr), the footprint on entry, is more than {this}) and otherwise allocate a new one
//   (fresh(n): n was made by this call). Release(n) takes back a node the pool does not own and
//   moves it INTO Repr. Available() returns the number of free nodes, |Repr| - 1. The usual
//   mutator contract (M044/M045) is: modifies Repr; ensures Valid();
//   ensures fresh(Repr - old(Repr)), i.e. every object that joined the footprint during the
//   call was allocated by it. This pool deviates twice: Alloc and Release write only the pool
//   (modifies this: no node is ever written), and Release cannot promise
//   fresh(Repr - old(Repr)), because the node it takes back is an old object. "Owns" here is
//   ghost bookkeeping kept by each pool on its own, not exclusive ownership (cheatsheet, Traps).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid is frozen; the hole is constructor (Pool), which must establish it
  Read Valid first: the constructor and every method must leave all its conjuncts true.
  1. No free nodes yet: free is the empty sequence.
  2. The footprint is the pool alone: Repr := {this}. It is new, so fresh(Repr) holds; and
     Elems([]) is the empty set, so Repr == {this as object} + Elems(free) holds. No assert
     needed.
  Checkpoints. Without step 1: two "a postcondition could not be proved on this return
  path" errors (free holds an unknown sequence), on Valid's Repr == {this as object} +
  Elems(free) and on Distinct(free). Without step 2: three such errors (Valid's this in Repr
  and Repr == {this as object} + Elems(free), and fresh(Repr)).
*/

// BEGIN SPEC
class PNode {
  var val: int

  constructor ()
    ensures val == 0
  {
    val := 0;
  }
}

ghost function Elems(s: seq<PNode>): set<PNode>
{
  set x | x in s
}

ghost predicate Distinct(s: seq<PNode>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
}

class Pool {
  var free: seq<PNode>
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr && Repr == {this as object} + Elems(free) && Distinct(free)
  }

  constructor ()
    ensures Valid() && fresh(Repr) && Repr == {this}
// END SPEC
  {
    free := [];
    Repr := {this};
  }

/* SKELETON · Alloc
  Alloc writes only this (modifies this). Two cases, on whether there is a free node.
  1. No free node (|free| == 0; then Valid gives Repr == {this}, no assert needed): make a
     new node with new PNode(). It is fresh, so it is not in Repr, and Repr stays as it is.    R2
  2. Otherwise reuse the LAST free node: n is free[|free| - 1]; drop it from free
     (free[..|free| - 1]); and move it out of the footprint: Repr := Repr - {n}.              R1
     Why the shorter free list matches Repr - {n}: Distinct(free) says the last node does
     not occur in the rest (R3), and n != this because a PNode is never a Pool. Both follow
     with no assert.                                                                          R3
  Checkpoints. Always allocating a new node (no reuse): one "a postcondition could not be
  proved on this return path", on if old(Repr) == {this} then fresh(n) else n in old(Repr).
  Without Repr := Repr - {n}: two, on Valid's Repr == {this as object} + Elems(free) and on
  n !in Repr. Without dropping n from free: one, on Valid's Repr == {this as object} +
  Elems(free).
*/

// BEGIN SPEC
  method Alloc() returns (n: PNode)
    requires Valid()
    modifies this
    ensures Valid() && n !in Repr && Repr == old(Repr) - {n}
    ensures if old(Repr) == {this} then fresh(n) else n in old(Repr)
// END SPEC
  {
    if |free| == 0 {
      n := new PNode();
    } else {
      n := free[|free| - 1];
      free := free[..|free| - 1];
      Repr := Repr - {n};
    }
  }

/* SKELETON · Release
  Release writes only this: the node is not written, so the caller keeps its fields.
  1. Put n on the free list: free + [n] (or [n] + free; either end verifies).
  2. Move n into the footprint: Repr := Repr + {n}. n is an old object, which is why this
     contract has no fresh(Repr - old(Repr)).                                                 R4
  The other Valid conjuncts need no assert. Distinct(free + [n]) follows from the requires
  n !in Repr: n is not on the free list yet, so it is not there twice. And
  Elems(free + [n]) == Elems(free) + {n}, because Elems is defined by membership (x in s).
  Checkpoints. Without step 1, or without step 2: one "a postcondition could not be proved
  on this return path", on Valid's Repr == {this as object} + Elems(free).
*/

// BEGIN SPEC
  method Release(n: PNode)
    requires Valid() && n !in Repr
    modifies this
    ensures Valid() && Repr == old(Repr) + {n}
// END SPEC
  {
    free := free + [n];
    Repr := Repr + {n};
  }

/* SKELETON · Available
  Available is a query (no modifies). The count is |free|, but the ensures speaks of Repr,
  and the verifier does not know |Elems(free)| == |free|: the size of a set built from a
  sequence needs an induction.
  1. Write a helper lemma OUTSIDE the class, as W1: for s: seq<PNode>,
       requires Distinct(s)   ensures |Elems(s)| == |s|
     Proof, when s is non-empty: assert that Elems(s) is Elems(s[..|s| - 1]) + {s[|s| - 1]},
     then the recursive call on s[..|s| - 1].                                                 R5, W1
     The recursive call's Distinct(s[..|s| - 1]), and the fact that the last element is new
     to the set (R3), follow from Distinct(s) with no assert.
  2. In Available: call the lemma on free, then return |free|. |Repr| - 1 == |Elems(free)|
     because this is a Pool, not a PNode, so it is not in Elems(free). No assert needed.
  Checkpoints. Without the lemma call: one "a postcondition could not be proved on this
  return path", on k == |Repr| - 1. In the lemma, without the assert, or without the
  recursive call: the same error, on the lemma's ensures |Elems(s)| == |s|.
*/

// BEGIN SPEC
  method Available() returns (k: nat)
    requires Valid()
    ensures k == |Repr| - 1
// END SPEC
  {
    ElemsCard(free);
    k := |free|;
  }
}

lemma ElemsCard(s: seq<PNode>)
  requires Distinct(s)
  ensures |Elems(s)| == |s|
{
  if |s| > 0 {
    assert Elems(s) == Elems(s[..|s| - 1]) + {s[|s| - 1]};
    ElemsCard(s[..|s| - 1]);
  }
}

// BEGIN SPEC
method Client()
{
  var p := new Pool();
  var q := new Pool();
  var a := p.Alloc();
  var b := p.Alloc();
  assert a != b;
  a.val := 1;
  b.val := 2;
  p.Release(a);
  var k := p.Available();
  assert k == 1;
  var c := p.Alloc();
  assert c == a;
  c.val := 3;
  q.Release(b);
  var d := q.Alloc();
  assert d == b && d.val == 2 && a.val == 3;
  q.Release(d);
  p.Release(c);
  assert p.Valid() && p.Repr == {p, a};
  assert q.Valid() && q.Repr == {q, b};
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every method is a few lines plus a ghost update of Repr: Release moves the node in (R4),
    Alloc's reuse branch moves it out (R1). Alloc reuses a free node when there is one and makes
    a new one otherwise (R2). Available needs a helper lemma about the size of Elems (R5, W1).
H2. Alloc: if |free| == 0, n := new PNode(); else take the last node of free, shorten free, and
    remove n from Repr (R1). Release: append n to free and add it to Repr (R4). Available: a
    lemma Distinct(s) ==> |Elems(s)| == |s| by induction on s, dropping the last element (W1),
    called on free; then k := |free|.
H3. Constructor: free := []; Repr := {this};
    Alloc, reuse branch: n := free[|free| - 1]; free := free[..|free| - 1]; Repr := Repr - {n};
    lemma ElemsCard(s: seq<PNode>) requires Distinct(s) ensures |Elems(s)| == |s|
    { if |s| > 0 { assert Elems(s) == Elems(s[..|s| - 1]) + {s[|s| - 1]}; ElemsCard(s[..|s| - 1]); } }
*/
