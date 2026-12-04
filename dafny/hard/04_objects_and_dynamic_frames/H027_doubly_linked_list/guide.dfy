/* Guide for H027 (Doubly linked list with removal by handle).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/04_objects_and_dynamic_frames/H027_doubly_linked_list/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H027` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a train of cars: an insertion
behind a car, dropping the last car, and the train's weight without one car).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, sequences and slices, lemmas, recursive functions) and H026's spine shape (a ghost
sequence of the chain's objects, a footprint `Repr` that contains them, ghost updates,
`fresh(Repr - old(Repr))`).
*/
module H027Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Car carries a load w and two couplings: fore (the car in front of it, or null) and aft (the
  // car behind it, or null). A TRAIN is a sequence of cars C, front car first.
  class Car {
    var w: int
    var fore: Car?
    var aft: Car?

    constructor (x: int)
      ensures w == x && fore == null && aft == null
    {
      w := x;
      fore := null;
      aft := null;
    }
  }

  // Coupled(C): consecutive cars point at each other both ways; nothing is in front of the first
  // car and nothing behind the last. It reads the fields of the cars in C, and nothing else.
  ghost predicate Coupled(C: seq<Car>)
    reads C
  {
    (forall k :: 0 <= k < |C| - 1 ==> C[k].aft == C[k + 1] && C[k + 1].fore == C[k]) &&
    (C != [] ==> C[0].fore == null && C[|C| - 1].aft == null)
  }

  // Unique(C): no car occurs twice in C.
  ghost predicate Unique(C: seq<Car>)
  {
    forall a, b :: 0 <= a < b < |C| ==> C[a] != C[b]
  }

  // Weight(C): the total load of the cars of C, by recursion from the front car. Its frame C`w
  // is a FIELD frame over a sequence: it reads only the w field of the cars of C.
  ghost function Weight(C: seq<Car>): int
    reads C`w
  {
    if C == [] then 0 else C[0].w + Weight(C[1..])
  }

  // WeightWide(C): the same total, with the whole-object frame `reads C`.
  ghost function WeightWide(C: seq<Car>): int
    reads C
  {
    if C == [] then 0 else C[0].w + WeightWide(C[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `reads C` on a predicate, with C a sequence of objects, changes the GOAL LIST and the
  // CONTEXT. The goal: the body may read fields only of the objects in C (the probe NoFrame reads
  // them with no reads clause and is rejected). The context: Coupled(C) depends only on the cars
  // of C, so a write to an object that is not in C keeps it. A car from `new` is in no sequence the
  // method was given, so writing its fields keeps Coupled(C) with no requires.
  // ? ghost predicate NoFrame(C: seq<Car>) { forall k :: 0 <= k < |C| ==> C[k].w == 0 }

  method R1_frame(C: seq<Car>, x: Car)
    requires Coupled(C)
    requires x !in C                // ◀ R1
    modifies x
    ensures Coupled(C)
  {
    x.aft := null;
  }

  method R1_fresh(C: seq<Car>) returns (n: Car)
    requires Coupled(C) && Unique(C)
    ensures Coupled(C)
  {
    n := new Car(5);
    n.aft := null;
    // ? assert n !in C;
    // ? assert Unique([n] + C);
  }

  // R2 · naming a neighbour, `assert p == (if k == 0 then null else C[k - 1]);`, changes the
  // CONTEXT. The ghost parameter k (the verifier sees it, code cannot read it) says where the
  // handle c sits: C[k] == c. Coupled holds the fact "c.fore is C[k - 1]", but Dafny uses a forall
  // only on terms that occur in the proof, and the code reads c.fore, which does not have the
  // forall's shape. The assert names C[k - 1]; then p is known to be a car of C, so p is in R.
  method R2_name(C: seq<Car>, ghost k: nat, c: Car, ghost R: set<object>) returns (p: Car?)
    requires Coupled(C) && k < |C| && C[k] == c
    requires forall j :: 0 <= j < |C| ==> C[j] in R
    ensures p == null || p in R
  {
    p := c.fore;
    // ? assert p == null || p in R;
    assert p == (if k == 0 then null else C[k - 1]);   // ◀ R2
  }

  // R3 · `Unique(C)` (no repeated object) changes the CONTEXT: writing a field of C[j] changes that
  // field of no other C[k], because C[k] != C[j]. Without it, C[j] may also be a later car of the
  // train, and the write would break that car's link too. A different field is never affected.
  method R3_unique(C: seq<Car>, j: nat)
    requires Coupled(C) && j + 1 < |C|
    requires Unique(C)              // ◀ R3
    modifies C[j]
    ensures forall k :: j < k < |C| - 1 ==> C[k].aft == C[k + 1]
  {
    C[j].aft := null;
    // ? assert C[j + 1].fore == C[j];
  }

  // R4 · the sequence without element k, `C[..k] + C[k + 1..]`, changes the CONTEXT with no step:
  // its length is |C| - 1, index j < k is C[j], index j >= k is C[j + 1], and it has no repeats
  // when C has none. The probes ask for each fact.
  lemma R4_drop(C: seq<Car>, k: nat)
    requires Unique(C) && k < |C|
  {
    // ? assert |C[..k] + C[k + 1..]| == |C| - 1;
    // ? assert forall j :: 0 <= j < k ==> (C[..k] + C[k + 1..])[j] == C[j];
    // ? assert forall j :: k < j < |C| ==> (C[..k] + C[k + 1..])[j - 1] == C[j];
    // ? assert Unique(C[..k] + C[k + 1..]);
    // ? assert C[k] !in C[..k] + C[k + 1..];
  }

  // R5 · a field frame over a sequence, `reads C`w`, changes the CONTEXT: after a write to any
  // other field (aft, fore) of any car, even a car of C, Weight(C) keeps its value with no step.
  // The whole-object frame `reads C` forgets the value after any write to a car of C. Writing w
  // itself changes Weight(C), as it should.
  method R5_field_frame(C: seq<Car>, j: nat)
    requires j < |C|
    modifies C[j]
    ensures Weight(C) == old(Weight(C))
  {
    C[j].aft := null;
    // ? assert WeightWide(C) == old(WeightWide(C));
    // ? C[j].w := C[j].w + 1;
  }

  // R6 · induction on a sequence, for a function defined by recursion from the front, changes the
  // GOAL LIST: two cases, A == [] and A != [], and in the second the lemma's own statement for
  // A[1..] is available by a recursive call. Each case also needs a sequence equation said out
  // loud: Dafny does not see that [] + B is B, or that (A + B)[1..] is A[1..] + B, until an assert
  // names it. {:induction false} turns off Dafny's automatic induction, so the recursive call is a
  // step you can toggle (without it Dafny would make that call by itself).
  lemma {:induction false} R6_append(A: seq<Car>, B: seq<Car>)
    ensures Weight(A + B) == Weight(A) + Weight(B)
  {
    if A == [] {
      assert A + B == B;                      // ◀ R6
    } else {
      assert (A + B)[1..] == A[1..] + B;      // ◀ R6
      R6_append(A[1..], B);                   // ◀ R6
    }
  }

  // R7 · a sequence as two slices, `assert C == C[..k] + C[k..];`, changes the CONTEXT: a lemma
  // about a concatenation (R6) now applies to C itself, because Weight(C) and
  // Weight(C[..k] + C[k..]) become the same term.
  lemma R7_split(C: seq<Car>, k: nat)
    requires k <= |C|
    ensures Weight(C) == Weight(C[..k]) + Weight(C[k..])
  {
    assert C == C[..k] + C[k..];              // ◀ R7
    R6_append(C[..k], C[k..]);                // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: put a fresh car n behind the car c, which sits at ghost index k.
  //   name the car behind c before any write (R2);
  //   couple n both ways, then c.aft and (when there is one) the next car's fore;
  //   every other coupling survives because the train has no repeats (R3), and the new train
  //   D is two slices with n in between (R4).
  method W1_insert_behind(C: seq<Car>, ghost k: nat, c: Car, x: int) returns (n: Car, ghost D: seq<Car>)
    requires Coupled(C) && Unique(C) && k < |C| && C[k] == c
    modifies C
    ensures D == C[..k + 1] + [n] + C[k + 1..]
    ensures Coupled(D) && Unique(D)
  {
    var q := c.aft;
    assert q == (if k == |C| - 1 then null else C[k + 1]);
    n := new Car(x);
    n.fore := c;
    n.aft := q;                     // ◀ W1
    c.aft := n;
    if q != null {
      q.fore := n;                  // ◀ W1
    }
    D := C[..k + 1] + [n] + C[k + 1..];
  }

  // W2 · R2 + a case split on null: a train object drops its last car. The car in front of the
  // last one is named first (R2); it becomes the new back car, and its aft must be cleared, but
  // only when it exists: with one car the train becomes empty and both ends become null.
  class W2_Train {
    var front: Car?
    var back: Car?
    ghost var Cars: seq<Car>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (forall j :: 0 <= j < |Cars| ==> Cars[j] in Repr) &&
      Coupled(Cars) && Unique(Cars) &&
      (if Cars == [] then front == null && back == null
       else front == Cars[0] && back == Cars[|Cars| - 1])
    }

    method DropLast()
      requires Inv() && |Cars| > 0
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Cars == old(Cars)[..|old(Cars)| - 1]
    {
      var p := back.fore;
      assert p == (if |Cars| == 1 then null else Cars[|Cars| - 2]);
      back := p;
      if p == null {
        front := null;                // ◀ W2
      } else {
        p.aft := null;                // ◀ W2
      }
      // ? p.aft := null;
      Cars := Cars[..|Cars| - 1];
    }
  }

  // W3 · R6 + R7: the weight of the train without car k. R6 on the two slices around k, and R7 at
  // k; the piece C[k..] then unfolds once by itself into C[k].w and the rest, C[k + 1..].
  lemma W3_drop(C: seq<Car>, k: nat)
    requires k < |C|
    ensures Weight(C[..k] + C[k + 1..]) == Weight(C) - C[k].w
  {
    R6_append(C[..k], C[k + 1..]);            // ◀ W3
    R7_split(C, k);                           // ◀ W3
  }
}
