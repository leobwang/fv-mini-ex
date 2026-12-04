/* Guide for H094 (Grace hash join: partition, then join each partition).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/13_storage_engines_and_indexes/H094_grace_hash_join/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H094` runs every experiment and
    prints what it says. For a scratch copy elsewhere, run `tools/check-file <copy>` or
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (coats and lockers, not rows and
partitions).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, datatypes, lemmas) and the nested-loop join problem's append lemma and prefix steps.
*/
module H094Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cloakroom. A coat has a ticket number and a size. Coats are hung in 3 lockers by ticket:
  // Locker(t) = t % 3, which is 0, 1 or 2 even for a negative ticket. InLocker(cs, l) is the coats
  // of cs that go to locker l, in order; Weight(cs) is the total size of cs; WeightIn(cs, l) is the
  // total size of the coats of cs that go to locker l; Tags(cs) is the tickets of cs, in order. All
  // four are defined from the FRONT (the first coat, then the rest cs[1..]) and are ghost: code
  // cannot call them. Locker is not ghost.
  datatype Coat = Coat(ticket: int, size: int)

  function Locker(t: int): int { t % 3 }

  ghost function InLocker(cs: seq<Coat>, l: int): seq<Coat> {
    if |cs| == 0 then []
    else (if Locker(cs[0].ticket) == l then [cs[0]] else []) + InLocker(cs[1..], l)
  }

  ghost function Weight(cs: seq<Coat>): int {
    if |cs| == 0 then 0 else cs[0].size + Weight(cs[1..])
  }

  ghost function WeightIn(cs: seq<Coat>, l: int): int {
    if |cs| == 0 then 0
    else (if Locker(cs[0].ticket) == l then cs[0].size else 0) + WeightIn(cs[1..], l)
  }

  ghost function Tags(cs: seq<Coat>): seq<int> {
    if |cs| == 0 then [] else [cs[0].ticket] + Tags(cs[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (cs + [c])[1..] == cs[1..] + [c];` changes the CONTEXT. A loop adds coats at the
  // BACK, but InLocker recurses from the FRONT, so "one more coat at the back" is a lemma, proved
  // by induction on cs. Dafny supplies the induction by itself (the lemma at cs[1..]), but that
  // speaks of cs[1..] + [c], while unfolding InLocker(cs + [c], l) gives (cs + [c])[1..]. The
  // assert compares the two element by element; then the induction hypothesis applies.
  lemma R1_snoc(cs: seq<Coat>, c: Coat, l: int)
    ensures InLocker(cs + [c], l) == InLocker(cs, l) + (if Locker(c.ticket) == l then [c] else [])
  {
    if |cs| > 0 {
      // ? assert (cs + [c])[0] == cs[0];
      assert (cs + [c])[1..] == cs[1..] + [c];                  // ◀ R1
    }
  }

  // R2 · `forall l | 0 <= l < 3 { R1_snoc(cs, c, l); }` changes the CONTEXT. A forall statement
  // whose body is ONE lemma call proves the lemma at every l in the range at once: afterwards
  // `forall l :: 0 <= l < 3 ==> (R1's ensures at l)` is known. One call R1_snoc(cs, c, 0) would
  // give locker 0 only. Outside the range nothing is known.
  method R2_every(cs: seq<Coat>, c: Coat)
    ensures forall l :: 0 <= l < 3 ==>
              InLocker(cs + [c], l) == InLocker(cs, l) + (if Locker(c.ticket) == l then [c] else [])
  {
    forall l | 0 <= l < 3 { R1_snoc(cs, c, l); }               // ◀ R2
    // ? assert InLocker(cs + [c], 3) == InLocker(cs, 3) + (if Locker(c.ticket) == 3 then [c] else []);
  }

  // R3 · `bins' := bins[b := bins[b] + [c]];` changes the CONTEXT. For a sequence of sequences,
  // this makes bins' the old bins with entry b replaced by entry b with c at its back. Known with no step: the length is the
  // same, entry b is the old entry b plus [c], and every other entry is unchanged. b must be a
  // valid index; Locker(t) = t % 3 is in 0..2 by itself, even for a negative t.
  method R3_update(bins: seq<seq<Coat>>, c: Coat) returns (bins': seq<seq<Coat>>)
    requires |bins| == 3
    ensures |bins'| == 3
  {
    var b := Locker(c.ticket);
    // ? assert 0 <= b < 3;
    bins' := bins[b := bins[b] + [c]];
    // ? assert bins'[b] == bins[b] + [c];
    // ? assert forall l :: 0 <= l < 3 && l != b ==> bins'[l] == bins[l];
  }

  // R4 · `assert InLocker(cs, l) == InLocker(cs[1..], l);` changes the CONTEXT. When the first
  // coat does NOT go to locker l, InLocker(cs, l) unfolds to [] + InLocker(cs[1..], l). The
  // verifier knows that form, but a function applied to it (Weight here) does not see through
  // the `[] +`: the assert compares the sequences, and then Weight of one is Weight of the other.
  // When the first coat DOES go to locker l, no step is needed: InLocker(cs, l) is [cs[0]] + …,
  // and Weight unfolds on it by itself. Induction on cs is done by Dafny.
  lemma R4_skip(cs: seq<Coat>, l: int)
    ensures Weight(InLocker(cs, l)) == WeightIn(cs, l)
  {
    if |cs| > 0 && Locker(cs[0].ticket) != l {
      // ? assert InLocker(cs, l) == [] + InLocker(cs[1..], l);
      assert InLocker(cs, l) == InLocker(cs[1..], l);           // ◀ R4
    }
  }

  // R5 · `forall l | 0 <= l < 3 ensures Q(l) { … }` changes the CONTEXT. A forall statement with
  // an ensures proves Q(l) for an arbitrary l in the range, with a body that may split cases and
  // assert, and then `forall l :: 0 <= l < 3 ==> Q(l)` is known. Here Q(l) is one unfolding step
  // of Weight(InLocker(cs, l)) for every locker: the first coat counts in its own locker and
  // nowhere else. The step toggled here is R4's, inside the body: without it the forall
  // statement cannot prove its own ensures. The two probes, one before the forall statement and
  // one after it, ask the same question at locker 0 (the sum written in either order): the
  // difference is what the statement itself adds.
  lemma R5_each(cs: seq<Coat>)
    requires |cs| > 0
    ensures forall l :: 0 <= l < 3 ==>
              Weight(InLocker(cs, l))
              == (if Locker(cs[0].ticket) == l then cs[0].size else 0) + Weight(InLocker(cs[1..], l))
  {
    // ? assert Weight(InLocker(cs, 0)) == (if Locker(cs[0].ticket) == 0 then cs[0].size else 0) + Weight(InLocker(cs[1..], 0));
    forall l | 0 <= l < 3
      ensures Weight(InLocker(cs, l))
              == (if Locker(cs[0].ticket) == l then cs[0].size else 0) + Weight(InLocker(cs[1..], l))
    {
      if Locker(cs[0].ticket) != l {
        assert InLocker(cs, l) == InLocker(cs[1..], l);         // ◀ R5
      }
    }
    // ? assert Weight(InLocker(cs, 0)) == Weight(InLocker(cs[1..], 0)) + (if Locker(cs[0].ticket) == 0 then cs[0].size else 0);
  }

  // R6 · `multiset(s)` changes the GOAL. multiset(s) is the bag of s's elements: each element with
  // its count, order forgotten. Known with no step: multiset(a + b) == multiset(a) + multiset(b)
  // on a written a + b, and + on multisets is commutative and associative. So two sequences in
  // different orders can have equal multisets while the sequences differ.
  method R6_bag(a: seq<int>, b: seq<int>)
  {
    // ? assert multiset(a + b) == multiset(b) + multiset(a);
    // ? assert multiset(a + b) == multiset(b + a);
    // ? assert a + b == b + a;
    // ? assert multiset([1, 2] + [3]) == multiset([3] + [1, 2]) && [1, 2] + [3] != [3] + [1, 2];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: hang every coat in its locker, one coat at a time, and prove each locker
  // holds InLocker(cs, l).
  //   invariants: bins keeps its 3 entries; entry l is InLocker of the coats already hung (R3);
  //   in the body: R1 at every locker (R2), and the step that turns cs[..i + 1] into
  //   cs[..i] + [cs[i]], so R1's fact (about cs[..i] + [cs[i]]) speaks of the prefix;
  //   after the loop: cs[..|cs|] is cs.
  method W1_hang(cs: seq<Coat>) returns (bins: seq<seq<Coat>>)
    ensures |bins| == 3
    ensures forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs, l)
  {
    bins := [[], [], []];
    for i := 0 to |cs|
      invariant |bins| == 3                                       // ◀ W1
      invariant forall l :: 0 <= l < 3 ==> bins[l] == InLocker(cs[..i], l)   // ◀ W1
    {
      forall l | 0 <= l < 3 { R1_snoc(cs[..i], cs[i], l); }      // ◀ W1
      assert cs[..i + 1] == cs[..i] + [cs[i]];                   // ◀ W1
      var b := Locker(cs[i].ticket);
      bins := bins[b := bins[b] + [cs[i]]];
    }
    assert cs[..|cs|] == cs;                                      // ◀ W1
  }

  // W2 · R4 + R5 + R6: the tickets of the cloakroom, as a bag, are the tickets of the three
  // lockers together. Induction on cs, done by Dafny. Tags(cs) unfolds to [cs[0].ticket] +
  // Tags(cs[1..]); the forall statement (R5) gives the same unfolding for each locker, with the R4
  // step where the first coat is not in it. The multiset sum regroups by itself (R6).
  lemma W2_tags(cs: seq<Coat>)
    ensures multiset(Tags(cs))
            == multiset(Tags(InLocker(cs, 0))) + multiset(Tags(InLocker(cs, 1)))
             + multiset(Tags(InLocker(cs, 2)))
  {
    if |cs| > 0 {
      forall l | 0 <= l < 3
        ensures Tags(InLocker(cs, l))
                == (if Locker(cs[0].ticket) == l then [cs[0].ticket] else []) + Tags(InLocker(cs[1..], l))
      {
        if Locker(cs[0].ticket) != l {
          assert InLocker(cs, l) == InLocker(cs[1..], l);       // ◀ W2
        }
      }
    }
  }
}
