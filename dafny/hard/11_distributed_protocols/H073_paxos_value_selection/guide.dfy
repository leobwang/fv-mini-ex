/* Guide for H073 (Paxos picks a safe value).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H073_paxos_value_selection/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H073` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no acceptors, ballots, votes or
quorums).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sets and `|A|`, `exists`/`forall`), naming a
known `exists` with `:|` and splitting on `if exists … { … } else { … }` (M127), and SubsetCard
on a union (E110).
*/
module H073Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The six faces of a die, 0 .. 5. A set of faces A is Tall with 4 or more faces, Big with 3 or
  // more. CardLe is E110's SubsetCard under another name, proved. A colouring c gives each face a
  // number, and Lit(c, f) says face f has a positive one. Low(A, f): f is in A and below 3.
  // Top(A, m): no low face of A is above m.
  type Face = i: int | 0 <= i < 6

  lemma CardLe<T>(a: set<T>, b: set<T>)
    requires a <= b
    ensures |a| <= |b|
  {
    if a != {} {
      var x :| x in a;
      CardLe(a - {x}, b - {x});
    }
  }

  ghost predicate Tall(A: set<Face>) { |A| >= 4 }

  ghost predicate Big(B: set<Face>) { |B| >= 3 }

  ghost predicate Lit(c: seq<int>, f: Face) { |c| == 6 && c[f] > 0 }

  ghost predicate Low(A: set<Face>, f: Face) { f in A && f < 3 }

  ghost predicate Top(A: set<Face>, m: int) { forall g: Face :: Low(A, g) ==> g <= m }

  // ==== Part R ===============================================================================

  // R1 · `CardLe(A + B, {0, 1, 2, 3, 4, 5});` changes the CONTEXT: |A + B| <= 6. The verifier
  // already knows |A + B| + |A * B| == |A| + |B| (the first probe) but not that a set of faces has
  // at most 6 members (the second). With both, 4 + 3 - 6 >= 1 members are shared. Call the
  // subset lemma on the UNION, not on each set.
  lemma R1_overlap(A: set<Face>, B: set<Face>)
    requires Tall(A) && Big(B)
    ensures A * B != {}
  {
    // ? assert |A + B| + |A * B| == |A| + |B|;
    // ? assert |A + B| <= 6;
    CardLe(A + B, {0, 1, 2, 3, 4, 5});   // ◀ R1
  }

  // A lemma that RETURNS a shared face: R1, then `:|` names one member of A * B as the result.
  lemma Pick(A: set<Face>, B: set<Face>) returns (f: Face)
    requires Tall(A) && Big(B)
    ensures f in A && f in B
  {
    R1_overlap(A, B);
    f :| f in A && f in B;
  }

  // R2 · `var f := Pick(A, B);` changes the CONTEXT: Pick's ensures hold of the new name f
  // (f in A && f in B), and f is now a term in the proof. The verifier never invents a witness
  // for an `exists` goal, but it tries the terms it has, so the `exists` follows from f.
  lemma R2_witness(A: set<Face>, B: set<Face>)
    requires Tall(A) && Big(B)
    requires forall g: Face :: g in A ==> g != 5
    ensures exists f: Face :: f in B && f != 5
  {
    // ? assert exists f: Face :: f in B && f in A;
    var f := Pick(A, B);   // ◀ R2
  }

  // R3 · `forall A, B | Tall(A) && Big(B) ensures A * B != {} { R1_overlap(A, B); }` changes the
  // CONTEXT: the body proves the ensures for one arbitrary pair (here by calling a lemma at it),
  // and afterwards the whole `forall` is known. A predicate whose body is that `forall` (AllMeet)
  // then follows. Without the call the body has nothing (the probe), and the error is "possible
  // violation of postcondition of forall statement".
  ghost predicate AllMeet()
  {
    forall A: set<Face>, B: set<Face> :: Tall(A) && Big(B) ==> A * B != {}
  }

  lemma R3_forall()
    ensures AllMeet()
  {
    forall A: set<Face>, B: set<Face> | Tall(A) && Big(B)
      ensures A * B != {}
    {
      // ? assert A * B != {};
      R1_overlap(A, B);   // ◀ R3
    }
  }

  // R4 · `assert !Low(A, f);` changes the CONTEXT. The hypothesis `forall g: Face :: !Low(A, g)`
  // is used only at a term Low(A, t) already in the proof (Low(A, g) is its trigger). The goal
  // f !in A does not mention Low, so the verifier never connects the two. The assert mentions
  // Low(A, f): the hypothesis fires at f, and Low's body gives f !in A (f < 3 is known).
  lemma R4_mention(A: set<Face>, f: Face)
    requires forall g: Face :: !Low(A, g)
    requires f < 3
    ensures f !in A
  {
    assert !Low(A, f);   // ◀ R4
  }

  // R5 · the same line, a different hypothesis. Top(A, m) is `forall g :: Low(A, g) ==> g <= m`,
  // so it says something only where Low(A, t) holds. To prove `!Low(A, f)` the verifier assumes
  // Low(A, f) and looks for a contradiction: the term is in, Top fires at f and gives f <= m,
  // which contradicts m < f. Asserting a negation is how you use a hypothesis "by contradiction".
  lemma R5_contra(A: set<Face>, m: int, f: Face)
    requires Top(A, m)
    requires m < f < 3
    ensures f !in A
  {
    assert !Low(A, f);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2: every Big set of faces contains a lit face, when all faces of a Tall A are lit.
  // The goal is a `forall` whose body is an `exists`. A forall statement (R3) takes one Big B; in
  // its body, Pick names a face of A that is also in B (R2), and that face is the witness.
  ghost predicate EveryBigLit(c: seq<int>)
  {
    forall B: set<Face> :: Big(B) ==> exists f: Face :: f in B && Lit(c, f)
  }

  lemma W1_lit(c: seq<int>, A: set<Face>)
    requires Tall(A)
    requires forall f: Face :: f in A ==> Lit(c, f)
    ensures EveryBigLit(c)
  {
    forall B: set<Face> | Big(B)
      ensures exists f: Face :: f in B && Lit(c, f)
    {
      var f := Pick(A, B);   // ◀ W1
    }
  }

  // W2 · a case split + R3 + R4/R5. Every low face m of A lights all faces up to m (LitUpTo), and
  // A has no low face or a highest one. Then a face t is lit, or no face from t up to 2 is in A.
  // Split on "some highest low face m is at or above t". Then: t is lit by m, with nothing to
  // write (the probe). Else: A has no low face at all, or its highest one is below t; either way
  // a forall statement shows each face g from t up is not in A, and its body needs the mention
  // of Low(A, g) (R4 for the first case, R5 for the second; one line serves both).
  ghost predicate LitUpTo(c: seq<int>, m: Face)
  {
    forall g: Face :: g <= m ==> Lit(c, g)
  }

  lemma W2_split(A: set<Face>, c: seq<int>, t: Face)
    requires forall m: Face :: Low(A, m) ==> LitUpTo(c, m)
    requires (forall g: Face :: !Low(A, g)) || (exists m: Face :: Low(A, m) && Top(A, m))
    ensures Lit(c, t) || forall g: Face :: t <= g < 3 ==> g !in A
  {
    if exists m: Face :: Low(A, m) && Top(A, m) && t <= m {
      // ? assert Lit(c, t);
    } else {
      forall g: Face | t <= g < 3
        ensures g !in A
      {
        // ? assert g !in A;
        assert !Low(A, g);   // ◀ W2
      }
    }
  }
}
