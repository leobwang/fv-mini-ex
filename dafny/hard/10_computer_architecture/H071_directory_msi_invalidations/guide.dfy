/* Guide for H071 (Directory MSI with invalidation messages).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/10_computer_architecture/H071_directory_msi_invalidations/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H071` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no caches, no directory, no
invalidations).
Assumed: M123 (an inductive invariant for a state machine, strengthened until it is inductive),
E108's behaviors (a run as a sequence of states, an invariant at every index by induction on the
index, lifted by a forall statement), and Dafny basics (lemmas, datatypes, sets, `match`).
*/
module H071Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A help desk with tickets 0 .. n - 1. A note in the set `notes` is Ask(k) (ticket k waits)
  // or Reply(k) (ticket k has been answered). `answered` counts the answered tickets, and DOk
  // says the count is right: it is the size of the set Answered(d) of answered tickets.
  datatype Note = Ask(k: nat) | Reply(k: nat)
  datatype Desk = Desk(n: nat, notes: set<Note>, answered: nat)

  ghost function Answered(d: Desk): set<nat>
  {
    set k | 0 <= k < d.n && Reply(k) in d.notes
  }

  ghost predicate DOk(d: Desk)
  {
    && (forall m :: m in d.notes ==> m.k < d.n)
    && d.answered == |Answered(d)|
  }

  // One step: open ticket k (a new Ask), answer it (its Ask becomes a Reply, the count goes UP
  // by one), or look (nothing changes). A run starts with no notes and a zero count.
  datatype Act = Open(k: nat) | Answer(k: nat) | Look

  ghost predicate DNext(d: Desk, d': Desk, a: Act)
  {
    match a
    case Open(k) =>
      k < d.n && Ask(k) !in d.notes && Reply(k) !in d.notes
      && d' == d.(notes := d.notes + {Ask(k)})
    case Answer(k) =>
      Ask(k) in d.notes && Reply(k) !in d.notes
      && d' == d.(notes := d.notes - {Ask(k)} + {Reply(k)}, answered := d.answered + 1)
    case Look => d' == d
  }

  ghost predicate IsRun(r: seq<Desk>, acts: seq<Act>)
  {
    && |r| == |acts| + 1
    && r[0].notes == {} && r[0].answered == 0
    && (forall i :: 0 <= i < |acts| ==> DNext(r[i], r[i + 1], acts[i]))
  }

  // ==== Part R ===============================================================================

  // R1 · `set k | k in A :: F(k)` (a set comprehension with a term) changes the CONTEXT: y is a
  // member exactly when y == F(k) for some k in A. Membership of F(x) for a given x in A, and
  // facts about every member, are known by themselves. The SIZE of the set is not: the verifier
  // has no rule for the size of a comprehension, even when F is a constructor.
  lemma R1_members(A: set<nat>, x: nat)
    requires x in A
  {
    var T := set k | k in A :: Ask(k);
    // ? assert Ask(x) in T;
    // ? assert Reply(x) !in T;
    // ? assert forall m :: m in T ==> m.Ask? && m.k in A;
    // ? assert |T| == |A|;
  }

  // R2 · `assert A == B;` on sets changes the CONTEXT. The verifier proves a set equation member
  // by member, and afterwards A and B are interchangeable: every fact about |B| is a fact about
  // |A|. It is how a size reaches a comprehension, whose size is otherwise unknown (R1).
  lemma R2_same_size(A: set<nat>, n: nat)
    requires forall k :: k in A ==> k < n
    ensures |set k | 0 <= k < n && k in A| == |A|
  {
    assert (set k | 0 <= k < n && k in A) == A;   // ◀ R2
  }

  // R3 · sizes of `A + {x}` and `A - {x}` change the CONTEXT: they are known by themselves once
  // the verifier knows whether x is in A. So when a counted set gains (or loses) one element,
  // say so as a set equation, `Answered(d') == Answered(d) + {k}`, and the size follows.
  lemma R3_card(A: set<nat>, x: nat)
  {
    // ? assert x !in A ==> |A + {x}| == |A| + 1;
    // ? assert x in A ==> |A - {x}| == |A| - 1;
    // ? assert |A| == 0 ==> A == {};
    // ? assert |A + {x}| == |A| + 1;
  }

  lemma R3_grow(d: Desk, d': Desk, k: nat)
    requires d'.n == d.n && k < d.n && Reply(k) !in d.notes
    requires forall j :: Reply(j) in d'.notes <==> Reply(j) in d.notes || j == k
    ensures |Answered(d')| == |Answered(d)| + 1
  {
    assert Answered(d') == Answered(d) + {k};   // ◀ R3
  }

  // R4 · mentioning a membership term, `assert forall k: nat :: P(k) ==> k in A;`, changes the
  // CONTEXT. From a zero count the verifier knows A == {} (R3), but to rule out one note it must
  // see that note's ticket as a candidate member of A, and it never invents that term. The
  // assert puts the term `k in A` in front of it for every k with P(k). A bound variable with no
  // type takes its type from its uses: `k < d.n` makes k an int, and then `Reply(k)` (a nat
  // field) fails "value does not satisfy the subset constraints of 'nat'". Write `k: nat`.
  lemma R4_none(d: Desk)
    requires DOk(d) && d.answered == 0
    ensures forall k :: Reply(k) !in d.notes
  {
    // ? assert Answered(d) == {};
    // ? assert forall k :: Reply(k) in d.notes ==> k < d.n;
    // ? assert forall k: nat :: Reply(k) in d.notes ==> k < d.n;
    assert forall k: nat :: Reply(k) in d.notes ==> k in Answered(d);   // ◀ R4
  }

  // R5 · `match a { case C(x) => … case _ => }` in a lemma changes the GOAL LIST: one goal per
  // case, each with `a == C(x)` known, so the step's predicate unfolds to that case only. An
  // error is reported at the case it belongs to. A lemma call in one case adds its ensures to
  // that case only; `case _ =>` collects every constructor not listed.
  lemma R5_cases(d: Desk, d': Desk, a: Act)
    requires DOk(d) && DNext(d, d', a) && !a.Open?
    ensures |Answered(d')| >= |Answered(d)|
  {
    match a
    case Answer(k) =>
      R3_grow(d, d', k);   // ◀ R5
    case _ =>
      // ? assert d' == d;
  }

  // R6 · a recursive lemma call at i - 1 changes the CONTEXT: the lemma's ensures at i - 1 is
  // known, an induction hypothesis you wrote. {:induction false} turns off Dafny's own
  // induction, so the call you write is the whole proof, as in the exercise's BehaviorInv.
  lemma {:induction false} R6_count(r: seq<Desk>, acts: seq<Act>, i: nat)
    requires IsRun(r, acts) && i < |r|
    ensures r[i].n == r[0].n
  {
    if i > 0 {
      R6_count(r, acts, i - 1);   // ◀ R6
    }
  }

  // R7 · `forall i | R(i) ensures Q(i) { L(i); }` changes the CONTEXT: it proves Q(i) for an
  // arbitrary i from the lemma call, then `forall i :: R(i) ==> Q(i)` is known. It turns a lemma
  // about one index into a fact about every index.
  lemma R7_all(r: seq<Desk>, acts: seq<Act>)
    requires IsRun(r, acts)
    ensures forall i :: 0 <= i < |r| ==> r[i].n == r[0].n
  {
    forall i | 0 <= i < |r| ensures r[i].n == r[0].n {
      R6_count(r, acts, i);   // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R5: every step keeps DOk. Each case that changes the notes names the new
  // counted set as a set equation: unchanged by Open (R2), one element more after Answer (R3).
  lemma W1_step(d: Desk, d': Desk, a: Act)
    requires DOk(d) && DNext(d, d', a)
    ensures DOk(d')
  {
    match a
    case Open(k) =>
      assert Answered(d') == Answered(d);   // ◀ W1
    case Answer(k) =>
      assert Answered(d') == Answered(d) + {k};   // ◀ W1
    case Look =>
  }

  // W2 · R6 + R7 + R4: DOk at every state of a run (induction, then W1 across the last step),
  // and then a consequence at every state: a zero count means no Reply is in the set.
  lemma {:induction false} W2_ok(r: seq<Desk>, acts: seq<Act>, i: nat)
    requires IsRun(r, acts) && i < |r|
    ensures DOk(r[i])
  {
    if i > 0 {
      W2_ok(r, acts, i - 1);   // ◀ W2
      W1_step(r[i - 1], r[i], acts[i - 1]);   // ◀ W2
    }
  }

  lemma W2_quiet(r: seq<Desk>, acts: seq<Act>)
    requires IsRun(r, acts)
    ensures forall i :: 0 <= i < |r| && r[i].answered == 0 ==> forall k :: Reply(k) !in r[i].notes
  {
    forall i | 0 <= i < |r| && r[i].answered == 0 ensures forall k :: Reply(k) !in r[i].notes {
      W2_ok(r, acts, i);   // ◀ W2
      R4_none(r[i]);   // ◀ W2
    }
  }
}
