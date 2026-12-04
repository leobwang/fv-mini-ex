/* Guide for H075 (2PC with timeouts, any n).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H075_two_phase_commit_with_timeouts/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H075` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no votes, no decisions, no
network).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sets and maps, `exists`/`forall`, `if` on a step predicate), and the topic's mediums (state
machines, Init/Next, the three obligations).
*/
module H075Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ticket desk. paid, queue and stamped are sets of ticket numbers. A ticket is paid (Pay),
  // joins the queue once paid (Line), is stamped once queued (Punch), and may be refunded when it
  // is neither queued nor stamped (Refund). DeskStep is one step of any kind, for some ticket k.
  // The property we want: every stamped ticket is paid.
  datatype Desk = Desk(paid: set<int>, queue: set<int>, stamped: set<int>)

  ghost predicate Pay(d: Desk, d': Desk, k: int)
  {
    d' == d.(paid := d.paid + {k})
  }

  ghost predicate Line(d: Desk, d': Desk, k: int)
  {
    k in d.paid && d' == d.(queue := d.queue + {k})
  }

  ghost predicate Punch(d: Desk, d': Desk, k: int)
  {
    k in d.queue && d' == d.(stamped := d.stamped + {k})
  }

  ghost predicate Refund(d: Desk, d': Desk, k: int)
  {
    k !in d.queue && k !in d.stamped && d' == d.(paid := d.paid - {k})
  }

  ghost predicate DeskStep(d: Desk, d': Desk)
  {
    exists k: int :: Pay(d, d', k) || Line(d, d', k) || Punch(d, d', k) || Refund(d, d', k)
  }

  // An exam sheet with n questions. Mark(k, v) puts a Stamp(k, v) on the sheet (question k got
  // score v). Record(st) copies a stamp into the score table scores (question -> score). Certify
  // issues the certificate once every question 0 .. n - 1 has the full score 10 in the table
  // (AllFull, a named predicate like the exercise's AllRecordedYes).
  datatype Stamp = Stamp(q: int, score: int)
  datatype Exam = Exam(n: nat, scores: map<int, int>, stamps: set<Stamp>, cert: bool)

  ghost predicate AllFull(n: nat, scores: map<int, int>)
  {
    forall k :: 0 <= k < n ==> k in scores && scores[k] == 10
  }

  ghost predicate Mark(e: Exam, e': Exam, k: int, v: int)
  {
    e' == e.(stamps := e.stamps + {Stamp(k, v)})
  }

  ghost predicate Record(e: Exam, e': Exam, st: Stamp)
  {
    st in e.stamps && e' == e.(scores := e.scores[st.q := st.score])
  }

  ghost predicate Certify(e: Exam, e': Exam)
  {
    !e.cert && AllFull(e.n, e.scores) && e' == e.(cert := true)
  }

  ghost predicate ExamStep(e: Exam, e': Exam)
  {
    || (exists k: int, v: int :: Mark(e, e', k, v))
    || (exists st: Stamp :: Record(e, e', st))
    || Certify(e, e')
  }

  ghost predicate ExamInv(e: Exam)
  {
    && (forall k :: k in e.scores ==> Stamp(k, e.scores[k]) in e.stamps)   // a recorded score was stamped
    && (e.cert ==> forall k :: 0 <= k < e.n ==> Stamp(k, 10) in e.stamps)  // a certificate has a full stamp per question
  }

  // A colour that may be missing.
  datatype Color = Red | Green
  datatype Maybe<T> = Nothing | Just(get: T)

  // ==== Part R ===============================================================================

  // R1 · a strengthening conjunct changes the CONTEXT and the GOAL of the step lemma: the lemma
  // may assume it of the old state (context), and must prove it again of the new one (goal).
  // "Every stamped ticket is paid" alone is true on every run but not inductive: from a state with
  // a queued ticket that is not paid, which no run reaches, Punch stamps an unpaid ticket (the
  // first probe; a counterexample to induction). The error's related location names the conjunct
  // that broke; the fix is a fact about the OLD state that rules the bad state out, here "every
  // queued ticket is paid". That fact must itself be kept by every step (Refund needs k !in queue).
  ghost predicate DeskInv(d: Desk)
  {
    && d.stamped <= d.paid     // what we want: every stamped ticket is paid
    && d.queue <= d.paid       // ◀ R1
  }

  lemma R1_strengthen(d: Desk, d': Desk)
    requires DeskInv(d) && DeskStep(d, d')
    ensures DeskInv(d')
  {
    // ? assert Punch(Desk({}, {1}, {}), Desk({}, {1}, {1}), 1);
    // ? assert DeskInv(Desk({}, {1}, {}));
  }

  // R2 · `assert k in scores;` inside a forall statement changes the CONTEXT: a forall fact (here
  // AllFull's body) is used only at terms that match its trigger, `k in scores` or `scores[k]`.
  // The goal Stamp(k, 10) in stamps mentions neither, so nothing fires (the probe). Mentioning
  // `k in scores` puts the term in: AllFull gives the score 10 at k, and the second requires turns
  // that into the stamp. The forall statement proves the goal for an arbitrary k in range.
  lemma R2_trigger(n: nat, scores: map<int, int>, stamps: set<Stamp>)
    requires AllFull(n, scores)
    requires forall k :: k in scores ==> Stamp(k, scores[k]) in stamps
    ensures forall k :: 0 <= k < n ==> Stamp(k, 10) in stamps
  {
    forall k | 0 <= k < n ensures Stamp(k, 10) in stamps {
      // ? assert Stamp(k, 10) in stamps;
      assert k in scores;   // ◀ R2
    }
  }

  // R3 · `assert o.Just? ==> o.get == Red || o.get == Green;` changes the CONTEXT: the verifier
  // knows o is Nothing or Just(o.get) (the first probe), but it splits the colour inside into Red
  // and Green only for a term o.get that it sees in a case split. Say it through the destructor,
  // and o's three values follow. Put it in a small lemma, so one call gives the split anywhere.
  lemma R3_cases(o: Maybe<Color>)
    ensures o == Nothing || o == Just(Red) || o == Just(Green)
  {
    // ? assert o.Just? ==> o == Just(o.get);
    // ? assert o != Nothing ==> o == Just(Red) || o == Just(Green);
    assert o.Just? ==> o.get == Red || o.get == Green;   // ◀ R3
  }

  // R4 · `forall i | 0 <= i < |s| { R3_cases(s[i]); }` changes the CONTEXT: a forall statement
  // whose body is ONE lemma call needs no ensures. It calls the lemma at every i in range, and
  // afterwards the lemma's ensures at s[i] is known for every such i. Here that is the split of
  // every element, which "two decided elements agree" needs.
  lemma R4_every_index(s: seq<Maybe<Color>>)
    requires forall i :: 0 <= i < |s| ==> s[i] != Just(Green)
    ensures forall i, j :: 0 <= i < |s| && 0 <= j < |s| && s[i] != Nothing && s[j] != Nothing ==> s[i] == s[j]
  {
    // ? assert forall i :: 0 <= i < |s| && s[i] != Nothing ==> s[i] == Just(Red);
    forall i | 0 <= i < |s| { R3_cases(s[i]); }   // ◀ R4
  }

  // R5 · a recursive lemma call on an index changes the CONTEXT: R5_at(b, k - 1) is the induction
  // hypothesis, the fact at k - 1, from which one more step (the requires at k - 1) gives the
  // fact at k. Dafny's automatic induction does not find this one by itself. R5_all then has the
  // shape of a behavior proof: a forall statement WITH an ensures, calling R5_at at every k.
  lemma R5_at(b: seq<int>, k: int)
    requires |b| >= 1 && b[0] >= 0
    requires forall j :: 0 <= j < |b| - 1 ==> b[j] <= b[j + 1]
    requires 0 <= k < |b|
    ensures b[k] >= 0
  {
    if k > 0 {
      // ? assert b[k - 1] <= b[k];
      R5_at(b, k - 1);   // ◀ R5
    }
  }

  lemma R5_all(b: seq<int>)
    requires |b| >= 1 && b[0] >= 0
    requires forall j :: 0 <= j < |b| - 1 ==> b[j] <= b[j + 1]
    ensures forall k :: 0 <= k < |b| ==> b[k] >= 0
  {
    forall k | 0 <= k < |b| ensures b[k] >= 0 {
      R5_at(b, k);   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: ExamStep keeps ExamInv. Its second conjunct is a strengthening of the kind R1
  // finds, and its first is what makes the second inductive. Mark and Record need no help. Certify
  // does: branch on it, and prove the full stamps by a forall statement whose body puts the
  // trigger term `k in e.scores` in (R2).
  lemma W1_step(e: Exam, e': Exam)
    requires ExamInv(e) && ExamStep(e, e')
    ensures ExamInv(e')
  {
    if Certify(e, e') {
      // ? assert AllFull(e.n, e.scores);
      // ? assert forall k :: 0 <= k < e.n ==> Stamp(k, 10) in e.stamps;
      forall k | 0 <= k < e.n ensures Stamp(k, 10) in e.stamps {
        assert k in e.scores;   // ◀ W1
      }
    }
  }
}
