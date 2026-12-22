/* Guide for H138 (Trap frames and context switch restore user registers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/20_processes_and_scheduling/H138_trap_frames_and_context_switch/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H138` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a table of piles that is not a
state machine; a library book whose run is followed between two returns).
Assumed: Dafny basics (datatypes and update syntax `d.(f := v)`, ghost predicates, lemmas,
recursive lemma calls, sequences and slices).
*/
module H138Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // R1-R3, W1: an office with three desks (0..2) and one clerk. pile[d] is desk d's pile of
  // folders, bottom first; a folder is a seq<int> of page numbers. at is the desk the clerk
  // sits at; busy should say that desk's pile is not empty.
  datatype Office = Office(at: int, busy: bool, pile: seq<seq<seq<int>>>)

  // R4-R7, W2: a library book as a state machine. where says whether it is on the shelf or out,
  // reader is its last borrower (0 before the first loan), due is the day it is due back. Three
  // steps: Lend(r) (on the shelf: reader r > 0 takes it, due on day 14), Renew(d) (out: the due
  // day moves to a later day d) and Return (out: back on the shelf; reader and due stay as the
  // record of the last loan). BNext is "some step", and Loans(t) is a run: t[0] satisfies BInit
  // and every two neighbours are one BNext step apart. BOk: a book that is out has a real
  // reader (a number > 0).
  datatype Where = Shelf | Out
  datatype Book = Book(where: Where, reader: int, due: int)

  ghost predicate BInit(b: Book) { b == Book(Shelf, 0, 0) }
  ghost predicate Lend(b: Book, b': Book, r: int) { b.where == Shelf && r > 0 && b' == Book(Out, r, 14) }
  ghost predicate Renew(b: Book, b': Book, d: int) { b.where == Out && d > b.due && b' == b.(due := d) }
  ghost predicate Return(b: Book, b': Book) { b.where == Out && b' == b.(where := Shelf) }
  ghost predicate BNext(b: Book, b': Book)
  {
    (exists r :: Lend(b, b', r)) || (exists d :: Renew(b, b', d)) || Return(b, b')
  }
  ghost predicate Loans(t: seq<Book>)
  {
    |t| > 0 && BInit(t[0]) && forall j :: 0 <= j < |t| - 1 ==> BNext(t[j], t[j + 1])
  }
  ghost predicate BOk(b: Book) { b.where == Out ==> b.reader > 0 }

  // ==== Part R ===============================================================================

  // R1 · a push `st + [f]` and a pop `st[..|st| - 1]` change the CONTEXT, and Dafny knows what
  // they do to the bottom element st[0] with no step: a push onto a nonempty stack keeps it, a
  // push onto an empty stack makes f the bottom, and a pop that leaves at least one element
  // keeps it. The one fact you supply is the length: the top st[|st| - 1] is the bottom st[0]
  // exactly when the stack has one element, so a pop that EMPTIES a stack returns its bottom.
  lemma R1_last(st: seq<seq<int>>, f: seq<int>)
    requires st != []
    requires |st| == 1          // ◀ R1
    ensures st[|st| - 1] == st[0]
  {
    // ? assert (st + [f])[0] == st[0];
    // ? assert st[..|st| - 1] == [];
  }

  lemma R1_keep(st: seq<seq<int>>, f: seq<int>)
    requires |st| >= 2
  {
    // ? assert st[..|st| - 1][0] == st[0];
    // ? assert ([] + [f])[0] == f;
    // ? assert st[|st| - 1] == st[0];
  }

  // R2 · a one-entry update of a table of stacks, p[d := p[d] + [f]], changes the CONTEXT: entry
  // d is the pushed stack and every other entry is unchanged, both known with no step. So a fact
  // about every entry, here "every nonempty pile's bottom folder is first[e]", is kept by a push
  // onto a nonempty pile (R1). Every index in a predicate must be in range: the lengths come
  // first (`|p| == 3`). Otherwise the verifier reports "index out of range" at each index that
  // comes before them, alongside the other errors (the last probe shows one).
  lemma R2_push(p: seq<seq<seq<int>>>, first: seq<seq<int>>, d: int, f: seq<int>)
    requires |p| == 3 && |first| == 3 && 0 <= d < 3
    requires forall e :: 0 <= e < 3 && p[e] != [] ==> p[e][0] == first[e]
    requires p[d] != []         // ◀ R2
    ensures forall e :: 0 <= e < 3 && p[d := p[d] + [f]][e] != [] ==> p[d := p[d] + [f]][e][0] == first[e]
  {
    // ? assert p[d := p[d] + [f]][d] == p[d] + [f];
    // ? assert forall e :: 0 <= e < 3 && e != d ==> p[d := p[d] + [f]][e] == p[e];
    // ? assert p[3] == p[3];
  }

  // R3 · a fact about every desk EXCEPT the current one changes the CONTEXT when the current
  // desk changes. After o' == o.(at := d), desk d is the current one, and "every other desk's
  // pile is nonempty" is the only thing that tells the verifier d's pile is nonempty, so that
  // busy <==> pile[at] != [] still holds. The old current desk joins the others: busy said its
  // pile is nonempty. Without the fact, both ensures fail.
  lemma R3_move(o: Office, o': Office, d: int)
    requires |o.pile| == 3 && 0 <= o.at < 3 && 0 <= d < 3 && d != o.at
    requires o.busy && (o.busy <==> o.pile[o.at] != [])
    requires forall e :: 0 <= e < 3 && e != o.at ==> o.pile[e] != []     // ◀ R3
    requires o' == o.(at := d)
    ensures o'.busy <==> o'.pile[o'.at] != []
    ensures forall e :: 0 <= e < 3 && e != o'.at ==> o'.pile[e] != []
  {
    // ? assert o.pile[d] != [];
  }

  // R4 · a recursive call on k - 1 changes the CONTEXT: it is the induction hypothesis, BOk at
  // t[k - 1]. Loans already links t[k - 1] to t[k] by BNext, and Dafny checks that each step
  // keeps BOk by itself, the existential steps (some r, some d) included. At k == 0, BInit gives
  // BOk with no step. Dafny does not do this induction on its own.
  lemma R4_trace(t: seq<Book>, k: int)
    requires Loans(t) && 0 <= k < |t|
    ensures BOk(t[k])
  {
    if k > 0 {
      R4_trace(t, k - 1);       // ◀ R4
    }
  }

  // R5 · induction along a SEGMENT of a run changes the CONTEXT: a field that only one step can
  // change keeps its value over a stretch of the run where that step cannot happen. Here only
  // Lend changes reader, and Lend needs the book on the shelf. The requires says "out at every
  // index from lo up to k - 1"; the recursive call at k - 1 needs the same with a shorter
  // range, which follows from it with no step, and gives the value at k - 1.
  lemma R5_kept(t: seq<Book>, lo: int, k: int)
    requires Loans(t) && 0 <= lo <= k < |t|
    requires forall m :: lo <= m < k ==> t[m].where == Out
    ensures t[k].reader == t[lo].reader
  {
    if k > lo {
      R5_kept(t, lo, k - 1);    // ◀ R5
    }
  }

  // R6 · `forall k | R(k) { L(k); }` changes the CONTEXT: L's ensures at every k in R becomes
  // known, here BOk at every index. The body is a single lemma call, so the statement needs no
  // `ensures`.
  lemma R6_all(t: seq<Book>)
    requires Loans(t)
    ensures forall k :: 0 <= k < |t| ==> BOk(t[k])
  {
    forall k | 0 <= k < |t| {
      R4_trace(t, k);           // ◀ R6
    }
  }

  // R7 · `assert BNext(t[j - 1], t[j]);` changes the CONTEXT. Loans(t) says every link is a
  // BNext step, but as a forall: Dafny uses it only at terms already in the proof. Mentioning the
  // link puts it in, and Dafny then rules out every step whose guard fails by itself. Here
  // nothing in the lemma mentions t[j - 1] until the assert does.
  lemma R7_link(t: seq<Book>, j: int)
    requires Loans(t) && 0 < j < |t|
    requires t[j].where == Out && t[j].due != 14
    ensures exists k :: 0 <= k < j && t[k].where == Out
  {
    // ? assert t[j - 1].where == Out;
    assert BNext(t[j - 1], t[j]);    // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 for a POP from one entry of a table of piles. A pop that leaves a folder keeps
  // every bottom fact (R1, R2); a pop that empties pile d hands back first[d] (R1's length fact,
  // here as the left side of an implication). Both come from the one fact about every pile's
  // bottom: the body is empty, and only that requires is a step.
  lemma W1_pop(p: seq<seq<seq<int>>>, first: seq<seq<int>>, d: int)
    requires |p| == 3 && |first| == 3 && 0 <= d < 3 && p[d] != []
    requires forall e :: 0 <= e < 3 && p[e] != [] ==> p[e][0] == first[e]     // ◀ W1
    ensures var q := p[d := p[d][..|p[d]| - 1]];
      forall e :: 0 <= e < 3 && q[e] != [] ==> q[e][0] == first[e]
    ensures |p[d]| == 1 ==> p[d][|p[d]| - 1] == first[d]
  {
    // ? assert |p[d]| >= 2 ==> p[d][..|p[d]| - 1][0] == first[d];
  }

  // W2 · R5 between two returns: the book is lent at i (on the shelf at i, out at i + 1) and j
  // is the next index at which it is on the shelf again. Then it came back with the due day of
  // its loan (14) or a later one. Renew only moves the due day later, so the segment induction
  // carries a >= fact rather than an equality, and it runs from i + 1 up to j itself: the
  // Return into j is one of its steps. The loan at i needs no line: the call mentions t[i + 1]
  // and the requires mentions t[i], so Dafny uses the link from i to i + 1 by itself.
  lemma W2_later(t: seq<Book>, lo: int, k: int)
    requires Loans(t) && 0 <= lo <= k < |t|
    requires forall m :: lo <= m < k ==> t[m].where == Out
    ensures t[k].due >= t[lo].due
  {
    if k > lo {
      W2_later(t, lo, k - 1);   // ◀ W2
    }
  }

  lemma W2_back(t: seq<Book>, i: int, j: int)
    requires Loans(t) && 0 <= i < j < |t|
    requires t[i].where == Shelf && t[i + 1].where == Out && t[j].where == Shelf
    requires forall k :: i < k < j ==> t[k].where == Out
    ensures t[j].due >= 14
  {
    W2_later(t, i + 1, j);      // ◀ W2
  }
}
