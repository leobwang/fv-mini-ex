/* Guide for M211 (Duplicate atomics are replayed, not re-executed).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M211_atomic_replay_cache/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M211` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a scoreboard, not a responder).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, `match` and update syntax
`d.(f := v)`, sequences and slices, maps, multisets, `exists` and `forall`).
*/
module M211Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A scoreboard fed by notes. pts[k] is what round k scored, and a note Note(k, v) says "round k
  // scored v". Notes lie on a tray, a multiset: Post(k) puts a note for round k on it, Lose(n)
  // removes one copy, and the scorer may Take any note on it. The scorer keeps hi, the best score
  // of the rounds 0 .. done - 1. It uses a note only when it is for the next round (k == done)
  // and throws any other note away.
  datatype Note = Note(k: nat, v: int)
  datatype Board = Board(pts: seq<int>, done: nat, hi: int, tray: multiset<Note>)
  datatype Act = Post(k: nat) | Take(n: Note) | Lose(n: Note)

  function Max(a: int, b: int): int { if a >= b then a else b }

  // Best(s): the largest element of s, or 0 when s is empty. Like the exercise's Sum it peels off
  // the LAST element.
  ghost function Best(s: seq<int>): int
  {
    if |s| == 0 then 0 else Max(Best(s[..|s| - 1]), s[|s| - 1])
  }

  ghost predicate BStart(b: Board)
  {
    b.done == 0 && b.hi == 0 && b.tray == multiset{}
  }

  ghost predicate BAct(b: Board, b': Board, a: Act)
  {
    match a
    case Post(k) => k < |b.pts| && b' == b.(tray := b.tray + multiset{Note(k, b.pts[k])})
    case Take(n) =>
      && n in b.tray
      && if n.k == b.done then b' == b.(done := b.done + 1, hi := Max(b.hi, n.v),
                                        tray := b.tray - multiset{n})
         else b' == b.(tray := b.tray - multiset{n})
    case Lose(n) => n in b.tray && b' == b.(tray := b.tray - multiset{n})
  }

  ghost predicate BNext(b: Board, b': Board)
  {
    exists a :: BAct(b, b', a)
  }

  ghost predicate BIsTrace(t: seq<Board>)
  {
    |t| >= 1 && BStart(t[0]) && forall j :: 0 <= j < |t| - 1 ==> BNext(t[j], t[j + 1])
  }

  // GoodNote(b, n): note n tells the truth about a real round.
  ghost predicate GoodNote(b: Board, n: Note)
  {
    n.k < |b.pts| && n.v == b.pts[n.k]
  }

  // ==== Part R ===============================================================================

  // R1 · `forall n :: n in m ==> P(n)` over a multiset m changes the CONTEXT: every element in it,
  // each copy alike, satisfies P. After `m + multiset{x}` the verifier knows the elements are those
  // of m and x, and after `m - multiset{x}` that every element was already in m, so such a fact is
  // kept by adding an x that satisfies P and by removing anything. Without the fact, nothing is
  // known about what the multiset holds.
  lemma R1_bag(b: Board, b': Board, k: nat)
    requires forall n :: n in b.tray ==> GoodNote(b, n)     // ◀ R1
    requires BAct(b, b', Post(k))
    ensures forall n :: n in b'.tray ==> GoodNote(b', n)
  {
    // ? assert Note(k, b.pts[k]) in b'.tray;
    // ? assert forall n :: n in b'.tray && n != Note(k, b.pts[k]) ==> n in b.tray;
  }

  // R2 · `forall k :: k in m ==> P(k, m[k])` over a map m changes the CONTEXT: every key of m has a
  // value satisfying P. The guard `k in m` comes first, because the lookup m[k] needs it. After
  // `m[j := v]`, j is a key with value v and every other key keeps its value, so the fact is
  // kept by a v that satisfies P at j. (m2 names the updated map: `m[j := v][k]` inside a
  // forall has no trigger, a warning, and warnings are errors.)
  lemma R2_map(m: map<nat, int>, m2: map<nat, int>, j: nat, v: int)
    requires forall k :: k in m ==> m[k] >= k                // ◀ R2
    requires v >= j && m2 == m[j := v]
    ensures forall k :: k in m2 ==> m2[k] >= k
  {
    // ? assert j in m2 && m2[j] == v;
    // ? assert forall k :: k in m2 && k != j ==> k in m && m2[k] == m[k];
  }

  // R3 · `a :| P(a);` changes the CONTEXT. From a known `exists a :: P(a)` (here BNext unfolds to
  // one) it picks one such a and names it; afterwards P(a) is known and nothing else about a.
  // With the name, code can branch on the step (`if a.Take? && …`) or pass it on. Here a is
  // declared first only so that the file still resolves with the step commented out; usually you
  // write `var a :| P(a);`.
  lemma R3_name(b: Board, b': Board) returns (a: Act)
    requires BNext(b, b')
    ensures BAct(b, b', a)
  {
    a := Lose(Note(0, 0));
    a :| BAct(b, b', a);                                     // ◀ R3
    // ? assert a.Post? || a.Take? || a.Lose?;
  }

  // R4 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. Best(s[..k + 1]) is defined from
  // Best(s[..k + 1][..k]), and the verifier does not see by itself that this prefix of a prefix
  // is s[..k]. The assert compares the two element by element (extensionality); afterwards
  // Best(s[..k + 1]) unfolds to Max(Best(s[..k]), s[k]). Put it in a small lemma like this one,
  // with the bound k < |s| in its requires, and call it where the unfolding is needed.
  lemma R4_unfold(s: seq<int>, k: int)
    requires 0 <= k < |s|
    ensures Best(s[..k + 1]) == Max(Best(s[..k]), s[k])
  {
    // ? assert s[..k + 1][k] == s[k];
    assert s[..k + 1][..k] == s[..k];                        // ◀ R4
  }

  // R5 · `assert P(s0, s1, label);` before an `exists a :: P(s0, s1, a)` goal changes the CONTEXT.
  // The verifier never invents a step label: it tries only terms already in the proof. Asserting
  // the step at a concrete label puts the term in, and BNext(s0, s1) follows.
  lemma R5_witness(pts: seq<int>)
    requires |pts| > 0
    ensures BNext(Board(pts, 0, 0, multiset{}), Board(pts, 0, 0, multiset{Note(0, pts[0])}))
  {
    // ? assert BNext(Board(pts, 0, 0, multiset{}), Board(pts, 0, 0, multiset{Note(0, pts[0])}));
    assert BAct(Board(pts, 0, 0, multiset{}), Board(pts, 0, 0, multiset{Note(0, pts[0])}), Post(0)); // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R4: every step keeps the board right.
  //   BGood says: done is a real round count, hi is the best of the rounds done, and every note on
  //   the tray tells the truth (R1). Name the step (R3); only a Take of the next round's note
  //   needs help: Best must unfold one element (R4), which needs done < |pts|, and that comes
  //   from the note being good.
  ghost predicate BGood(b: Board)
  {
    && b.done <= |b.pts|
    && b.hi == Best(b.pts[..b.done])
    && (forall n :: n in b.tray ==> GoodNote(b, n))          // ◀ W1
  }

  lemma W1_step(b: Board, b': Board)
    requires BGood(b) && BNext(b, b')
    ensures BGood(b')
  {
    var a :| BAct(b, b', a);
    if a.Take? && a.n.k == b.done {
      // ? assert b.done < |b.pts|;
      R4_unfold(b.pts, b.done);                              // ◀ W1
    }
  }

  // W2 · R5 on a whole run: a trace of three boards in which round 0's note is posted and taken.
  //   Name the states, write each one as its step leaves it, assert each step at its label (R5),
  //   and return them as a sequence literal.
  lemma W2_trace(pts: seq<int>) returns (t: seq<Board>)
    requires |pts| > 0
    ensures BIsTrace(t) && t[|t| - 1].done == 1
  {
    var n := Note(0, pts[0]);
    var b0 := Board(pts, 0, 0, multiset{});
    var b1 := b0.(tray := multiset{n});
    var b2 := b1.(done := 1, hi := Max(0, pts[0]), tray := multiset{});
    assert BAct(b0, b1, Post(0));                            // ◀ W2
    assert BAct(b1, b2, Take(n));                            // ◀ W2
    t := [b0, b1, b2];
  }
}
