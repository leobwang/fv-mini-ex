/* Guide for M245 (Synchronous IPC endpoint (rendezvous)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M245_synchronous_ipc_endpoint/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M245` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a queue step of a different shape (the head moves to the tail, it
does not leave).
Assumed: Dafny basics (datatypes and update syntax `d.(f := v)`, ghost predicates, lemmas,
recursive lemma calls, sequences, slices `p[1..]` and concatenation `p + [x]`).
*/
module M245Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A jukebox. up is its queue of song numbers: up[0] plays next. The album has songs 0..9.
  // Distinct(p): no song is queued twice. OnAlbum(p): every queued song is on the album.
  // Two steps: Add(b, b', x) queues album song x at the tail, if it is not queued yet; Play
  // plays the head: it leaves the queue, and played counts one more song. JNext is "some step",
  // and JRun(r) is a run: r[0] is the empty jukebox and every two neighbours are one JNext
  // step apart.
  ghost predicate Distinct(p: seq<int>) { forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j] }
  ghost predicate OnAlbum(p: seq<int>) { forall x :: x in p ==> 0 <= x < 10 }

  datatype Box = Box(up: seq<int>, played: nat)

  ghost predicate JInit(b: Box) { b == Box([], 0) }
  ghost predicate Add(b: Box, b': Box, x: int)
  {
    0 <= x < 10 && x !in b.up && b' == b.(up := b.up + [x])
  }
  ghost predicate Play(b: Box, b': Box) { |b.up| > 0 && b' == Box(b.up[1..], b.played + 1) }
  ghost predicate JNext(b: Box, b': Box) { (exists x :: Add(b, b', x)) || Play(b, b') }
  ghost predicate JRun(r: seq<Box>)
  {
    |r| > 0 && JInit(r[0]) && forall j :: 0 <= j < |r| - 1 ==> JNext(r[j], r[j + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a distinctness fact changes the CONTEXT. From Distinct(p), Dafny knows that the head
  // p[0] is not in the tail p[1..]: once the head is taken out, it is gone from the queue.
  // Without Distinct, the same song may wait again further back.
  lemma R1_head(p: seq<int>)
    requires |p| > 0
    requires Distinct(p)        // ◀ R1
    ensures p[0] !in p[1..]
  {
    // ? assert Distinct(p[1..]);
    // ? assert Distinct(p + [p[0]]);
  }

  // R2 · `assert forall x :: x in p[1..] ==> x in p;` changes the CONTEXT: it links membership
  // in the tail to membership in p. Dafny does not make that link by itself, so a fact about
  // every song in p (OnAlbum) does not carry over to p[1..] without it. Appending needs no
  // such step: Dafny knows that x in p + [y] means x in p or x == y.
  lemma R2_tail(p: seq<int>)
    requires |p| > 0 && OnAlbum(p)
    ensures OnAlbum(p[1..])
  {
    // ? assert forall x :: x in p + [3] ==> x in p || x == 3;
    // ? assert OnAlbum(p + [3]);
    assert forall x :: x in p[1..] ==> x in p;    // ◀ R2
  }

  // A step lemma: every step keeps OnAlbum. Dafny opens JNext's `exists` by itself; Play needs
  // R2's fact.
  lemma JStep(b: Box, b': Box)
    requires OnAlbum(b.up) && JNext(b, b')
    ensures OnAlbum(b'.up)
  {
    if |b.up| > 0 {
      R2_tail(b.up);
    }
  }

  // R3 · in a lemma by induction along a run, a recursive call on k - 1 changes the CONTEXT:
  // it is the induction hypothesis, OnAlbum at r[k - 1]. JRun already links r[k - 1] to r[k]
  // by JNext, and the step lemma moves the fact across that link. Each of the two calls is
  // needed: the step lemma's `requires` needs the hypothesis, and the step itself needs R2's
  // fact, which only the step lemma supplies. At k == 0, JInit gives the fact with no step.
  lemma R3_run(r: seq<Box>, k: nat)
    requires JRun(r) && k < |r|
    ensures OnAlbum(r[k].up)
  {
    if k > 0 {
      // ? assert JNext(r[k - 1], r[k]);
      R3_run(r, k - 1);         // ◀ R3
      JStep(r[k - 1], r[k]);    // ◀ R3
    }
  }

  // R4 · `forall k | R(k) { L(k); }` changes the CONTEXT: L's ensures at every k in R becomes
  // known, here OnAlbum at every index. The body is a single lemma call, so the statement needs
  // no `ensures`. With an empty body it concludes nothing, and Dafny also warns that it found
  // no trigger (a warning, so the checker fails).
  lemma R4_all(r: seq<Box>)
    requires JRun(r)
    ensures forall k :: 0 <= k < |r| ==> OnAlbum(r[k].up)
  {
    forall k | 0 <= k < |r| {
      R3_run(r, k);             // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on the repeat button: the head moves to the tail instead of leaving. The new
  // queue p[1..] + [p[0]] has no repeat because p has none (R1: Dafny then checks the moved
  // head against the tail by itself). Every song in it is on the album because every song in
  // it was in p: R2's link, stated for the whole new queue at once, since the head p[0] needs
  // it too.
  lemma W1_repeat(p: seq<int>)
    requires |p| > 0 && OnAlbum(p)
    requires Distinct(p)                                    // ◀ W1
    ensures Distinct(p[1..] + [p[0]]) && OnAlbum(p[1..] + [p[0]])
  {
    // ? assert OnAlbum(p[1..]);
    // ? assert p[0] in p;
    assert forall x :: x in p[1..] + [p[0]] ==> x in p;    // ◀ W1
  }
}
