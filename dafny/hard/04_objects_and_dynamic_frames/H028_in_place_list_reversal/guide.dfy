/* Guide for H028 (In-place list reversal).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/04_objects_and_dynamic_frames/H028_in_place_list_reversal/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H028` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a walk that negates every
value, a write next to a doubled sequence; no reversal, no relinking).
Assumed: Dafny basics (classes, methods, `requires`/`ensures`, `modifies`, `old`, `while` loops,
sequences and slices) and H026's spine idea (a chain of objects described by a ghost sequence of
its nodes, with link facts between consecutive nodes).
*/
module H028Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Bead holds an int w and a pointer nxt to the next bead (Bead? is "a Bead or null"). A chain
  // of beads is described, as in the exercise, by a ghost sequence B of its beads, first one first.
  // Dup(s) repeats every element of s twice (Dup([1, 2]) == [1, 1, 2, 2]); like the exercise's
  // recursive function it peels off the FIRST element. AllPos(B) says every bead of B holds a
  // positive w; it reads the beads of B and nothing else.
  class Bead {
    var w: int
    var nxt: Bead?
  }

  ghost function Dup<T>(s: seq<T>): seq<T>
  {
    if |s| == 0 then [] else [s[0], s[0]] + Dup(s[1..])
  }

  ghost predicate AllPos(B: seq<Bead>)
    reads B
  {
    forall i :: 0 <= i < |B| ==> B[i].w > 0
  }

  // ==== Part R ===============================================================================

  // R1 · `reads B` with B a SEQUENCE of objects changes the CONTEXT: AllPos(B) depends only on the
  // objects in B. After a write to an object x, the verifier still knows AllPos(B) if it knows
  // x !in B, and forgets it otherwise (x might be one of the beads). `modifies B` reads the same
  // way: the method may write the objects in B and nothing else.
  method R1_frame(B: seq<Bead>, x: Bead)
    requires AllPos(B)
    requires x !in B                     // ◀ R1
    modifies x
    ensures AllPos(B)
  {
    // ? assert forall i :: 0 <= i < |B| ==> x != B[i];
    x.w := -1;
  }

  // R2 · a loop that writes objects changes the CONTEXT: at the loop head Dafny forgets every field
  // of every object the method may modify, also the fields the loop never writes. This loop writes
  // only nxt, yet without the invariant the w fields are forgotten, and the postcondition fails.
  method R2_loop(B: seq<Bead>)
    modifies B
    ensures forall x :: x in B ==> x.w == old(x.w)
  {
    var i := 0;
    while i < |B|
      invariant 0 <= i <= |B|
      invariant forall x :: x in B ==> x.w == old(x.w)   // ◀ R2
    {
      // ? assert B[i].w == old(B[i].w);
      B[i].nxt := null;
      i := i + 1;
    }
  }

  // R3 · `decreases |B| - n` changes the GOAL LIST: Dafny proves the loop ends because |B| - n
  // shrinks and stays >= 0. A guard such as p != null is no comparison, so Dafny guesses no measure
  // by itself; the ghost sequence B gives one. The second invariant ties the pointer p to its
  // position: p is bead n of B, or null once n reaches |B|.
  method R3_count(h: Bead?, ghost B: seq<Bead>) returns (n: nat)
    requires forall i :: 0 <= i < |B| - 1 ==> B[i].nxt == B[i + 1]
    requires if B == [] then h == null else h == B[0] && B[|B| - 1].nxt == null
    ensures n == |B|
  {
    n := 0;
    var p := h;
    while p != null
      invariant n <= |B|
      invariant if n == |B| then p == null else p == B[n]
      decreases |B| - n                  // ◀ R3
    {
      // ? assert p in B;
      p := p.nxt;
      n := n + 1;
    }
  }

  // R4 · `assert s[..k] == s;` changes the CONTEXT. After a loop the invariant holds at k == |s|,
  // but s[..k] and s are different terms to Dafny, so a fact about Dup(s[..k]) is not yet one
  // about Dup(s). The assert compares the two element by element (extensionality); afterwards
  // they are interchangeable.
  method R4_whole(s: seq<int>, k: int, d: seq<int>)
    requires k == |s| && Dup(s[..k]) == d
    ensures Dup(s) == d
  {
    // ? assert Dup(s[..|s|]) == d;
    assert s[..k] == s;                  // ◀ R4
  }

  // R5 · an induction lemma about a first-peeling function at s + [x] changes the CONTEXT. Dup
  // unfolds at the FRONT, but a loop grows a sequence at its END. The lemma proves the bridge by
  // induction on s: the recursive call is the hypothesis for s[1..], and the assert tells Dafny
  // that the sequences line up ((s + [x]) minus its first element is s[1..] + [x]). Without
  // either, the postcondition fails. {:induction false} turns off Dafny's own induction on s:
  // with it, the assert alone would do and the call would teach nothing.
  lemma {:induction false} R5_append<T>(s: seq<T>, x: T)
    ensures Dup(s + [x]) == Dup(s) + [x, x]
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];      // ◀ R5
      R5_append(s[1..], x);                       // ◀ R5
    }
  }

  // R6 · calling a lemma that Dafny proves by itself changes the CONTEXT. DupLen has an empty
  // body: Dafny proves it by automatic induction. But its ensures is known only where the lemma
  // is called; the verifier never applies it by itself. (R6_call is a method on purpose: a LEMMA
  // with parameters gets automatic induction of its own, and would prove this one without the
  // call.)
  lemma DupLen<T>(s: seq<T>)
    ensures |Dup(s)| == 2 * |s|
  {
  }

  method R6_call(s: seq<int>)
    ensures |Dup(s)| == 2 * |s|
  {
    // ? assert |Dup(s)| == 2 * |s|;
    DupLen(s);                           // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: walk a chain and negate every w in place, following the pointers.
  //   the walk: p is bead k of B, k is ghost, and decreases |B| - k (R3);
  //   the loop writes beads, so the link facts and the last bead's null are invariants (R2);
  //   the beads are distinct (the requires): writing B[k].w then changes no other B[i].w.
  //   Two invariants split B at k: the beads before k are done, the beads from k on untouched.
  method W1_negate(h: Bead?, ghost B: seq<Bead>)
    requires forall i, j :: 0 <= i < j < |B| ==> B[i] != B[j]                  // ◀ W1
    requires forall i :: 0 <= i < |B| - 1 ==> B[i].nxt == B[i + 1]
    requires if B == [] then h == null else h == B[0] && B[|B| - 1].nxt == null
    modifies B
    ensures forall i :: 0 <= i < |B| ==> B[i].w == -old(B[i].w)
  {
    var p := h;
    ghost var k := 0;
    while p != null
      invariant k <= |B|
      invariant if k == |B| then p == null else p == B[k]
      invariant forall i :: 0 <= i < |B| - 1 ==> B[i].nxt == B[i + 1]          // ◀ W1
      invariant B != [] ==> B[|B| - 1].nxt == null                              // ◀ W1
      invariant forall i :: 0 <= i < k ==> B[i].w == -old(B[i].w)
      invariant forall i :: k <= i < |B| ==> B[i].w == old(B[i].w)
      decreases |B| - k
    {
      p.w := -p.w;
      p := p.nxt;
      k := k + 1;
    }
  }

  // W2 · R1 + R6: AllPos(Dup(B)) reads the beads of Dup(B). A write to x keeps it only if x is
  // known not to be in Dup(B). x !in B is not enough by itself: it takes a lemma about Dup's
  // elements (DupOut, which Dafny proves alone, R6), called before the write.
  lemma DupOut<T>(s: seq<T>, x: T)
    requires x !in s
    ensures x !in Dup(s)
  {
  }

  method W2_poke(B: seq<Bead>, x: Bead)
    requires AllPos(Dup(B)) && x !in B
    modifies x
    ensures AllPos(Dup(B))
  {
    DupOut(B, x);                        // ◀ W2
    x.w := 0;
  }
}
