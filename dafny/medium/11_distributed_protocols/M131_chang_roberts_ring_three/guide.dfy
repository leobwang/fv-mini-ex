/* Guide for M131 (Chang-Roberts on a 3-ring).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M131_chang_roberts_ring_three/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M131` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no nodes, rings, ids or messages).
Assumed: M127's moves (a witness `assert P(t);` for an `exists` goal, naming a known `exists` with
`:|`, splitting a step relation with `if exists … { var … :| …; }`), lemma calls, sets and sequences.
*/
module M131Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A tiny state machine on a set of integers b. Tri(x, k): x is 3 times k. AllTri(b) says every
  // member of b has such a k: a forall over a set with an exists inside, like the exercise's
  // "every message has an owner". Three kinds of step: Put(n) adds 3n, Bump(x) adds x + 3 for a
  // member x, and Drop(x) removes x. Distinct(a) says no value occurs twice in the list a.
  ghost predicate Tri(x: int, k: nat)
  {
    x == 3 * k
  }

  ghost predicate AllTri(b: set<int>)
  {
    forall x :: x in b ==> exists k: nat :: Tri(x, k)
  }

  ghost predicate Put(b: set<int>, b': set<int>, n: nat)
  {
    b' == b + {3 * n}
  }

  ghost predicate Bump(b: set<int>, b': set<int>, x: int)
  {
    x in b && b' == b + {x + 3}
  }

  ghost predicate Drop(b: set<int>, b': set<int>, x: int)
  {
    b' == b - {x}
  }

  ghost predicate Step(b: set<int>, b': set<int>)
  {
    || (exists n: nat :: Put(b, b', n))
    || (exists x: int :: Bump(b, b', x))
    || (exists x: int :: Drop(b, b', x))
  }

  ghost predicate Distinct(a: seq<int>)
  {
    forall i, j :: 0 <= i < |a| && 0 <= j < |a| && a[i] == a[j] ==> i == j
  }

  // ==== Part R ===============================================================================

  // R1 · `assert P(y, t);` for the one new member y changes the CONTEXT. The goal AllTri(b + {y})
  // is a forall over the bigger set. The old members keep their witnesses with no step, because
  // Tri does not read the set. The new member y has none until a term Tri(y, t) is in the proof:
  // the verifier never invents the t inside the exists.
  lemma R1_put(b: set<int>, n: nat)
    requires AllTri(b)
    ensures AllTri(b + {3 * n})
  {
    // ? assert exists k: nat :: Tri(3 * n, k);
    // ? assert Tri(3 * n, n + 1);
    assert Tri(3 * n, n);   // ◀ R1
  }

  // R2 · `k :| Tri(x, k);` for a member x changes the CONTEXT. A `:|` must first prove that such
  // a k exists. Here that is already a known fact: AllTri(b) and `x in b` together give
  // `exists k: nat :: Tri(x, k)`, so `:|` can name that k; nothing else about k is known. The new
  // member's witness is then built from the name (the R1-style assert after the step). A `:|`
  // whose exists is not a known fact fails, even when a good value is in plain sight: in the
  // first probe k + 1 works, but the verifier does not invent the witness (R1's lesson), so it
  // cannot prove the exists. k is declared first (as 0) only so that the file still resolves
  // when the step is commented out; usually you write `var k: nat :| Tri(x, k);`.
  lemma R2_bump(b: set<int>, x: int)
    requires AllTri(b) && x in b
    ensures AllTri(b + {x + 3})
  {
    var k: nat := 0;
    k :| Tri(x, k);   // ◀ R2
    // ? var j: nat :| Tri(x + 3, j);
    // ? assert x == 3 * k;
    assert Tri(x + 3, k + 1);
  }

  // R3 · `forall i, j | R(i, j) ensures Q(i, j) { assert F; }` changes the CONTEXT: it proves Q
  // for arbitrary i and j with R, and then `forall i, j :: R(i, j) ==> Q(i, j)` is known. Here Q,
  // `i == j`, mentions no element of a, so the requires about a[i] and a[k] is never used: a
  // quantified fact fires only at terms the proof mentions. The assert in the body mentions a[i]
  // and a[j]; the requires then gives both inequalities, and Distinct gives i == j.
  lemma R3_lowest(a: seq<int>, low: seq<bool>)
    requires Distinct(a) && |low| == |a|
    requires forall i, k :: 0 <= i < |a| && 0 <= k < |a| && low[i] ==> a[i] <= a[k]
    ensures forall i, j :: 0 <= i < |a| && 0 <= j < |a| && low[i] && low[j] ==> i == j
  {
    forall i, j | 0 <= i < |a| && 0 <= j < |a| && low[i] && low[j]
      ensures i == j
    {
      // ? assert i == j;
      // ? assert a[i] <= a[j];
      assert a[i] == a[j];   // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · split + R2/R1 lemmas: Step keeps AllTri. Split Step into its three kinds (M127's
  // `if exists … { var … :| …; }`, with `else if` for the middle one), name each step's parameter,
  // and call the lemma for that kind: a lemma call adds its ensures to the context. Drop needs
  // nothing: removing members keeps a forall over the members.
  lemma W1_step(b: set<int>, b': set<int>)
    requires AllTri(b) && Step(b, b')
    ensures AllTri(b')
  {
    if exists n: nat :: Put(b, b', n) {
      var n: nat :| Put(b, b', n);
      R1_put(b, n);   // ◀ W1
    } else if exists x: int :: Bump(b, b', x) {
      var x: int :| Bump(b, b', x);
      R2_bump(b, x);   // ◀ W1
    } else {
      // ? assert exists x: int :: Drop(b, b', x);
    }
  }
}
