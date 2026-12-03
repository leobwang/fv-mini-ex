/* Guide for M040 (Braun tree as a flexible array).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M040_braun_flexible_array/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M040` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no trees of ints, no Interleave,
no Braun shape).
Assumed: Dafny basics (datatypes, `match`, recursive functions, lemmas, `requires`/`ensures`,
sequences and slices), and a lemma pair proved by induction (M035).
*/
module M040Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Turns(s, t): two players take turns drawing the first card of their own pile, s first. The
  // game stops as soon as the player to draw has an empty pile; Turns counts the draws. The
  // recursive call SWAPS the piles: it is Turns(t, s[1..]), not Turns(s[1..], t).
  ghost function Turns(s: seq<int>, t: seq<int>): nat
    decreases |s| + |t|
  {
    if |s| == 0 then 0 else 1 + Turns(t, s[1..])
  }

  // Pad(s) = s with a 0 after every element: Pad([5, 7]) == [5, 0, 7, 0].
  ghost function Pad(s: seq<int>): seq<int>
  {
    if |s| == 0 then [] else [s[0], 0] + Pad(s[1..])
  }

  // Dafny proves this one by automatic induction (empty body).
  lemma PadLen(s: seq<int>)
    ensures |Pad(s)| == 2 * |s|
  {
  }

  // Alt(x, y, n) = n entries alternating x, y, x, y, … (x first). The call swaps x and y.
  ghost function Alt(x: int, y: int, n: nat): seq<int>
    decreases n
  {
    if n == 0 then [] else [x] + Alt(y, x, n - 1)
  }

  // Rope: a sequence stored as a binary tree of chunks; Flat(r) is the sequence it stands for.
  // Len(r) is a compiled count of its elements, and FrontHeavy(r) says that at every Cat the back
  // holds at most as many elements as the front.
  datatype Rope = Chunk(c: seq<int>) | Cat(front: Rope, back: Rope)

  ghost function Flat(r: Rope): seq<int>
  {
    match r
    case Chunk(c) => c
    case Cat(a, b) => Flat(a) + Flat(b)
  }

  function Len(r: Rope): nat
  {
    match r
    case Chunk(c) => |c|
    case Cat(a, b) => Len(a) + Len(b)
  }

  ghost predicate FrontHeavy(r: Rope)
  {
    match r
    case Chunk(_) => true
    case Cat(a, b) => Len(b) <= Len(a) && FrontHeavy(a) && FrontHeavy(b)
  }

  // The compiled count agrees with the abstraction. Dafny proves it by automatic induction.
  lemma LenOk(r: Rope)
    ensures Len(r) == |Flat(r)|
  {
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases |s| + |t|` on a lemma whose recursive call swaps its arguments changes the
  // GOAL LIST. The default measure is the parameters in order, (s, t): the call R1_turns(t, s[1..])
  // puts t first, which is not smaller than s, so the termination goal fails. The sum of the
  // lengths goes down by one at every call. The same holds for a function (Turns itself carries
  // the clause). `{:induction false}` makes the call the only induction hypothesis (last probes:
  // automatic induction proves the lemma with an empty body, but only WITH the clause).
  lemma {:induction false} R1_turns(s: seq<int>, t: seq<int>)
    ensures Turns(s, t) <= |s| + |t|
    decreases |s| + |t|                  // ◀ R1
  {
    // ? assert Turns([5] + s, t) == 1 + Turns(t, s);
    if |s| > 0 {
      // ? assert Turns(s, t) == 1 + Turns(t, s[1..]);
      R1_turns(t, s[1..]);               // ◀ R1
    }
  }

  // ? lemma R1_auto(s: seq<int>, t: seq<int>) ensures Turns(s, t) <= |s| + |t| decreases |s| + |t| { }
  // ? lemma R1_auto_default(s: seq<int>, t: seq<int>) ensures Turns(s, t) <= |s| + |t| { }

  // R2 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT: L's ensures at x is
  // known while e is checked, so it serves the function's own ensures and the requires of every
  // call in e. Two other facts need no step: the function's own ensures at its recursive call
  // (R2_push(x, a) below) is known by itself, an induction hypothesis for free; and Flat of a Cat
  // unfolds by itself. A fact about the SIZE of the recursive result is not known: here
  // Len(R2_push(x, a)) comes from Flat's length, through LenOk on both trees.
  function R2_push(x: int, r: Rope): Rope
    requires FrontHeavy(r)
    ensures FrontHeavy(R2_push(x, r)) && Flat(R2_push(x, r)) == [x] + Flat(r)
  {
    match r
    case Chunk(c) => Chunk([x] + c)
    case Cat(a, b) =>
      // ? assert Flat(R2_push(x, a)) == [x] + Flat(a);
      // ? assert Len(R2_push(x, a)) == Len(a) + 1;
      LenOk(R2_push(x, a));              // ◀ R2
      LenOk(a);                          // ◀ R2
      Cat(R2_push(x, a), b)
  }

  // The requires of a recursive call is about the abstraction (i < |Flat(f)|) while the code tests
  // the compiled count (i < Len(f)): the lemma call links the two.
  function R2_at(r: Rope, i: nat): int
    requires i < |Flat(r)|
    ensures R2_at(r, i) == Flat(r)[i]
  {
    match r
    case Chunk(c) => c[i]
    case Cat(f, g) =>
      LenOk(f);                          // ◀ R2
      if i < Len(f) then R2_at(f, i) else R2_at(g, i - Len(f))
  }

  // R3 · an index lemma changes the GOAL LIST twice. Its second ensures reads Pad(s)[k], and an
  // ensures is checked for well-formedness assuming only the requires and the ensures above it:
  // so the length ensures must come first, and the lemma must then prove it as well (here by
  // calling PadLen). The element is stated by parity, `if k % 2 == 0 then … else …`, with k / 2
  // for the position in s. The induction is on the index: for k >= 2 the element of
  // [s[0], 0] + Pad(s[1..]) at k is the element of Pad(s[1..]) at k - 2 (the probe: known by
  // itself), and the call at s[1..], k - 2 gives it; k / 2 and k % 2 then line up by themselves.
  lemma {:induction false} R3_pad(s: seq<int>, k: nat)
    requires k < 2 * |s|
    ensures |Pad(s)| == 2 * |s|                                // ◀ R3
    ensures Pad(s)[k] == if k % 2 == 0 then s[k / 2] else 0
  {
    PadLen(s);                                                 // ◀ R3
    if k >= 2 {
      // ? assert Pad(s)[k] == Pad(s[1..])[k - 2];
      R3_pad(s[1..], k - 2);                                   // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: an index lemma for a function whose recursive call swaps two arguments.
  //   the element of Alt(x, y, n) at k > 0 is the element of Alt(y, x, n - 1) at k - 1 (probe);
  //   the call swaps x and y AND flips the parity of the index, so the two flips cancel (R3);
  //   the default measure (x, y, n, k) fails at the swap: write what goes down (R1).
  lemma {:induction false} W1_alt(x: int, y: int, n: nat, k: nat)
    requires k < |Alt(x, y, n)|
    ensures Alt(x, y, n)[k] == if k % 2 == 0 then x else y
    decreases k                                                // ◀ W1
  {
    if k > 0 {
      // ? assert Alt(x, y, n)[k] == Alt(y, x, n - 1)[k - 1];
      W1_alt(y, x, n - 1, k - 1);                              // ◀ W1
    }
  }
}
