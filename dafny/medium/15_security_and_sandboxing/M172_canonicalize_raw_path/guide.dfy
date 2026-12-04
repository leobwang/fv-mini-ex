/* Guide for M172 (Canonicalize a raw path).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M172_canonicalize_raw_path/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M172` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no paths, no strings).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, ghost functions).
*/
module M172Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Walk(x, s): start at level x and add the numbers of s one by one, FRONT to back; a level that
  // would go below 0 stays at 0 (like ".." at the root). Like the exercise's Resolve, it is a
  // left fold: it does s[0] first and recurses on the rest s[1..], carrying the level so far.
  ghost function Walk(x: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then x else Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..])
  }

  // Sign(w): +1 for "+", -1 for "-", 0 for every other string.
  ghost function Sign(w: string): int {
    if w == "+" then 1 else if w == "-" then -1 else 0
  }

  // Neg(s): s with every number negated, built element by element (a sequence comprehension,
  // like the exercise's Parse).
  ghost function Neg(s: seq<int>): seq<int> {
    seq(|s|, j requires 0 <= j < |s| => -s[j])
  }

  // A command log for an int stack: Skip does nothing, Undo drops the top (nothing at the
  // bottom), Push(v) puts v on top. Replay(st, ops) runs ops on st front to back.
  datatype Op = Skip | Undo | Push(v: int)

  ghost function Do(st: seq<int>, o: Op): seq<int> {
    match o
    case Skip => st
    case Undo => if |st| == 0 then [] else st[..|st| - 1]
    case Push(v) => st + [v]
  }

  ghost function Replay(st: seq<int>, ops: seq<Op>): seq<int>
    decreases |ops|
  {
    if |ops| == 0 then st else Replay(Do(st, ops[0]), ops[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a "done + remaining" invariant `invariant Walk(x, s[i..]) == Walk(x0, s)` changes the
  // GOAL LIST. A left fold carries its state forward, so the state after i items is not
  // Walk(x0, s[..i]) in any way the verifier can use: Walk(x0, s[..i + 1]) does s[0] first and has
  // no link to Walk(x0, s[..i]). Instead say "finishing the fold from here gives the answer":
  // the rest s[i..] resolved from the current x. At i = 0 that is the postcondition's right-hand
  // side, one pass unfolds Walk one item, and at i = |s| nothing is left, so Walk(x, []) == x.
  method R1_walk(s: seq<int>) returns (x: int)
    ensures x == Walk(0, s)
  {
    x := 0;
    for i := 0 to |s|
      invariant Walk(x, s[i..]) == Walk(0, s)   // ◀ R1
      // ? invariant x == Walk(0, s[..i])
    {
      // ? assert s[i..][1..] == s[i + 1..];
      x := if x + s[i] < 0 then 0 else x + s[i];
    }
    // ? assert s[|s|..] == [];
  }

  // R2 · a string test `if w == "-" { … }` changes the CONTEXT: inside, w == "-", so a ghost
  // function that tests w (Sign) unfolds to its "-" case; after a test that failed, w != "-" is
  // known. Two different literals are known to differ, and w != "" gives |w| > 0. Every string
  // the spec function treats specially needs its own test in the code.
  method R2_sign(w: string) returns (k: int)
    ensures k == Sign(w)
  {
    k := 0;
    if w == "+" { k := 1; }
    if w == "-" { k := -1; }   // ◀ R2
    if w != "" {
      // ? assert |w| > 0;
      // ? assert w != "+";
    }
    if w == "+" {
      // ? assert w != "-";
    }
  }

  // R3 · an "every element is good" invariant `invariant forall k :: 0 <= k < |st| ==> P(st[k])`
  // over a sequence used as a stack changes the GOAL LIST. Push is `st := st + [v]` (keeps it when
  // P(v)), pop is `st := st[..|st| - 1]` (always keeps it: what is left was there before). Without
  // the invariant the loop forgets everything about st.
  method R3_keep_positive(s: seq<int>) returns (st: seq<int>)
    ensures forall k :: 0 <= k < |st| ==> st[k] > 0
  {
    st := [];
    for i := 0 to |s|
      invariant forall k :: 0 <= k < |st| ==> st[k] > 0   // ◀ R3
    {
      if s[i] > 0 {
        st := st + [s[i]];
        // ? assert st[|st| - 1] == s[i];
      } else if |st| > 0 {
        st := st[..|st| - 1];
      }
    }
  }

  // R4 · a size invariant `invariant |st| <= i` changes the GOAL LIST: the stack grows by at most
  // one per item read, so after the loop |st| <= |s|. Nothing about the loop tells the verifier
  // that by itself.
  method R4_bound(s: seq<int>) returns (st: seq<int>)
    ensures |st| <= |s|
  {
    st := [];
    for i := 0 to |s|
      invariant |st| <= i   // ◀ R4
    {
      if s[i] > 0 { st := st + [s[i]]; }
      else if |st| > 0 { st := st[..|st| - 1]; }
    }
  }

  // R5 · a sequence-equality assert `assert Neg(s[i..])[1..] == Neg(s[i + 1..]);` changes the
  // CONTEXT. When the fold runs over a mapped sequence, the rest can be written two ways:
  // Neg(s)[i..] (slice the mapped sequence) or Neg(s[i..]) (map the sliced input). They are the
  // same sequence, but only the first unfolds by itself: a slice of a slice is known, while
  // Neg(s[i..])[1..] and Neg(s[i + 1..]) are two sequences built differently, and the verifier
  // compares them element by element only when an assert of their equality asks it to.
  // Either slice the mapped sequence (no assert needed), or write this assert.
  method R5_walk_neg(s: seq<int>) returns (x: int)
    ensures x == Walk(0, Neg(s))
  {
    x := 0;
    for i := 0 to |s|
      invariant Walk(x, Neg(s[i..])) == Walk(0, Neg(s))
    {
      assert Neg(s[i..])[1..] == Neg(s[i + 1..]);   // ◀ R5
      // ? assert Neg(s)[i..][1..] == Neg(s)[i + 1..];
      // ? assert Neg(s[i..])[0] == -s[i];
      x := if x - s[i] < 0 then 0 else x - s[i];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: compute Replay([], ops) with a stack; every Push in the log carries a positive
  // value (the precondition).
  //   invariant: finishing the replay from st gives the answer (R1);
  //   invariant: every value on the stack is positive (R3);
  //   in the body: one case per constructor, the same cases as Do.
  method W1_replay(ops: seq<Op>) returns (st: seq<int>)
    requires forall j :: 0 <= j < |ops| ==> (ops[j].Push? ==> ops[j].v > 0)
    ensures st == Replay([], ops)
    ensures forall k :: 0 <= k < |st| ==> st[k] > 0
  {
    st := [];
    for i := 0 to |ops|
      invariant Replay(st, ops[i..]) == Replay([], ops)   // ◀ W1
      invariant forall k :: 0 <= k < |st| ==> st[k] > 0    // ◀ W1
    {
      match ops[i]
      case Skip =>
      case Undo => if |st| > 0 { st := st[..|st| - 1]; }
      case Push(v) => st := st + [v];
    }
  }
}
