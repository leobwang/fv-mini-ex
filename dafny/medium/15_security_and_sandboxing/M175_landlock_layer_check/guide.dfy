/* Guide for M175 (Landlock layer check).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M175_landlock_layer_check/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M175` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no paths, no rules, no rights).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, sets, ghost functions) and set comprehensions with a witness index (E121).
*/
module M175Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pos(s) is the set of the positive numbers in s: a set comprehension over the index i (E121).
  ghost function Pos(s: seq<int>): set<int> {
    set i | 0 <= i < |s| && s[i] > 0 :: s[i]
  }

  // Dev: a device a sandboxed tool may use (like E122's grants, without the bottom and top).
  datatype Dev = Net | Disk | Gpu

  // A Box is open or shut and holds a set of devices. Visible(bs) is the union of the items of
  // the open boxes: a comprehension with two bound variables, the item x and the box index i.
  datatype Box = Box(open: bool, items: set<Dev>)

  ghost function Visible(bs: seq<Box>): set<Dev> {
    set x, i | 0 <= i < |bs| && bs[i].open && x in bs[i].items :: x
  }

  // ==== Part R ===============================================================================

  // R1 · an accumulation invariant `invariant t == Pos(s[..i])` changes the GOAL LIST: the set
  // built so far is exactly the comprehension over the part already scanned. A comprehension
  // over indices does not care about order, so this "done" form works (unlike a front fold,
  // M172): one pass adds index i, and the verifier sees Pos(s[..i + 1]) as Pos(s[..i]) plus
  // s[i]'s contribution by itself. After the loop s[..|s|] is s, also by itself.
  method R1_collect(s: seq<int>) returns (t: set<int>)
    ensures t == Pos(s)
  {
    t := {};
    for i := 0 to |s|
      invariant t == Pos(s[..i])   // ◀ R1
      // ? invariant t + Pos(s[i..]) == Pos(s)
    {
      // ? assert Pos(s[..i + 1]) == Pos(s[..i]) + (if s[i] > 0 then {s[i]} else {});
      if s[i] > 0 { t := t + {s[i]}; }
    }
    // ? assert s[..|s|] == s;
  }

  // R2 · a prefix test in code `if p <= q { … }` changes the CONTEXT. On sequences `<=` is
  // compiled (code may test it) and means "p is a prefix of q": where the test has passed, the
  // verifier knows |p| <= |q| and q[..|p|] == p, and that p stays a prefix of q extended. Here
  // the test is a guard that returns early; past it, k := |p| is at most |q| only because of
  // that context. The order matters: q <= p is a different test.
  method R2_prefix(p: seq<int>, q: seq<int>) returns (k: int)
    ensures 0 <= k <= |q|
  {
    k := 0;
    if !(p <= q) { return; }   // ◀ R2
    k := |p|;
    // ? assert q[..k] == p;
  }

  lemma R2_probe(p: seq<int>, q: seq<int>)
    requires p <= q
  {
    // ? assert |p| <= |q| && q[..|p|] == p;
    // ? assert p <= q + [7];
    // ? assert [] <= q;
    // ? assert q <= p;
  }

  // R3 · a narrowed inclusion `want * shelf <= have` changes the CONTEXT: every x in both want
  // and shelf is in have; nothing is said about an x outside shelf. That is how "a right the
  // layer does not handle is always allowed" is written: the request is cut down to the handled
  // rights before it is compared.
  lemma R3_narrow(want: set<Dev>, shelf: set<Dev>, have: set<Dev>, x: Dev)
    requires want * shelf <= have   // ◀ R3
    requires x in want && x in shelf
    ensures x in have
  {
    // ? assert want <= have;
    // ? assert want * shelf - have == {};
  }

  // R4 · comparing sets in code: `ok := A <= B;` and `d := A - B;` are compiled, and they give
  // the verifier exactly the fact the spec states. `d == {}` has the same truth value as A <= B,
  // but the verifier does not see that direction by itself: from `d == {}` it learns nothing
  // about a member x until the term `x in d` occurs. So decide ok by the comparison the spec
  // makes.
  method R4_compare(want: set<Dev>, have: set<Dev>) returns (ok: bool, missing: set<Dev>)
    ensures ok <==> want <= have
    ensures missing == want - have
  {
    missing := want - have;
    ok := want <= have;
    // ? ok := missing == {};
    // ? assert want <= have ==> missing == {};
    // ? assert missing == {} ==> want <= have;
  }

  // The reason, on one member: writing the term `x in want - have` lets the verifier use
  // `want - have == {}` at x.
  lemma R4_member(want: set<Dev>, have: set<Dev>, x: Dev)
    requires want - have == {}
    requires x in want
    ensures x in have
  {
    assert x !in want - have;   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4: which wanted devices are not visible? One pass over the boxes collects what
  // the open boxes show; then compare and subtract.
  //   invariant: the set holds exactly what the boxes scanned so far show (R1);
  //   in the body: a box counts only when it is open;
  //   after the loop: <= for ok, - for missing (R4).
  method W1_check(bs: seq<Box>, want: set<Dev>) returns (ok: bool, missing: set<Dev>)
    ensures ok <==> want <= Visible(bs)
    ensures missing == want - Visible(bs)
  {
    var v: set<Dev> := {};
    for i := 0 to |bs|
      invariant v == Visible(bs[..i])   // ◀ W1
    {
      if bs[i].open { v := v + bs[i].items; }
    }
    ok := want <= v;
    missing := want - v;
  }
}
