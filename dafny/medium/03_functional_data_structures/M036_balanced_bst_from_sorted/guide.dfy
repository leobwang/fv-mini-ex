/* Guide for M036 (Balanced BST from a sorted sequence).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M036_balanced_bst_from_sorted/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M036` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no search trees, no keys, no
node counts).
Assumed: Dafny basics (datatypes, `match`, recursive functions, lemmas, `requires`/`ensures`,
sequences and slices).
*/
module M036Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Rope: a sequence stored as a binary tree of chunks. Flat(r) is the sequence it stands for:
  // the chunks read left to right. Flat is ghost, like the exercise's Inorder.
  datatype Rope = Chunk(c: seq<int>) | Cat(front: Rope, back: Rope)

  ghost function Flat(r: Rope): seq<int> {
    match r
    case Chunk(c) => c
    case Cat(a, b) => Flat(a) + Flat(b)
  }

  // Weight(r) = how many ints r holds, added up chunk by chunk (a number, not a sequence).
  ghost function Weight(r: Rope): nat {
    match r
    case Chunk(c) => |c|
    case Cat(a, b) => Weight(a) + Weight(b)
  }

  // Members(r) = the set of ints r holds, collected chunk by chunk (a set, not a sequence).
  ghost function Members(r: Rope): set<int> {
    match r
    case Chunk(c) => set x | x in c
    case Cat(a, b) => Members(a) + Members(b)
  }

  // Up(s): s never goes down (each element is at most every later one).
  ghost predicate Up(s: seq<int>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
  }

  // ==== Part R ===============================================================================

  // R1 · a middle index `var m := |s| / 2;` changes the CONTEXT. With s nonempty, 0 <= m < |s|,
  // and the three pieces s[..m], s[m] and s[m + 1..] put back together are s, with no step. The
  // two slices differ in length by 0 or 1. A property stated for all pairs of indices, like Up,
  // carries over to a slice by itself, and so does "every element before position m is at
  // most s[m]". Each slice is a part of s, so a recursive call on it terminates (R2).
  lemma R1_middle(s: seq<int>)
    requires |s| > 0 && Up(s)
  {
    var m := |s| / 2;
    // ? assert s[..m] + [s[m]] + s[m + 1..] == s;
    // ? assert 0 <= |s[..m]| - |s[m + 1..]| <= 1;
    // ? assert Up(s[..m]) && Up(s[m + 1..]);
    // ? assert forall x :: x in s[..m] ==> x <= s[m];
  }

  // R2 · a function's own `ensures` changes the CONTEXT at its recursive calls: there the verifier
  // knows the ensures at the smaller argument, with no lemma. So Flat(a) == s[..m] below is
  // known. Nothing else about a is: a fact the ensures does not state (here its Weight) is not
  // known, even though it follows from Flat(a). The calls on the slices s[..m] and s[m..] need
  // no `decreases`: a slice of s counts as smaller. A sequence built anew does not, even a
  // shorter one (the last probe drops s[1]). A `decreases |s|` clause, as in the exercise,
  // accepts a call on any shorter sequence, that one included.
  function R2_build(s: seq<int>): Rope
    requires |s| > 0
    ensures Flat(R2_build(s)) == s
  {
    if |s| == 1 then Chunk(s)
    else
      var m := |s| / 2;
      var a := R2_build(s[..m]);
      var b := R2_build(s[m..]);
      // ? assert Flat(a) == s[..m];
      // ? assert Weight(a) == m;
      // ? var c := R2_build([s[0]] + s[2..]);
      Cat(a, b)
  }

  // R3 · a bridge lemma between two abstractions, proved by induction on the rope. Written out,
  // the induction is a `match` with a call on each part of a Cat: the calls change the CONTEXT
  // by adding the lemma's ensures for the parts, and Weight and Flat unfold one level by
  // themselves. Dafny's automatic induction makes those two calls by itself (the probe), so a
  // lemma like this verifies with an empty body; `{:induction false}` turns that off here.
  lemma {:induction false} R3_weight(r: Rope)
    ensures Weight(r) == |Flat(r)|
  {
    match r
    case Chunk(_) =>
    case Cat(a, b) =>
      R3_weight(a);     // ◀ R3
      R3_weight(b);     // ◀ R3
  }

  // ? lemma R3_auto(r: Rope) ensures Weight(r) == |Flat(r)| { }

  // The same for Members, stated as "the same members" (`<==>` for every x). Automatic
  // induction proves it with an empty body; with `{:induction false}` the empty body fails
  // (the probe).
  lemma R3_members(r: Rope)
    ensures forall x :: x in Members(r) <==> x in Flat(r)
  {
  }

  // ? lemma {:induction false} R3_bare(r: Rope) ensures forall x :: x in Members(r) <==> x in Flat(r) { }

  // R4 · a lemma call before the expression of a function body, `L(a); e`, changes the CONTEXT
  // of e and of the function's own ensures: L's ensures at a are known there. A function body is
  // one expression, so this prefix form is how a lemma's fact gets into a function. Each call
  // gives its fact for its own argument only.
  function R4_join(a: Rope, b: Rope): Rope
    ensures Weight(R4_join(a, b)) == |Flat(a)| + |Flat(b)|
  {
    R3_weight(a);       // ◀ R4
    R3_weight(b);       // ◀ R4
    Cat(a, b)
  }

  // ==== Part W ===============================================================================

  // FrontLight(r): at every Cat, the front holds at most as many ints as the back.
  ghost predicate FrontLight(r: Rope) {
    match r
    case Chunk(_) => true
    case Cat(a, b) => FrontLight(a) && FrontLight(b) && Weight(a) <= Weight(b)
  }

  // W1 · R1 + R2 + R4 with R3's Weight lemma: build a rope from a nonempty sequence by halving.
  //   the recursive calls give Flat(a) == s[..m] and FrontLight(a) (R2), and the same for b;
  //   Weight(a) <= Weight(b) needs the weights, which R2 does not give: call the bridge
  //   lemma on a and on b before the expression (R3, R4).
  function W1_build(s: seq<int>): Rope
    requires |s| > 0
    ensures Flat(W1_build(s)) == s && FrontLight(W1_build(s))
  {
    if |s| == 1 then Chunk(s)
    else
      var m := |s| / 2;
      var a := W1_build(s[..m]);
      var b := W1_build(s[m..]);
      R3_weight(a);     // ◀ W1
      R3_weight(b);     // ◀ W1
      Cat(a, b)
  }

  // W2 · R1 + R3 + R4 with R3's Members lemma: the members on each side of a middle element. The
  // ropes a and b stand for the parts of s before and after position m. Their Flat sides are
  // ordered against s[m] by themselves (R1, the probe); their Members are not, until the bridge
  // lemma is called on each rope (R3), as R4 does it in a function body.
  lemma W2_sides(s: seq<int>, m: nat, a: Rope, b: Rope)
    requires m < |s| && Up(s) && Flat(a) == s[..m] && Flat(b) == s[m + 1..]
    ensures forall x :: x in Members(a) ==> x <= s[m]
    ensures forall x :: x in Members(b) ==> s[m] <= x
  {
    // ? assert forall x :: x in Flat(a) ==> x <= s[m];
    R3_members(a);      // ◀ W2
    R3_members(b);      // ◀ W2
  }
}
