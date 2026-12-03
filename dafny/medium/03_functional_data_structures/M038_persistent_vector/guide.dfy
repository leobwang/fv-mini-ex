/* Guide for M038 (Persistent vector on a perfect tree).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M038_persistent_vector/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M038` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a rope split at a computed
length, no depth, no powers of two, no perfect trees).
Assumed: Dafny basics (datatypes, `match`, recursive functions and lemmas, `requires`/`ensures`,
sequences, `+` and `s[i := v]`).
*/
module M038Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Rope: a sequence stored as a binary tree of chunks. Flat(r) is the sequence it stands for: the
  // chunks read left to right. Flat is ghost, like the exercise's ToSeq: code may not call it.
  datatype Rope = Chunk(c: seq<int>) | Cat(front: Rope, back: Rope)

  ghost function Flat(r: Rope): seq<int> {
    match r
    case Chunk(c) => c
    case Cat(a, b) => Flat(a) + Flat(b)
  }

  // Len(r) = the length of the sequence, computed from the chunks. It is compiled, so code may use
  // it to decide which side of a Cat an index falls in. Nothing says Len(r) == |Flat(r)|: that is
  // a lemma (R1).
  function Len(r: Rope): nat {
    match r
    case Chunk(c) => |c|
    case Cat(a, b) => Len(a) + Len(b)
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma by structural induction on a tree changes the CONTEXT of its callers: one call
  // R1_len(r) adds |Flat(r)| == Len(r) for that one r. Its proof matches on r; in the Cat case the
  // calls on the two children are the induction hypotheses, and Flat and Len unfold one level by
  // themselves. `{:induction false}` turns off Dafny's own induction so that the two calls are
  // needed; without the attribute an empty body verifies (the probe lemma below).
  lemma {:induction false} R1_len(r: Rope)
    ensures |Flat(r)| == Len(r)
  {
    match r
    case Chunk(_) =>
    case Cat(a, b) =>
      R1_len(a);      // ◀ R1
      R1_len(b);      // ◀ R1
  }

  // ? lemma R1_auto(r: Rope) ensures |Flat(r)| == Len(r) { }

  // R2 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT of e: L's ensures at
  // x is known while e is checked, including the preconditions of the calls in e and the
  // function's own ensures. Here code splits the index at Len(a) (Flat is ghost and cannot be
  // used), and the recursive calls need i, or i - Len(a), to be an index of Flat(a) or Flat(b).
  // That holds only once the verifier knows Len(a) == |Flat(a)|.
  function R2_at(r: Rope, i: nat): int
    requires i < |Flat(r)|
    ensures R2_at(r, i) == Flat(r)[i]
  {
    match r
    case Chunk(c) => c[i]
    case Cat(a, b) =>
      // ? assert |Flat(a)| == Len(a);
      R1_len(a);      // ◀ R2
      if i < Len(a) then R2_at(a, i) else R2_at(b, i - Len(a))
  }

  // R3 · indexing and updating a concatenation: nothing to write. The verifier knows by itself
  // where index i of a + b lies (in a when i < |a|, else at i - |a| in b), and that updating that
  // index changes only the side it lies in. An entry with probes only.
  lemma R3_front(a: seq<int>, b: seq<int>, i: nat, x: int)
    requires i < |a|
  {
    // ? assert (a + b)[i] == a[i];
    // ? assert (a + b)[i := x] == a[i := x] + b;
  }

  lemma R3_back(a: seq<int>, b: seq<int>, j: nat, x: int)
    requires |a| <= j < |a| + |b|
  {
    // ? assert (a + b)[j] == b[j - |a|];
    // ? assert (a + b)[j := x] == a + b[j - |a| := x];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: write index i of a rope. One lemma call before the split (R2), then
  // rebuild the side the index lies in and keep the other side as it is. The update of
  // Flat(a) + Flat(b) splits by itself (R3), and the recursive call's own ensures gives Flat of
  // the rebuilt side.
  function W1_put(r: Rope, i: nat, x: int): Rope
    requires i < |Flat(r)|
    ensures Flat(W1_put(r, i, x)) == Flat(r)[i := x]
  {
    match r
    case Chunk(c) => Chunk(c[i := x])
    case Cat(a, b) =>
      R1_len(a);      // ◀ W1
      if i < Len(a) then Cat(W1_put(a, i, x), b) else Cat(a, W1_put(b, i - Len(a), x))
  }
}
