/* Guide for M248 (Iterative path walk).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M248_path_walk_iterative/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M248` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no paths).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, sequences and slices,
datatypes, `match`).
*/
module M248Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Res is a result that can fail: Bad, or Ok(val) carrying an int.
  datatype Res = Bad | Ok(val: int)

  // Total(acc, s) adds the elements of s to acc, FRONT to back: it handles s[0], then calls itself
  // on the rest s[1..] with the new running total. acc is the work done so far, s the work left.
  ghost function Total(acc: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then acc else Total(acc + s[0], s[1..])
  }

  // Checked(acc, s) is Total that can fail: it gives Bad at the first negative element.
  ghost function Checked(acc: int, s: seq<int>): Res
    decreases |s|
  {
    if |s| == 0 then Ok(acc) else if s[0] < 0 then Bad else Checked(acc + s[0], s[1..])
  }

  // Price(m, k) is a compiled function (no `ghost`): code may call it.
  function Price(m: map<int, int>, k: int): Res
  {
    if k in m then Ok(m[k]) else Bad
  }

  // ==== Part R ===============================================================================

  // R1 · `while i < |s|` with a bound invariant `invariant i <= |s|` changes the GOAL LIST: after
  // the loop the verifier knows only the invariants and the negated guard `i >= |s|`. With the bound
  // that makes i == |s|, so the slice s[i..] is empty. Dafny knows i >= 0 by itself (i starts at 0
  // and only grows), but never i <= |s|. In a loop whose invariant mentions s[i..], the bound is
  // also what makes that slice defined.
  method R1_bound(s: seq<int>) returns (i: nat)
    ensures i == |s|
  {
    i := 0;
    while i < |s|
      invariant i <= |s|        // ◀ R1
    {
      i := i + 1;
    }
    // ? assert i >= |s|;
    // ? assert s[i..] == [];
  }

  // R2 · a "what is left gives the same answer" invariant
  // `invariant Total(0, s) == Total(acc, s[i..])` changes the GOAL LIST. Total recurses on the
  // FRONT of its sequence and carries the work done in acc, so the loop state (acc, i) is exactly
  // a call of Total part-way through: the answer of the whole run equals Total on the part not read
  // yet, s[i..], from the current acc. At i = 0 the two sides are the same call; at i = |s| the
  // right side is Total(acc, []) == acc. The verifier unfolds Total(acc, s[i..]) one element by
  // itself: s[i..][0] is s[i] and s[i..][1..] is s[i + 1..] (the probes), so no assert is needed.
  method R2_rest(s: seq<int>) returns (acc: int)
    ensures acc == Total(0, s)
  {
    acc := 0;
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant Total(0, s) == Total(acc, s[i..])     // ◀ R2
    {
      // ? assert s[i..][1..] == s[i + 1..];
      // ? assert Total(acc, s[i..]) == Total(acc + s[i], s[i + 1..]);
      acc := acc + s[i];
      i := i + 1;
    }
    // ? assert Total(acc, s[i..]) == acc;
  }

  // R3 · `return e;` inside a loop changes the GOAL LIST: it ends the method, so every `ensures` is
  // a goal right there, and the invariant is not checked on that pass. After `if c { return e; }`
  // the loop body knows !c. Here: stop at the first negative element.
  method R3_return(s: seq<int>) returns (ok: bool)
    ensures ok == (forall k :: 0 <= k < |s| ==> s[k] >= 0)
  {
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant forall k :: 0 <= k < i ==> s[k] >= 0
    {
      // ? assert 0 <= s[i];
      if s[i] < 0 { return false; }     // ◀ R3
      // ? assert s[i] >= 0;
      i := i + 1;
    }
    return true;
  }

  // R4 · `match e { case Bad => … case Ok(v) => … }` on the result of a compiled function changes
  // the CONTEXT: in each case the verifier knows e equals that constructor (e == Ok(v) in the
  // second, with v bound to the field), and the function's body, so it knows WHY that case
  // happened (k in m, and v == m[k]). Code may call Price because it is not ghost; Total and
  // Checked above are ghost, so code may not.
  method R4_match(m: map<int, int>, k: int) returns (r: int)
    ensures k in m ==> r == m[k]
    ensures k !in m ==> r == 0
  {
    match Price(m, k) {
      case Bad =>
        // ? assert k !in m;
        r := 0;
      case Ok(v) =>
        // ? assert k in m && v == m[k];
        r := v;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Checked, run by a loop. The invariant is R2's, with Checked for Total; the
  // body returns Bad as soon as the next element is negative (R3), which is the case where
  // Checked(acc, s[i..]) is Bad; otherwise it does one step of Checked. The bound is R1's.
  method W1_checked(s: seq<int>) returns (r: Res)
    ensures r == Checked(0, s)
  {
    var acc := 0;
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant Checked(0, s) == Checked(acc, s[i..])   // ◀ W1
    {
      if s[i] < 0 { return Bad; }                       // ◀ W1
      acc := acc + s[i];
      i := i + 1;
    }
    return Ok(acc);
  }
}
