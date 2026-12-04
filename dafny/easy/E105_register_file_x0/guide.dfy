/* Guide for E105 (Register file with hardwired x0).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E105_register_file_x0/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E105` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a table of write-once slots).
Assumed: functions with a one-expression body, `ensures` on a function, the conditional expression
`if c then e1 else e2`, sequences `seq<int>` with `|s|` and `s[i]` (E003, the sequence problems).
*/
module E105Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // At(s, k) reads a 1-based table: the entries live in slots 1 .. |s| - 1, and slot 0 is padding
  // that no read ever looks at (R3).
  function At(s: seq<int>, k: nat): int
    requires 1 <= k < |s|
  {
    s[k]
  }

  // ==== Part R ===============================================================================

  // R1 · the sequence update `s[i := v]` changes the CONTEXT. It is a NEW sequence (s itself never
  // changes): the same length as s, v at index i, and every other element equal to s's. The
  // verifier knows all three with no step. It needs i < |s| (a goal at the update).
  function R1_Bump(s: seq<int>, i: nat): seq<int>
    requires i < |s|
    ensures |R1_Bump(s, i)| == |s|
    ensures R1_Bump(s, i)[i] == s[i] + 1
  {
    s
    [i := s[i] + 1]               // ◀ R1
  }

  method R1_probe(s: seq<int>, i: nat, v: int)
    requires i < |s|
  {
    var t := s[i := v];
    // ? assert |t| == |s|;
    // ? assert t[i] == v;
    // ? assert forall j :: 0 <= j < |s| && j != i ==> t[j] == s[j];
    // ? assert t == s;
    // ? assert s[i := s[i]] == s;
  }

  // R2 · a dropped write, `if c then s else s[i := v]`, changes the CONTEXT: in the `then` arm the
  // result IS s, the very same sequence, so every fact about s holds of it; in the `else` arm R1's
  // facts hold. Here a slot may only grow: a write of a smaller value is dropped.
  function R2_Raise(s: seq<int>, i: nat, v: int): seq<int>
    requires i < |s|
    ensures |R2_Raise(s, i, v)| == |s|
    ensures R2_Raise(s, i, v)[i] >= s[i]
  {
    if v < s[i] then s else       // ◀ R2
    s[i := v]
  }

  // R3 · a fact stated only through a reader (At) changes the GOAL less than it seems: it says
  // nothing about the slots the reader never looks at. Writing the padding slot 0 changes the
  // sequence, yet every read agrees, so the lemma below verifies with an empty body: the verifier
  // unfolds At (no recursion) and uses R1's facts. To say "slot 0 is untouched", a spec must talk
  // about s[0] itself.
  lemma R3_PaddingInvisible(s: seq<int>, v: int, k: nat)
    requires 1 <= k < |s|
    ensures At(s[0 := v], k) == At(s, k)
  {
    // ? assert s[0 := v][0] == s[0];
    // ? assert s[0 := v] == s;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a table of write-once slots, where 0 means "empty". Claim(s, i, v) writes v
  // into slot i only if the slot is empty; a write to a taken slot is dropped. The lemma states
  // what every slot holds afterwards and has an empty body: the verifier unfolds W1_Claim at the
  // call. So when the function is wrong, the error shows up at the LEMMA's ensures, not in the
  // function.
  function W1_Claim(s: seq<int>, i: nat, v: int): seq<int>
    requires i < |s|
  {
    if s[i] != 0 then s else      // ◀ W1
    s[i := v]
  }

  lemma W1_ClaimSlots(s: seq<int>, i: nat, v: int, j: nat)
    requires i < |s| && j < |s|
    ensures |W1_Claim(s, i, v)| == |s|
    ensures W1_Claim(s, i, v)[j] == (if j == i && s[i] == 0 then v else s[j])
  {
    // ? assert W1_Claim(s, i, v) == s[i := v];
  }
}
