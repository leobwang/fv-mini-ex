/* Guide for M147 (IP fragment reassembly).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M147_ip_fragment_reassembly/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M147` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on a table of doubles and on plain sequences (no fragments, no
payload, no reassembly state).
Assumed: Dafny basics (methods with `requires`/`ensures`, `for` and `while` loops with invariants,
sequences and slices `s[..k]`, maps `map<K, V>` with `k in m` and `m[k]`, datatypes).
*/
module M147Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Doubles(m): every key k of the map m is stored with the value 2 * k.
  ghost predicate Doubles(m: map<int, int>) { forall k :: k in m ==> m[k] == 2 * k }

  // A record with two fields: a table and a label that the loops below must not change.
  datatype Box = Box(tab: map<int, int>, tag: int)

  // A result with two kinds: found at an index, or found nowhere.
  datatype Found = At(k: nat) | Nowhere

  // A number that may be missing.
  datatype Maybe = Nothing | Just(n: int)

  // ==== Part R ===============================================================================

  // R1 · `m := m[k := v]` in a loop changes the CONTEXT: afterwards k is a key with value v, and
  // every other key keeps its membership and value. But a loop forgets everything it assigns,
  // so each fact about m that the code after the loop needs is an invariant: what the entries
  // hold (a named predicate such as Doubles works as an invariant and unfolds by itself), that
  // the keys m started with are still there, and that the keys inserted so far are there.
  // The first probe, at the top of the body, is a true fact that no invariant states: there the
  // verifier knows only the invariants, so it fails. The second, right after the update, holds.
  method R1_fill(m0: map<int, int>, lo: int, n: nat) returns (m: map<int, int>)
    requires Doubles(m0)
    ensures Doubles(m)
    ensures forall k :: k in m0 ==> k in m
    ensures forall k :: lo <= k < lo + n ==> k in m
  {
    m := m0;
    for j := 0 to n
      invariant Doubles(m)                                  // ◀ R1
      invariant forall k :: k in m0 ==> k in m              // ◀ R1
      invariant forall k :: lo <= k < lo + j ==> k in m     // ◀ R1
    {
      // ? assert forall k :: k in m ==> k in m0 || lo <= k < lo + j;
      m := m[lo + j := 2 * (lo + j)];
      // ? assert lo + j in m;
    }
  }

  // R2 · `b := b.(tab := e)` changes the CONTEXT: b's tab is e and every other field keeps its
  // value. Inside a loop that is not enough: the loop assigns b, so at the loop head it forgets
  // every field of b, including the ones no update touches. A field the loop must keep needs its
  // own invariant. The two probes sit at the top of the body: the tag is known (an invariant says
  // it), the keys of b0.tab are not (true, but no invariant says it).
  method R2_record(b0: Box, n: nat) returns (b: Box)
    ensures b.tag == b0.tag
  {
    b := b0;
    for j := 0 to n
      invariant b.tag == b0.tag                             // ◀ R2
    {
      // ? assert b.tag == b0.tag;
      // ? assert forall k :: k in b0.tab ==> k in b.tab;
      b := b.(tab := b.tab[j := 2 * j]);
    }
  }

  // R3 · building a sequence in a loop with `out := out + [x]` changes the GOAL LIST: the loop
  // needs an invariant that says which sequence out is so far. The prefix shape `out == s[..i]`
  // is kept by appending s[i] with no step, and at i = |s| it is `out == s[..|s|]`, which the
  // verifier knows is `out == s`.
  method R3_copy(s: seq<int>) returns (out: seq<int>)
    ensures out == s
  {
    out := [];
    for i := 0 to |s|
      invariant out == s[..i]                               // ◀ R3
    {
      // ? assert out + [s[i]] == s[..i + 1];
      out := out + [s[i]];
    }
    // ? assert out == s[..|s|];
  }

  // R4 · a search loop that returns from inside changes the GOAL LIST: every `return` must meet
  // the postconditions of the kind of result it returns (`r.At? ==> …` for At, `r.Nowhere? ==>
  // …` for Nowhere). "Every index below the cursor failed the test" is the invariant that gives
  // both: at an early return, the cursor is the FIRST index that passes; after the loop, no index
  // passes.
  method R4_first_zero(s: seq<int>) returns (r: Found)
    ensures r.At? ==> r.k < |s| && s[r.k] == 0
    ensures r.At? ==> forall j :: 0 <= j < r.k ==> s[j] != 0
    ensures r.Nowhere? ==> forall j :: 0 <= j < |s| ==> s[j] != 0
  {
    for i := 0 to |s|
      invariant forall j :: 0 <= j < i ==> s[j] != 0        // ◀ R4
    {
      if s[i] == 0 { return At(i); }
    }
    // ? assert forall j :: 0 <= j < |s| ==> s[j] != 0;
    return Nowhere;
  }

  // R5 · `if x.Nothing? { return …; }` changes the CONTEXT: after it, x.Just? is known, so the
  // field x.n may be read (reading it is allowed only where x.Just? is known). This entry has no
  // step: compare the same probe before and after the test, and read the field too early.
  method R5_guard(x: Maybe) returns (r: int)
    ensures x.Just? ==> r == x.n + 1
    ensures x.Nothing? ==> r == 0
  {
    // ? assert x.Just?; // before the test
    // ? r := x.n;
    if x.Nothing? { return 0; }
    // ? assert x.Just?; // after the test
    r := x.n + 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: fill the table of a Box with doubles and keep its tag. The loop assigns the
  // whole Box, so it needs both invariants: what the table holds (R1) and the unchanged field (R2).
  method W1_fill_box(b0: Box, n: nat) returns (b: Box)
    requires Doubles(b0.tab)
    ensures Doubles(b.tab) && b.tag == b0.tag
  {
    b := b0;
    for j := 0 to n
      invariant Doubles(b.tab)                              // ◀ W1
      invariant b.tag == b0.tag                             // ◀ W1
    {
      b := b.(tab := b.tab[j := 2 * j]);
    }
  }

  // W2 · R3 + R4: copy s up to its first negative element. stop is that element's index, or |s|
  // if there is none. One loop: stop at the first negative element (R4), otherwise append (R3).
  method W2_until_negative(s: seq<int>) returns (out: seq<int>, stop: nat)
    ensures stop <= |s| && out == s[..stop]
    ensures stop < |s| ==> s[stop] < 0
    ensures forall j :: 0 <= j < stop ==> s[j] >= 0
  {
    out := [];
    for i := 0 to |s|
      invariant out == s[..i]                               // ◀ W2
      invariant forall j :: 0 <= j < i ==> s[j] >= 0        // ◀ W2
    {
      if s[i] < 0 { return out, i; }
      out := out + [s[i]];
    }
    // ? assert out == s;
    return out, |s|;
  }
}
