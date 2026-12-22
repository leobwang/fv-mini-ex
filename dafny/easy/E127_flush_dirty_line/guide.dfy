/* Guide for E127 (Flush one dirty line).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E127_flush_dirty_line/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E127` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (program settings).
Assumed: Dafny basics (methods with out-parameters, `requires`/`ensures`, maps, `k in m` and the
lookup `m[k]`, map literals `map[1 := 10]`, sets and `m.Keys`).
*/
module E127Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Program settings. file: map<int, int> maps a setting number to the value in the config file;
  // flags: map<int, int> holds the settings overridden on the command line. Effective(file, flags)
  // is what the program uses: the flag where one is given, the file's value elsewhere. Only
  // settings that the file has exist.
  ghost function Effective(file: map<int, int>, flags: map<int, int>): map<int, int> {
    map k | k in file :: if k in flags then flags[k] else file[k]
  }

  // ==== Part R ===============================================================================

  // R1 · `m[k := v]` (map update) changes the CONTEXT: the result is a NEW map in which k is a key
  // with value v, and every other key keeps its membership and its value. m itself is a value and
  // does not change: after r := m[k := v], nothing new is known about m.
  method R1_update(m: map<int, int>, k: int, v: int) returns (r: map<int, int>)
    ensures k in r && r[k] == v
    ensures forall j :: j in m && j != k ==> j in r && r[j] == m[j]
  {
    r := m;
    r := r[k := v];                 // ◀ R1
    // ? assert r.Keys == m.Keys + {k};
    // ? assert k in m;
  }

  // R2 · `m - {k}` (key removal) changes the CONTEXT: k is not a key of the result, and every
  // other key keeps its membership and its value. (`m - s` removes every key in the set s.)
  // Afterwards a lookup at k is illegal.
  method R2_remove(m: map<int, int>, k: int) returns (r: map<int, int>)
    ensures k !in r
    ensures forall j :: j in m && j != k ==> j in r && r[j] == m[j]
  {
    r := m;
    r := r - {k};                   // ◀ R2
    // ? assert r.Keys == m.Keys - {k};
    // ? var bad := r[k];
  }

  // R3 · `map k | k in m :: e` (map comprehension) changes the CONTEXT: its keys are exactly the
  // k with k in m, and its value at such a k is e. Here the keys are the file's, and the value is
  // the flag where one is given. On literal maps the verifier computes it.
  lemma R3_view() {
    // ? assert Effective(map[1 := 10, 2 := 30], map[1 := 20])[1] == 20;
    // ? assert Effective(map[1 := 10, 2 := 30], map[1 := 20])[2] == 30;
    // ? assert 2 in Effective(map[1 := 10], map[2 := 20]);
    // ? assert Effective(map[1 := 10], map[2 := 20]) == map[1 := 10];
  }

  // R4 · `A == B` on maps as a GOAL is proved key by key: the same keys, and the same value at
  // every key (extensionality). Map updates, removals and comprehensions need no assert for it.
  // A false equation stays unproved.
  lemma R4_equal(m: map<int, int>, k: int, v: int)
    requires k in m
  {
    // ? assert (m - {k})[k := m[k]] == m;
    // ? assert m[k := v] - {k} == m - {k};
    // ? assert m[k := v] == m;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: drop the command-line flag for setting k. The program then uses the file's
  // value at k, and nothing else changes. The equation between the two Effective maps needs no
  // assert (R4).
  method W1_unset(file: map<int, int>, flags: map<int, int>, k: int) returns (flags': map<int, int>)
    requires k in file
    ensures Effective(file, flags') == Effective(file, flags)[k := file[k]]
  {
    flags' := flags;
    flags' := flags' - {k};         // ◀ W1
    // ? assert Effective(file, flags')[k] == file[k];
  }

  // W2 · R1 + R4: give setting k the flag value v. The program then uses v at k, and nothing
  // else changes.
  method W2_set(file: map<int, int>, flags: map<int, int>, k: int, v: int) returns (flags': map<int, int>)
    requires k in file
    ensures Effective(file, flags') == Effective(file, flags)[k := v]
  {
    flags' := flags;
    flags' := flags'[k := v];       // ◀ W2
  }
}
