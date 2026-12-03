/* Guide for E059 (Disjoint map union).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E059_disjoint_map_union/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E059` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry combined with disjointness `!!`, on an object that is not the exercise's (no
merge function).
Assumed: Dafny basics (methods, `requires`/`ensures`, `forall` in an `ensures`), maps `map<K, V>`
with `k in m`, `m[k]` and `m[k := v]` (E015), the key set `m.Keys` (E041), and set union `+`.
*/
module E059Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: the entries take maps from setting numbers to values. `defaults` holds the built-in
  // settings, `user` the ones a user changed. The result is always called r.

  // ==== Part R ===============================================================================

  // R1 · map union `a + b` changes the CONTEXT. The assignment `r := a + b;` lets the verifier know
  // r.Keys == a.Keys + b.Keys (every key of either map), r[k] == b[k] for every key k of b, and
  // r[k] == a[k] for every key of a that is NOT in b. On a key in both maps the RIGHT map wins:
  // `+` overrides, so it is not symmetric.
  method R1_override(defaults: map<int, int>, user: map<int, int>) returns (r: map<int, int>)
    ensures r.Keys == defaults.Keys + user.Keys
    ensures forall k :: k in user ==> r[k] == user[k]
  {
    // ? assert map[1 := 10, 2 := 20] + map[2 := 99] == map[1 := 10, 2 := 99];
    // ? assert map[2 := 99] + map[1 := 10, 2 := 20] == map[1 := 10, 2 := 99];
    r := defaults;
    r := defaults + user;           // ◀ R1
    // ? assert forall k :: k in defaults && k !in user ==> r[k] == defaults[k];
    // ? assert forall k :: k in defaults ==> r[k] == defaults[k];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + disjointness. For two sets A and B, `A !! B` means they share no element. As a
  // `requires` it changes the CONTEXT: here, no key of a is a key of b. Then nothing in a is
  // overridden, so (a + b)[k] == a[k] for every key of a, and the order of `+` no longer matters.
  lemma W1_disjoint(a: map<int, int>, b: map<int, int>)
    requires a.Keys !! b.Keys       // ◀ W1
    ensures a + b == b + a
  {
    // ? assert {1, 2} !! {3};
    // ? assert {1, 2} !! {2, 3};
    // ? assert forall k :: k in a ==> k !in b;
    // ? assert forall k :: k in a ==> (a + b)[k] == a[k];
  }
}
