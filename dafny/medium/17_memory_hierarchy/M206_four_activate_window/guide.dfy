/* Guide for M206 (tRRD and tFAW).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M206_four_activate_window/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M206` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a door log, not DRAM commands).
Assumed: E046 (ghost predicates), E128 (raising t to a bound with an `if`, an optimality
postcondition), M205 (a `ghost` datatype field) and Dafny basics (lemmas, methods, `requires`/`ensures`, sequences and slices).
*/
module M206Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A door log: h holds the cycles at which a door opened, oldest first. Spaced(h): an opening
  // and the second opening after it are at least SPAN cycles apart, so no SPAN cycles hold three
  // openings. Like the exercise's rules, it is a forall over index pairs of h.
  const SPAN := 7

  ghost predicate Spaced(h: seq<int>)
  {
    forall i :: 0 <= i && i + 2 < |h| ==> h[i + 2] >= h[i] + SPAN
  }

  // ==== Part R ===============================================================================

  // R1 · a suffix slice `w == h[|h| - 2..]` changes the CONTEXT with no step: the verifier knows
  // |w| == 2 and w[k] == h[|h| - 2 + k], so w[0] and w[1] are h's last two entries. It also knows
  // the entries and suffixes of h + [x] by itself: the new last entry is x, the old entries keep
  // their index, and the last two of h + [x] are w[1..] + [x]. So a short register w can stand
  // for the end of a long history h, and appending to h means "drop w's oldest, append x".
  lemma R1_suffix(h: seq<int>, w: seq<int>, x: int)
    requires |h| >= 2 && w == h[|h| - 2..]
  {
    // ? assert |w| == 2 && w[0] == h[|h| - 2] && w[1] == h[|h| - 1];
    // ? assert (h + [x])[|h|] == x && (h + [x])[|h| - 2] == w[0];
    // ? assert (h + [x])[|h| + 1 - 2..] == w[1..] + [x];
    // ? assert w + [x] == (h + [x])[|h| + 1 - 2..];
  }

  // R2 · `assert g[j] < g[j - 2] + SPAN;` before the goal !Spaced(g) changes the CONTEXT: it
  // names the broken pair. !Spaced(g) says "SOME index pair breaks the rule": it is an exists, and
  // the verifier never invents the index. An assert that mentions BOTH entries of the pair, g[j - 2]
  // and g[j], as entries of g itself, makes it try the rule at i = j - 2, find it false, and
  // conclude !Spaced(g). One entry alone is not enough (R2_try).
  lemma R2_witness(h: seq<int>, x: int)
    requires |h| >= 2 && x < h[|h| - 2] + SPAN
    ensures !Spaced(h + [x])
  {
    var g := h + [x];
    assert g[|h|] < g[|h| - 2] + SPAN;      // ◀ R2
  }

  // The same situation with no step: which asserts give the verifier the broken pair?
  lemma R2_try(h: seq<int>, x: int)
    requires |h| >= 2 && x < h[|h| - 2] + SPAN
  {
    var g := h + [x];
    // ? assert !Spaced(g);
    // ? assert g[|h|] == x; assert !Spaced(g);
    // ? assert g[|h|] == x && g[|h| - 2] == h[|h| - 2]; assert !Spaced(g);
  }

  // R3 · `forall u | R(u) ensures Q(u) { L(u); }` changes the CONTEXT: it proves Q(u) for an
  // arbitrary u with R(u), by calling the lemma L at that u, and afterwards
  // forall u :: R(u) ==> Q(u) is known. It turns a lemma about one value into a fact about all of
  // them, such as "no cycle in lo..hi - 1 works".
  lemma R3_all(h: seq<int>, lo: int, hi: int)
    requires |h| >= 2 && hi <= h[|h| - 2] + SPAN
    ensures forall u :: lo <= u < hi ==> !Spaced(h + [u])
  {
    // ? assert lo < hi ==> !Spaced(h + [lo]);
    forall u | lo <= u < hi ensures !Spaced(h + [u]) { R2_witness(h, u); }   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3, with E128's raise: the first cycle t >= lo at which the door may open
  // again. The log h is ghost (a ghost parameter: specs and lemma calls may use it, code may not);
  // the code sees only w, the last two openings (R1). Raise t to the one bound, w[0] + SPAN; then
  // the new log h + [t] is Spaced with no further step (the only new pair ends at t), and the
  // forall statement (R3) over R2's lemma shows that no earlier cycle works.
  method W1_earliest(ghost h: seq<int>, w: seq<int>, lo: int) returns (t: int)
    requires Spaced(h) && |h| >= 2 && w == h[|h| - 2..]
    ensures t >= lo && Spaced(h + [t])
    ensures forall u :: lo <= u < t ==> !Spaced(h + [u])
  {
    t := lo;
    if t < w[0] + SPAN { t := w[0] + SPAN; }                                 // ◀ W1
    forall u | lo <= u < t ensures !Spaced(h + [u]) { R2_witness(h, u); }    // ◀ W1
  }
}
