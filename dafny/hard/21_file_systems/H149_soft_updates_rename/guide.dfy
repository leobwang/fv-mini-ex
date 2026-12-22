/* Guide for H149 (Soft-updates rename: crashes only leak).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/21_file_systems/H149_soft_updates_rename/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H149` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no disks, no inodes, no names).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, datatypes, maps, sets,
sequences, slices and `+`), and induction lemmas with `{:induction false}` (E140, M262).
*/
module H149Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Vol(v, ts) is the volume of a speaker that starts at v and gets the knob turns ts, front to
  // back. Like the exercise's Apply, it peels the FRONT and carries the value reached so far in
  // its first argument.
  function Vol(v: int, ts: seq<int>): int
    decreases ts
  {
    if |ts| == 0 then v else Vol(v + ts[0], ts[1..])
  }

  // A shelf sh maps slot labels (strings) to book numbers. Copies(sh, bk) is the set of labels
  // whose slot holds book bk. It is OPAQUE, like the exercise's Names: outside a
  // `reveal Copies();` the verifier knows only that Copies is some function.
  ghost opaque function Copies(sh: map<string, int>, bk: int): set<string> {
    set l: string | l in sh && sh[l] == bk
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases ts` on a lemma changes the GOAL LIST: the termination goal of the recursive
  // call compares ts instead of Dafny's default, the parameters in order (v first). The call
  // passes the new volume v + ts[0], which can be bigger than v, so the default fails; ts[1..]
  // is a part of ts. (The volume and turns are nat here, so the volume only goes up.)
  lemma {:induction false} R1_decreases(v: nat, ts: seq<nat>)
    ensures Vol(v, ts) >= v
    decreases ts                                             // ◀ R1
  {
    if |ts| > 0 {
      R1_decreases(v + ts[0], ts[1..]);
    }
  }

  // R2 · `assert (ts + [t])[1..] == ts[1..] + [t];` changes the CONTEXT. Vol(v, ts + [t]) unfolds
  // by itself to Vol(v + ts[0], (ts + [t])[1..]). An induction hypothesis talks about
  // ts[1..] + [t]: the same turns, different text. The assert makes the verifier compare the two
  // element by element (extensionality).
  lemma R2_tail(v: int, ts: seq<int>, t: int)
    requires |ts| > 0
    ensures Vol(v, ts + [t]) == Vol(v + ts[0], ts[1..] + [t])
  {
    assert (ts + [t])[1..] == ts[1..] + [t];                 // ◀ R2
  }

  // R3 · `assert ts[..k + 1] == ts[..k] + [ts[k]];` changes the CONTEXT: the first k + 1 turns
  // are the first k followed by turn k. After it, a fact about a sequence with one more element
  // at the END (written s + [x]) applies to ts[..k + 1].
  lemma R3_prefix(v: int, ts: seq<int>, k: nat)
    requires k < |ts|
    ensures Vol(v, ts[..k + 1]) == Vol(v, ts[..k] + [ts[k]])
  {
    assert ts[..k + 1] == ts[..k] + [ts[k]];                 // ◀ R3
  }

  // R4 · `reveal Copies();` changes the CONTEXT: from that line on (on the same path), the body
  // of the opaque function is known, so `l in Copies(sh, bk)` unfolds to `l in sh && sh[l] == bk`.
  // Before it, the probe fails. Reveal inside the small lemmas that need the body, and nowhere
  // else: every other proof stays free of the set comprehension.
  lemma R4_reveal(sh: map<string, int>, l: string)
    requires l in sh
    ensures l in Copies(sh, sh[l])
  {
    // ? assert l in Copies(sh, sh[l]);
    reveal Copies();                                         // ◀ R4
  }

  // R5 · `assert Copies(sh[l := bk], bk) == Copies(sh, bk) + {l};` changes the CONTEXT. The size
  // |S| of a set comprehension is never computed. A set EQUATION with a known set on the right
  // (here S + {l}, with l not in S) is proved member by member, and then the size follows from
  // the built-in facts |S + {x}| == |S| + 1 (x !in S) and |S - {x}| == |S| - 1 (x in S).
  lemma R5_size(sh: map<string, int>, l: string, bk: int)
    requires l !in sh
    ensures |Copies(sh[l := bk], bk)| == |Copies(sh, bk)| + 1
  {
    reveal Copies();
    // ? assert |Copies(sh[l := bk], bk)| == |Copies(sh, bk)| + 1;
    assert Copies(sh[l := bk], bk) == Copies(sh, bk) + {l};  // ◀ R5
    // ? assert l !in Copies(sh, bk);
  }

  // R6 · `assert l in Copies(sh, 7);` changes the CONTEXT: a set with a member you have NAMED has
  // size at least 1. The verifier never looks for a member by itself; mentioning one is enough.
  lemma R6_member(sh: map<string, int>, l: string)
    requires l in sh && sh[l] == 7
    ensures |Copies(sh, 7)| >= 1
  {
    reveal Copies();
    assert l in Copies(sh, 7);                               // ◀ R6
  }

  // R7 · `forall l: string | l in sh ensures Q(l) { L(l); }` (a forall statement) changes the
  // CONTEXT: it proves Q(l) for an arbitrary l with the body's help, a lemma call at that l, and
  // afterwards `forall l :: l in sh ==> Q(l)` is known. A lemma call alone talks about one value;
  // the statement turns it into a fact about all of them.
  lemma R7_forall(sh: map<string, int>)
    ensures forall l: string :: l in sh ==> |Copies(sh, sh[l])| >= 1
  {
    forall l: string | l in sh ensures |Copies(sh, sh[l])| >= 1 {
      R4_reveal(sh, l);                                      // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: move book bk from slot l1 to an empty slot l2. Two set equations, one per
  // change (removing l1, then adding l2), and the count of bk comes out unchanged.
  lemma W1_move(sh: map<string, int>, l1: string, l2: string)
    requires l1 in sh && l2 !in sh
    ensures |Copies((sh - {l1})[l2 := sh[l1]], sh[l1])| == |Copies(sh, sh[l1])|
  {
    reveal Copies();                                                            // ◀ W1
    var bk := sh[l1];
    assert Copies(sh - {l1}, bk) == Copies(sh, bk) - {l1};                      // ◀ W1
    assert Copies((sh - {l1})[l2 := bk], bk) == Copies(sh - {l1}, bk) + {l2};   // ◀ W1
  }

  // W2 · R4 + R6 + R7: when no copy of bk is left, no slot holds bk. A forall statement over the
  // slots; in its body, a slot that held bk would be a named member of an empty set.
  lemma W2_none_left(sh: map<string, int>, bk: int)
    requires |Copies(sh, bk)| == 0
    ensures forall l: string :: l in sh ==> sh[l] != bk
  {
    forall l: string | l in sh ensures sh[l] != bk {
      reveal Copies();                                       // ◀ W2
      // ? assert sh[l] != bk;
      assert sh[l] == bk ==> l in Copies(sh, bk);            // ◀ W2
    }
  }
}
