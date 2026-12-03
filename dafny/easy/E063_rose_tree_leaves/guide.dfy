/* Guide for E063 (Leaves of a rose tree).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E063_rose_tree_leaves/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E063` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry used for lemmas, on objects that are not the exercise's (no leaves, no node values).
Assumed: Dafny basics (functions with `ensures`, `datatype`, sequences `s[0]`, `s[1..]`, `|s|`),
and a recursive function whose `ensures` is used at its own recursive call.
*/
module E063Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A directory holds some files and a sequence of subdirectories. The type is nested THROUGH a
  // sequence: a Dir contains a seq<Dir>, not a Dir directly.
  //   Dirs(d)   = how many directories the tree d has (d itself and all below it);
  //   DirsAll   = the same, summed over a sequence of trees (a "forest").
  //   Files(d)  = how many files the tree d holds in all; FilesAll the same over a forest.
  datatype Dir = Dir(files: nat, subs: seq<Dir>)

  function Dirs(d: Dir): nat { 1 + DirsAll(d.subs) }
  function DirsAll(ds: seq<Dir>): nat {
    if |ds| == 0 then 0 else Dirs(ds[0]) + DirsAll(ds[1..])
  }

  function Files(d: Dir): nat { d.files + FilesAll(d.subs) }
  function FilesAll(ds: seq<Dir>): nat {
    if |ds| == 0 then 0 else Files(ds[0]) + FilesAll(ds[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a mutually recursive pair over a type nested through a sequence changes the GOAL LIST.
  // One function handles a tree, the other a forest (a seq of trees); each calls the other.
  // Termination needs no `decreases` clause: Dafny accepts a call when its argument is a part of
  // the caller's argument. d.subs is a part of d, ds[0] is an element of ds and so a part of it,
  // and ds[1..] is shorter than ds. A sequence that CONTAINS d ([d]) is not a part of d.
  // The `ensures` of each function is known at every call of either one, the calls inside the
  // pair included, as long as the call terminates: that is induction over the tree. Here the
  // tree's bound needs the forest's bound at d.subs, and the forest's bound needs both.
  // R1_Empty(d) = how many directories of d hold no files.
  function R1_Empty(d: Dir): nat
    ensures R1_Empty(d) <= Dirs(d)
  {
    // ? assert R1_EmptyAll(d.subs) <= DirsAll(d.subs);
    // ? assert R1_EmptyAll([d]) >= 0;
    (if d.files == 0 then 1 else 0) + R1_EmptyAll(d.subs)
  }

  function R1_EmptyAll(ds: seq<Dir>): nat
    ensures R1_EmptyAll(ds) <= DirsAll(ds)            // ◀ R1
    // ? decreases |ds|
  {
    if |ds| == 0 then 0
    else
      // ? assert R1_Empty(Dir(0, ds)) >= 0;
      R1_Empty(ds[0]) + R1_EmptyAll(ds[1..])
  }

  // ==== Part W ===============================================================================

  // W1 · R1 for lemmas: a mutually recursive PAIR OF LEMMAS, one for a tree and one for a forest,
  // with the same termination rule (each call on a part of the argument, no `decreases`).
  // Every directory either holds a file or is empty, so Dirs(d) <= Files(d) + R1_Empty(d).
  // `{:induction false}` stops Dafny from trying an induction of its own, so the calls are needed.
  lemma {:induction false} W1_tree(d: Dir)
    ensures Dirs(d) <= Files(d) + R1_Empty(d)
  {
    W1_all(d.subs);                                     // ◀ W1
    // ? W1_all([d]);
  }

  lemma {:induction false} W1_all(ds: seq<Dir>)
    ensures DirsAll(ds) <= FilesAll(ds) + R1_EmptyAll(ds)
  {
    if |ds| > 0 {
      W1_tree(ds[0]);                                   // ◀ W1
      W1_all(ds[1..]);                                  // ◀ W1
      // ? W1_tree(Dir(0, ds));
    }
  }
}
