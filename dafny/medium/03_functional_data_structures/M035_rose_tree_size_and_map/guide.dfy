/* Guide for M035 (Rose trees: size, flatten and map).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M035_rose_tree_size_and_map/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M035` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no rose trees, no flatten, no map).
Assumed: Dafny basics (datatypes, recursive functions, lemmas, `requires`/`ensures`, sequences).
*/
module M035Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A directory holds some files and a sequence of any number of subdirectories. The datatype
  // refers to itself THROUGH a sequence: a nested datatype.
  datatype Dir = Dir(files: nat, subs: seq<Dir>)

  // Files(d) = how many files d holds, its subdirectories included. A function on Dir needs a
  // partner on seq<Dir> (FilesAll, the total over a sequence of directories), and the two call
  // each other: a mutually recursive pair.
  ghost function Files(d: Dir): nat {
    d.files + FilesAll(d.subs)
  }

  ghost function FilesAll(ds: seq<Dir>): nat {
    if |ds| == 0 then 0 else Files(ds[0]) + FilesAll(ds[1..])
  }

  // Counts(d) = the file count of every directory, d's own first, then each subdirectory's list.
  ghost function Counts(d: Dir): seq<nat> {
    [d.files] + CountsAll(d.subs)
  }

  ghost function CountsAll(ds: seq<Dir>): seq<nat> {
    if |ds| == 0 then [] else Counts(ds[0]) + CountsAll(ds[1..])
  }

  // Total(s) = the sum of s. It peels off the FIRST element: Total(s) is defined from s[0] and
  // Total(s[1..]).
  ghost function Total(s: seq<nat>): nat {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  // Double(d) = the same directories with every file count doubled: a function that builds a new
  // Dir, again as a pair.
  function Double(d: Dir): Dir {
    Dir(2 * d.files, DoubleAll(d.subs))
  }

  function DoubleAll(ds: seq<Dir>): seq<Dir> {
    if |ds| == 0 then [] else [Double(ds[0])] + DoubleAll(ds[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a nested datatype changes the CONTEXT of every termination check: an element of d.subs
  // is smaller than d, and ds[0] and ds[1..] are smaller than ds. So the pairs above need no
  // `decreases`. Between two datatype values, `a < b` (first probe) is that structural order:
  // a occurs inside b, as a field or an element of a sequence field, at any depth. (Between
  // two sequences `<` means proper prefix instead.) The functions unfold by themselves: fully on
  // a concrete Dir, and one level on a symbolic one (a one-element sequence is enough for
  // FilesAll to reach Files).
  lemma R1_order(d: Dir, e: Dir)
  {
    // ? assert |d.subs| > 0 ==> d.subs[0] < d;
    // ? assert Files(Dir(2, [Dir(3, [])])) == 5;
    // ? assert FilesAll([e]) == Files(e);
  }

  // R2 · a mutually recursive pair of LEMMAS. A lemma about Files needs a partner lemma about
  // FilesAll, and the two call each other, as the functions do. In the tree lemma, the call on
  // d.subs changes the CONTEXT: the partner's ensures at d.subs becomes known. In the partner,
  // the calls on ds[0] and ds[1..] are the two induction hypotheses. Dafny's own induction never
  // supplies the call that crosses to the other lemma (the last probe), so the tree lemma needs no
  // attribute. On the partner it would supply the call on ds[1..]; `{:induction false}` turns it
  // off, so every hypothesis is a call written here.
  lemma R2_tree(d: Dir)
    ensures Files(Double(d)) == 2 * Files(d)
  {
    // ? assert Files(Double(d)) == 2 * d.files + FilesAll(DoubleAll(d.subs));
    // ? assert FilesAll(DoubleAll(d.subs)) == 2 * FilesAll(d.subs);
    R2_all(d.subs);         // ◀ R2
  }

  lemma {:induction false} R2_all(ds: seq<Dir>)
    ensures FilesAll(DoubleAll(ds)) == 2 * FilesAll(ds)
  {
    if |ds| > 0 {
      // ? R2_tree(Dir(0, ds));
      R2_tree(ds[0]);       // ◀ R2
      R2_all(ds[1..]);      // ◀ R2
    }
  }

  // ? lemma R2_auto(ds: seq<Dir>) ensures FilesAll(DoubleAll(ds)) == 2 * FilesAll(ds) { }

  // R3 · the head and tail of a concatenation. Total(s + t) unfolds by itself to (s + t)[0] and
  // Total((s + t)[1..]). To turn that into a statement about s[1..] + t, the verifier needs
  // `(s + t)[1..] == s[1..] + t`, which it does not see by itself: the assert changes the CONTEXT
  // by comparing the two sequences element by element (extensionality). When s is empty, the same
  // holds for `s + t == t`.
  lemma R3_tail(s: seq<nat>, t: seq<nat>)
    requires |s| > 0
    ensures Total(s + t) == s[0] + Total(s[1..] + t)
  {
    // ? assert Total(s + t) == s[0] + Total((s + t)[1..]);
    assert (s + t)[1..] == s[1..] + t;   // ◀ R3
  }

  lemma R3_empty(s: seq<nat>, t: seq<nat>)
    requires |s| == 0
    ensures Total(s + t) == Total(t)
  {
    // ? assert |s + t| == |t|;
    assert s + t == t;                   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + induction on a sequence: Total of a concatenation, by induction on the first one.
  //   s empty:     the concatenation is just t (R3);
  //   s nonempty:  the tail of the concatenation is s[1..] + t (R3), then the lemma on s[1..],
  //                which adds its ensures for the shorter sequence.
  lemma {:induction false} W1_concat(s: seq<nat>, t: seq<nat>)
    ensures Total(s + t) == Total(s) + Total(t)
  {
    if |s| == 0 {
      assert s + t == t;                 // ◀ W1
    } else {
      assert (s + t)[1..] == s[1..] + t; // ◀ W1
      W1_concat(s[1..], t);              // ◀ W1
    }
  }

  // W2 · R2 + W1: a pair of functions that build a sequence meets a sequence function. The total
  // of the listed counts is the number of files.
  //   tree lemma:  Total([d.files] + …) unfolds by itself; call the partner on d.subs (R2);
  //   partner:     the tree lemma on ds[0] and the partner on ds[1..] give the two parts (R2);
  //                W1 then splits Total(Counts(ds[0]) + CountsAll(ds[1..])) into the same parts.
  lemma W2_tree(d: Dir)
    ensures Total(Counts(d)) == Files(d)
  {
    W2_all(d.subs);                      // ◀ W2
  }

  lemma {:induction false} W2_all(ds: seq<Dir>)
    ensures Total(CountsAll(ds)) == FilesAll(ds)
  {
    if |ds| > 0 {
      W2_tree(ds[0]);                                 // ◀ W2
      W2_all(ds[1..]);                                // ◀ W2
      // ? assert Total(CountsAll(ds)) == Total(Counts(ds[0])) + Total(CountsAll(ds[1..]));
      W1_concat(Counts(ds[0]), CountsAll(ds[1..]));   // ◀ W2
    }
  }
}
