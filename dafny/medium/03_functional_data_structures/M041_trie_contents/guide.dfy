/* Guide for M041 (Trie with a Contents set).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M041_trie_contents/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M041` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no tries, no stored words, no
end markers).
Assumed: Dafny basics (datatypes, functions, lemmas, `requires`/`ensures`, sequences and slices,
strings as `seq<char>`, sets and maps).
*/
module M041Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A directory holds some files and names each subdirectory by one character. The datatype
  // refers to itself THROUGH a map: a nested datatype, like a rose tree's sequence of children.
  datatype Dir = Dir(files: nat, subs: map<char, Dir>)

  // Paths(d) = the paths from d to each directory below it, written as the string of names on
  // the way: "" for d itself, and [c] + q for every name c in d.subs and every path q inside
  // d.subs[c]. A set comprehension over the map's keys, with two bound variables.
  ghost function Paths(d: Dir): set<string> {
    {""} + (set c, q | c in d.subs && q in Paths(d.subs[c]) :: [c] + q)
  }

  // Prepend(c, T) = every string of T with c put in front.
  ghost function Prepend(c: char, T: set<string>): set<string> {
    set t | t in T :: [c] + t
  }

  // Drop(S, n) = every string of S that has at least n characters, with the first n removed.
  ghost function Drop(S: set<string>, n: nat): set<string> {
    set s | s in S && |s| >= n :: s[n..]
  }

  // Under(d, c) = the paths of d that start with the name c, with c removed. On sequences (and
  // strings) `a <= s` says a is a prefix of s, so `[c] <= s` says s starts with c.
  ghost function Under(d: Dir, c: char): set<string> {
    set s | s in Paths(d) && [c] <= s :: s[1..]
  }

  // ==== Part R ===============================================================================

  // R1 · recursion through a map. A value stored in d.subs is smaller than d, so a function that
  // goes from d to d.subs[c] terminates by Dafny's default measure (the parameters in order).
  // A lookup d.subs[c] needs `c in d.subs` (a guard). A call on a directory built anew, such as
  // the empty Dir(0, map[]), is not smaller than d: then the measure must be another parameter
  // that does get smaller, here the path s. `decreases s` changes the GOAL LIST: every recursive
  // call must make s smaller, and s[1..] is.
  function R1_mkdir(d: Dir, s: string): Dir
    decreases s             // ◀ R1
  {
    if |s| == 0 then d
    else
      var sub := if s[0] in d.subs then d.subs[s[0]] else Dir(0, map[]);
      // ? assert s[0] in d.subs ==> d.subs[s[0]] < d;
      Dir(d.files, d.subs[s[0] := R1_mkdir(sub, s[1..])])
  }

  // R2 · the head/tail step, `assert s == [s[0]] + s[1..];`, changes the CONTEXT. A set
  // comprehension `set c, q | … :: [c] + q` has members of the form [c] + q, and a string s is
  // shown to be one only through that form. The verifier does not see by itself that a nonempty
  // s equals [s[0]] + s[1..]; the assert makes it compare the two strings element by element
  // (extensionality). The other direction needs no step when s is known to be nonempty: a member
  // s gives s[0] in d.subs and s[1..] in Paths(d.subs[s[0]]) by itself (R2_out). W1 shows a
  // member known only through a prefix fact, where the step is needed again.
  lemma R2_in(d: Dir, s: string)
    requires |s| > 0 && s[0] in d.subs && s[1..] in Paths(d.subs[s[0]])
    ensures s in Paths(d)
  {
    // ? assert [s[0]] + s[1..] in Paths(d);
    // ? assert s in Paths(d);
    assert s == [s[0]] + s[1..];   // ◀ R2
  }

  lemma R2_out(d: Dir, s: string)
    requires |s| > 0 && s in Paths(d)
  {
    // ? assert s[0] in d.subs && s[1..] in Paths(d.subs[s[0]]);
    // ? assert "" in Paths(d);
  }

  // R3 · `var s :| P(s);` (assign such that) changes the CONTEXT. From `x in Drop(S, 1)` the
  // verifier knows that SOME s in S has x == s[1..], but it has no name for s, so you cannot
  // write a term built from it. The `:|` line proves that such an s exists (here it follows from
  // the requires) and names it. Then a witness: the goal `x in Drop(Prepend(c, S), 2)` needs a
  // member of Prepend(c, S) that gives x when its first 2 characters are removed. That is
  // [c] + s, and the step asserts exactly that slice fact; the verifier never invents the term
  // [c] + s by itself (second probe: knowing it is a member is not enough).
  lemma R3_pick(c: char, S: set<string>, x: string)
    requires x in Drop(S, 1)
    ensures x in Drop(Prepend(c, S), 2)
  {
    var s :| s in S && |s| >= 1 && x == s[1..];
    // ? assert x in Drop(Prepend(c, S), 2);
    // ? assert [c] + s in Prepend(c, S);
    assert ([c] + s)[2..] == x;    // ◀ R3
  }

  // R4 · `forall x | x in A ensures x in B { … }` (a forall statement) changes the CONTEXT: it
  // proves `x in B` for an arbitrary x in A, using the body, and then knows A <= B. A set
  // equality A == B is two such inclusions. Often only one of them needs a body: here the
  // inclusion Drop(Prepend(c, T), 1) <= T is known by itself (first probe), and the other one
  // needs, for each x, the member [c] + x mentioned.
  lemma R4_ext(c: char, T: set<string>)
    ensures Drop(Prepend(c, T), 1) == T
  {
    // ? assert Drop(Prepend(c, T), 1) <= T;
    // ? assert T <= Drop(Prepend(c, T), 1);
    forall x | x in T ensures x in Drop(Prepend(c, T), 1) {
      assert [c] + x in Prepend(c, T);   // ◀ R4
    }
  }

  // R5 · a lemma call inside a function body, `L(x); e`, changes the CONTEXT: L's ensures is
  // known while e and the function's own ensures are checked. A function body may also hold a
  // forall statement before its result, but a proof that long reads (and is tested) better as
  // a lemma of its own, which the body calls.
  ghost function R5_back(c: char, T: set<string>): set<string>
    ensures R5_back(c, T) == T
  {
    R4_ext(c, T);                  // ◀ R5
    Drop(Prepend(c, T), 1)
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R2 + R3: the paths under a subdirectory, seen from its parent. A set equality,
  // one forall statement per inclusion (R4).
  //   paths of d.subs[c] into Under(d, c): mention the member [c] + x of Paths(d), as in R4;
  //   Under(d, c) into the paths of d.subs[c]: name the path s of d that x comes from (R3), then
  //     the head/tail step (R2) splits s into its first name and the path below it.
  lemma W1_under(d: Dir, c: char)
    requires c in d.subs
    ensures Under(d, c) == Paths(d.subs[c])
  {
    forall x | x in Paths(d.subs[c]) ensures x in Under(d, c) {
      assert [c] + x in Paths(d);              // ◀ W1
    }
    forall x | x in Under(d, c) ensures x in Paths(d.subs[c]) {
      var s :| s in Paths(d) && [c] <= s && x == s[1..];
      // ? assert s[0] == c;
      // ? assert x in Paths(d.subs[c]);
      assert s == [s[0]] + s[1..];             // ◀ W1
    }
  }

  // W2 · R5 + W1: going down one level, with the paths of the result in the ensures.
  function W2_down(d: Dir, c: char): Dir
    requires c in d.subs
    ensures Paths(W2_down(d, c)) == Under(d, c)
  {
    W1_under(d, c);                            // ◀ W2
    d.subs[c]
  }
}
