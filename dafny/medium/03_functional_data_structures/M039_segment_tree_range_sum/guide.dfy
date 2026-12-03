/* Guide for M039 (Segment tree: range-sum query).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M039_segment_tree_range_sum/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M039` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no segment tree, no sums).
Assumed: Dafny basics (datatypes, `match`, recursive functions, lemmas, `requires`/`ensures`,
sequences and slices).
*/
module M039Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pos(s) = how many elements of s are positive. It peels off the FIRST element: Pos(s) is
  // defined from s[0] and Pos(s[1..]). Ghost: specs, lemmas and asserts may use it, code may not.
  ghost function Pos(s: seq<int>): nat {
    if |s| == 0 then 0 else (if s[0] > 0 then 1 else 0) + Pos(s[1..])
  }

  // A counted list: every Cons cell CACHES the length of the list that starts at it.
  //   Len(s)    = the cached length (0 for Nil). It trusts the cache: it does not count.
  //   Items(s)  = the values of s, in order, as a sequence.
  //   Cached(s) = the cache is right at every cell: s.len == Len(s.tail) + 1, all the way down.
  datatype CList = Nil | Cons(len: nat, head: int, tail: CList)

  function Len(s: CList): nat { if s.Nil? then 0 else s.len }

  ghost function Items(s: CList): seq<int> {
    if s.Nil? then [] else [s.head] + Items(s.tail)
  }

  ghost predicate Cached(s: CList) {
    s.Nil? || (Cached(s.tail) && s.len == Len(s.tail) + 1)
  }

  // Two compiled functions on a counted list, recursive like the code a proof is about:
  //   Last(s)     = the last value of a nonempty list (it walks down to the final cell);
  //   From(s, lo) = how many values at positions lo, lo + 1, ... are positive.
  function Last(s: CList): int
    requires s.Cons?
  {
    if s.tail.Nil? then s.head else Last(s.tail)
  }

  function From(s: CList, lo: nat): nat {
    if s.Nil? then 0
    else if lo == 0 then (if s.head > 0 then 1 else 0) + From(s.tail, 0)
    else From(s.tail, lo - 1)
  }

  // Rope: a sequence stored as a binary tree of chunks. Flat(r) is the sequence it stands for:
  // the chunks read left to right. PosR(r) adds up Pos of every chunk, along the tree.
  datatype Rope = Chunk(c: seq<int>) | Cat(front: Rope, back: Rope)

  ghost function Flat(r: Rope): seq<int> {
    match r
    case Chunk(c) => c
    case Cat(a, b) => Flat(a) + Flat(b)
  }

  ghost function PosR(r: Rope): nat {
    match r
    case Chunk(c) => Pos(c)
    case Cat(a, b) => PosR(a) + PosR(b)
  }

  // ==== Part R ===============================================================================

  // R1 · the head and tail of a concatenation. Pos(s + t) unfolds by itself to (s + t)[0] and
  // Pos((s + t)[1..]). To turn that into a statement about s[1..] + t, the verifier needs
  // `(s + t)[1..] == s[1..] + t`, which it does not see by itself: the assert changes the CONTEXT
  // by comparing the two sequences element by element (extensionality). When s is empty, the same
  // holds for `s + t == t`.
  lemma R1_tail(s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures Pos(s + t) == (if s[0] > 0 then 1 else 0) + Pos(s[1..] + t)
  {
    // ? assert Pos(s + t) == (if s[0] > 0 then 1 else 0) + Pos((s + t)[1..]);
    assert (s + t)[1..] == s[1..] + t;   // ◀ R1
  }

  lemma R1_empty(s: seq<int>, t: seq<int>)
    requires |s| == 0
    ensures Pos(s + t) == Pos(t)
  {
    assert s + t == t;                   // ◀ R1
  }

  // R2 · a cache lemma. Cached(s) says each cell's len is one more than the next cell's Len; it
  // does not say what Len has to do with Items. That link holds at every cell, so it is an
  // induction on s: the call on s.tail changes the CONTEXT by adding the lemma's ensures one
  // cell down. With {:induction false} Dafny does not make that call by itself.
  lemma {:induction false} R2_len(s: CList)
    requires Cached(s)
    ensures Len(s) == |Items(s)|
  {
    if s.Cons? {
      // ? assert Len(s) == Len(s.tail) + 1;
      // ? assert Len(s.tail) == |Items(s.tail)|;
      R2_len(s.tail);                    // ◀ R2
    }
  }

  // R3 · an equation between sequences, under a function. Pos of a slice of a concatenation is
  // not rewritten by itself: the verifier must first know the two sequences are equal, which
  // the assert proves element by element and adds to the CONTEXT. The bare equation, in a
  // lemma of its own, needs no body (first probe). Pos around a slice in a lemma with an empty
  // body is not just unproved: the verifier gives up at the resource limit (second probe).
  lemma R3_under(s: seq<int>, t: seq<int>, lo: nat, hi: nat)
    requires lo <= hi <= |s|
    ensures Pos((s + t)[lo..hi]) == Pos(s[lo..hi])
  {
    assert (s + t)[lo..hi] == s[lo..hi];   // ◀ R3
  }

  // ? lemma R3_bare(s: seq<int>, t: seq<int>, lo: nat, hi: nat) requires lo <= hi <= |s| ensures (s + t)[lo..hi] == s[lo..hi] { }
  // ? lemma R3_whole(s: seq<int>, t: seq<int>) ensures Pos((s + t)[0..|s| + |t|]) == Pos(s + t) { }

  // R4 · automatic induction on a lemma about a recursive function. Without {:induction false},
  // Dafny adds to the CONTEXT the lemma itself at smaller arguments, here at s.tail, which is
  // where Last calls itself: the induction hypothesis comes without a call. With the attribute
  // (as below) the call on s.tail is the step; the probe is the same lemma without the
  // attribute, and with an empty body: it verifies.
  lemma {:induction false} R4_last(s: CList)
    requires s.Cons?
    ensures Last(s) == Items(s)[|Items(s)| - 1]
  {
    if s.tail.Cons? {
      R4_last(s.tail);                     // ◀ R4
    }
  }

  // ? lemma R4_auto(s: CList) requires s.Cons? ensures Last(s) == Items(s)[|Items(s)| - 1] { }

  // ==== Part W ===============================================================================

  // W1 · R1 + induction on a sequence: Pos of a concatenation, by induction on the first one.
  //   s empty:     the concatenation is just t (R1);
  //   s nonempty:  the tail of the concatenation is s[1..] + t (R1), then the lemma on s[1..].
  lemma {:induction false} W1_concat(s: seq<int>, t: seq<int>)
    ensures Pos(s + t) == Pos(s) + Pos(t)
  {
    if |s| == 0 {
      assert s + t == t;                   // ◀ W1
    } else {
      assert (s + t)[1..] == s[1..] + t;   // ◀ W1
      W1_concat(s[1..], t);                // ◀ W1
    }
  }

  // W2 · R2's shape on a tree + W1: what a tree adds up along its nodes is Pos of what it stands
  // for. A Cat needs the lemma on both halves (R2's call, twice), and then W1 at exactly the two
  // sequences that Flat(r) unfolds to.
  lemma {:induction false} W2_tree(r: Rope)
    ensures Pos(Flat(r)) == PosR(r)
  {
    match r
    case Chunk(_) =>
    case Cat(a, b) =>
      W2_tree(a);                          // ◀ W2
      W2_tree(b);                          // ◀ W2
      // ? assert Pos(Flat(r)) == Pos(Flat(a)) + Pos(Flat(b));
      W1_concat(Flat(a), Flat(b));         // ◀ W2
  }

  // W3 · R3 + R4: a lemma about a recursive function whose ensures is about a slice. The slice
  // equation goes, bare, into a lemma of its own (empty body, R3's first probe), called at the
  // sequences the unfolding produces: Items(s) is [s.head] + Items(s.tail). The lemma on
  // s.tail, at From's recursive call, comes from automatic induction (R4): the probe.
  lemma W3_drop(h: int, t: seq<int>, lo: nat)
    requires 0 < lo <= |t| + 1
    ensures ([h] + t)[lo..] == t[lo - 1..]
  {
  }

  lemma W3_from(s: CList, lo: nat)
    requires lo <= |Items(s)|
    ensures From(s, lo) == Pos(Items(s)[lo..])
  {
    if s.Cons? && lo > 0 {
      // ? assert From(s.tail, lo - 1) == Pos(Items(s.tail)[lo - 1..]);
      W3_drop(s.head, Items(s.tail), lo);  // ◀ W3
    }
  }
}
