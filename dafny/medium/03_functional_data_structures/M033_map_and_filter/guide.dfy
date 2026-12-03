/* Guide for M033 (Map and filter).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M033_map_and_filter/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M033` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no MapSeq, no Filter).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices).
*/
module M033Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // CountIf(p, s) = how many elements of s satisfy p. `p: int -> bool` is a function-typed
  // parameter: any total function from int to bool; `p(x)` applies it. The verifier knows nothing
  // about p except its type, so it treats p(x) as an unknown bool. CountIf peels off the FIRST
  // element: CountIf(p, s) is defined from s[0] and CountIf(p, s[1..]).
  function CountIf(p: int -> bool, s: seq<int>): nat {
    if |s| == 0 then 0 else (if p(s[0]) then 1 else 0) + CountIf(p, s[1..])
  }

  // Rep(x, n) = the sequence of n copies of x, built from the front.
  function Rep(x: int, n: nat): seq<int> {
    if n == 0 then [] else [x] + Rep(x, n - 1)
  }

  // Cap(hi, s) = s with every element above hi replaced by hi, built from the front.
  function Cap(hi: int, s: seq<int>): seq<int> {
    if |s| == 0 then [] else [if s[0] <= hi then s[0] else hi] + Cap(hi, s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `seq(n, i requires 0 <= i < n => e)` changes the CONTEXT: it is the sequence of length n
  // whose element i is e, and afterwards the verifier knows both facts (|r| == n and r[i] == e for
  // every i in range). The lambda `i => e` is checked on its own, for every int i: if e indexes a
  // sequence (s[...]), the `requires` clause is what tells the verifier that i is in range.
  method R1_comprehension(s: seq<int>) returns (r: seq<int>)
    ensures |r| == |s|
    ensures forall i :: 0 <= i < |s| ==> r[i] == s[|s| - 1 - i]
  {
    r := seq(|s|, i
               requires 0 <= i < |s|      // ◀ R1
               => s[|s| - 1 - i]);
    // ? assert |r| == |s|;
    // ? assert forall i :: 0 <= i < |s| ==> r[i] == s[|s| - 1 - i];
  }

  // R2 · a lemma that calls itself on a smaller argument changes the CONTEXT: the call
  // `R2_induction(p, s[1..]);` puts the lemma's own ensures at s[1..] into the context (the
  // induction hypothesis). The verifier checks that the argument is smaller (|s[1..]| < |s|), so
  // the recursion is a proof by induction. `{:induction false}` turns off Dafny's automatic
  // induction, which would otherwise supply this call by itself.
  lemma {:induction false} R2_induction(p: int -> bool, s: seq<int>)
    ensures CountIf(p, s) <= |s|
  {
    if |s| > 0 {
      // ? assert CountIf(p, s) == (if p(s[0]) then 1 else 0) + CountIf(p, s[1..]);
      // ? assert CountIf(p, s[1..]) <= |s[1..]|;
      R2_induction(p, s[1..]);   // ◀ R2
    }
  }

  // R3 · `assert (s + t)[1..] == s[1..] + t;` changes the CONTEXT. CountIf(p, s + t) unfolds by
  // itself to the first element plus CountIf(p, (s + t)[1..]), but the verifier does not see that
  // (s + t)[1..] is s[1..] + t. The assert makes it compare the two sequences element by element
  // (extensionality); afterwards CountIf(p, (s + t)[1..]) and CountIf(p, s[1..] + t) are the
  // same term.
  lemma R3_tail(p: int -> bool, s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures CountIf(p, s + t) == (if p(s[0]) then 1 else 0) + CountIf(p, s[1..] + t)
  {
    // ? assert (s + t)[0] == s[0];
    // ? assert CountIf(p, s + t) == (if p(s[0]) then 1 else 0) + CountIf(p, (s + t)[1..]);
    assert (s + t)[1..] == s[1..] + t;   // ◀ R3
  }

  // R4 · `assert s + t == t;` (with s empty) changes the CONTEXT. Concatenating an empty sequence
  // changes nothing, but CountIf(p, s + t) is a different term from CountIf(p, t) until the
  // verifier compares the two sequences (extensionality, as in R3).
  lemma R4_empty(p: int -> bool, s: seq<int>, t: seq<int>)
    requires |s| == 0
    ensures CountIf(p, s + t) == CountIf(p, t)
  {
    // ? assert |s + t| == |t|;
    assert s + t == t;   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 on a "for every element" ensures: every element of Cap(hi, s) is in s or is hi.
  //   s non-empty: Cap(hi, s) is a one-element sequence + Cap(hi, s[1..]); membership in a
  //   concatenation, and "in s[1..] implies in s", the verifier knows by itself. What it lacks is
  //   the statement for Cap(hi, s[1..]): the induction hypothesis (R2).
  lemma {:induction false} W1_cap(hi: int, s: seq<int>)
    ensures forall x :: x in Cap(hi, s) ==> (x in s || x == hi) && x <= hi
  {
    if |s| > 0 {
      // ? assert forall x :: x in s[1..] ==> x in s;
      // ? assert forall x :: x in Cap(hi, s[1..]) ==> (x in s[1..] || x == hi) && x <= hi;
      W1_cap(hi, s[1..]);   // ◀ W1
    }
  }

  // W2 · R2 + R3 + R4: Rep(x, n) + t has n more elements satisfying p than t if p(x), else as
  // many. Induction on n (R2):
  //   n > 0: the tail of the concatenation is Rep(x, n - 1) + t (R3's shape), then the
  //          induction hypothesis at n - 1 (R2);
  //   n = 0: the concatenation is just t (R4's shape).
  lemma {:induction false} W2_rep(p: int -> bool, x: int, n: nat, t: seq<int>)
    ensures CountIf(p, Rep(x, n) + t) == (if p(x) then n else 0) + CountIf(p, t)
  {
    if n > 0 {
      assert (Rep(x, n) + t)[1..] == Rep(x, n - 1) + t;   // ◀ W2
      W2_rep(p, x, n - 1, t);                              // ◀ W2
    } else {
      assert Rep(x, n) + t == t;                           // ◀ W2
    }
  }
}
