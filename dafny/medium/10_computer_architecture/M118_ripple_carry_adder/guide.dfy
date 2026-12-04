/* Guide for M118 (Ripple-carry adder equals +).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M118_ripple_carry_adder/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M118` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an MSB-first value, a
half-adder incrementer).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, ghost functions).
*/
module M118Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Bit(x) is 1 for true and 0 for false. Ones(s) counts the true entries of s; like the
  // exercise's Val it peels off the FIRST element. Exp2(k) is 2^k.
  // Num(s) reads s as a binary number MOST significant bit first (s[|s| - 1] weighs 1, the bit
  // before it 2, ...), so it peels off the LAST element: the dual of the exercise's Val.
  function Bit(p: bool): nat { if p then 1 else 0 }

  ghost function Ones(s: seq<bool>): nat { if |s| == 0 then 0 else Bit(s[0]) + Ones(s[1..]) }

  ghost function Exp2(k: nat): nat { if k == 0 then 1 else 2 * Exp2(k - 1) }

  ghost function Num(s: seq<bool>): nat {
    if |s| == 0 then 0 else 2 * Num(s[..|s| - 1]) + Bit(s[|s| - 1])
  }

  // Inc(s, c) adds the bit c to the MSB-first number s with a chain of half adders, starting at
  // the last (least significant) bit: increment the prefix by that bit's carry, then append the
  // bit's sum. It returns the new bits and the carry out of the top. Appending a bit at the end
  // is how Num is defined, so NumSnoc needs no proof; W3 calls it.
  function Inc(s: seq<bool>, c: bool): (seq<bool>, bool) {
    if |s| == 0 then ([], c)
    else
      var (t, k) := Inc(s[..|s| - 1], s[|s| - 1] && c);
      (t + [s[|s| - 1] != c], k)
  }

  lemma NumSnoc(t: seq<bool>, x: bool)
    ensures Num(t + [x]) == 2 * Num(t) + Bit(x)
  {
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call `L(s[1..]);` inside lemma L changes the CONTEXT: it is the induction
  // hypothesis, L's ensures for the shorter sequence s[1..]. `{:induction false}` turns off
  // Dafny's automatic induction, so the call is the only way to get that fact. The base case
  // |s| == 0 needs nothing: the function unfolds on it by itself.
  lemma {:induction false} R1_ones_le(s: seq<bool>)
    ensures Ones(s) <= |s|
  {
    if |s| > 0 {
      // ? assert Ones(s[1..]) <= |s[1..]|;
      R1_ones_le(s[1..]);                    // ◀ R1
    }
  }

  // R2 · induction on the PREFIX: `L(s[..|s| - 1]);` changes the CONTEXT by L's ensures for s
  // without its last element. This is the induction to use for a function that peels off the
  // last element (Num here). The verifier unfolds Exp2(|s|) to 2 * Exp2(|s| - 1) by itself.
  lemma {:induction false} R2_num_lt(s: seq<bool>)
    ensures Num(s) < Exp2(|s|)
  {
    if |s| > 0 {
      // ? assert Num(s[..|s| - 1]) < Exp2(|s| - 1);
      R2_num_lt(s[..|s| - 1]);               // ◀ R2
      // ? assert Exp2(|s|) == 2 * Exp2(|s| - 1);
    }
  }

  // R3 · `assert (s + [x])[1..] == s[1..] + [x];` changes the CONTEXT. Ones(s + [x]) unfolds to
  // Bit(s[0]) + Ones((s + [x])[1..]), but the verifier does not see by itself that dropping the
  // first element of s + [x] is the same as appending x to s[1..]. The assert makes it compare
  // the two sequences element by element (extensionality); afterwards Ones of one is Ones of the
  // other.
  lemma R3_front(s: seq<bool>, x: bool)
    requires |s| > 0
    ensures Ones(s + [x]) == Bit(s[0]) + Ones(s[1..] + [x])
  {
    // ? assert Ones(s + [x]) == Bit(s[0]) + Ones((s + [x])[1..]);
    assert (s + [x])[1..] == s[1..] + [x];   // ◀ R3
  }

  // R4 · `assert s == s[..|s| - 1] + [s[|s| - 1]];` changes the CONTEXT. Some facts are known
  // only about a sequence WRITTEN as u + [x]: here, that multiset(u + [x]) is multiset(u) plus
  // x; in the exercise, the ensures of your own lemma about u + [x]. The assert says that s IS
  // such a sequence (extensionality again), so those facts apply to s itself.
  lemma R4_split(s: seq<bool>)
    requires |s| > 0
    ensures multiset(s) == multiset(s[..|s| - 1]) + multiset{s[|s| - 1]}
  {
    // ? assert multiset(s[..|s| - 1] + [s[|s| - 1]]) == multiset(s[..|s| - 1]) + multiset{s[|s| - 1]};
    assert s == s[..|s| - 1] + [s[|s| - 1]];   // ◀ R4
  }

  // R5 · a function that returns a pair `(seq<bool>, bool)`. `F(x).0` and `F(x).1` select its
  // parts, and `var (t, k) := F(x);` names them: it changes the CONTEXT by t == F(x).0 and
  // k == F(x).1. One unfolding of Inc is known; a fact that needs induction, such as the length
  // of the result, is not: the recursive call on the named prefix supplies it for t (R2).
  lemma {:induction false} R5_len(s: seq<bool>, c: bool)
    ensures |Inc(s, c).0| == |s|
  {
    if |s| > 0 {
      var n := |s| - 1;
      var (t, k) := Inc(s[..n], s[n] && c);
      // ? assert Inc(s, c) == (t + [s[n] != c], k);
      // ? assert Inc(s, c).1 == k;
      // ? assert |t| == n;
      R5_len(s[..n], s[n] && c);   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a bit put in FRONT of an MSB-first number weighs 2^(length of the rest). Num
  // peels the end, so this needs induction on the prefix (R2), and an extensionality step that
  // says what the prefix of [x] + u is (R3, with front and end swapped).
  lemma {:induction false} W1_cons(x: bool, u: seq<bool>)
    ensures Num([x] + u) == Bit(x) * Exp2(|u|) + Num(u)
  {
    if |u| > 0 {
      assert ([x] + u)[..|u|] == [x] + u[..|u| - 1];   // ◀ W1
      W1_cons(x, u[..|u| - 1]);                        // ◀ W1
      // ? assert Exp2(|u|) == 2 * Exp2(|u| - 1);
    }
  }

  // W2 · R4 + W1: read off the top bit of an MSB-first number. W1 is about a sequence written
  // [x] + u, so s must first be written that way (R4). A missing step can also show as "out of
  // resource": the verifier searched and gave up.
  lemma W2_top(s: seq<bool>)
    requires |s| > 0
    ensures Num(s) == Bit(s[0]) * Exp2(|s| - 1) + Num(s[1..])
  {
    assert s == [s[0]] + s[1..];   // ◀ W2
    W1_cons(s[0], s[1..]);         // ◀ W2
  }

  // W3 · R2 + R5: the incrementer adds c. The induction hypothesis on the prefix (R2) gives the
  // length of t and its equation; NumSnoc unfolds Num on t + [bit]. The carry out of the top
  // weighs 2^|s|. The probe: a half adder's sum and carry add up to its two inputs; the verifier
  // checks the four cases of two booleans by itself. NumSnoc's line is not an experiment: with
  // it commented out the verifier searches until it times out after 30 seconds (uncommenting the
  // probe instead makes it verify again). It does not say which fact is missing.
  lemma {:induction false} W3_inc(s: seq<bool>, c: bool)
    ensures |Inc(s, c).0| == |s|
    ensures Num(Inc(s, c).0) + Bit(Inc(s, c).1) * Exp2(|s|) == Num(s) + Bit(c)
  {
    if |s| > 0 {
      var n := |s| - 1;
      var (t, k) := Inc(s[..n], s[n] && c);
      W3_inc(s[..n], s[n] && c);   // ◀ W3
      NumSnoc(t, s[n] != c);
      // ? assert Bit(s[n] != c) + 2 * Bit(s[n] && c) == Bit(s[n]) + Bit(c);
    }
  }
}
