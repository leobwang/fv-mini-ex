/* Guide for M143 (Incremental credits are conserved).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M143_credit_conservation_fifo/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M143` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no credits, no channels, no
packets).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, `if`, datatypes,
sequences, concatenation `s + t` and slices `s[1..]`, `exists`).
*/
module M143Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Odds(s) = how many elements of s are odd. Like the exercise's Sum, it peels off the FIRST
  // element: Odds(s) is defined from Odds(s[1..]). So Dafny can unfold Odds at the front of a
  // sequence by itself, and a fact about the far end (Odds(s + t)) takes an induction.
  ghost function Odds(s: seq<int>): nat
  {
    if |s| == 0 then 0 else (if s[0] % 2 == 1 then 1 else 0) + Odds(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (s + t)[1..] == s[1..] + t;` changes the CONTEXT. Unfolding Odds(s + t) one
  // level gives the head's count plus Odds((s + t)[1..]). To relate that to s[1..], Dafny needs
  // "(s + t) without its head is s[1..] + t". It does not see that by itself: the assert makes
  // it compare the two sequences element by element (extensionality), and afterwards the two
  // terms are known to be equal.
  lemma R1_peel(s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures Odds(s + t) == (if s[0] % 2 == 1 then 1 else 0) + Odds(s[1..] + t)
  {
    assert (s + t)[1..] == s[1..] + t;   // ◀ R1
  }

  // R2 · a recursive lemma call `R2_concat(s[1..], t);` changes the CONTEXT: the lemma's own
  // `ensures` at the shorter sequence, Odds(s[1..] + t) == Odds(s[1..]) + Odds(t), becomes known
  // (the induction hypothesis). With R1's unfolding of Odds(s + t) and Dafny's own unfolding of
  // Odds(s), the `ensures` at s follows. `{:induction false}` keeps Dafny from looking for the
  // hypothesis on its own, so the call is visibly the step. The base case s == [] needs
  // [] + t == t, which is again a sequence equality Dafny checks only when asked (R1's kind of
  // step). With a one-element t = [x] the base case [] + [x] needs no help.
  lemma {:induction false} R2_concat(s: seq<int>, t: seq<int>)
    ensures Odds(s + t) == Odds(s) + Odds(t)
  {
    if |s| > 0 {
      R1_peel(s, t);              // ◀ R2
      // ? assert Odds(s[1..] + t) == Odds(s[1..]) + Odds(t);
      R2_concat(s[1..], t);       // ◀ R2
    } else {
      assert s + t == t;          // ◀ R2
    }
  }

  // R3 · `if t: T :| P(t) { L(t); }` changes the CONTEXT: on the path where some t with P(t)
  // exists, it picks one, names it t, and adds P(t); the body can then call a lemma at t.
  // Where no such t exists, the body is skipped. `var t: T :| P(t);` (no `if`) instead puts
  // "some t has P(t)" on the GOAL LIST, which fails when the hypothesis is a disjunction whose
  // other side gives no such t (here: Odds(a) == 0 says nothing about b).
  ghost predicate Glue(a: seq<int>, b: seq<int>, t: seq<int>)
  {
    b == a + t
  }

  lemma R3_glue(a: seq<int>, b: seq<int>)
    requires Odds(a) == 0 || exists t: seq<int> :: Glue(a, b, t)
    ensures Odds(a) <= Odds(b)
  {
    // ? var u: seq<int> :| Glue(a, b, u);
    if t: seq<int> :| Glue(a, b, t) { R2_concat(a, t); }   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: moving elements between two lists keeps the total count of odd elements.
  // Two moves: Flip(p, q) swaps the lists, and Shift(p, q, k) moves the first k elements of p.x
  // to the end of p.y. Dafny checks Flip by itself. For Shift, W1_shift names k (R3), splits p.x
  // into its two parts with an extensionality step (R1), and uses the concatenation fact (R2)
  // once for the split and once for the new p.y.
  datatype Pair = Pair(x: seq<int>, y: seq<int>)

  ghost predicate Flip(p: Pair, q: Pair)
  {
    q == Pair(p.y, p.x)
  }

  ghost predicate Shift(p: Pair, q: Pair, k: int)
  {
    0 <= k <= |p.x| && q == Pair(p.x[k..], p.y + p.x[..k])
  }

  lemma W1_shift(p: Pair, q: Pair)
    requires Flip(p, q) || exists k: int :: Shift(p, q, k)
    ensures Odds(q.x) + Odds(q.y) == Odds(p.x) + Odds(p.y)
  {
    if k: int :| Shift(p, q, k) {
      assert p.x[..k] + p.x[k..] == p.x;   // ◀ W1
      R2_concat(p.x[..k], p.x[k..]);       // ◀ W1
      R2_concat(p.y, p.x[..k]);            // ◀ W1
    }
  }
}
