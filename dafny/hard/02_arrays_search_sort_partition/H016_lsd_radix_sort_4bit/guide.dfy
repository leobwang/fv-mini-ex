/* Guide for H016 (LSD radix sort on 4-bit keys).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H016_lsd_radix_sort_4bit/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H016` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no digits, no buckets, no
  passes, no ascending order: the guide's order is descending).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences, slices, `multiset(s)`, the `forall x | P(x) ensures Q(x) { … }` statement), a ghost
function on a slice and its unfold step (M020), splitting a multiset and the all-pairs sorted
predicate (H010).
*/
module H016Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Side(s, b): the elements x of s with (x < 0) == b, in their order in s (a stable filter:
  // the negatives for b == true, the rest for b == false). Like most recursive spec functions on
  // sequences it peels off the LAST element. It is ghost: specs, asserts and lemmas only.
  ghost function Side(s: seq<int>, b: bool): seq<int> {
    if |s| == 0 then []
    else Side(s[..|s| - 1], b) + (if (s[|s| - 1] < 0) == b then [s[|s| - 1]] else [])
  }

  // Down(s): s never goes up, comparing ANY two positions p < q.
  predicate Down(s: seq<int>) { forall p, q :: 0 <= p < q < |s| ==> s[p] >= s[q] }

  // Ones(x): x % 10, in 0..9 (Dafny's % is never negative: -3 % 10 == 7, not 3).
  // DownOnes(s): the last digits never go up, any two positions.
  function Ones(x: int): int { x % 10 }

  predicate DownOnes(s: seq<int>) { forall p, q :: 0 <= p < q < |s| ==> Ones(s[p]) >= Ones(s[q]) }

  // ==== Part R ===============================================================================

  // R1 · one loop, ONE ACCUMULATOR PER FILTER changes the GOAL LIST: each accumulator gets its own
  // invariant "the filter of the part already scanned", and each invariant is re-proved for
  // s[..i + 1]. One unfold step (M020's) serves all of them: after it, every Side(s[..i + 1], _)
  // unfolds to Side(s[..i], _) plus the new element or nothing. After the loop, s[..|s|] is s.
  method R1_split(s: seq<int>) returns (n: seq<int>, p: seq<int>)
    ensures n == Side(s, true) && p == Side(s, false)
  {
    n, p := [], [];
    for i := 0 to |s|
      invariant n == Side(s[..i], true)
      invariant p == Side(s[..i], false)        // ◀ R1
    {
      // ? assert Side(s[..i + 1], true) == Side(s[..i], true) + (if s[i] < 0 then [s[i]] else []);
      assert s[..i + 1][..i] == s[..i];         // ◀ R1
      if s[i] < 0 { n := n + [s[i]]; } else { p := p + [s[i]]; }
    }
    assert s[..|s|] == s;                       // ◀ R1
  }

  // R2 · a recursive lemma call on s[..|s| - 1] changes the CONTEXT: the lemma's ensures for the
  // shorter sequence (the induction hypothesis) becomes known. `{:induction false}` turns off
  // the induction Dafny does by itself, so here the call is needed. (The exercise's BucketMem has
  // no attribute: Dafny makes this very call by itself, and its body is empty.)
  lemma {:induction false} R2_mem(s: seq<int>, b: bool)
    ensures forall x :: x in Side(s, b) ==> x in s && (x < 0) == b
  {
    if |s| > 0 {
      R2_mem(s[..|s| - 1], b);                  // ◀ R2
    }
  }

  // R3 · an order fact over the MEMBERS of a sequence, `assert forall x :: x in t ==> K(x) …;`,
  // changes the CONTEXT. An order predicate such as DownOnes talks about positions (t[p]); a
  // lemma like R2 talks about members (x in t ==> x in u). The verifier does not chain
  // "position p of t, so a member of t, so a member of u, so a position of u" by itself. State
  // the order fact for every member of t, the sequence whose positions the goal is about: the
  // verifier proves that assert from the membership hop, and the goal from the assert.
  lemma R3_bridge(s: seq<int>, t: seq<int>)
    requires |s| > 0 && DownOnes(s) && DownOnes(t)
    requires forall x :: x in t ==> x in s[..|s| - 1]
    ensures DownOnes(t + [s[|s| - 1]])
  {
    // ? assert forall k :: 0 <= k < |t| ==> Ones(t[k]) >= Ones(s[|s| - 1]);
    // ? assert forall x :: x in s[..|s| - 1] ==> Ones(x) >= Ones(s[|s| - 1]);
    assert forall x :: x in t ==> Ones(x) >= Ones(s[|s| - 1]);   // ◀ R3
  }

  // R4 · a `forall p, q | 0 <= p < q < |b| ensures … { … }` statement whose body MENTIONS
  // `b[p] in b` changes the CONTEXT: a fact quantified over members (`forall x :: x in b ==> …`)
  // is used only at terms `t in b` already in the proof, and the order predicate gives only
  // b[p], b[q]. Mentioning the membership terms makes the member fact apply to b[p] and b[q].
  // Digit arithmetic with a literal base (x == 10 * (x / 10) + x % 10) needs no step.
  lemma R4_tens(b: seq<int>, h: int)
    requires DownOnes(b)
    requires forall x :: x in b ==> x / 10 == h
    ensures Down(b)
  {
    forall p, q | 0 <= p < q < |b| ensures b[p] >= b[q] {
      // ? assert b[p] == 10 * (b[p] / 10) + Ones(b[p]);
      // ? assert b[p] / 10 == h;
      assert b[p] in b && b[q] in b;            // ◀ R4
    }
  }

  // R5 · a CASE SPLIT inside a forall statement changes the GOAL: for a concatenation c = a + b
  // the pairs p < q fall in a, in b, or across the seam. The first two are known from Down(a)
  // and Down(b); a pair across the seam needs the cross fact, used at c[p] in a and c[q] in b,
  // which are true only there.
  lemma R5_append(a: seq<int>, b: seq<int>)
    requires Down(a) && Down(b)
    requires forall x, y :: x in a && y in b ==> x >= y
    ensures Down(a + b)
  {
    var c := a + b;
    forall p, q | 0 <= p < q < |c| ensures c[p] >= c[q] {
      // ? assert c[p] in a;
      if p < |a| <= q { assert c[p] in a && c[q] in b; }   // ◀ R5
    }
  }

  // R6 · `assert t[i] in multiset(s);` changes the CONTEXT. From multiset(t) == multiset(s), a
  // fact about s's elements reaches t[i] only when t[i] is shown to be in multiset(s); then it
  // is in s, at some position, where the fact holds.
  lemma R6_perm(s: seq<int>, t: seq<int>)
    requires multiset(t) == multiset(s)
    requires forall i :: 0 <= i < |s| ==> s[i] < 0
    ensures forall i :: 0 <= i < |t| ==> t[i] < 0
  {
    forall i | 0 <= i < |t| ensures t[i] < 0 {
      // ? assert t[i] in multiset(t);
      assert t[i] in multiset(s);               // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a stable filter keeps an order. If s is DownOnes, so is Side(s, b):
  //   the induction hypothesis on s' (R2), the membership lemma R2_mem on s',
  //   and the order fact over the members of Side(s', b), the filter of s' (R3).
  lemma {:induction false} W1_stable(s: seq<int>, b: bool)
    requires DownOnes(s)
    ensures DownOnes(Side(s, b))
  {
    if |s| > 0 {
      var s' := s[..|s| - 1];
      W1_stable(s', b);                                            // ◀ W1
      R2_mem(s', b);                                               // ◀ W1
      assert forall x :: x in Side(s', b) ==> Ones(x) >= Ones(s[|s| - 1]);  // ◀ W1
    }
  }

  // W2 · R2 + H010's split step: the two sides together hold every element of s once.
  //   the induction hypothesis on s', then s is s' with its last element appended.
  lemma {:induction false} W2_parts(s: seq<int>)
    ensures multiset(Side(s, true)) + multiset(Side(s, false)) == multiset(s)
  {
    if |s| > 0 {
      var s' := s[..|s| - 1];
      W2_parts(s');                             // ◀ W2
      assert s == s' + [s[|s| - 1]];            // ◀ W2
    }
  }

  // W3 · R2 + R5: glue the two sides. The non-negatives (each >= 0) come before the negatives;
  //   R2_mem gives the sign of every member of each side, and R5 glues them.
  lemma W3_glue(s: seq<int>)
    requires Down(Side(s, false)) && Down(Side(s, true))
    ensures Down(Side(s, false) + Side(s, true))
  {
    R2_mem(s, false);                           // ◀ W3
    R2_mem(s, true);                            // ◀ W3
    R5_append(Side(s, false), Side(s, true));   // ◀ W3
  }
}
