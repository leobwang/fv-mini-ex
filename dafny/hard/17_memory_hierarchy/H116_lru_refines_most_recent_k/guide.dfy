/* Guide for H116 (LRU refines most-recent-k).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H116_lru_refines_most_recent_k/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H116` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no cache, no recency list).
Assumed: Dafny basics (methods, `requires`/`ensures`, datatypes, sequences and slices, sets,
lemmas with a recursive call as in E017, ghost datatype fields as in E062).
*/
module H116Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Vals(s): the set of elements of s.
  ghost function Vals(s: seq<int>): set<int>
  {
    set x | x in s
  }

  // Rev(t): t reversed. Like the exercise's replay it peels off the LAST element, so a proof
  // about it is an induction on the prefix t[..|t| - 1].
  ghost function Rev(t: seq<int>): seq<int>
  {
    if |t| == 0 then [] else [t[|t| - 1]] + Rev(t[..|t| - 1])
  }

  // Pos(s): the positive elements of s, in order. A filter that peels off the FIRST element.
  function Pos(s: seq<int>): seq<int>
  {
    if |s| == 0 then [] else (if s[0] > 0 then [s[0]] else []) + Pos(s[1..])
  }

  // Inc(s): s is strictly increasing (so no value occurs twice).
  ghost predicate Inc(s: seq<int>)
  {
    forall i, j :: 0 <= i < j < |s| ==> s[i] < s[j]
  }

  // Distinct(s): no value occurs twice in s.
  ghost predicate Distinct(s: seq<int>)
  {
    forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
  }

  // Hist: a compiled list newest (most recent first) and a ghost list seen (oldest first).
  datatype Hist = Hist(newest: seq<int>, ghost seen: seq<int>)

  // ==== Part R ===============================================================================

  // R1 · a recursive call at the prefix, `L(t[..|t| - 1]);`, changes the CONTEXT: it adds the
  // lemma's ensures at the prefix (the induction hypothesis). With {:induction false} the
  // verifier knows nothing about smaller arguments until you make that call.
  lemma {:induction false} R1_len(t: seq<int>)
    ensures |Rev(t)| == |t|
  {
    if |t| > 0 {
      // ? assert |Rev(t[..|t| - 1])| == |t| - 1;
      R1_len(t[..|t| - 1]);   // ◀ R1
    }
  }

  // R2 · `assert Vals(t) == Vals(p) + {x};` (p the prefix, x the last element) changes the
  // CONTEXT. A set built from a sequence is not split by the verifier on its own: the assert makes
  // it compare the two sets member by member (set extensionality), and afterwards the equation is
  // known, so the hypothesis about p carries over to t.
  lemma {:induction false} R2_vals(t: seq<int>)
    ensures Vals(Rev(t)) == Vals(t)
  {
    if |t| > 0 {
      var p, x := t[..|t| - 1], t[|t| - 1];
      R2_vals(p);
      // ? assert t == p + [x];
      // ? assert x in Vals(t);
      assert Vals(t) == Vals(p) + {x};   // ◀ R2
    }
  }

  // R3 · `assert s[1..][..n - 1] == s[..n][1..];` changes the CONTEXT. To split a front-peeling
  // filter at n, the hypothesis is about s[1..] cut at n - 1, while the goal unfolds s[..n] one
  // element: the verifier must see that those are the same sequence (sequence extensionality).
  lemma {:induction false} R3_split(s: seq<int>, n: nat)
    requires n <= |s|
    ensures Pos(s) == Pos(s[..n]) + Pos(s[n..])
  {
    if n > 0 {
      R3_split(s[1..], n - 1);
      // ? assert s[1..][n - 1..] == s[n..];
      assert s[1..][..n - 1] == s[..n][1..];   // ◀ R3
    }
  }

  // R4 · `assert Vals(s) == {s[0]} + Vals(s[1..]);` changes the CONTEXT, and with it the size.
  // The size of a set is known only for set expressions the verifier sees: once Vals(s) is
  // written as {s[0]} plus Vals(s[1..]), and s[0] is not in the tail, |Vals(s)| is one more than
  // |Vals(s[1..])|.
  lemma {:induction false} R4_card(s: seq<int>)
    requires Inc(s)
    ensures |Vals(s)| == |s|
  {
    if |s| > 0 {
      R4_card(s[1..]);
      // ? assert s[0] !in Vals(s[1..]);
      assert Vals(s) == {s[0]} + Vals(s[1..]);   // ◀ R4
    }
  }

  // a helper for R5: what is in Pos(s), one value at a time
  lemma {:induction false} PosMem(s: seq<int>, x: int)
    ensures x in Pos(s) <==> x in s && x > 0
  {
    if |s| > 0 { PosMem(s[1..], x); }
  }

  // R5 · `forall x | R(x) ensures Q(x) { L(x); }` changes the CONTEXT: it proves Q for an
  // arbitrary x (the body calls a per-element lemma at that x), then `forall x :: R(x) ==> Q(x)`
  // is known. A set equality then follows member by member.
  lemma R5_forall(s: seq<int>)
    ensures Vals(Pos(s)) == set x | x in s && x > 0
  {
    forall x
      ensures x in Pos(s) <==> x in s && x > 0
    {
      PosMem(s, x);   // ◀ R5
    }
  }

  // R6 · `assert x in Vals(b);` changes the CONTEXT. From Vals(a) == Vals(b) and x in b, the
  // verifier does not conclude x in a by itself: the set equality is used only at terms already
  // in the proof. Writing the term x in Vals(b) puts it in; then x in Vals(a), then x in a.
  lemma R6_transport(a: seq<int>, b: seq<int>, x: int)
    requires Vals(a) == Vals(b) && x in b
    ensures x in a
  {
    // ? assert x in Vals(a);
    assert x in Vals(b);   // ◀ R6
  }

  // R7 · a lemma call in a method, after building a datatype with a ghost field, changes the
  // CONTEXT: the lemma's ensures at the new value become known. Compiled code may write the ghost
  // field (seen) but never read it; the lemma is about the ghost field.
  method R7_push(h: Hist, x: int) returns (h': Hist)
    requires h.newest == Rev(h.seen)
    ensures h'.newest == Rev(h'.seen) && |h'.newest| == |h'.seen|
  {
    h' := Hist([x] + h.newest, h.seen + [x]);
    R1_len(h'.seen);   // ◀ R7
  }

  // R8 · `assert s[0] !in s[1..];` changes the CONTEXT. A filter that peels off the first element
  // builds [s[0]] + (filtered tail). The recursive call gives that the filtered tail is Distinct
  // and which values it holds; the tail s[1..] itself being Distinct is known too. What is
  // missing is that the head is not in the tail: then it is not in the filtered tail either, and
  // Distinct survives the cons.
  lemma {:induction false} R8_distinct(s: seq<int>)
    ensures forall x :: x in Pos(s) <==> x in s && x > 0
    ensures Distinct(s) ==> Distinct(Pos(s))
  {
    if |s| > 0 {
      R8_distinct(s[1..]);
      if Distinct(s) {
        // ? assert Distinct(s[1..]);
        // ? assert s[0] !in Pos(s[1..]);
        assert s[0] !in s[1..];   // ◀ R8
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: two layers bridged by lemma calls. The size of the set of values of
  // Rev(t) is |t|: R2 moves from Rev(t) to t, and R4 counts t.
  lemma W1_count(t: seq<int>)
    requires Inc(t)
    ensures |Vals(Rev(t))| == |t|
  {
    R2_vals(t);   // ◀ W1
    R4_card(t);   // ◀ W1
  }

  // W2 · R7 with a branch: both branches build a new Hist, and one lemma call after the if, at
  // the new value, serves both.
  method W2_maybe_push(h: Hist, x: int) returns (h': Hist)
    requires h.newest == Rev(h.seen)
    ensures h'.newest == Rev(h'.seen) && Vals(h'.newest) == Vals(h'.seen)
  {
    if x > 0 {
      h' := Hist([x] + h.newest, h.seen + [x]);
    } else {
      h' := h;
    }
    R2_vals(h'.seen);   // ◀ W2
  }
}
