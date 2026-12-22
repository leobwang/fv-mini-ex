/* Guide for H148 (Journaled transactions are atomic and durable).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/21_file_systems/H148_journal_atomic_transactions/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H148` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a print shop and a volume knob,
no disk, no journal).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, `{:induction false}`
with a recursive call and `decreases`, sequences and slices, `forall` statements).
*/
module H148Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A print shop. A document is a seq of page numbers. Doc(b) is what it puts in the spool: one
  // Page per number, then a Staple. Spool(bs) spools the documents bs in order; like the
  // exercise's Plan it peels the LAST document: Spool(bs) is Spool(all but the last) + Doc(last).
  datatype Job = Page(n: int) | Staple

  function Doc(b: seq<int>): seq<Job>
  {
    seq(|b|, i requires 0 <= i < |b| => Page(b[i])) + [Staple]
  }

  function Spool(bs: seq<seq<int>>): seq<Job>
  {
    if |bs| == 0 then [] else Spool(bs[..|bs| - 1]) + Doc(bs[|bs| - 1])
  }

  // Staples(js) counts the Staple entries, peeling the LAST entry (as the exercise's Commits).
  function Staples(js: seq<Job>): nat
  {
    if |js| == 0 then 0 else Staples(js[..|js| - 1]) + (if js[|js| - 1].Staple? then 1 else 0)
  }

  // Pages(js, acc) collects the page numbers of js after acc, peeling the FIRST entry, with the
  // list collected so far as an accumulator (as the exercise's Parse carries cur).
  function Pages(js: seq<Job>, acc: seq<int>): seq<int>
  {
    if |js| == 0 then acc else Pages(js[1..], acc + (if js[0].Page? then [js[0].n] else []))
  }

  // Clamp(s): a volume knob's log with every level above 100 cut to 100, peeling the FIRST entry.
  function Clamp(s: seq<int>): seq<int>
    ensures |Clamp(s)| == |s|
  {
    if |s| == 0 then [] else [if s[0] > 100 then 100 else s[0]] + Clamp(s[1..])
  }

  // Proved helpers about the objects above (no experiments in them).
  lemma {:induction false} StaplesAppend(a: seq<Job>, b: seq<Job>)
    ensures Staples(a + b) == Staples(a) + Staples(b)
    decreases |b|
  {
    if |b| > 0 {
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];
      StaplesAppend(a, b[..|b| - 1]);
    } else {
      assert a + b == a;
    }
  }

  lemma {:induction false} NoStaple(js: seq<Job>)
    requires forall i: nat :: i < |js| ==> !js[i].Staple?
    ensures Staples(js) == 0
    decreases |js|
  {
    if |js| > 0 {
      NoStaple(js[..|js| - 1]);
    }
  }

  lemma DocStaples(b: seq<int>, r: nat)
    requires r <= |Doc(b)|
    ensures Staples(Doc(b)[..r]) <= 1
  {
    if r <= |b| {
      NoStaple(Doc(b)[..r]);
    } else {
      assert Doc(b)[..r] == Doc(b)[..|b|] + [Staple];
      NoStaple(Doc(b)[..|b|]);
      StaplesAppend(Doc(b)[..|b|], [Staple]);
    }
  }

  lemma {:induction false} ClampAt(s: seq<int>, i: nat)
    requires i < |s|
    ensures Clamp(s)[i] == if s[i] > 100 then 100 else s[i]
    decreases |s|
  {
    if i > 0 {
      ClampAt(s[1..], i - 1);
    } else if |s| > 1 {
      ClampAt(s[1..], 0);
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (a + b)[..|a| + r] == a + b[..r];` changes the CONTEXT. A crash point inside
  // the second part of a joined plan cuts the join: the first |a| + r entries are all of a and
  // the first r of b. The verifier knows the length of the slice, but not that it is this
  // concatenation, so a function of the slice (here Staples) cannot be split with a lemma about
  // a + b' until the assert compares the two element by element.
  lemma R1_cut(a: seq<Job>, b: seq<Job>, r: nat)
    requires r <= |b|
    ensures Staples((a + b)[..|a| + r]) == Staples(a) + Staples(b[..r])
  {
    // ? assert |(a + b)[..|a| + r]| == |a| + r;
    // ? assert Staples((a + b)[..|a| + r]) == Staples(a + b[..r]);
    assert (a + b)[..|a| + r] == a + b[..r];   // ◀ R1
    StaplesAppend(a, b[..r]);
  }

  // R2 · induction from the BACK changes the CONTEXT. Spool peels its last document, so the
  // proof does too: the recursive call on bs[..|bs| - 1] (all but the last document) gives the
  // induction hypothesis, and Spool(bs) unfolds by itself to Spool(bs[..|bs| - 1]) + Doc(last).
  // `{:induction false}` turns off Dafny's automatic induction, so the hypothesis exists only
  // where the call is. bs[..|bs| - 1] is shorter, so the default termination measure holds.
  lemma {:induction false} R2_back(bs: seq<seq<int>>)
    ensures |Spool(bs)| >= |bs|
  {
    if |bs| > 0 {
      // ? assert Spool(bs) == Spool(bs[..|bs| - 1]) + Doc(bs[|bs| - 1]);
      R2_back(bs[..|bs| - 1]);   // ◀ R2
    }
  }

  // R3 · a lemma about a function with an accumulator keeps the accumulator as a PARAMETER, and
  // its recursive call passes the NEW accumulator: Pages(js, acc) unfolds to
  // Pages(js[1..], acc + x), so the induction hypothesis is needed at acc + x (and here also at
  // x, for the right side). A lemma stated only for acc == [] would have no usable hypothesis.
  // The regrouping assert lines the hypotheses up: (acc + x) + rest is acc + (x + rest).
  lemma {:induction false} R3_acc(js: seq<Job>, acc: seq<int>)
    ensures Pages(js, acc) == acc + Pages(js, [])
    decreases |js|
  {
    if |js| > 0 {
      var x := if js[0].Page? then [js[0].n] else [];
      // ? assert Pages(js, acc) == Pages(js[1..], acc + x);
      R3_acc(js[1..], acc + x);                                    // ◀ R3
      R3_acc(js[1..], [] + x);                                     // ◀ R3
      assert acc + x + Pages(js[1..], []) == acc + (x + Pages(js[1..], []));
    }
  }

  // R4 · `assert (a + b)[|a|] == b[0];` (mentioning one element) changes the CONTEXT. A forall
  // fact in the context, such as the requires below, is used only at terms already in the proof
  // that match its trigger, here (a + b)[i]. The goal mentions b[0], not (a + b)[|a|], so the
  // fact never fires until the assert puts that term in and says it is b[0].
  lemma R4_one(a: seq<int>, b: seq<int>)
    requires forall i: nat :: i < |a + b| ==> (a + b)[i] < 10
    requires |b| > 0
    ensures b[0] < 10
  {
    assert (a + b)[|a|] == b[0];   // ◀ R4
  }

  // R5 · `forall i: nat | R(i) ensures Q(i) { … }` changes the CONTEXT: it proves Q(i) for an
  // arbitrary i, then `forall i :: R(i) ==> Q(i)` is known. Here it restates a fact about a + b
  // for the part b, which is what a lemma about b alone needs as its requires. Its body is the
  // R4 step at the element |a| + i.
  lemma R5_part(a: seq<int>, b: seq<int>)
    requires forall i: nat :: i < |a + b| ==> (a + b)[i] < 10
    ensures forall i: nat :: i < |b| ==> b[i] < 10
  {
    forall i: nat | i < |b|
      ensures b[i] < 10
    {
      assert (a + b)[|a| + i] == b[i];   // ◀ R5
    }
  }

  // R6 · a forall statement followed by a sequence equality changes the GOAL. Two sequences of
  // the same length are equal when they agree at every index; the verifier compares them element
  // by element by itself, once it knows every element. So prove the elements with a forall
  // statement (a lemma call per index) and leave the equality to the verifier. The lemma carries
  // {:induction false}: without it, Dafny's automatic induction proves this small lemma alone.
  lemma {:induction false} R6_pointwise(s: seq<int>)
    ensures Clamp(Clamp(s)) == Clamp(s)
  {
    forall i: nat | i < |s|
      ensures Clamp(Clamp(s))[i] == Clamp(s)[i]
    {
      ClampAt(s, i);           // ◀ R6
      ClampAt(Clamp(s), i);    // ◀ R6
    }
    // ? assert Clamp(Clamp(s)) == Clamp(s);
  }

  // R7 · `if !exists i: nat :: P(i) { L(); }` (a case split on an existential) changes the
  // CONTEXT. In the branch where no i works, the verifier knows `forall i :: !P(i)` (the probe),
  // which is the requires of a lemma that needs it; in the other branch the exists itself is
  // what the goal needs. Each branch calls only the lemma whose requires holds there. (Also
  // {:induction false}, for the same reason as R6.)
  lemma {:induction false} R7_split(js: seq<Job>)
    ensures Staples(js) == 0 || exists i: nat :: i < |js| && js[i].Staple?
  {
    if !exists i: nat :: i < |js| && js[i].Staple? {
      // ? assert forall i: nat :: i < |js| ==> !js[i].Staple?;
      NoStaple(js);   // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1: every prefix of the spool holds at most |bs| staples. Induction from the
  // back on the documents (R2). A cut point k either lies in the spool of the earlier documents
  // (the two prefixes are equal, R1, and the hypothesis at k applies) or inside the last
  // document's entries: then the prefix is the whole earlier spool plus a prefix of Doc(last)
  // (R1), the earlier spool counts at most |bs| - 1 (the hypothesis at the FULL earlier length,
  // after the R1-style step that its full prefix is itself), and Doc's prefix at most 1.
  lemma {:induction false} W1_prefix(bs: seq<seq<int>>, k: nat)
    requires k <= |Spool(bs)|
    ensures Staples(Spool(bs)[..k]) <= |bs|
  {
    if |bs| > 0 {
      var I := bs[..|bs| - 1];
      var d := Doc(bs[|bs| - 1]);
      if k <= |Spool(I)| {
        assert Spool(bs)[..k] == Spool(I)[..k];       // ◀ W1
        W1_prefix(I, k);                              // ◀ W1
      } else {
        var r := k - |Spool(I)|;
        assert Spool(bs)[..k] == Spool(I) + d[..r];   // ◀ W1
        StaplesAppend(Spool(I), d[..r]);
        W1_prefix(I, |Spool(I)|);                     // ◀ W1
        assert Spool(I)[..|Spool(I)|] == Spool(I);    // ◀ W1
        DocStaples(bs[|bs| - 1], r);                  // ◀ W1
      }
    }
  }

  // W2 · R7 + R6: the knob log is unchanged by Clamp exactly when no level is above 100. Split on
  // whether some level is above 100 (R7): if one is, name it j with :| and ClampAt at j shows
  // Clamp changed it; if none is, a forall statement proves every element unchanged and the
  // sequence equality follows (R6).
  lemma {:induction false} W2_fixed(s: seq<int>)
    ensures Clamp(s) == s <==> forall i: nat :: i < |s| ==> s[i] <= 100
  {
    if exists i: nat :: i < |s| && s[i] > 100 {
      var j: nat :| j < |s| && s[j] > 100;
      ClampAt(s, j);          // ◀ W2
    } else {
      forall i: nat | i < |s|
        ensures Clamp(s)[i] == s[i]
      {
        ClampAt(s, i);        // ◀ W2
      }
    }
  }
}
