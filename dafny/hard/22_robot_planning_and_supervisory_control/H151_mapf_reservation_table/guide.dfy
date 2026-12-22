/* Guide for H151 (Prioritized MAPF with an exact reservation table).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/22_robot_planning_and_supervisory_control/H151_mapf_reservation_table/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H151` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a search engine's word index,
not a reservation table; documents, not robot plans).
Assumed: M266 (wait-at-goal plans, nat-bound quantifiers, the horizon step) and Dafny basics
(lemmas, datatypes, sequences, sets and maps, `for` loops with invariants, `exists`).
*/
module H151Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A search engine's inverted index. A document doc: seq<int> is a sequence of word ids, and
  // docs: seq<seq<int>> is the collection. Has(docs, d, k, w): document d has word w at position
  // k. An index ix: set<(int, nat)> holds (word, position) pairs; Indexes(ix, docs) says it holds
  // exactly the pairs some document has. Put(ix, doc) adds one document's pairs (a compiled
  // function). Of(docs) is the index built by putting the documents one by one, a fold like a
  // running total. Seen(m, doc, i) records, word by word from position i on, the position where
  // each word was seen last. Show(s, t) is a ticker: it shows s[t] at tick t, and its last entry
  // forever after it ends.
  ghost predicate Has(docs: seq<seq<int>>, d: int, k: nat, w: int)
  {
    0 <= d < |docs| && k < |docs[d]| && docs[d][k] == w
  }

  ghost predicate Indexes(ix: set<(int, nat)>, docs: seq<seq<int>>)
  {
    forall w: int, k: nat :: (w, k) in ix <==> exists d :: Has(docs, d, k, w)
  }

  function Put(ix: set<(int, nat)>, doc: seq<int>): set<(int, nat)>
  {
    ix + (set k: nat | k < |doc| :: (doc[k], k))
  }

  ghost function Of(docs: seq<seq<int>>): set<(int, nat)>
  {
    if |docs| == 0 then {} else Put(Of(docs[..|docs| - 1]), docs[|docs| - 1])
  }

  // Pair(doc, k): the two neighbouring words at position k, with k (a bigram). Pairs(doc) is
  // the set of all of them, built by a comprehension whose element is a function call.
  function Pair(doc: seq<int>, k: nat): (int, int, nat)
    requires k + 1 < |doc|
  {
    (doc[k], doc[k + 1], k)
  }

  function Pairs(doc: seq<int>): set<(int, int, nat)>
  {
    set k: nat | k + 1 < |doc| :: Pair(doc, k)
  }

  // A spam filter: Clean(bad, doc) says no bigram of doc is in the banned set bad. It is a
  // compiled bounded forall whose element is the function call Pair(doc, k); CleanInline says
  // the same with the element written out.
  predicate Clean(bad: set<(int, int, nat)>, doc: seq<int>)
  {
    forall k: nat :: k + 1 < |doc| ==> Pair(doc, k) !in bad
  }

  predicate CleanInline(bad: set<(int, int, nat)>, doc: seq<int>)
  {
    forall k: nat :: k + 1 < |doc| ==> (doc[k], doc[k + 1], k) !in bad
  }

  function Seen(m: map<int, nat>, doc: seq<int>, i: nat): map<int, nat>
    decreases |doc| - i
  {
    if i >= |doc| then m else Seen(m[doc[i] := i], doc, i + 1)
  }

  function Show(s: seq<int>, t: nat): int
    requires |s| >= 1
  {
    if t < |s| then s[t] else s[|s| - 1]
  }

  // ==== Part R ===============================================================================

  // R1 · `var d :| Has(docs, d, k, w);` (a such-that) changes the CONTEXT: when
  // `exists d :: Has(docs, d, k, w)` is known, it names one such d, and Has(docs, d, k, w) is
  // known for it. Facts about that d can then be stated: here, the same d is a document of the
  // longer collection docs + [doc]. The exists is known (probe) but unused until a d is named.
  lemma R1_pick(ix: set<(int, nat)>, docs: seq<seq<int>>, doc: seq<int>, w: int, k: nat)
    requires Indexes(ix, docs) && (w, k) in ix
    ensures exists d :: Has(docs + [doc], d, k, w)
  {
    // ? assert exists d :: Has(docs, d, k, w);
    var d :| Has(docs, d, k, w); assert Has(docs + [doc], d, k, w);   // ◀ R1
  }

  // R2 · `assert Has(docs + [doc], |docs|, k, doc[k]);` changes the CONTEXT: it puts the term
  // Has(docs + [doc], |docs|, k, doc[k]) into the proof. A goal `exists d :: Has(…)` is proved
  // only from such a term: the verifier does not invent the witness d, even when it knows every
  // fact about it (probe). Name the body of an exists as a predicate (Has) so the witness can be
  // written as one term.
  lemma R2_witness(docs: seq<seq<int>>, doc: seq<int>, k: nat)
    requires k < |doc|
    ensures exists d :: Has(docs + [doc], d, k, doc[k])
  {
    // ? assert (docs + [doc])[|docs|] == doc;
    assert Has(docs + [doc], |docs|, k, doc[k]);   // ◀ R2
  }

  // R3 · `forall w: int, k: nat | P(w, k) ensures Q(w, k) { … }` (a forall statement) changes
  // the GOAL LIST: it proves Q for every pair by proving it for one arbitrary pair in the body,
  // where steps about that pair can be written (here a call of R1's lemma). Afterwards the
  // whole `forall` is known. A quantified goal such as Indexes(…) is proved this way.
  lemma R3_forall(ix: set<(int, nat)>, docs: seq<seq<int>>, doc: seq<int>)
    requires Indexes(ix, docs)
    ensures forall w: int, k: nat :: (w, k) in ix ==> exists d :: Has(docs + [doc], d, k, w)
  {
    forall w: int, k: nat | (w, k) in ix ensures exists d :: Has(docs + [doc], d, k, w) { R1_pick(ix, docs, doc, w, k); }   // ◀ R3
  }

  // R4 · `assert Pair(doc, k) in Pairs(doc);` changes the CONTEXT. Membership in a set
  // comprehension `set k | R(k) :: f(k)` is an exists over k, and the verifier finds the k only
  // from a term that looks like the element f(k). With an inline element such as (doc[k], k)
  // the term doc[k] is usually there (probe); with a function call Pair(doc, k) it is not,
  // until the assert writes it.
  lemma R4_member(doc: seq<int>, k: nat)
    requires k + 1 < |doc|
    ensures (doc[k], doc[k + 1], k) in Pairs(doc)
  {
    // ? assert (doc[k], k) in Put({}, doc);
    assert Pair(doc, k) in Pairs(doc);   // ◀ R4
  }

  // The same holds for a forall whose element is a function call, as in Clean: it says
  // something about the bigram at k only once a term Pair(doc, k) is in the proof (probe: not
  // before). Written out, as in CleanInline, it needs no step and gets no matching-loop
  // warning (R4_inline verifies as it stands).
  lemma R4_test(bad: set<(int, int, nat)>, doc: seq<int>, k: nat)
    requires Clean(bad, doc) && k + 1 < |doc|
    ensures (doc[k], doc[k + 1], k) !in bad
  {
    // ? assert (doc[k], doc[k + 1], k) !in bad;
    assert Pair(doc, k) !in bad;   // ◀ R4
  }

  lemma R4_inline(bad: set<(int, int, nat)>, doc: seq<int>, k: nat)
    requires CleanInline(bad, doc) && k + 1 < |doc|
    ensures (doc[k], doc[k + 1], k) !in bad
  {
  }

  // R5 · a recursive lemma call `R5_keeps(m[doc[i] := i], doc, i + 1);` changes the CONTEXT:
  // the lemma's ensures for the rest of the walk becomes known (the induction hypothesis).
  // Seen walks forward from i, so the call is at i + 1 with the updated map, and
  // `decreases |doc| - i` is its measure. {:induction false} turns off Dafny's own induction,
  // so the call is the only source of the hypothesis. A map update m[x := v] has x as a key
  // with value v, and keeps every other key's value (probe). The call gives both kinds of
  // fact: the keys survive, and each stored value is an old value or a position of the word
  // at or after i (a witness clause; the value itself is the witness, so no exists).
  lemma {:induction false} R5_keeps(m: map<int, nat>, doc: seq<int>, i: nat)
    requires i <= |doc|
    ensures forall c :: c in m ==> c in Seen(m, doc, i)
    ensures forall c :: c in Seen(m, doc, i) ==>
              (c in m && Seen(m, doc, i)[c] == m[c]) || (i <= Seen(m, doc, i)[c] < |doc| && doc[Seen(m, doc, i)[c]] == c)
    decreases |doc| - i
  {
    if i < |doc| {
      // ? assert doc[i] in m[doc[i] := i];
      R5_keeps(m[doc[i] := i], doc, i + 1);   // ◀ R5
    }
  }

  // R6 · `assert docs[..|docs| - 1] + [docs[|docs| - 1]] == docs;` changes the CONTEXT. A fact
  // proved about "the collection without its last document, plus that document" is not, to the
  // verifier, a fact about docs: the two are different terms until the assert makes it compare
  // them element by element (extensionality). A fold such as Of peels the last element, so its
  // induction needs exactly this step.
  lemma R6_whole(ix: set<(int, nat)>, docs: seq<seq<int>>)
    requires |docs| > 0 && Indexes(ix, docs[..|docs| - 1] + [docs[|docs| - 1]])
    ensures Indexes(ix, docs)
  {
    assert docs[..|docs| - 1] + [docs[|docs| - 1]] == docs;   // ◀ R6
  }

  // R7 · `assert Show(a, |a| + |b|) == Show(b, |a| + |b|);` (a tick past both ends) changes the
  // CONTEXT: it is R2's witness for `exists t: nat`, at a tick where both tickers already show
  // their last entries. A tick inside one sequence is no good (probe: |a| - 1 may be before
  // b ends). To refute "never equal" (a forall over every tick) you name such a tick too.
  lemma R7_horizon(a: seq<int>, b: seq<int>)
    requires |a| >= 1 && |b| >= 1 && a[|a| - 1] == b[|b| - 1]
    ensures exists t: nat :: Show(a, t) == Show(b, t)
  {
    // ? assert Show(a, |a| - 1) == Show(b, |a| - 1);
    assert Show(a, |a| + |b|) == Show(b, |a| + |b|);   // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Put keeps the index exact. One forall statement over every pair (R3);
  // in its body, both directions of the iff:
  //   an old pair has a document d in docs (pick it, R1), which is also a document of ds;
  //   a new pair comes from doc, which is document |docs| of ds (R2);
  //   a document d of ds before |docs| is a document of docs (R2 again, for the old index).
  // Membership in Put's set comprehension needs no step: the verifier unfolds it both ways.
  lemma W1_put(ix: set<(int, nat)>, docs: seq<seq<int>>, doc: seq<int>)
    requires Indexes(ix, docs)
    ensures Indexes(Put(ix, doc), docs + [doc])
  {
    var ds := docs + [doc];
    forall w: int, k: nat
      ensures (w, k) in Put(ix, doc) <==> exists d :: Has(ds, d, k, w)
    {
      if (w, k) in ix { var d :| Has(docs, d, k, w); assert Has(ds, d, k, w); }   // ◀ W1
      if (w, k) in Put(ix, doc) - ix { assert Has(ds, |docs|, k, w); }          // ◀ W1
      if exists d :: Has(ds, d, k, w) {
        var d :| Has(ds, d, k, w);
        if d < |docs| { assert Has(docs, d, k, w); }   // ◀ W1
      }
    }
  }

  // W2 · R5 + R6 + W1: the folded index is exact, by induction on the collection. The recursive
  // call gives the index of all but the last document (R5); W1 adds the last one; R6's step
  // turns "init + [last]" back into docs.
  lemma {:induction false} W2_of(docs: seq<seq<int>>)
    ensures Indexes(Of(docs), docs)
  {
    if |docs| > 0 {
      var init := docs[..|docs| - 1];
      W2_of(init);                                     // ◀ W2
      W1_put(Of(init), init, docs[|docs| - 1]);        // ◀ W2
      assert init + [docs[|docs| - 1]] == docs;        // ◀ W2
    }
  }

  // W3 · W2 in a loop: keep the nonempty documents and their index. The invariant ties the
  // compiled index to the ghost fold over what was kept; Of(kept + [x]) unfolds by itself
  // (the verifier knows (kept + [x])[..|kept|] == kept). After the loop, W2 makes it exact.
  method W3_keep(docs: seq<seq<int>>) returns (kept: seq<seq<int>>, ix: set<(int, nat)>)
    ensures Indexes(ix, kept)
    ensures forall d :: 0 <= d < |kept| ==> |kept[d]| > 0
  {
    kept := [];
    ix := {};
    for i := 0 to |docs|
      invariant ix == Of(kept)                                  // ◀ W3
      invariant forall d :: 0 <= d < |kept| ==> |kept[d]| > 0   // ◀ W3
    {
      if |docs[i]| > 0 {
        // ? assert Of(kept + [docs[i]]) == Put(Of(kept), docs[i]);
        kept := kept + [docs[i]];
        ix := Put(ix, docs[i]);
      }
    }
    W2_of(kept);                                                // ◀ W3
  }
}
