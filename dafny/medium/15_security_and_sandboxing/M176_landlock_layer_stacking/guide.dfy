/* Guide for M176 (Stacked Landlock layers only restrict).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M176_landlock_layer_stacking/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M176` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no layers, rules or paths).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, `multiset(s)`,
recursive predicates), and E121 (a forall statement over set members, `:|`).
*/
module M176Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Has(s, y): the number y is in the set s.
  predicate Has(s: set<int>, y: int)
  {
    y in s
  }

  // InAll(ss, y): y is in every set of the list ss. Like the exercise's Allows, it is checked
  // FRONT to back: ss[0] first, then the rest ss[1..]. The order of ss does not change the
  // answer, but the verifier only sees the definition, which mentions the order.
  predicate InAll(ss: seq<set<int>>, y: int)
    decreases |ss|
  {
    |ss| == 0 || (Has(ss[0], y) && InAll(ss[1..], y))
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `R1_char(ss[1..], y);` changes the CONTEXT: it is the induction
  // hypothesis, the lemma's own ensures for the list without its first set. Here the ensures is
  // a characterization: InAll said with membership `s in ss` instead of the front-to-back
  // recursion, so the order is gone. The unfolding of InAll one level and the membership split
  // of ss into ss[0] and ss[1..] are known by themselves (the probes); only the fact about the
  // rest needs the call. {:induction false} stops Dafny from doing this induction for you, so
  // the step can be toggled.
  lemma {:induction false} R1_char(ss: seq<set<int>>, y: int)
    ensures InAll(ss, y) <==> forall s :: s in ss ==> Has(s, y)
  {
    if |ss| > 0 {
      // ? assert InAll(ss, y) <==> Has(ss[0], y) && InAll(ss[1..], y);
      // ? assert forall s :: s in ss <==> s == ss[0] || s in ss[1..];
      R1_char(ss[1..], y);   // ◀ R1
    }
  }

  // R2 · calling a characterization lemma `R1_char(t, y);` at a list t changes the CONTEXT: InAll(t, y)
  // is now known to mean "y is in every set in t". A statement about several lists needs the
  // call at EACH of them, the one in the requires and the one in the ensures alike. After the
  // calls, the goal is about membership only, which the verifier handles by itself for a
  // written ss + ts.
  lemma R2_join(ss: seq<set<int>>, ts: seq<set<int>>, y: int)
    requires InAll(ss, y) && InAll(ts, y)
    ensures InAll(ss + ts, y)
  {
    // ? assert forall s :: s in ss + ts ==> s in ss || s in ts;
    R1_char(ss, y);        // ◀ R2
    R1_char(ts, y);        // ◀ R2
    R1_char(ss + ts, y);   // ◀ R2
  }

  // R3 · `assert forall x :: x in u <==> x in multiset(u);` changes the CONTEXT. A requires
  // multiset(u) == multiset(v) is an equation between multisets; the verifier links it to
  // sequence membership `x in u` only at terms `x in multiset(u)` it has seen. The assert puts
  // that term in for every x, and afterwards membership in u carries over to v.
  lemma R3_members(u: seq<int>, v: seq<int>)
    requires multiset(u) == multiset(v)
    ensures forall x :: x in u ==> x in v
  {
    // ? assert forall x :: x in multiset(u) ==> x in multiset(v);
    // ? assert forall x :: x in u <==> x in v;
    assert forall x :: x in u <==> x in multiset(u);   // ◀ R3
  }

  // R4 · `assert t in ss + [t];` changes the CONTEXT: it mentions the term `t in ss + [t]`. A
  // known `forall s :: s in ss + [t] ==> Has(s, y)` is used only at sets the verifier sees named
  // as members of ss + [t], and the goal names t only inside Has(t + u, y), which unfolds to
  // y in t + u, never to Has(t, y). After the assert the forall applies to t, so y in t is known.
  lemma R4_last(ss: seq<set<int>>, t: set<int>, u: set<int>, y: int)
    requires forall s :: s in ss + [t] ==> Has(s, y)
    ensures Has(t + u, y)
  {
    // ? assert y in t;
    assert t in ss + [t];   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a list a whose sets all occur in b (multiset(a) <= multiset(b): each set of a
  // occurs in b at least as often) keeps InAll. The characterization at both lists (R2) turns
  // the goal into membership; the multiset assert (R3) gives the membership.
  lemma W1_sub(a: seq<set<int>>, b: seq<set<int>>, y: int)
    requires multiset(a) <= multiset(b)
    requires InAll(b, y)
    ensures InAll(a, y)
  {
    R1_char(a, y);   // ◀ W1
    R1_char(b, y);   // ◀ W1
    assert forall s :: s in a <==> s in multiset(a);   // ◀ W1
  }

  // W2 · R2 + R4: the last set t of a list grows to t + u, and InAll is kept. The
  // characterization at both lists (R2) turns the goal into "every set of ss + [t + u] has y";
  // for t + u that needs y in t, which the membership assert (R4) supplies.
  lemma W2_grow(ss: seq<set<int>>, t: set<int>, u: set<int>, y: int)
    requires InAll(ss + [t], y)
    ensures InAll(ss + [t + u], y)
  {
    R1_char(ss + [t], y);       // ◀ W2
    R1_char(ss + [t + u], y);   // ◀ W2
    assert t in ss + [t];       // ◀ W2
  }
}
