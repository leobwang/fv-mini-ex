/* Guide for H160 (The Abelian sandpile: every stabilization topples the same sites equally often).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/23_discrete_event_and_physics_simulation/H160_abelian_sandpile_least_action/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H160` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (climbers on a rope, no grains).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices, ghost
predicates, `if` in a lemma body, `forall` facts, induction by a recursive lemma call).
*/
module H160Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Times(L, b): how often the number b occurs in the list L. The type nat says that it is never
  // negative. Like the other functions here, it peels off the LAST entry.
  ghost function Times(L: seq<int>, b: int): nat
  {
    if L == [] then 0 else Times(L[..|L| - 1], b) + (if L[|L| - 1] == b then 1 else 0)
  }

  // A lift with two buttons. Button 0 takes it up 3 floors, button 1 takes it down 1 floor. L lists
  // the buttons pressed, in order. Floor(x, L): where the lift is after L, starting on floor x.
  ghost function Floor(x: int, L: seq<int>): int
  {
    if L == [] then x else Floor(x, L[..|L| - 1]) + (if L[|L| - 1] == 0 then 3 else -1)
  }

  // Every entry of L is one of the two buttons.
  ghost predicate Buttons(L: seq<int>) { forall i :: 0 <= i < |L| ==> L[i] == 0 || L[i] == 1 }

  // Every press in L was allowed: down only from floor 1 or higher.
  ghost predicate Allowed(x: int, L: seq<int>)
  {
    L == [] ||
    (Allowed(x, L[..|L| - 1]) &&
     (L[|L| - 1] == 0 || (L[|L| - 1] == 1 && Floor(x, L[..|L| - 1]) >= 1)))
  }

  // Climbers 0 to |w| - 1 on one rope, all starting at height 0. A climb takes one climber one step
  // up, so climber v is at height Times(L, v) after the climbs in L. Climber v must never be more
  // than w[v] steps above the next one, v + 1. Number |w| is a hook in the wall at height 0.
  // Roped(w, L): every climb in L kept to that.
  ghost predicate Roped(w: seq<nat>, L: seq<int>)
  {
    L == [] ||
    (var L' := L[..|L| - 1];
     var v := L[|L| - 1];
     Roped(w, L') && 0 <= v < |w| && Times(L', v) < Times(L', v + 1) + w[v])
  }

  // After the climbs in M nobody may go up.
  ghost predicate Stuck(w: seq<nat>, M: seq<int>)
  {
    forall v :: 0 <= v < |w| ==> Times(M, v) >= Times(M, v + 1) + w[v]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call on the list without its last entry changes the CONTEXT: the lemma's
  // ensures is known for the shorter list. Floor, Times and Allowed are defined from that same
  // shorter list, so each unfolds one entry by itself, and Allowed's body says that the shorter
  // list is allowed too. ({:induction false} turns off Dafny's automatic induction, which would
  // make the call for us.)
  lemma {:induction false} R1_prefix(x: int, L: seq<int>)
    requires Allowed(x, L)
    ensures Buttons(L)
  {
    if L != [] {
      // ? assert Allowed(x, L[..|L| - 1]);
      // ? assert L[|L| - 1] == 0 || L[|L| - 1] == 1;
      // ? assert L[0] == 0 || L[0] == 1;
      R1_prefix(x, L[..|L| - 1]);                              // ◀ R1
    }
  }

  // R2 · a closed form changes the CONTEXT for everyone who calls it: the result of a replay is
  // written with the counts alone, and the order of the entries is gone. Its proof is R1. Its use:
  // two lists with the same counts end in the same place, although nothing relates their entries.
  lemma {:induction false} R2_closed(x: int, L: seq<int>)
    requires Buttons(L)                                        // ◀ R2
    ensures Floor(x, L) == x + 3 * Times(L, 0) - Times(L, 1)
  {
    if L != [] {
      R2_closed(x, L[..|L| - 1]);                              // ◀ R2
    }
  }

  lemma R2_order(x: int, L: seq<int>, M: seq<int>)
    requires Buttons(L) && Buttons(M)
    requires Times(L, 0) == Times(M, 0) && Times(L, 1) == Times(M, 1)
    ensures Floor(x, L) == Floor(x, M)
  {
    // ? assert Floor(x, L) == Floor(x, M);
    R2_closed(x, L);                                           // ◀ R2
    R2_closed(x, M);                                           // ◀ R2
  }

  // R3 · mentioning both neighbours changes the CONTEXT. The first requires is a forall whose body
  // uses f at three places: i - 1, i and i + 1. The verifier uses such a fact at i == v only when
  // f(v - 1) and f(v + 1) are both in the proof already. The goal mentions s[v] alone, so nothing
  // is known about it. An assert about each neighbour brings the two terms in. (Any true fact about
  // them will do. Here the bound 5 is also needed for the goal.)
  lemma R3_mention(s: seq<int>, f: int -> nat, v: int)
    requires forall i :: 0 <= i < |s| ==> s[i] == f(i - 1) + f(i + 1) - f(i)
    requires forall k :: f(k) <= 5
    requires 0 <= v < |s|
    ensures s[v] <= 10
  {
    // ? assert s[v] <= 10;
    // ? assert s[v] == f(v - 1) + f(v + 1) - f(v);
    assert f(v - 1) <= 5;                                      // ◀ R3
    assert f(v + 1) <= 5;                                      // ◀ R3
  }

  // R4 · one more entry in a list changes one count. If every count of L is at most the one of M,
  // then after b is added to L this can fail at b only, and only if the two counts of b were
  // equal. So an induction that adds one entry has a single bad case, Times(L, b) == Times(M, b),
  // and the work is to refute it.
  lemma R4_one_more(L: seq<int>, M: seq<int>, b: int)
    requires forall k :: Times(L, k) <= Times(M, k)
    requires Times(L, b) != Times(M, b)                        // ◀ R4
    ensures forall k :: Times(L + [b], k) <= Times(M, k)
  {
  }

  lemma R4_others(L: seq<int>, M: seq<int>, b: int)
    requires forall k :: Times(L, k) <= Times(M, k)
  {
    // ? assert forall k :: k != b ==> Times(L + [b], k) <= Times(M, k);
    // ? assert Times(L + [b], b) <= Times(M, b) + 1;
    // ? assert Times(L + [b], b) <= Times(M, b);
  }

  // R5 · a forall statement changes the CONTEXT: its body proves s[v] == t[v] for one arbitrary v,
  // and afterwards it is known for every v. With equal lengths that gives s == t. The body is the
  // place for steps that need a name for the index, such as R3's.
  lemma R5_equal(s: seq<int>, t: seq<int>, f: int -> nat, g: int -> nat)
    requires |s| == |t|
    requires forall i :: 0 <= i < |s| ==> s[i] == f(i - 1) + f(i + 1) - f(i)
    requires forall i :: 0 <= i < |t| ==> t[i] == g(i - 1) + g(i + 1) - g(i)
    requires forall k :: f(k) == g(k)
    ensures s == t
  {
    // ? assert s == t;
    forall v | 0 <= v < |s|
      ensures s[v] == t[v]
    {
      // ? assert s[v] == t[v];
      assert f(v - 1) == g(v - 1);                             // ◀ R5
      assert f(v + 1) == g(v + 1);                             // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R4: whatever the order of the climbs in L, nobody is ever higher than in M, where
  // everybody is stuck. Induction on L (R1). The last climb was by v, and the only bad case (R4) is
  // that v was already as high as in M. Then v had at least the room in M that he had in L', because
  // climber v + 1 is at least as high in M. In L' he could climb, so he can in M: M is not stuck.
  // The verifier finds that contradiction by itself. It has Times(M, v + 1) from Stuck's body only
  // if that term is mentioned, and here Roped's body and the call's ensures mention it.
  lemma {:induction false} W1_never_higher(w: seq<nat>, L: seq<int>, M: seq<int>)
    requires Roped(w, L) && Stuck(w, M)
    ensures forall k :: Times(L, k) <= Times(M, k)
  {
    if L != [] {
      var L' := L[..|L| - 1];
      var v := L[|L| - 1];
      W1_never_higher(w, L', M);                               // ◀ W1
      // ? assert Times(L', v) <= Times(M, v);
      if Times(L', v) == Times(M, v) {
        // ? assert Times(L', v) < Times(L', v + 1) + w[v];
        // ? assert Times(M, v) >= Times(M, v + 1) + w[v];
        // ? assert false;
      }
    }
  }

  // W2 · W1 both ways: <= in both directions is ==. The lemma does not care which list is which, as
  // long as the first is allowed and the second is stuck, so call it twice with L and M swapped.
  lemma W2_same(w: seq<nat>, L: seq<int>, M: seq<int>)
    requires Roped(w, L) && Stuck(w, L)
    requires Roped(w, M) && Stuck(w, M)
    ensures forall k :: Times(L, k) == Times(M, k)
  {
    W1_never_higher(w, L, M);                                  // ◀ W2
    // ? assert forall k :: Times(L, k) <= Times(M, k);
    // ? assert forall k :: Times(L, k) == Times(M, k);
    W1_never_higher(w, M, L);                                  // ◀ W2
  }
}
