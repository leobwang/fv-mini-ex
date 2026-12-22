/* Guide for M201 (LRU cache: map plus recency list).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be an `ensures` line: commenting it out removes
    that promise, and the callers that needed it fail.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M201_lru_map_and_list/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M201` runs every experiment and prints what it says.
  - To try a checkpoint of the exercise, work on a copy: `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a filter that drops negative
numbers, a pool of ids with owners).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, datatypes, maps, sets and
sequences, slices `s[1..]` and `s[..k]`, `if` in a lemma body).
*/
module M201Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Keep(s) = s with its negative numbers dropped, the others in their old order. Like most
  // recursive functions on sequences built front first, it looks at s[0] and recurses on s[1..].
  // It is a compiled function, so methods may call it. Distinct(t): no value appears twice in t.
  function Keep(s: seq<int>): seq<int>
  {
    if |s| == 0 then []
    else if s[0] < 0 then Keep(s[1..])
    else [s[0]] + Keep(s[1..])
  }

  ghost predicate Distinct(t: seq<int>)
  {
    forall p, q :: 0 <= p < q < |t| ==> t[p] != t[q]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call on s[1..] changes the CONTEXT: it is the induction hypothesis,
  // the lemma's ensures for the tail s[1..]. Keep(s) unfolds one level by itself (to Keep(s[1..])
  // with or without s[0]); the call says what is known about Keep(s[1..]). {:induction false}
  // turns off Dafny's own induction, so the call is needed. No decreases is needed: s[1..] is a
  // slice of s, which the default measure counts as smaller.
  lemma {:induction false} R1_len(s: seq<int>)
    ensures |Keep(s)| <= |s|
  {
    if |s| > 0 {
      // ? assert |Keep(s[1..])| <= |s[1..]|;
      R1_len(s[1..]);                                          // ◀ R1
    }
  }

  // R2 · an ensures stated PER MEMBER, `forall x :: x in F(s) <==> …`, changes the CONTEXT of
  // every caller: membership in F(s) is decided element by element, and a set equality
  // `(set x | x in F(s)) == …` then follows with no step. The same fact stated as a set equality
  // does not survive its own induction (R2_setform: the hypothesis for s[1..] alone does not prove
  // it), and is weaker at the callers, which mostly ask about one element.
  lemma {:induction false} R2_members(s: seq<int>)
    ensures forall x :: x in Keep(s) <==> x in s && x >= 0       // ◀ R2
  {
    if |s| > 0 {
      R2_members(s[1..]);
    }
  }

  lemma {:induction false} R2_setform(s: seq<int>)
    ensures (set x | x in Keep(s)) == (set x | x in s && x >= 0)
  {
    if |s| > 0 {
      R2_setform(s[1..]);
    }
    R2_members(s);                                             // ◀ R2
  }

  // R3 · `assert s[0] !in s[1..];` changes the CONTEXT. Distinct(s) is a forall over pairs of
  // indices; the verifier uses it only at index terms that are already in the proof. As a goal
  // the assert is easy (each element of s[1..] is some s[j + 1], with j + 1 > 0); afterwards "the
  // head is not in the tail" is known, so the head is not in u, whose members all lie in the
  // tail, and putting s[0] in front of u keeps it distinct. Without the assert, the goal
  // Distinct([s[0]] + u) never mentions s[1..], and the verifier does not make that detour.
  lemma R3_head(s: seq<int>, u: seq<int>)
    requires Distinct(s) && |s| > 0 && Distinct(u)
    requires forall x :: x in u ==> x in s[1..]
    ensures Distinct([s[0]] + u)
  {
    assert s[0] !in s[1..];                                    // ◀ R3
  }

  // R4 · a lemma call inside a method changes the CONTEXT: its ensures at the arguments are known
  // from that line on, for the code below it and for the method's ensures. The lemma is ghost and
  // costs nothing at run time; the method itself stays compiled.
  method R4_front(s: seq<int>, y: int) returns (r: seq<int>)
    requires y >= 0
    ensures (set x | x in r) == (set x | x in s && x >= 0) + {y}
  {
    // ? assert forall x :: x in Keep(s) ==> x >= 0;
    R2_members(s);                                             // ◀ R4
    r := [y] + Keep(s);
  }

  // R5 · a ghost out-parameter, `returns (r: T, ghost g: U)`, changes the GOAL LIST: like any
  // out-parameter, every ensures about it must hold on every path, so each path assigns it. It may
  // be assigned compiled values; compiled code may not read it (a resolution error). Here cut is
  // first assigned a default, so turning the step off leaves it assigned and only the ensures
  // fails. A path that assigns it nowhere gets one more error, "out-parameter 'cut' ... might be
  // uninitialized at this return point" (the Put checkpoint in problem.dfy shows it).
  method R5_ghostout(s: seq<int>) returns (r: seq<int>, ghost cut: bool)
    ensures cut == (|s| > 0 && s[0] < 0)
  {
    r := s;
    cut := false;
    if |s| > 0 && s[0] < 0 {
      r := s[1..];
      cut := true;                                             // ◀ R5
    }
  }

  // R6 · a prefix t[..|t| - 1] (drop the last element) and the map operations m - {x} and
  // m[k := v] change the CONTEXT with no step. With Distinct(t), the last element is not in the
  // prefix, the prefix is still distinct, and its members are t's members minus the last one.
  // (A set comprehension over a slice can lack a trigger: assert (set y | y in t[..|t| - 1]) <=
  // (set y | y in t); warns, and warnings fail the checker. Over a plain sequence it is fine.)
  lemma R6_prefix(t: seq<int>, m: map<int, int>, x: int, k: int)
    requires Distinct(t) && |t| > 0 && x in m && k !in m
  {
    // ? assert |t[..|t| - 1]| == |t| - 1;
    // ? assert t[|t| - 1] !in t[..|t| - 1];
    // ? assert Distinct(t[..|t| - 1]);
    // ? assert forall y :: y in t[..|t| - 1] <==> y in t && y != t[|t| - 1];
    // ? assert ((m - {x})[k := 7]).Keys == m.Keys - {x} + {k};
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Keep keeps a list distinct. The hypothesis for s[1..] (R1) gives
  // Distinct(Keep(s[1..])) and its members (R2); when s[0] is kept, it goes in front of
  // Keep(s[1..]), so it must not be a member of it, which the R3 step gives.
  lemma {:induction false} W1_facts(s: seq<int>)
    requires Distinct(s)
    ensures Distinct(Keep(s))
    ensures forall x :: x in Keep(s) <==> x in s && x >= 0
  {
    if |s| > 0 {
      W1_facts(s[1..]);                                        // ◀ W1
      assert s[0] !in s[1..];                                  // ◀ W1
    }
  }

  // W2 · R4 + W1: a record whose list and map must agree. Ok(p): the ids are distinct and are
  // exactly the keys of owner. Dropping the negative ids builds a new record; one lemma call
  // supplies both facts Ok(p') needs. The ghost out-parameter lost (R5) holds exactly the dropped
  // ids: the last ensures fixes it, so lost := {} would fail.
  datatype Pool = Pool(ids: seq<int>, owner: map<int, int>)

  ghost predicate Ok(p: Pool)
  {
    && Distinct(p.ids)
    && (set x | x in p.ids) == p.owner.Keys
  }

  method W2_dropneg(p: Pool) returns (p': Pool, ghost lost: set<int>)
    requires Ok(p)
    ensures Ok(p')
    ensures p'.ids == Keep(p.ids)
    ensures forall x :: x in lost <==> x in p.owner && x < 0
  {
    W1_facts(p.ids);                                           // ◀ W2
    p' := Pool(Keep(p.ids), map x | x in p.owner && x >= 0 :: p.owner[x]);
    lost := p.owner.Keys - p'.owner.Keys;
  }
}
