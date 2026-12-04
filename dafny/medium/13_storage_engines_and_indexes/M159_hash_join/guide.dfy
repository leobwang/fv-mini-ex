/* Guide for M159 (Hash join: build on S, probe with R).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M159_hash_join/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M159` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (room visits, not rows).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, datatypes, maps).
*/
module M159Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A visitor log: Visit(room, mins) says someone spent mins minutes in a room. Like the exercise's
  // functions, the three below are defined from the FRONT: the first visit, then the rest.
  //   MinsIn(log, r)   the minutes of the visits to room r, in log order (a list)
  //   TimeIn(log, r)   the same minutes, added up directly
  //   VisitsTo(log, r) how many visits room r got
  // Sum adds up a list, also from the front. Or0(m, k) is m[k], or 0 for a key m lacks.
  datatype Visit = Visit(room: int, mins: int)

  ghost function MinsIn(log: seq<Visit>, r: int): seq<int> {
    if |log| == 0 then []
    else (if log[0].room == r then [log[0].mins] else []) + MinsIn(log[1..], r)
  }

  ghost function TimeIn(log: seq<Visit>, r: int): int {
    if |log| == 0 then 0
    else (if log[0].room == r then log[0].mins else 0) + TimeIn(log[1..], r)
  }

  ghost function VisitsTo(log: seq<Visit>, r: int): nat {
    if |log| == 0 then 0
    else (if log[0].room == r then 1 else 0) + VisitsTo(log[1..], r)
  }

  function Sum(xs: seq<int>): int {
    if |xs| == 0 then 0 else xs[0] + Sum(xs[1..])
  }

  function Or0(m: map<int, nat>, k: int): nat {
    if k in m then m[k] else 0
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `L(log[1..], r);` changes the CONTEXT: L's ensures at the rest of
  // the list becomes known. That is the induction hypothesis. With {:induction false} Dafny does
  // not do this by itself, so without the call the verifier knows nothing about the rest: it can
  // unfold MinsIn(log, r) one level, but not bound MinsIn(log[1..], r).
  lemma {:induction false} R1_len(log: seq<Visit>, r: int)
    ensures |MinsIn(log, r)| <= |log|
  {
    if |log| > 0 {
      // ? assert |MinsIn(log[1..], r)| <= |log[1..]|;
      R1_len(log[1..], r);                                   // ◀ R1
    }
  }

  // R2 · `assert [] + t == t;` changes the CONTEXT. Dafny proves a sequence equation when you ask
  // (element by element), but it does not rewrite inside a function call by itself: Sum([] + t)
  // and Sum(t) are different terms to it. Once the equation is asserted, every function of one
  // side is the same function of the other.
  lemma R2_empty_front(t: seq<int>)
    ensures Sum([] + t) == Sum(t)
  {
    // ? assert Sum([] + t) == Sum(t);
    assert [] + t == t;                                      // ◀ R2
  }

  // R3 · `invariant acc + F(xs[i..]) == F(xs)` changes the GOAL LIST. For F defined from the
  // front, a forward loop says what is LEFT: the result so far, combined with F of the part not
  // read yet, is the whole answer. F(xs[i..]) unfolds by itself to xs[i] and F(xs[i + 1..]), so
  // one pass keeps it with no step. At i = 0 it is F(xs); after the loop xs[|xs|..] is empty.
  // The prefix form acc == F(xs[..i]) is true but not kept: F(xs[..i + 1]) does not unfold at
  // the back.
  method R3_total(xs: seq<int>) returns (acc: int)
    ensures acc == Sum(xs)
  {
    acc := 0;
    for i := 0 to |xs|
      invariant acc + Sum(xs[i..]) == Sum(xs)                // ◀ R3
      // ? invariant acc == Sum(xs[..i])
    {
      // ? assert Sum(xs[i..]) == xs[i] + Sum(xs[i + 1..]);
      acc := acc + xs[i];
    }
  }

  // R4 · `m[k := v]` with a lookup that has a default (`Or0`) changes the CONTEXT, with no step:
  // afterwards k is a key with value v, and every other key keeps its lookup. A default lookup
  // never needs `k in m`, so it can sit in a `forall q ::` over EVERY key. Nothing is known about
  // the old value at k.
  method R4_bump(m: map<int, nat>, k: int) returns (m2: map<int, nat>)
  {
    m2 := m[k := Or0(m, k) + 1];
    // ? assert k in m2;
    // ? assert Or0(m2, k) == Or0(m, k) + 1;
    // ? assert forall q :: q != k ==> Or0(m2, q) == Or0(m, q);
    // ? assert Or0(m, k) == 0;
  }

  // R5 · a lemma call on a `ghost` parameter changes the CONTEXT. Code may not read a ghost
  // parameter (log below), but specs and lemma calls may: the call is ghost code too. Here b is
  // known to be MinsIn(log, r), and only the lemma call brings in a bound on its length.
  method R5_ghost(ghost log: seq<Visit>, r: int, b: seq<int>) returns (n: int)
    requires b == MinsIn(log, r)
    ensures n <= |log|
  {
    R1_len(log, r);                                          // ◀ R5
    n := |b|;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: adding up room r's list gives its total time. Induction on the log (R1). When
  // the first visit is to room r, no step: the list is [mins] + the rest, and Sum unfolds. When it
  // is not, the list is [] + the rest: assert that the two lists are equal (R2), so Sum of one is
  // Sum of the other.
  lemma {:induction false} W1_time(log: seq<Visit>, r: int)
    ensures Sum(MinsIn(log, r)) == TimeIn(log, r)
  {
    if |log| > 0 {
      W1_time(log[1..], r);                                  // ◀ W1
      if log[0].room != r {
        assert MinsIn(log, r) == MinsIn(log[1..], r);        // ◀ W1
      }
    }
  }

  // W2 · R3 + R4: count the visits to every room in one pass, in a map. The invariant is over
  // every room (R4) and says what is left (R3): the count so far, plus the visits still to read,
  // is the whole count.
  method W2_count(log: seq<Visit>) returns (cnt: map<int, nat>)
    ensures forall r :: Or0(cnt, r) == VisitsTo(log, r)
  {
    cnt := map[];
    for j := 0 to |log|
      invariant forall r :: Or0(cnt, r) + VisitsTo(log[j..], r) == VisitsTo(log, r)   // ◀ W2
      // ? invariant forall r :: Or0(cnt, r) == VisitsTo(log[..j], r)
    {
      cnt := cnt[log[j].room := Or0(cnt, log[j].room) + 1];
    }
  }
}
