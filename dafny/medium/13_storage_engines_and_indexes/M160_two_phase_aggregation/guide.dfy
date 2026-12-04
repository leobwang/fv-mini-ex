/* Guide for M160 (Two-phase GROUP BY with AVG partials).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M160_two_phase_aggregation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M160` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (badges, not rows).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, `if` in a lemma body, sequences and
slices, maps and `k in m`, recursive ghost functions).
*/
module M160Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An office door logs badge numbers: a log is a seq<int>, one entry per swipe.
  //   Total(s)      = the sum of a list of amounts (a till roll);
  //   Swipes(s, b)  = how many times badge b appears in log s;
  //   Seen(s)       = the badges that appear in s.
  // Like the exercise's SumCount, both recursive functions peel off the LAST element.
  ghost function Total(s: seq<int>): int
  { if |s| == 0 then 0 else Total(s[..|s| - 1]) + s[|s| - 1] }

  ghost function Swipes(s: seq<int>, b: int): nat
  { if |s| == 0 then 0 else Swipes(s[..|s| - 1], b) + (if s[|s| - 1] == b then 1 else 0) }

  ghost function Seen(s: seq<int>): set<int> { set b | b in s }

  // ==== Part R ===============================================================================

  // R1 · `map k | k in a.Keys + b.Keys :: …` changes the CONTEXT: the result's keys are the union
  // (known with no step), and its value at k is the expression at k. Reading a[k] needs `k in a`
  // to be known there, so a side that may lack k is read with a default:
  // `if k in a then a[k] else 0`. So per-case ensures on such a function (k in a only, in b
  // only, in both) need no step: the last three probes. Visits adds two doors' swipe counts per
  // badge.
  function Visits(a: map<int, nat>, b: map<int, nat>): map<int, nat>
  {
    map k | k in a.Keys + b.Keys :: (if k in a then a[k] else 0) + (if k in b then b[k] else 0)
  }

  lemma R1_union(a: map<int, nat>, b: map<int, nat>, k: int)
  {
    // ? var bad := map j | j in a.Keys + b.Keys :: a[j] + b[j];
    // ? assert Visits(a, b).Keys == a.Keys + b.Keys;
    // ? assert k in a && k !in b ==> Visits(a, b)[k] == a[k];
    // ? assert k in a && k in b ==> Visits(a, b)[k] == a[k] + b[k];
  }

  // R2 · induction on the RIGHT operand of a + b, for a function that peels the last element.
  // `if |b| == 0 … else …` changes the GOAL LIST: the ensures is proved once per branch. Two
  // asserts change the CONTEXT: `a + b == a` (when b is empty) and "a + b without its last
  // element is a + b[..|b| - 1]" (otherwise); the verifier sees neither by itself, and only after
  // the second does Total(a + b) unfold one element. The call on b[..|b| - 1] adds the induction
  // hypothesis. A call on b itself is rejected: it would not terminate.
  lemma {:induction false} R2_total_concat(a: seq<int>, b: seq<int>)
    ensures Total(a + b) == Total(a) + Total(b)
  {
    if |b| == 0 {
      assert a + b == a;                                       // ◀ R2
    } else {
      // ? assert Total(a + b) == Total(a + b[..|b| - 1]) + b[|b| - 1];
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];       // ◀ R2
      R2_total_concat(a, b[..|b| - 1]);                        // ◀ R2
      // ? R2_total_concat(a, b);
    }
  }

  // R3 · automatic induction changes the CONTEXT. A lemma WITHOUT {:induction false} gets
  // Dafny's own induction: its ensures at smaller arguments is assumed, so a simple fact such as
  // "a badge that never swiped has 0 swipes" verifies with an empty body (the probe lemma below).
  // With {:induction false}, as here, you write the call yourself.
  lemma {:induction false} R3_unseen(s: seq<int>, b: int)
    requires b !in s
    ensures Swipes(s, b) == 0
  {
    if |s| > 0 {
      // ? assert b !in s[..|s| - 1];
      R3_unseen(s[..|s| - 1], b);                              // ◀ R3
    }
  }
  // ? lemma R3_auto(s: seq<int>, b: int) requires b !in s ensures Swipes(s, b) == 0 { }

  // R4 · `forall k | k in K ensures m1[k] == m2[k] { L(k); }` changes the GOAL. Two maps are
  // equal when they have the same keys and the same value at every key. The keys of two
  // comprehensions are usually known with no step; the values need a lemma per key. The forall
  // statement proves its ensures for every k in K (its body may call lemmas on k), and then the
  // map equality follows. Here: every till roll m[k] gets the same extra amounts e.
  ghost function Takings(m: map<int, seq<int>>): map<int, int>
  { map k | k in m :: Total(m[k]) }

  ghost function Extend(m: map<int, seq<int>>, e: seq<int>): map<int, seq<int>>
  { map k | k in m :: m[k] + e }

  ghost function Bump(t: map<int, int>, d: int): map<int, int>
  { map k | k in t :: t[k] + d }

  lemma R4_extend(m: map<int, seq<int>>, e: seq<int>)
    ensures Takings(Extend(m, e)) == Bump(Takings(m), Total(e))
  {
    // ? assert Takings(Extend(m, e)).Keys == Bump(Takings(m), Total(e)).Keys;
    forall k | k in m ensures Takings(Extend(m, e))[k] == Bump(Takings(m), Total(e))[k] { R2_total_concat(m[k], e); }   // ◀ R4
  }

  // R5 · `ensures exists a, b :: P(a, b)` is proved by a witness: `assert P(w1, w2);` changes the
  // GOAL LIST, since the exists is then known for that witness. P is a named ghost predicate, so
  // the exists has a trigger. Before the assert, the facts the verifier cannot work out about
  // the concrete values come from lemma calls: here Total([1, 2] + [-3]) from R2.
  ghost predicate Cancels(a: seq<int>, b: seq<int>)
  { Total(a) > 0 && Total(b) < 0 && Total(a + b) == 0 }

  lemma R5_witness()
    ensures exists a, b :: Cancels(a, b)
  {
    var a := [1, 2];
    var b := [-3];
    R2_total_concat(a, b);                                    // ◀ R5
    assert Cancels(a, b);                                     // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: counting swipes over more badges than were seen only adds zero entries. The
  // forall runs over the key union; a badge outside Seen(s) needs R3's lemma, a seen one nothing.
  ghost function Over(s: seq<int>, keys: set<int>): map<int, nat>
  { map x | x in keys :: Swipes(s, x) }

  lemma W1_more_badges(s: seq<int>, extra: set<int>)
    ensures Over(s, Seen(s) + extra) == Over(s, Seen(s)) + map x | x in extra - Seen(s) :: 0
  {
    forall x | x in Seen(s) + extra
      ensures Over(s, Seen(s) + extra)[x] == (Over(s, Seen(s)) + map x | x in extra - Seen(s) :: 0)[x]
    {
      if x !in Seen(s) { R3_unseen(s, x); }                   // ◀ W1
    }
  }
}
