/* Guide for H162 (LRU inclusion: one more frame never misses more).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H162_lru_inclusion_property/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H162` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pages, no recency list).
Assumed: Dafny basics (`requires`/`ensures`, sequences and slices, ghost predicates as in E046,
lemmas with a recursive call as in E017).
*/
module H162Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Below(s, b): the elements of s that are less than b, in order. It peels off the FIRST element.
  ghost function Below(s: seq<int>, b: int): seq<int>
  {
    if |s| == 0 then [] else (if s[0] < b then [s[0]] else []) + Below(s[1..], b)
  }

  // Uniq(s): no value occurs twice in s.
  ghost predicate Uniq(s: seq<int>)
  {
    forall p, q :: 0 <= p < q < |s| ==> s[p] != s[q]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call at the tail, `L(s[1..], …);`, changes the CONTEXT: it adds the lemma's
  // ensures at the tail (the induction hypothesis). With {:induction false} the verifier knows
  // nothing about smaller arguments until you make that call.
  lemma {:induction false} R1_members(s: seq<int>, b: int)
    ensures forall y :: y in Below(s, b) <==> y in s && y < b
  {
    if |s| > 0 {
      R1_members(s[1..], b);   // ◀ R1
    }
  }

  // R2 · `assert s[0] !in s[1..];` changes the CONTEXT. A filter keeps the head in front of the
  // filtered tail. The call gives that the filtered tail is Uniq and which values it holds; what
  // is missing is that the head is not one of them.
  lemma {:induction false} R2_uniq(s: seq<int>, b: int)
    requires Uniq(s)
    ensures forall y :: y in Below(s, b) <==> y in s && y < b
    ensures Uniq(Below(s, b))
  {
    if |s| > 0 {
      R2_uniq(s[1..], b);
      // ? assert Uniq(s[1..]);
      // ? assert Uniq([s[0]] + Below(s[1..], b));
      assert s[0] !in s[1..];   // ◀ R2
    }
  }

  // R3 · `assert (s + [y])[1..] == s[1..] + [y];` changes the CONTEXT. Below peels the front, but
  // the new element is at the end. Below(s + [y], b) unfolds to s[0] and Below((s + [y])[1..], b);
  // the assert (sequence extensionality) says that this tail is s[1..] + [y], which is where the
  // induction hypothesis speaks.
  lemma {:induction false} R3_append(s: seq<int>, y: int, b: int)
    ensures Below(s + [y], b) == Below(s, b) + (if y < b then [y] else [])
  {
    if |s| > 0 {
      R3_append(s[1..], y, b);
      // ? assert (s + [y])[0] == s[0];
      assert (s + [y])[1..] == s[1..] + [y];   // ◀ R3
    }
  }

  // R4 · `assert s == s[..n] + [s[n]];` changes the CONTEXT. A lemma about `u + [y]` says nothing
  // about s until s is written in that form. The call gives the fact about the text
  // `s[..n] + [s[n]]`; the assert says that this is s. Both lines are needed.
  lemma R4_split(s: seq<int>, n: nat, b: int)
    requires |s| == n + 1 && s[n] >= b
    ensures Below(s, b) == Below(s[..n], b)
  {
    assert s == s[..n] + [s[n]];   // ◀ R4
    // ? assert Below(s[..n] + [s[n]], b) == Below(s[..n], b);
    R3_append(s[..n], s[n], b);    // ◀ R4
  }

  // Two versions of a shelf with 4 places: Put works on the list itself, Tally only counts.
  function Put(s: seq<int>, v: int): seq<int>
  {
    if |s| >= 4 then s else s + [v]
  }
  function Tally(n: nat): nat
  {
    if n == 4 then n else n + 1
  }

  // R5 · a second line in a relation changes the CONTEXT (what is known before the step) and the
  // GOAL LIST (it must be kept too). `n == |s|` is what we want to keep, and it holds at the start.
  // But it also holds of pairs no run reaches, such as |s| == 5, and there one step breaks it. The
  // extra line rules those pairs out. The error shows up at the line you wanted, not at the one
  // that is missing: ask from which pairs the step goes wrong.
  lemma R5_line(s: seq<int>, n: nat, x: int)
    requires n == |s|
    requires |s| <= 4   // ◀ R5
    ensures Tally(n) == |Put(s, x)|
    ensures |Put(s, x)| <= 4
  {
    // ? assert |s| < 4 ==> Tally(n) == |Put(s, x)|;
  }

  // A log with a limit b: Add keeps x when it is below b and refuses it otherwise. Log(t, b, s) is
  // the log after the inputs t, from the log s; Refused(t, b) counts the refused inputs.
  function Add(s: seq<int>, x: int, b: int): seq<int>
  {
    if x < b then s + [x] else s
  }
  function Log(t: seq<int>, b: int, s: seq<int>): seq<int>
  {
    if |t| == 0 then s else Log(t[1..], b, Add(s, t[0], b))
  }
  function Refused(t: seq<int>, b: int): nat
  {
    if |t| == 0 then 0 else (if t[0] < b then 0 else 1) + Refused(t[1..], b)
  }

  // a and c are the logs of the same inputs with limits 10 and 100
  ghost predicate Agree(a: seq<int>, c: seq<int>)
  {
    a == Below(c, 10)
  }

  // R6 · one machine, two parameters, the same inputs. Two calls change the CONTEXT. The step
  // lemma gives that the two NEXT states are related again; that is what the recursive call at
  // those states requires, and the call gives every ensures for the rest of the inputs. The lemma
  // holds for ANY related pair (a, c), because the states change along the run.
  lemma R6_step(a: seq<int>, c: seq<int>, x: int)
    requires Agree(a, c)
    ensures Agree(Add(a, x, 10), Add(c, x, 100))
  {
    R3_append(c, x, 10);   // ◀ R6
  }
  lemma {:induction false} R6_run(t: seq<int>, a: seq<int>, c: seq<int>)
    requires Agree(a, c)
    ensures Log(t, 10, a) == Below(Log(t, 100, c), 10)
    ensures Refused(t, 100) <= Refused(t, 10)
  {
    if |t| > 0 {
      R6_step(a, c, t[0]);   // ◀ R6
      R6_run(t[1..], Add(a, t[0], 10), Add(c, t[0], 100));   // ◀ R6
    }
  }

  // Batches of two: a full batch is thrown away when the next element arrives.
  function Batch(s: seq<int>, v: int): seq<int>
  {
    if |s| == 2 then [v] else s + [v]
  }
  function Batches(t: seq<int>, s: seq<int>): seq<int>
  {
    if |t| == 0 then s else Batches(t[1..], Batch(s, t[0]))
  }

  // one input of a run; the unfolding of Batches, so the body is empty
  lemma OneBatch(t: seq<int>, s: seq<int>, s': seq<int>)
    requires |t| > 0 && Batch(s, t[0]) == s'
    ensures Batches(t, s) == Batches(t[1..], s')
  {
  }

  // R7 · a concrete run, one call per input, changes the CONTEXT. The verifier unfolds a recursive
  // function on a concrete input only a few levels by itself. Each call moves the run one input
  // further, with the next state written out, and the calls chain from t[0..] to the end.
  lemma R7_run() returns (t: seq<int>)
    ensures 7 !in Batches(t, []) && 9 in Batches(t, [])
  {
    t := [5, 6, 7, 8, 9];
    // ? assert Batches(t, []) == [9];
    OneBatch(t[0..], [], [5]); OneBatch(t[1..], [5], [5, 6]);
    OneBatch(t[2..], [5, 6], [7]); OneBatch(t[3..], [7], [7, 8]); OneBatch(t[4..], [7, 8], [9]);   // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R6 used: a statement about runs from the empty log is the run lemma at that one pair.
  // Agree([], []) holds with no step. An induction on t stated here, at [], would have nothing to
  // say about the rest of the run, which starts at Add([], t[0], b).
  lemma {:induction false} W1_from_empty(t: seq<int>)
    ensures Log(t, 10, []) == Below(Log(t, 100, []), 10)
  {
    // ? assert Agree([], []);
    // ? assert |t| > 0 ==> Log(t, 10, []) == Log(t[1..], 10, Add([], t[0], 10));
    R6_run(t, [], []);   // ◀ W1
  }
}
