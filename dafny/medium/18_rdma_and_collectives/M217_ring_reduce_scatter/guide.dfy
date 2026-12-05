/* Guide for M217 (Ring reduce-scatter).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M217_ring_reduce_scatter/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M217` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (cups and a round table, not
nodes and chunks).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences, `forall` and recursion).
*/
module M217Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bucket brigade: cups in a row, c[j] the water in cup j. Pour(c, r) is round r: cup r + 1
  // gets cup r's water added, every other cup stays. Brigade(c, k) is the cups after rounds
  // 0 .. k - 1, defined by recursion on the number of rounds. Total(c, k) = c[0] + ... + c[k].
  function Pour(c: seq<int>, r: int): seq<int>
    requires 0 <= r < |c| - 1
  {
    seq(|c|, j requires 0 <= j < |c| => if j == r + 1 then c[j] + c[r] else c[j])
  }

  function Brigade(c: seq<int>, k: int): seq<int>
    requires 0 <= k < |c|
    ensures |Brigade(c, k)| == |c|
  {
    if k == 0 then c else Pour(Brigade(c, k - 1), k - 1)
  }

  ghost function Total(c: seq<int>, k: int): int
    requires 0 <= k < |c|
  {
    if k == 0 then c[0] else Total(c, k - 1) + c[k]
  }

  // A dial with hours 0 .. n - 1. Ahead(h, k, n) is k hours forward from h, Behind(h, k, n) k hours
  // back, each wrapped round by one `if` instead of `%`.
  function Ahead(h: int, k: int, n: int): int
    requires 0 <= h < n && 0 <= k < n
  {
    if h + k >= n then h + k - n else h + k
  }

  function Behind(h: int, k: int, n: int): int
    requires 0 <= h < n && 0 <= k < n
  {
    if h < k then h + n - k else h - k
  }

  // A round table: c[h] is the coins at seat h, and in every round each seat takes the coins of
  // the seat one place Behind it, all seats at once. Spin(c, k) is the table after k rounds.
  function Spin(c: seq<int>, k: int): seq<int>
    requires 2 <= |c| && 0 <= k
    ensures |Spin(c, k)| == |c|
  {
    if k == 0 then c
    else seq(|c|, h requires 0 <= h < |c| => Spin(c, k - 1)[Behind(h, 1, |c|)])
  }

  // ==== Part R ===============================================================================

  // R1 · a function over rounds (recursion on k, each round a `seq(n, j => …)`) changes the
  // CONTEXT: on a symbolic k > 0 the verifier unfolds Brigade(c, k) one level by itself, and it
  // knows every element of the comprehension. It does NOT unfold all k levels: a fact that needs
  // every earlier round (cup k holds a total) needs an induction.
  lemma R1_unfold(c: seq<int>, k: int)
    requires 0 < k < |c|
  {
    // ? assert Brigade(c, k) == Pour(Brigade(c, k - 1), k - 1);
    // ? assert Brigade(c, k)[k] == Brigade(c, k - 1)[k] + Brigade(c, k - 1)[k - 1];
    // ? assert Brigade(c, k)[k] == c[k] + Total(c, k - 1);
  }

  // R2 · `{:induction false}` plus a recursive call `L(c, k - 1, t);` changes the CONTEXT. With
  // {:induction false} Dafny assumes nothing about smaller k by itself; the call is the induction
  // hypothesis: L's ensures at k - 1 becomes known. Here: a cup that no round has reached yet
  // (t > k) still holds its own water.
  lemma {:induction false} R2_untouched(c: seq<int>, k: int, t: int)
    requires 0 <= k < t < |c|
    ensures Brigade(c, k)[t] == c[t]
  {
    if k > 0 {
      R2_untouched(c, k - 1, t);              // ◀ R2
    }
  }

  // R3 · a second `ensures` that strengthens the induction hypothesis changes the GOAL LIST (one
  // more thing to prove) and, at the recursive call, the CONTEXT (one more thing known at k - 1).
  // "Cup k holds Total(c, k)" alone is not inductive: round k - 1 adds cup k - 1 into cup k, and
  // the hypothesis says nothing about what cup k held before. The second clause says it was
  // still untouched.
  lemma {:induction false} R3_strengthen(c: seq<int>, k: int)
    requires 0 <= k < |c|
    ensures Brigade(c, k)[k] == Total(c, k)
    ensures forall t :: k < t < |c| ==> Brigade(c, k)[t] == c[t]   // ◀ R3
  {
    if k > 0 {
      R3_strengthen(c, k - 1);
    }
  }

  // R4 · index helpers with one `if` (Ahead, Behind) change the CONTEXT: a non-recursive
  // function's body is known wherever it is applied, and these bodies are linear arithmetic with
  // one case split, so facts that combine them (one step back then k - 1 more is k back; n - 1 back
  // is 1 forward; different offsets give different hours) are known with no step. What is not
  // known is a formula that ignores the wrap-around.
  lemma R4_dial(h: int, k: int, n: int)
    requires 0 <= h < n && 0 < k < n
  {
    // ? assert Behind(Behind(h, 1, n), k - 1, n) == Behind(h, k, n);
    // ? assert Behind(h, n - 1, n) == Ahead(h, 1, n);
    // ? assert forall t :: 0 <= t < n && t != k ==> Behind(h, t, n) != Behind(h, k, n);
    // ? assert Behind(h, k, n) == h - k;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4 on a round table: after k rounds seat h holds the coins seat Behind(h, k) started
  // with. Round k gives seat h what its neighbour Behind(h, 1) held after k - 1 rounds, so the
  // induction hypothesis is needed at THAT seat, not at h. This lemma speaks about one seat h, and
  // its step is the recursive call at the neighbour. The first call, on h itself, is what a
  // one-seat induction writes: it stays in, and on its own it does not prove the ensures. (The
  // other way to reach the neighbour: a `forall h` in the ensures, so one call at k - 1 covers
  // every seat.)
  lemma {:induction false} W1_spin(c: seq<int>, k: int, h: int)
    requires 2 <= |c| && 0 <= k < |c| && 0 <= h < |c|
    ensures Spin(c, k)[h] == c[Behind(h, k, |c|)]
  {
    if k > 0 {
      W1_spin(c, k - 1, h);                   // the same seat: not what round k reads
      W1_spin(c, k - 1, Behind(h, 1, |c|));   // ◀ W1
    }
  }

  // W2 · R3 at the last round: the strengthened lemma, called once at k = |c| - 1, gives the fact
  // about the end of the brigade. The second clause is simply not needed there.
  lemma W2_last_cup(c: seq<int>)
    requires 1 <= |c|
    ensures Brigade(c, |c| - 1)[|c| - 1] == Total(c, |c| - 1)
  {
    R3_strengthen(c, |c| - 1);               // ◀ W2
  }
}
