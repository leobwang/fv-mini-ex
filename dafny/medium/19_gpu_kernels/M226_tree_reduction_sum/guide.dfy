/* Guide for M226 (Shared-memory tree reduction equals the sum).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M226_tree_reduction_sum/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M226` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a pedometer's daily step counts (no Sum, no RedStep, no Run).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, sequences and slices, recursive functions).
*/
module M226Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A pedometer logs the steps walked on each day: days[i] is day i's count. Total(days) is the
  // number of steps over all the days. Like most recursive spec functions on sequences it peels
  // off the LAST element, as the exercise's Sum does.
  const WEEK: int := 7

  function Total(days: seq<int>): int {
    if |days| == 0 then 0 else Total(days[..|days| - 1]) + days[|days| - 1]
  }

  // A talent show: in each round the first r people of the line go through to the next round,
  // and r halves, until r = 0. Cut(line, r) is the line that is left.
  function Cut(line: seq<int>, r: int): seq<int>
    requires 0 <= r <= |line|
    decreases r
  {
    if r == 0 then line else Cut(line[..r], r / 2)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];` changes the CONTEXT. Total(a + b)
  // unfolds by itself to Total((a + b)[..|a + b| - 1]) plus the last day, but that prefix is a
  // different term from a + b[..|b| - 1], which is what a fact about appends talks about. The
  // assert compares the two element by element (extensionality); afterwards Total of one is
  // Total of the other.
  lemma R1_unfold_append(a: seq<int>, b: seq<int>)
    requires |b| > 0
    ensures Total(a + b) == Total(a + b[..|b| - 1]) + b[|b| - 1]
  {
    // ? assert Total(a + b) == Total((a + b)[..|a + b| - 1]) + b[|b| - 1];
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];   // ◀ R1
  }

  // R2 · `{:induction false}` plus a recursive call on shorter sequences changes the CONTEXT.
  // With the attribute, the lemma's own ensures at smaller arguments is known only where the body
  // calls it: the call is the induction hypothesis. Here: if each day's count is the morning
  // walk plus the evening walk, the total is the morning total plus the evening total. The
  // call's requires on the three prefixes holds by itself.
  lemma {:induction false} R2_pairwise(day: seq<int>, am: seq<int>, pm: seq<int>)
    requires |day| == |am| == |pm|
    requires forall i :: 0 <= i < |day| ==> day[i] == am[i] + pm[i]
    ensures Total(day) == Total(am) + Total(pm)
    decreases |day|
  {
    if |day| > 0 {
      var n := |day| - 1;
      // ? assert forall i :: 0 <= i < n ==> day[..n][i] == am[..n][i] + pm[..n][i];
      R2_pairwise(day[..n], am[..n], pm[..n]);   // ◀ R2
    }
  }

  // R3 · `assert v[..2 * k] == v[..k] + v[k..2 * k];` changes the CONTEXT. A fact about an
  // append (Total(a + b)) applies to a slice only once the slice is known to BE that append.
  // The assert proves it element by element; afterwards the two terms are interchangeable.
  lemma R3_split(v: seq<int>, k: int)
    requires 0 <= k && 2 * k <= |v|
    ensures Total(v[..2 * k]) == Total(v[..k] + v[k..2 * k])
  {
    // ? assert Total(v[..2 * k]) == Total(v[..k]) + Total(v[k..2 * k]);
    assert v[..2 * k] == v[..k] + v[k..2 * k];   // ◀ R3
  }

  // R4 · induction on a halving parameter, `requires r in {1, 2, 4, 8, 16, 32, 64}` with
  // `decreases r` and a recursive call at r / 2, changes the CONTEXT. The call is the induction
  // hypothesis for the next round, on the line that round leaves. That r / 2 is again in the
  // set, that Cut unfolds one round, and the last case r = 1 all need no step. Here: the
  // winner of the show is whoever stood first.
  lemma {:induction false} R4_halving(line: seq<int>, r: int)
    requires r in {1, 2, 4, 8, 16, 32, 64} && r <= |line|
    ensures Cut(line, r) == line[..1]
    decreases r
  {
    if r > 1 {
      // ? assert r / 2 in {1, 2, 4, 8, 16, 32};
      // ? assert Cut(line, r) == Cut(line[..r], r / 2);
      // ? assert Cut(line[..r], r / 2) == line[..r][..1];
      R4_halving(line[..r], r / 2);   // ◀ R4
    }
  }

  // R5 · `assert v[..WEEK] == v;` changes the CONTEXT. A whole-length slice equals the sequence,
  // but Total(v[..WEEK]) and Total(v) are different terms until the assert compares the two
  // sequences element by element.
  lemma R5_whole(v: seq<int>)
    requires |v| == WEEK
    ensures Total(v[..WEEK]) == Total(v)
  {
    // ? assert |v[..WEEK]| == |v|;
    assert v[..WEEK] == v;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the steps of two logs one after the other add up. Induction on the second log:
  // when it is empty, a + b is a (one extensionality step); otherwise unfold the last day (R1)
  // and call the lemma on the shorter second log (R2).
  lemma {:induction false} W1_append(a: seq<int>, b: seq<int>)
    ensures Total(a + b) == Total(a) + Total(b)
    decreases |b|
  {
    if |b| == 0 {
      assert a + b == a;   // ◀ W1
    } else {
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];   // ◀ W1
      W1_append(a, b[..|b| - 1]);   // ◀ W1
    }
  }

  // W2 · R2 + R3 + W1: two shifts folded into one. The log v holds a morning shift v[..k] and an
  // evening shift v[k..2 * k]; x[i] is day i's two shifts added. Then x's total is the total of
  // both shifts: R2 on the three logs, R3 to see v[..2 * k] as the two shifts appended, W1 to add.
  lemma W2_two_shifts(x: seq<int>, v: seq<int>, k: int)
    requires 0 <= k && 2 * k <= |v| && |x| == k
    requires forall i :: 0 <= i < k ==> x[i] == v[i] + v[k + i]
    ensures Total(x) == Total(v[..2 * k])
  {
    R2_pairwise(x, v[..k], v[k..2 * k]);   // ◀ W2
    // ? assert Total(x) == Total(v[..k]) + Total(v[k..2 * k]);
    assert v[..2 * k] == v[..k] + v[k..2 * k];   // ◀ W2
    W1_append(v[..k], v[k..2 * k]);   // ◀ W2
  }
}
