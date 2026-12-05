/* Guide for M222 (Ring all-reduce = reduce-scatter + all-gather).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M222_ring_allreduce/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M222` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (posts on a circular track and
a table of seats with stamped slots, not nodes and chunks).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences, `forall`, recursion), and the
constructs of M217 (ring reduce-scatter): a function over rounds built from
`seq(n, j => …)`, induction on a round count with `{:induction false}`, a two-clause induction
hypothesis about every position at once, and one-`if` wrap-around helpers.
*/
module M222Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A dial with hours 0 .. n - 1. Ahead(h, k, n) is k hours forward from h, Behind(h, k, n) k
  // hours back, each wrapped round by one `if` instead of `%`.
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

  // Posts 0 .. |p| - 1 on a straight track, p[j] the points at post j. Upto(p, d) is the points
  // on the first d posts, p[0] + ... + p[d - 1]; it peels off the LAST post.
  ghost function Upto(p: seq<int>, d: int): int
    requires 0 <= d <= |p|
  {
    if d == 0 then 0 else Upto(p, d - 1) + p[d - 1]
  }

  // Wraps(h, k, n): walking k hours back from hour h, one hour at a time, how many times the walk
  // steps from hour 0 to hour n - 1. The recursive call moves h (back, so possibly UP from 0 to
  // n - 1) and lowers k, so the measure is k alone.
  function Wraps(h: int, k: int, n: int): int
    requires 0 <= h < n && 0 <= k < n
    decreases k
  {
    if k == 0 then 0 else (if h == 0 then 1 else 0) + Wraps(Behind(h, 1, n), k - 1, n)
  }

  // A circular track: Lap(p, h, k) is the points on the k + 1 posts h, Ahead(h, 1), ..., Ahead(h, k),
  // going forward round the circle.
  ghost function Lap(p: seq<int>, h: int, k: int): int
    requires 0 <= h < |p| && 0 <= k < |p|
    decreases k
  {
    if k == 0 then p[h] else p[h] + Lap(p, Ahead(h, 1, |p|), k - 1)
  }

  // A table of n seats with n slots each: b[h][c] is slot c of seat h. Stamp(b, n, k) is round k:
  // every seat h at once writes the round number k into its slot Behind(h, k); every other slot
  // stays. It is a nested comprehension, like one step of a protocol over n nodes. Stamps(b, n, k)
  // is the table after rounds 0 .. k - 1.
  predicate Table(b: seq<seq<int>>, n: int)
  {
    |b| == n && forall h :: 0 <= h < n ==> |b[h]| == n
  }

  function Stamp(b: seq<seq<int>>, n: int, k: int): seq<seq<int>>
    requires Table(b, n) && 0 <= k < n
    ensures Table(Stamp(b, n, k), n)
  {
    seq(n, h requires 0 <= h < n =>
      seq(n, c requires 0 <= c < n => if c == Behind(h, k, n) then k else b[h][c]))
  }

  function Stamps(b: seq<seq<int>>, n: int, k: int): seq<seq<int>>
    requires Table(b, n) && 0 <= k <= n
    ensures Table(Stamps(b, n, k), n)
  {
    if k == 0 then b else Stamp(Stamps(b, n, k - 1), n, k - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases k` changes the GOAL LIST: every recursive call must lower k (and only k). With
  // no `decreases`, the measure is all the parameters in order, and a call that moves h back
  // from 0 to n - 1 raises the first one that changes, so termination fails, even though k goes
  // down.
  lemma {:induction false} R1_bound(h: int, k: int, n: int)
    requires 0 <= h < n && 0 <= k < n
    decreases k                                // ◀ R1
    ensures 0 <= Wraps(h, k, n) <= k
  {
    if k > 0 {
      R1_bound(Behind(h, 1, n), k - 1, n);
    }
  }

  // R2 · two `ensures A ==> P` clauses, one per case, change the GOAL LIST (each is proved under
  // its own case) and, at the recursive call, the CONTEXT: both clauses are known at the smaller
  // arguments, so one case may lean on the other. A walk that has not reached hour 0 (k <= h)
  // never wraps; one that has (h < k) wraps once. At h == 0 the walk wraps now and continues from
  // n - 1 with k - 1 <= n - 1 steps left, so the second clause needs the FIRST one at the call.
  lemma {:induction false} R2_once(h: int, k: int, n: int)
    requires 0 <= h < n && 0 <= k < n
    decreases k
    ensures k <= h ==> Wraps(h, k, n) == 0     // ◀ R2
    ensures h < k ==> Wraps(h, k, n) == 1
  {
    if k > 0 {
      R2_once(Behind(h, 1, n), k - 1, n);
    }
  }

  // R3 · a range sum written as a difference of prefix sums, Upto(p, hi) - Upto(p, lo), changes
  // the CONTEXT: one or two posts at the top unfold by themselves, and gluing two adjacent ranges
  // is plain linear arithmetic, with no split lemma. A range that has to be counted post by post
  // still needs an induction.
  lemma R3_ranges(p: seq<int>, lo: int, m: int, hi: int)
    requires 0 <= lo <= m <= hi <= |p| && hi >= 2
  {
    // ? assert Upto(p, hi) - Upto(p, hi - 1) == p[hi - 1];
    // ? assert Upto(p, hi) - Upto(p, hi - 2) == p[hi - 2] + p[hi - 1];
    // ? assert (Upto(p, m) - Upto(p, lo)) + (Upto(p, hi) - Upto(p, m)) == Upto(p, hi) - Upto(p, lo);
    // ? assert Upto(p, hi) - Upto(p, 0) == Upto(p, hi);
    // ? assert Upto(p, hi) - Upto(p, lo) >= 0;
  }

  // R4 · in a nested comprehension, an `assert` that names the cell being written changes the
  // CONTEXT. Stamp's inner condition `c == Behind(h, k, n)` is evaluated only on terms already in
  // the proof, and the verifier does not produce Behind(h, k, n) for your h by itself: it cannot
  // tell whether slot Ahead(h, 1) was the one stamped. Asserting that the slot you read differs
  // from the stamped one puts the term in; afterwards the slot is known to be unchanged.
  lemma R4_other_slot(b: seq<seq<int>>, n: int, k: int, h: int)
    requires 2 <= n && Table(b, n) && 0 <= k < n - 1 && 0 <= h < n
    ensures Stamp(b, n, k)[h][Ahead(h, 1, n)] == b[h][Ahead(h, 1, n)]
  {
    // ? assert Stamp(b, n, k)[h][Ahead(h, 1, n)] == b[h][Ahead(h, 1, n)];
    assert Ahead(h, 1, n) != Behind(h, k, n);   // ◀ R4
  }

  // R5 · `forall h | R(h) { L(h); }` changes the CONTEXT: a lemma about one h becomes a fact about
  // every h, `forall h :: R(h) ==> (L's ensures at h)`. That is how the result of one lemma is
  // handed, for every position at once, to a lemma whose `requires` is a `forall`.
  lemma R5_every(k: int, n: int)
    requires 0 <= k < n
    ensures forall h :: 0 <= h < k ==> Wraps(h, k, n) == 1
  {
    forall h | 0 <= h < n {
      R2_once(h, k, n);                        // ◀ R5
    }
  }

  // R6 · an `assert` that a computed index equals your target changes the CONTEXT. A fact
  // `forall t :: … ==> P(Behind(h, t, n))` is used only at terms Behind(h, t, n) already in the
  // proof. To get P(x) for a given hour x, name the offset that reaches x, Behind(h, x, n), and
  // assert Behind(h, Behind(h, x, n), n) == x: the term is now in the proof, and it is x.
  lemma R6_reach(h: int, x: int, n: int, a: seq<int>)
    requires 0 <= h < n && 0 <= x < n && |a| == n
    requires forall t :: 0 <= t < n ==> a[Behind(h, t, n)] == 7
    ensures a[x] == 7
  {
    // ? assert a[x] == 7;
    assert Behind(h, Behind(h, x, n), n) == x;   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a lap of the circular track, all |p| posts from any start h, is the whole
  // track. The window is split by cases: it stays below |p| (one range), or it wraps (the posts
  // from h to the end, plus the posts from 0). At h == |p| - 1 the next post is 0 and the rest of
  // the window does not wrap, so the wrapping clause leans on the other one (R2).
  lemma {:induction false} W1_window(p: seq<int>, h: int, k: int)
    requires 0 <= h < |p| && 0 <= k < |p|
    decreases k                                                                     // ◀ W1
    ensures h + k < |p| ==> Lap(p, h, k) == Upto(p, h + k + 1) - Upto(p, h)          // ◀ W1
    ensures |p| <= h + k ==> Lap(p, h, k) == Upto(p, |p|) - Upto(p, h) + Upto(p, h + k + 1 - |p|)
  {
    if k > 0 {
      W1_window(p, Ahead(h, 1, |p|), k - 1);                                       // ◀ W1
    }
  }

  lemma W1_full_lap(p: seq<int>, h: int)
    requires 0 <= h < |p|
    ensures Lap(p, h, |p| - 1) == Upto(p, |p|)
  {
    W1_window(p, h, |p| - 1);                                                       // ◀ W1
  }

  // W2 · R4 + R6 with an induction over rounds: after k rounds, seat h's slot Behind(h, t) holds t
  // for every t < k. The induction step reads slot Behind(h, t) of the table after round k - 1:
  // the slot just stamped (t == k - 1) needs nothing, an older one must be shown different from
  // the slot round k - 1 stamped (R4). After all n rounds, slot x of seat h was stamped in round
  // Behind(h, x), and R6 names that round.
  lemma {:induction false} W2_stamped(b: seq<seq<int>>, n: int, k: int)
    requires 2 <= n && Table(b, n) && 0 <= k <= n
    ensures forall h, t :: 0 <= h < n && 0 <= t < k ==> Stamps(b, n, k)[h][Behind(h, t, n)] == t
  {
    if k > 0 {
      W2_stamped(b, n, k - 1);
      forall h, t | 0 <= h < n && 0 <= t < k
        ensures Stamps(b, n, k)[h][Behind(h, t, n)] == t
      {
        if t < k - 1 {
          assert Behind(h, t, n) != Behind(h, k - 1, n);                          // ◀ W2
        }
      }
    }
  }

  lemma W2_every_slot(b: seq<seq<int>>, n: int, h: int, x: int)
    requires 2 <= n && Table(b, n) && 0 <= h < n && 0 <= x < n
    ensures Stamps(b, n, n)[h][x] == Behind(h, x, n)
  {
    W2_stamped(b, n, n);                                                            // ◀ W2
    // ? assert Stamps(b, n, n)[h][x] == Behind(h, x, n);
    assert Behind(h, Behind(h, x, n), n) == x;                                      // ◀ W2
  }
}
