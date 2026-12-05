/* Guide for M227 (Hillis-Steele inclusive scan).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M227_hillis_steele_scan/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M227` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a rain gauge (no sums, no BLOCK, no HSStep or Run).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, recursive functions, sequences, `forall`
in specs, the seq comprehension `seq(n, i => e)`).
*/
module M227Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A rain gauge read once a day for DAYS = 30 days: r[i] is the rain on day i, in mm.
  // Rained(r, lo, hi): it rained (r[i] > 0) on some day lo .. hi - 1; false when lo == hi.
  // RainedSplit cuts a range of days in two. Dafny proves it by automatic induction, so its body
  // is empty.
  // Spread(w, k) is one round of a phone tree over the days: day i (i >= k) also learns what day
  // i - k knew. It is one seq comprehension, and every day reads w as it was before the round.
  // Rounds(w, k) runs the rounds k, 2k, 4k, ... while k < DAYS.
  // From(k, i) is the first day of the k days ending at day i, cut off at day 0.
  const DAYS: int := 30

  function Rained(r: seq<int>, lo: int, hi: int): bool
    requires 0 <= lo <= hi <= |r|
    decreases hi - lo
  {
    if lo == hi then false else Rained(r, lo, hi - 1) || r[hi - 1] > 0
  }

  lemma RainedSplit(r: seq<int>, lo: int, mid: int, hi: int)
    requires 0 <= lo <= mid <= hi <= |r|
    ensures Rained(r, lo, hi) == (Rained(r, lo, mid) || Rained(r, mid, hi))
  {
  }

  function Spread(w: seq<bool>, k: int): seq<bool>
    requires |w| == DAYS && 0 <= k < DAYS
  {
    seq(DAYS, i requires 0 <= i < DAYS => if i >= k then w[i] || w[i - k] else w[i])
  }

  function Rounds(w: seq<bool>, k: int): seq<bool>
    requires |w| == DAYS && k >= 1
    ensures |Rounds(w, k)| == DAYS
    decreases DAYS - k
  {
    if k >= DAYS then w else Rounds(Spread(w, k), 2 * k)
  }

  function From(k: int, i: int): int { if i - k + 1 < 0 then 0 else i - k + 1 }

  // ==== Part R ===============================================================================

  // R1 · applying a seq comprehension, `Spread(w, k)[i]`, changes the CONTEXT: its length and its
  // element at i (the lambda's body at i, with the if-then-else) are known with no step. What is
  // not known is anything the element does not say by itself. No step: every probe is either
  // known or unknown.
  lemma R1_elements(w: seq<bool>, k: int, i: int)
    requires |w| == DAYS && 0 <= k < DAYS && 0 <= i < DAYS
  {
    // ? assert |Spread(w, k)| == DAYS;
    // ? assert i >= k ==> Spread(w, k)[i] == (w[i] || w[i - k]);
    // ? assert i < k ==> Spread(w, k)[i] == w[i];
    // ? assert Spread(w, k)[i] ==> w[i];
  }

  // R2 · `forall i | R(i) ensures Q(i) { L(.., i); }` over a RANGE changes the CONTEXT. One call
  // RainedSplit(r, 0, j, i) cuts ONE range at ONE point. The forall statement makes the call for
  // an arbitrary i in the range, with the cut point written in terms of i, and afterwards
  // `forall i :: R(i) ==> Q(i)` is known. Outside R(i) it says nothing.
  lemma R2_lift(r: seq<int>, k: int)
    requires |r| == DAYS && 1 <= k <= DAYS
    ensures forall i :: k <= i <= DAYS ==> Rained(r, 0, i) == (Rained(r, 0, i - k) || Rained(r, i - k, i))
  {
    // ? assert Rained(r, 0, DAYS) == (Rained(r, 0, DAYS - k) || Rained(r, DAYS - k, DAYS));
    forall i | k <= i <= DAYS ensures Rained(r, 0, i) == (Rained(r, 0, i - k) || Rained(r, i - k, i)) { RainedSplit(r, 0, i - k, i); }   // ◀ R2
  }

  // R3 · an induction on a DOUBLING stride changes the GOAL LIST. Rounds(w, k) calls itself at
  // 2 * k, so a lemma about it does the same: the recursive call R3(Spread(w, k), 2 * k) is the
  // induction hypothesis, for the buffer after one round. The parameter k goes UP, so the default
  // measure fails; `decreases DAYS - k` (the same as Rounds') is the termination goal it needs.
  // The lemma is about EVERY buffer w that satisfies the requires, so the hypothesis applies to
  // Spread(w, k) once that buffer satisfies it too (here with no step, R1). Dafny's automatic
  // induction would find the recursive call by itself; `{:induction false}` turns that off, so
  // that the step shows.
  lemma {:induction false} R3_stays_dry(w: seq<bool>, k: int)
    requires |w| == DAYS && k >= 1
    requires forall i :: 0 <= i < DAYS ==> !w[i]
    ensures forall i :: 0 <= i < DAYS ==> !Rounds(w, k)[i]
    decreases DAYS - k                            // ◀ R3
  {
    if k < DAYS {
      // ? assert forall i :: 0 <= i < DAYS ==> !Spread(w, k)[i];
      R3_stays_dry(Spread(w, k), 2 * k);          // ◀ R3
    }
    // ? assert k >= DAYS ==> Rounds(w, k) == w;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: one round of the phone tree doubles the window. If day i knows whether it
  // rained in the k days ending at day i (cut off at day 0), then after Spread(w, k) it knows the
  // same for the 2k days ending at day i. For i >= k, w[i] covers From(k, i) = i - k + 1 .. i
  // and w[i - k] covers From(2 * k, i) .. i - k, so the cut goes at i - k + 1, where the two
  // windows meet (R2). For i < k both windows start at day 0: no step (R1).
  lemma W1_one_round(r: seq<int>, w: seq<bool>, k: int)
    requires |r| == DAYS && |w| == DAYS && 1 <= k < DAYS
    requires forall i :: 0 <= i < DAYS ==> w[i] == Rained(r, From(k, i), i + 1)
    ensures forall i :: 0 <= i < DAYS ==> Spread(w, k)[i] == Rained(r, From(2 * k, i), i + 1)
  {
    forall i | k <= i < DAYS ensures Spread(w, k)[i] == Rained(r, From(2 * k, i), i + 1) {
      RainedSplit(r, From(2 * k, i), i - k + 1, i + 1);   // ◀ W1
    }
    // ? assert forall i :: 0 <= i < k ==> Spread(w, k)[i] == w[i];
  }
}
