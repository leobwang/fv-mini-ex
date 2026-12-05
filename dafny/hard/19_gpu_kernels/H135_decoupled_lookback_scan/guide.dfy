/* Guide for H135 (Decoupled look-back single-pass scan).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/19_gpu_kernels/H135_decoupled_lookback_scan/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H135` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no tiles, no flags, no
look-back).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and their discriminators `d.C?`,
sequences and slices, `exists`/`forall`), and the topic's state machines (Init/Next, the three
obligations Init ==> Inv, Inv && Next ==> Inv', Inv ==> Safe).
*/
module H135Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // (1) A running track. Each runner t[r] is in Warmup, Lapping(lap, clicks) (on lap number lap,
  // with the coach's clicker showing clicks) or Finished(total) (the clicker's final count). Go
  // starts a runner at lap 0 with 0 clicks; Lap runs one lap and clicks once; Stop ends the run
  // after LAPS laps and records the clicks. TrackStep is one step of any runner.
  const LAPS: int := 12

  datatype Run = Warmup | Lapping(lap: int, clicks: int) | Finished(total: int)

  ghost predicate Go(t: seq<Run>, t': seq<Run>, r: int)
  {
    0 <= r < |t| && t[r] == Warmup && t' == t[r := Lapping(0, 0)]
  }

  ghost predicate Lap(t: seq<Run>, t': seq<Run>, r: int)
  {
    0 <= r < |t| && t[r].Lapping? && t[r].lap < LAPS
    && t' == t[r := Lapping(t[r].lap + 1, t[r].clicks + 1)]
  }

  ghost predicate Stop(t: seq<Run>, t': seq<Run>, r: int)
  {
    0 <= r < |t| && t[r].Lapping? && t[r].lap == LAPS && t' == t[r := Finished(t[r].clicks)]
  }

  ghost predicate TrackStep(t: seq<Run>, t': seq<Run>)
  {
    exists r: int :: Go(t, t', r) || Lap(t, t', r) || Stop(t, t', r)
  }

  // (2) A football season. g[i] is the goal difference of match i, and match i is a win when
  // g[i] > 0. Wins(g) is the number of wins. Like the exercise's Sum, it peels off the LAST match.
  ghost function Wins(g: seq<int>): int
  {
    if |g| == 0 then 0 else Wins(g[..|g| - 1]) + (if g[|g| - 1] > 0 then 1 else 0)
  }

  // (3) A press box. Each reporter d[r] is Waiting, Counting(next, wins) (about to look at match
  // next, with wins counted so far) or Filed(seen, total) (the story is sent: total wins in the
  // first seen matches). Begin starts a reporter at match 0; Tick looks at one match; File sends
  // the story at any time, with the matches looked at so far. DeskStep is one step of any
  // reporter.
  datatype Rep = Waiting | Counting(next: int, wins: int) | Filed(seen: int, total: int)

  ghost predicate Begin(g: seq<int>, d: seq<Rep>, d': seq<Rep>, r: int)
  {
    0 <= r < |d| && d[r] == Waiting && d' == d[r := Counting(0, 0)]
  }

  ghost predicate Tick(g: seq<int>, d: seq<Rep>, d': seq<Rep>, r: int)
  {
    0 <= r < |d| && d[r].Counting? && 0 <= d[r].next < |g|
    && d' == d[r := Counting(d[r].next + 1, d[r].wins + (if g[d[r].next] > 0 then 1 else 0))]
  }

  ghost predicate File(g: seq<int>, d: seq<Rep>, d': seq<Rep>, r: int)
  {
    0 <= r < |d| && d[r].Counting? && d' == d[r := Filed(d[r].next, d[r].wins)]
  }

  ghost predicate DeskStep(g: seq<int>, d: seq<Rep>, d': seq<Rep>)
  {
    exists r: int :: Begin(g, d, d', r) || Tick(g, d, d', r) || File(g, d, d', r)
  }

  // A counting reporter's count is right for the matches it has looked at.
  ghost predicate CountRight(g: seq<int>, d: seq<Rep>)
  {
    forall r :: 0 <= r < |d| && d[r].Counting? ==>
      0 <= d[r].next <= |g| && d[r].wins == Wins(g[..d[r].next])
  }

  // ==== Part R ===============================================================================

  // R1 · a strengthening conjunct changes the CONTEXT and the GOAL of the step lemma: the lemma
  // may assume it of the old state (context), and must prove it again of the new one (goal).
  // "A finished runner's count is LAPS" alone is true on every run but not inductive: from a
  // runner Lapping(LAPS, 3), which no run reaches, Stop records 3 (the first probe: a
  // counterexample to induction). The error's related location names the conjunct that broke;
  // the fix is a fact about the OLD state that rules the bad state out. Here it is about the
  // runner's local state, guarded by its discriminator: a lapping runner's clicks equal its lap.
  ghost predicate TrackInv(t: seq<Run>)
  {
    && (forall r :: 0 <= r < |t| && t[r].Finished? ==> t[r].total == LAPS)   // what we want
    && (forall r :: 0 <= r < |t| && t[r].Lapping? ==> t[r].clicks == t[r].lap)   // ◀ R1
  }

  lemma R1_strengthen(t: seq<Run>, t': seq<Run>)
    requires TrackInv(t) && TrackStep(t, t')
    ensures TrackInv(t')
  {
    // ? assert Stop([Lapping(LAPS, 3)], [Finished(3)], 0);
    // ? assert TrackInv([Lapping(LAPS, 3)]);
  }

  // R2 · `assert g[..k + 1][..k] == g[..k];` changes the CONTEXT. Wins peels off the last match,
  // so unfolding Wins(g[..k + 1]) needs "g[..k + 1] without its last element is g[..k]". The
  // verifier does not see that by itself: the assert makes it compare the two sequences element
  // by element (extensionality), and afterwards Wins(g[..k + 1]) unfolds one match.
  lemma R2_unfold(g: seq<int>, k: int)
    requires 0 <= k < |g|
    ensures Wins(g[..k + 1]) == Wins(g[..k]) + (if g[k] > 0 then 1 else 0)
  {
    assert g[..k + 1][..k] == g[..k];   // ◀ R2
  }

  // R3 · `var r :| Begin(..) || Tick(..);` changes the CONTEXT: DeskStep is an exists over the
  // reporter, and the verifier never names its witness. The such-that statement does: afterwards
  // the step's predicate holds at r, so `if Tick(g, d, d', r)` gives a branch where d[r] and
  // d'[r] are terms you can use. There, the lemma call at d[r].next puts the one unfolding fact
  // the new count needs into the context (the probe: before it, the count is unknown).
  lemma R3_name_the_step(g: seq<int>, d: seq<Rep>, d': seq<Rep>)
    requires CountRight(g, d)
    requires exists r: int :: Begin(g, d, d', r) || Tick(g, d, d', r)
    ensures CountRight(g, d')
  {
    var r :| Begin(g, d, d', r) || Tick(g, d, d', r);
    if Tick(g, d, d', r) {
      // ? assert d'[r].wins == Wins(g[..d'[r].next]);
      R2_unfold(g, d[r].next);   // ◀ R3
    }
  }

  // R4 · a recursive lemma call on an index changes the CONTEXT: R4_at(h, k - 1) is the
  // induction hypothesis, the fact at k - 1, from which one more step (the requires at k - 1)
  // gives the fact at k. R4_all then has the shape of a behavior proof: a forall statement WITH
  // an ensures, calling R4_at at every k. Here h is a staircase: h[k] is the height of step k,
  // step 0 is at height 0, and each step is at least 1 higher than the one below.
  lemma R4_at(h: seq<int>, k: int)
    requires |h| >= 1 && h[0] == 0
    requires forall j :: 0 <= j < |h| - 1 ==> h[j] + 1 <= h[j + 1]
    requires 0 <= k < |h|
    ensures h[k] >= k
  {
    if k > 0 {
      // ? assert h[k - 1] + 1 <= h[k];
      R4_at(h, k - 1);   // ◀ R4
    }
  }

  lemma R4_all(h: seq<int>)
    requires |h| >= 1 && h[0] == 0
    requires forall j :: 0 <= j < |h| - 1 ==> h[j] + 1 <= h[j + 1]
    ensures forall k :: 0 <= k < |h| ==> h[k] >= k
  {
    forall k | 0 <= k < |h| ensures h[k] >= k {
      R4_at(h, k);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the press box with File. What we want is "a filed story's count is
  // right"; alone it is not inductive (File from a reporter with a wrong count), so DeskInv adds
  // the reporters' local fact (R1). The step lemma names the reporter (R3), and only Tick needs a
  // fact: one unfolding at the match the reporter looks at (R2). File copies a count that the
  // local fact already describes, so it needs nothing (the probe).
  ghost predicate DeskInv(g: seq<int>, d: seq<Rep>)
  {
    && (forall r :: 0 <= r < |d| && d[r].Filed? ==>
          0 <= d[r].seen <= |g| && d[r].total == Wins(g[..d[r].seen]))   // what we want
    && CountRight(g, d)   // ◀ W1
  }

  lemma W1_step(g: seq<int>, d: seq<Rep>, d': seq<Rep>)
    requires DeskInv(g, d) && DeskStep(g, d, d')
    ensures DeskInv(g, d')
  {
    var r :| Begin(g, d, d', r) || Tick(g, d, d', r) || File(g, d, d', r);
    if Tick(g, d, d', r) {
      R2_unfold(g, d[r].next);   // ◀ W1
    }
    // ? assert File(g, d, d', r) ==> d'[r].total == Wins(g[..d'[r].seen]);
  }
}
