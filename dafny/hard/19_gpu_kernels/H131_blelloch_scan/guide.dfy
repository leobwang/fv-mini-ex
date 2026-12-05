/* Guide for H131 (Blelloch work-efficient exclusive scan).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/19_gpu_kernels/H131_blelloch_scan/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H131` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on the same tennis draw (no Sum, no Contract, Expand, UpSweep,
DownSweep or Scan).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, recursive functions, sequences and slices,
`forall` in specs, the seq comprehension `seq(n, i requires … => e)`).
*/
module H131Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A knockout tennis draw. p[i] is player i's rating. In one round, match t pits player 2t
  // against player 2t + 1, and the higher rating goes through.
  // Best(s) is the highest rating in s (0 when s is empty). Like the exercise's Sum, it peels off
  // the LAST element.
  // Round(p) is the line-up after one round: match t's winner, as one seq comprehension.
  // Draw(k) is the size of a draw with k rounds (2^k players), and Stage(p, k, j) is the
  // line-up after j rounds; Stage(p, k, k) is the champion alone.
  // Dbl(s) rescales every rating by 2. Court(a, b) is the order of play on centre court: the
  // even slots are a's matches, the odd slots b's. Back(p, k, j, c) walks back down the draw
  // from round j, where c holds one value per match, to the first round: each round, both
  // players of match t get c[t] (that is Court(c, c)). AtMost: no rating is above Best (proved
  // here, R4 calls it).
  function Max(x: int, y: int): int { if x >= y then x else y }

  function Best(s: seq<nat>): nat {
    if |s| == 0 then 0 else Max(Best(s[..|s| - 1]), s[|s| - 1])
  }

  function Round(p: seq<nat>): seq<nat>
    requires |p| % 2 == 0
  {
    seq(|p| / 2, t requires 0 <= t < |p| / 2 => Max(p[2 * t], p[2 * t + 1]))
  }

  function Draw(k: nat): nat { if k == 0 then 1 else 2 * Draw(k - 1) }

  function Stage(p: seq<nat>, k: nat, j: nat): seq<nat>
    requires |p| == Draw(k) && j <= k
    ensures |Stage(p, k, j)| == Draw(k - j)
    decreases j
  {
    if j == 0 then p else Round(Stage(p, k, j - 1))
  }

  function Dbl(s: seq<nat>): seq<nat> {
    seq(|s|, t requires 0 <= t < |s| => 2 * s[t])
  }

  function Court(a: seq<nat>, b: seq<nat>): seq<nat>
    requires |a| == |b|
  {
    seq(2 * |a|, i requires 0 <= i < 2 * |a| => if i % 2 == 0 then a[i / 2] else b[i / 2])
  }

  function Back(p: seq<nat>, k: nat, j: nat, c: seq<nat>): seq<nat>
    requires |p| == Draw(k) && j <= k && |c| == Draw(k - j)
    ensures |Back(p, k, j, c)| == |p|
    decreases j
  {
    if j == 0 then c else Back(p, k, j - 1, Court(c, c))
  }

  lemma AtMost(s: seq<nat>, j: int)
    requires 0 <= j < |s|
    ensures s[j] <= Best(s)
  {
    if j < |s| - 1 { AtMost(s[..|s| - 1], j); }
  }

  // ==== Part R ===============================================================================

  // R1 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. Best(s[..k + 1]) unfolds to
  // Max(Best(<s[..k + 1] without its last element>), s[k]), and the verifier does not see by
  // itself that "s[..k + 1] without its last element" is s[..k]. The assert makes it compare the
  // two sequences element by element (extensionality); afterwards the unfolding is known.
  lemma R1_unfold(s: seq<nat>, k: int)
    requires 0 <= k < |s|
    ensures Best(s[..k + 1]) == Max(Best(s[..k]), s[k])
  {
    // ? assert Best(s[..k + 1]) == Max(Best(s[..k + 1][..k]), s[k]);
    assert s[..k + 1][..k] == s[..k];   // ◀ R1
  }

  // R2 · applying a seq comprehension changes the CONTEXT: its length and its element at an
  // index are known with no step, and so is the `/` and `%` arithmetic by the constant 2 inside
  // it. What is not known: anything about a SLICE of it that needs an unfolding (R1 is needed on
  // the comprehension too). No step: every probe is either known or unknown.
  lemma R2_elements(p: seq<nat>, a: seq<nat>, b: seq<nat>, t: int, i: int)
    requires |p| % 2 == 0 && 0 <= t < |p| / 2
    requires |a| == |b| && 0 <= i < 2 * |a|
  {
    // ? assert |Round(p)| == |p| / 2;
    // ? assert Round(p)[t] == Max(p[2 * t], p[2 * t + 1]);
    // ? assert i % 2 == 0 ==> Court(a, b)[i] == a[i / 2] && i == 2 * (i / 2);
    // ? assert i % 2 == 1 ==> Court(a, b)[i] == b[i / 2] && i - 1 == 2 * (i / 2);
    // ? assert Best(Round(p)[..t + 1]) == Max(Best(Round(p)[..t]), Round(p)[t]);
  }

  // R3 · `{:induction false}` plus a recursive call at i - 1 changes the CONTEXT: the call is the
  // induction hypothesis, the lemma's own ensures at the shorter prefix. With it, two R1 calls
  // unfold the prefix of length i on both sides, one for each sequence. Dafny's automatic
  // induction is turned off, so that the recursive call shows as a step.
  lemma {:induction false} R3_double(s: seq<nat>, i: int)
    requires 0 <= i <= |s|
    ensures Best(Dbl(s)[..i]) == 2 * Best(s[..i])
  {
    if i > 0 {
      // ? assert Best(Dbl(s)[..i - 1]) == 2 * Best(s[..i - 1]);
      R3_double(s, i - 1);        // ◀ R3
      R1_unfold(s, i - 1);        // ◀ R3
      R1_unfold(Dbl(s), i - 1);   // ◀ R3
    }
  }

  // R4 · `forall i | R(i) ensures Q(i) { if i % 2 == 0 { L1(..); } else { L2(..); } }` changes
  // the CONTEXT. One lemma call covers one index. The forall statement makes the call for an
  // arbitrary i of the range, and the if-then-else picks the call each parity needs, at an
  // argument written in terms of i (here i / 2). Afterwards forall i :: R(i) ==> Q(i) is known.
  lemma R4_court(a: seq<nat>, b: seq<nat>)
    requires |a| == |b|
    ensures forall i :: 0 <= i < 2 * |a| ==> Court(a, b)[i] <= Max(Best(a), Best(b))
  {
    forall i | 0 <= i < 2 * |a| ensures Court(a, b)[i] <= Max(Best(a), Best(b)) {
      // ? assert Court(a, b)[i] <= Max(Best(a), Best(b));
      if i % 2 == 0 { AtMost(a, i / 2); } else { AtMost(b, i / 2); }   // ◀ R4
    }
  }

  // R5 · a lemma for EVERY state of a run changes the GOAL LIST. Back(p, k, j, c) is a loop
  // written as a recursion: its recursive call changes both j and c. A claim about one start
  // (R5_top: j = k, c = the champion's rating alone) is not an induction you can run, because
  // the call's c is a different sequence. So state the claim for every j and every c that meets
  // an invariant (here: every entry of c is x), prove that by induction on j (R5_back: the
  // recursive call at (j - 1, Court(c, c)) is the hypothesis, and Court(c, c) meets the
  // invariant with no step), then call it once at the start. Parameters in the order p, k, j, c:
  // the default measure (the parameters in order) shrinks at j - 1, so no `decreases` is
  // needed. `{:induction false}` turns Dafny's automatic induction off; without it Dafny would
  // make the recursive call by itself.
  lemma {:induction false} R5_back(p: seq<nat>, k: nat, j: nat, c: seq<nat>, x: nat)
    requires |p| == Draw(k) && j <= k && |c| == Draw(k - j)
    requires forall t :: 0 <= t < |c| ==> c[t] == x
    ensures forall i :: 0 <= i < |p| ==> Back(p, k, j, c)[i] == x
  {
    if j > 0 {
      // ? assert Stage(p, k, j) == Round(Stage(p, k, j - 1));
      // ? assert forall t :: 0 <= t < |Court(c, c)| ==> Court(c, c)[t] == x;
      R5_back(p, k, j - 1, Court(c, c), x);   // ◀ R5
    }
  }

  lemma R5_top(p: seq<nat>, k: nat)
    requires |p| == Draw(k)
    ensures forall i :: 0 <= i < |p| ==> Back(p, k, k, [Stage(p, k, k)[0]])[i] == Stage(p, k, k)[0]
  {
    // ? assert forall t :: 0 <= t < 1 ==> [Stage(p, k, k)[0]][t] == Stage(p, k, k)[0];
    R5_back(p, k, k, [Stage(p, k, k)[0]], Stage(p, k, k)[0]);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the first 2i slots of the order of play have the same best rating as the
  // first i players of the two draws together. By induction on i: the hypothesis at i - 1 (R3),
  // then one unfolding per element gained. The order of play (the comprehension, here the LONGER
  // sequence) grows by two slots, and each draw by one player: four unfoldings. R1 is needed on
  // the comprehension as well (R2's last probe).
  lemma {:induction false} W1_court(a: seq<nat>, b: seq<nat>, i: int)
    requires |a| == |b| && 0 <= i <= |a|
    ensures Best(Court(a, b)[..2 * i]) == Max(Best(a[..i]), Best(b[..i]))
  {
    if i > 0 {
      W1_court(a, b, i - 1);               // ◀ W1
      R1_unfold(Court(a, b), 2 * i - 2);   // ◀ W1
      R1_unfold(Court(a, b), 2 * i - 1);   // ◀ W1
      R1_unfold(a, i - 1);                 // ◀ W1
      R1_unfold(b, i - 1);                 // ◀ W1
    }
  }
}
