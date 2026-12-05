/* Guide for M212 (Send-queue completions with selective signaling).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M212_sq_selective_signaling/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M212` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a gauge and a notebook, not a
send queue).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, datatypes,
sequences and slices).
*/
module M212Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Like SignaledIds and MaxAck in the exercise, these are given definitions inside a BEGIN/END
  // SPEC region: the exercise bans the word function in YOUR code, and nothing below the region
  // declares one.
  // A gauge: Peak(xs) is the highest of the readings xs (0 for none). Like the exercise's MaxAck,
  // it peels off the LAST reading: Peak(xs) is defined from Peak(xs[..|xs| - 1]).
  // BEGIN SPEC
  function Max2(x: nat, y: nat): nat { if x >= y then x else y }

  ghost function Peak(xs: seq<nat>): nat
  {
    if |xs| == 0 then 0 else Max2(Peak(xs[..|xs| - 1]), xs[|xs| - 1])
  }

  // A notebook: Starred(ps, n) is the increasing list of page numbers k < n whose page carries a
  // star. Like the exercise's SignaledIds, it is defined from the list below n - 1: the bound is
  // a NUMBER, not a slice. Both are ghost: specs, invariants and asserts may use them, code may not.
  datatype Page = Page(starred: bool)

  ghost function Starred(ps: seq<Page>, n: nat): seq<nat>
  {
    if n == 0 then []
    else Starred(ps, n - 1) + (if n - 1 < |ps| && ps[n - 1].starred then [n - 1] else [])
  }
  // END SPEC

  // ==== Part R ===============================================================================

  // R1 · `assert xs[..k + 1][..k] == xs[..k];` changes the CONTEXT. Peak(xs[..k + 1]) is defined
  // from Peak(xs[..k + 1][..k]), and the verifier does not see by itself that this prefix of a
  // prefix is xs[..k]. The assert makes it compare the two sequences element by element
  // (extensionality); afterwards Peak(xs[..k + 1]) unfolds to Max2(Peak(xs[..k]), xs[k]).
  lemma R1_unfold(xs: seq<nat>, k: nat)
    requires k < |xs|
    ensures Peak(xs[..k + 1]) == Max2(Peak(xs[..k]), xs[k])
  {
    // ? assert xs[..k + 1][k] == xs[k];
    assert xs[..k + 1][..k] == xs[..k];   // ◀ R1
  }

  // R2 · a running maximum: `invariant m == Peak(xs[..i])` changes the GOAL LIST. The loop must
  // keep it on BOTH paths of the `if`: a reading above m replaces m, and a reading that is not
  // above m (a stale one) changes nothing, because Max2 then gives m back. The R1 step comes first
  // in the body, so that Peak(xs[..i + 1]) unfolds.
  method R2_running_peak(xs: seq<nat>, n: nat) returns (m: nat)
    requires n <= |xs|
    ensures m == Peak(xs[..n])
  {
    m := 0;
    for i := 0 to n
      invariant m == Peak(xs[..i])        // ◀ R2
    {
      // ? assert Peak(xs[..i + 1]) == Max2(m, xs[i]);
      assert xs[..i + 1][..i] == xs[..i];
      if xs[i] > m {
        m := xs[i];
      } else {
        // ? assert Peak(xs[..i + 1]) == m;
      }
    }
  }

  // R3 · a fold over a NUMBER bound: `invariant out == Starred(ps, j)` changes the GOAL LIST.
  // Starred(ps, j + 1) unfolds to Starred(ps, j) plus page j by itself: the argument j + 1 is a
  // number, so there is no prefix of a prefix and no R1 step. What the fold does NOT say is that
  // its page numbers are below j: the probe after the loop fails (R4 adds that).
  method R3_collect(ps: seq<Page>, n: nat) returns (out: seq<nat>)
    requires n <= |ps|
    ensures out == Starred(ps, n)
  {
    out := [];
    for j := 0 to n
      invariant out == Starred(ps, j)     // ◀ R3
    {
      // ? assert Starred(ps, j + 1) == Starred(ps, j) + (if ps[j].starred then [j] else []);
      if ps[j].starred { out := out + [j]; }
    }
    // ? assert |out| > 0 ==> out[|out| - 1] < n;
  }

  // R4 · a bound invariant `invariant forall k :: 0 <= k < |out| ==> out[k] < j` changes the GOAL
  // LIST. It holds at j = 0 (out is empty), and appending j keeps it at j + 1. After the loop it
  // gives a fact about the LAST element, out[|out| - 1] < n, that the list's definition alone
  // does not give without an induction.
  method R4_below(ps: seq<Page>, n: nat) returns (out: seq<nat>)
    requires n <= |ps|
    ensures |out| > 0 ==> out[|out| - 1] < n
  {
    out := [];
    for j := 0 to n
      invariant forall k :: 0 <= k < |out| ==> out[k] < j   // ◀ R4
    {
      if ps[j].starred { out := out + [j]; }
      // ? assert forall k :: 0 <= k < |out| ==> out[k] < j + 1;
    }
  }

  // R5 · `assert xs[..|xs|] == xs;` changes the CONTEXT. After a loop over all of xs, the
  // invariant speaks about Peak(xs[..|xs|]), and to the verifier that is a different term from
  // Peak(xs). The assert compares the two sequences element by element; afterwards the two
  // applications of Peak are known equal.
  lemma R5_whole(xs: seq<nat>)
    ensures Peak(xs[..|xs|]) == Peak(xs)
  {
    assert xs[..|xs|] == xs;              // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1 + R5: the peak of ALL the readings. The running maximum (R2) with the R1 step
  // first in the body; after the loop the invariant is about xs[..|xs|], and the R5 step turns
  // that into xs.
  method W1_peak(xs: seq<nat>) returns (m: nat)
    ensures m == Peak(xs)
  {
    m := 0;
    for i := 0 to |xs|
      invariant m == Peak(xs[..i])            // ◀ W1
    {
      assert xs[..i + 1][..i] == xs[..i];     // ◀ W1
      if xs[i] > m { m := xs[i]; }
    }
    // ? assert m == Peak(xs[..|xs|]);
    // ? assert m == Peak(xs);
    assert xs[..|xs|] == xs;                  // ◀ W1
  }

  // W2 · R3 + R4, starting in the middle: extend a list that already holds the starred pages
  // below lo to the starred pages below hi. Both invariants hold on entry only because the
  // `requires` give them at j = lo. In the exercise this loop sits inside another loop, and its
  // "requires" are that outer loop's invariants, known at the inner loop's start.
  method W2_extend(ps: seq<Page>, lo: nat, hi: nat, out0: seq<nat>) returns (out: seq<nat>)
    requires lo <= hi <= |ps|
    requires out0 == Starred(ps, lo)                          // ◀ W2
    requires forall k :: 0 <= k < |out0| ==> out0[k] < lo
    ensures out == Starred(ps, hi)
    ensures |out| > 0 ==> out[|out| - 1] < hi
  {
    out := out0;
    for j := lo to hi
      invariant out == Starred(ps, j)                         // ◀ W2
      invariant forall k :: 0 <= k < |out| ==> out[k] < j     // ◀ W2
    {
      if ps[j].starred { out := out + [j]; }
    }
  }
}
