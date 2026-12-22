/* Guide for M258 (Clone and delete keep refcounts exact).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M258_cow_clone_refcounts/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M258` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no files, no blocks, no counts).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices, set
comprehensions, recursive functions).
*/
module M258Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A print spooler: q is the queue of jobs, each job a number of pages. Pages(q) is the total
  // number of pages in the queue. Like the exercise's counting functions it peels off the LAST
  // element: Pages(q) is Pages(q without its last job) plus the last job.
  ghost function Pages(q: seq<nat>): nat
  {
    if |q| == 0 then 0 else Pages(q[..|q| - 1]) + q[|q| - 1]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix `q[..|q| - 1]` inside a `{:induction false}` lemma changes
  // the CONTEXT: the lemma's own `ensures` at the prefix becomes known (the induction hypothesis).
  // `{:induction false}` turns off Dafny's automatic induction, so that call is the ONLY way the
  // hypothesis gets in. The prefix is a slice of q, so it counts as smaller: no `decreases` needed.
  // Here: one job is at most the whole queue. Pages peels off the last job n, so split on where
  // job k is: k == n is Pages's own unfolding; k < n is the same claim about the prefix q[..n].
  lemma {:induction false} R1_prefix(q: seq<nat>, k: nat)
    requires k < |q|
    ensures q[k] <= Pages(q)
  {
    var n := |q| - 1;
    if k < n {
      // ? assert q[..n][k] <= Pages(q[..n]);
      R1_prefix(q[..n], k);                                // ◀ R1
    }
  }

  // R2 · `assert u == v;` on two sequences changes the CONTEXT: the verifier compares them element
  // by element (extensionality), and afterwards u == v is known, so Pages(u) may be rewritten as
  // Pages(v). It does not do that comparison by itself, not even for s + t == s when t is empty,
  // nor for a slice of a concatenation such as (s + t)[..|s + t| - 1] == s + t[..|t| - 1]. Here:
  // appending t to s adds Pages(t) pages, by induction on t (the side Pages peels). The base case
  // needs the first assert; the step needs the second to join the unfolding of Pages(s + t) to
  // the induction hypothesis.
  lemma {:induction false} R2_ext(s: seq<nat>, t: seq<nat>)
    ensures Pages(s + t) == Pages(s) + Pages(t)
  {
    if |t| == 0 {
      assert s + t == s;                                   // ◀ R2
    } else {
      R2_ext(s, t[..|t| - 1]);
      // ? assert Pages(s + t) == Pages((s + t)[..|s + t| - 1]) + t[|t| - 1];
      assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];   // ◀ R2
    }
  }

  // R3 · `forall x | R(x) { L(x); }` (a forall statement whose body is one lemma call) changes the
  // CONTEXT: L's `ensures` becomes known at EVERY x with R(x), as one quantified fact. That fact
  // is what a quantified goal needs, and also an equality between two set comprehensions: two
  // sets are equal when the same x pass both filters, which the verifier checks x by x.
  // Here: for every job list qs[j], appending it to q adds no pages exactly when it is empty.
  lemma R3_forall(q: seq<nat>, qs: seq<seq<nat>>)
    ensures (set j: nat | j < |qs| && Pages(q + qs[j]) == Pages(q))
         == (set j: nat | j < |qs| && Pages(qs[j]) == 0)
  {
    // ? assert |qs| > 0 ==> Pages(q + qs[0]) == Pages(q) + Pages(qs[0]);
    forall j: nat | j < |qs| { R2_ext(q, qs[j]); }         // ◀ R3
    // ? assert forall j: nat :: j < |qs| ==> Pages(q + qs[j]) == Pages(q) + Pages(qs[j]);
  }

  // R4 · a helper lemma with NO attribute and an empty body changes the CONTEXT where it is called:
  // Dafny's automatic induction proves the helper by itself (R1's statement, here with no proof
  // at all), and each call adds its `ensures` at the arguments. The caller below is
  // `{:induction false}` only so that its own automatic induction does not hide the call's effect.
  lemma R4_atMost(q: seq<nat>, k: nat)
    requires k < |q|
    ensures q[k] <= Pages(q)
  {
  }

  lemma {:induction false} R4_call(q: seq<nat>, k: nat)
    requires k < |q| && Pages(q) == 0
    ensures q[k] == 0
  {
    // ? assert q[k] <= Pages(q);
    R4_atMost(q, k);                                       // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a case split: replacing job i by x changes the total by x - q[i]. Induction on q from
  // the end, split on where job i is, as in R1: if i is the last job, Pages(q[i := x]) unfolds to
  // Pages(q[..n]) + x; if i is earlier, the replacement happens inside q[..n], so the induction
  // hypothesis is the claim for q[..n] (R1). No R2 assert is needed here: an update keeps the
  // length, and the verifier knows by itself that the prefix of q[i := x] is q[..n][i := x] (the
  // probe). A change of length, such as removing an element, is where R2's asserts come back.
  lemma {:induction false} W1_replace(q: seq<nat>, i: nat, x: nat)
    requires i < |q|
    ensures Pages(q[i := x]) + q[i] == Pages(q) + x
  {
    var n := |q| - 1;
    if i < n {
      // ? assert q[i := x][..n] == q[..n][i := x];
      W1_replace(q[..n], i, x);                            // ◀ W1
    }
  }

  // W2 · R3 + R4: a drained queue holds only empty jobs. R4's helper gives one job at a time; the
  // forall statement (R3) gives all of them at once.
  lemma {:induction false} W2_drained(q: seq<nat>)
    requires Pages(q) == 0
    ensures forall k: nat :: k < |q| ==> q[k] == 0
  {
    forall k: nat | k < |q| { R4_atMost(q, k); }           // ◀ W2
  }
}
