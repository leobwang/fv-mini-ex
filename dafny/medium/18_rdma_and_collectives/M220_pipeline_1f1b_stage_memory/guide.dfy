/* Guide for M220 (1F1B: per-stage activation bound).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M220_pipeline_1f1b_stage_memory/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M220` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (coats in a cloakroom, not
microbatches on a stage).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, `forall` and recursion).
*/
module M220Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cloakroom for one evening. Tag is a ticket event: Hang(c) hangs coat c on the rack,
  // Fetch(c) gives it back. Evening(n) is n coats hung, 0 .. n - 1, then all n fetched in the same
  // order: two seq comprehensions joined by `+`. OnRack(ts) = (number of Hang) - (number of Fetch)
  // in ts, the coats on the rack afterwards. Like most recursive spec functions on sequences, it
  // peels off the LAST element.
  datatype Tag = Hang(c: nat) | Fetch(c: nat)

  function Evening(n: nat): seq<Tag>
  {
    seq(n, i requires 0 <= i < n => Hang(i)) + seq(n, i requires 0 <= i < n => Fetch(i))
  }

  ghost function OnRack(ts: seq<Tag>): int
  {
    if |ts| == 0 then 0
    else OnRack(ts[..|ts| - 1]) + (if ts[|ts| - 1].Hang? then 1 else -1)
  }

  // ==== Part R ===============================================================================

  // R1 · `seq(n, i requires 0 <= i < n => e)` and `a + b` change the CONTEXT: the length and
  // every element are known with no step, also across the join (element n + k of a + b is
  // element k of b when |a| == n). The `requires` in the lambda is what lets its body use i as
  // an index or a `nat`. What is NOT known is a recursive count over a symbolic prefix: that
  // needs an induction (R3).
  lemma R1_known(n: nat, k: nat)
    requires 2 <= n && k < n
  {
    // ? assert |Evening(n)| == 2 * n;
    // ? assert Evening(n)[k] == Hang(k);
    // ? assert Evening(n)[n + k] == Fetch(k);
    // ? assert OnRack(Evening(n)[..k]) == k;
  }

  // R2 · `assert t[..k][..k - 1] == t[..k - 1];` changes the CONTEXT. To unfold OnRack(t[..k])
  // one element, the verifier needs "t[..k] without its last element is t[..k - 1]". It does not
  // see that by itself: the assert makes it compare the two sequences element by element
  // (extensionality), and afterwards OnRack(t[..k]) unfolds to OnRack(t[..k - 1]) and t[k - 1].
  lemma R2_unfold(t: seq<Tag>, k: nat)
    requires 0 < k <= |t|
    ensures OnRack(t[..k]) == OnRack(t[..k - 1]) + (if t[k - 1].Hang? then 1 else -1)
  {
    assert t[..k][..k - 1] == t[..k - 1];   // ◀ R2
  }

  // R3 · a recursive call `L(n, k - 1);` changes the CONTEXT: the induction hypothesis, L's
  // ensures at k - 1, becomes known. Dafny's automatic induction does not supply it here, so the
  // call is needed. With R2 on the prefix, the value after k events follows from the value after
  // k - 1. Here: in the first half of the evening, k events have hung k coats.
  lemma R3_hung(n: nat, k: nat)
    requires k <= n
    ensures OnRack(Evening(n)[..k]) == k
  {
    if k > 0 {
      R3_hung(n, k - 1);                                         // ◀ R3
      assert Evening(n)[..k][..k - 1] == Evening(n)[..k - 1];
    }
  }

  // R4 · `forall k | R(k) { L(n, k); }` (a forall statement whose body is one lemma call) changes
  // the CONTEXT: Dafny proves L at an arbitrary k in the range and concludes
  // `forall k :: R(k) ==> (L's ensures at k)`. It turns a lemma about one k into a fact about
  // every k.
  lemma R4_all(n: nat)
    ensures forall k :: 0 <= k <= n ==> OnRack(Evening(n)[..k]) == k
  {
    forall k | 0 <= k <= n { R3_hung(n, k); }   // ◀ R4
  }

  // R5 · `assert t[p] == x;` before a goal `x in t[..j]` changes the CONTEXT. Membership is an
  // `exists` over positions, and the verifier never invents a position: it tries only terms that
  // are already in the proof. Asserting the element at a concrete p < j supplies one.
  lemma R5_witness(t: seq<int>, c: int, j: int)
    requires forall i :: 0 <= i < |t| ==> t[i] == 2 * i
    requires 0 <= c < j <= |t|
    ensures 2 * c in t[..j]
  {
    assert t[c] == 2 * c;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 with a closed form that changes regime: the coats on the rack after every
  // prefix of the evening, k while coats are hung, 2 * n - k while they are fetched. One `if`
  // in the ensures; the proof does not split on it: R1 tells the verifier which event
  // Evening(n)[k - 1] is.
  lemma W1_evening(n: nat, k: nat)
    requires k <= 2 * n
    ensures OnRack(Evening(n)[..k]) == if k <= n then k else 2 * n - k
  {
    if k > 0 {
      W1_evening(n, k - 1);                                      // ◀ W1
      assert Evening(n)[..k][..k - 1] == Evening(n)[..k - 1];   // ◀ W1
    }
  }

  // W2 · R4 + W1: a bound over every prefix, from the exact value. The bound alone would not be
  // inductive (the count goes up, then down); the exact value is. After the forall statement the
  // fact is known at any particular k too, such as the peak k = n.
  lemma W2_bound(n: nat)
    ensures forall k :: 0 <= k <= 2 * n ==> 0 <= OnRack(Evening(n)[..k]) <= n
  {
    forall k | 0 <= k <= 2 * n { W1_evening(n, k); }   // ◀ W2
    // ? assert OnRack(Evening(n)[..n]) == n;
  }

  // W3 · R5 inside a forall statement with `ensures`: every Fetch(c) of the evening comes after
  // Hang(c). The body is more than one lemma call, so the statement needs its own `ensures`
  // (the conclusion), and the witness is the position of Hang(c). Write c: nat in the forall
  // statement: without it Dafny types c as int here, and Fetch(c) gets "value does not satisfy
  // the subset constraints of 'nat'".
  lemma W3_fetch_after_hang(n: nat)
    ensures forall j, c: nat :: 0 <= j < 2 * n && Evening(n)[j] == Fetch(c) ==> Hang(c) in Evening(n)[..j]
  {
    forall j, c: nat | 0 <= j < 2 * n && Evening(n)[j] == Fetch(c) ensures Hang(c) in Evening(n)[..j] {
      assert Evening(n)[c] == Hang(c);   // ◀ W3
    }
  }
}
