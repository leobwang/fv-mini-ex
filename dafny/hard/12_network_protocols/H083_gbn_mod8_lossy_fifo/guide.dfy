/* Guide for H083 (Go-Back-N with 3-bit sequence numbers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/12_network_protocols/H083_gbn_mod8_lossy_fifo/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H083` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no packets, wire numbers, acks
or channels: a queue with a moving floor, and a counter machine).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sequences and slices, `%`), and from this topic: a protocol as Init, named steps and Next (M138,
M127), splitting Next with `if … { } else if exists … { var … :| … }` (M127's R3), and the
induction along a behavior (E108's InvAt).
*/
module H083Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Queues of ints. AllPos(q): every element is positive, said by index. Sorted(q): no element is
  // above a LATER one (a fact about pairs). Floor(lo, q): every element is at least lo.
  ghost predicate AllPos(q: seq<int>) { forall i :: 0 <= i < |q| ==> q[i] > 0 }

  ghost predicate Sorted(q: seq<int>) { forall a, b :: 0 <= a < b < |q| ==> q[a] <= q[b] }

  ghost predicate Floor(lo: int, q: seq<int>) { forall i :: 0 <= i < |q| ==> lo <= q[i] }

  // A 12-hour clock. A Stamp is a reading r on the clock face together with the true time t in
  // hours. t is a ghost field: specs, asserts and lemmas may read it, compiled code may not.
  const K := 12
  datatype Stamp = Stamp(r: int, ghost t: int)

  // A counter machine: it starts at 0 and moves by 2 either way. GTrace(t): t starts at GInit and
  // takes one GNext step at a time.
  datatype G = G(x: int)
  ghost predicate GInit(g: G) { g.x == 0 }
  ghost predicate GNext(g: G, g': G) { g'.x == g.x + 2 || g'.x == g.x - 2 }
  ghost predicate GTrace(t: seq<G>)
  {
    |t| >= 1 && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a per-element fact written by index, `forall i :: 0 <= i < |q| ==> P(q[i])`, changes the
  // CONTEXT for every queue built from q: the head removed (q[1..]), one element dropped
  // (q[..j] + q[j + 1..]) and one appended (q + [x]) all get it with no step. The same fact by
  // membership, `forall x :: x in q ==> P(x)`, gives none of the three: the verifier does not
  // connect `x in q[1..]` (or the dropped or appended queue) back to `x in q`.
  lemma R1_index(q: seq<int>, j: int)
    requires 0 <= j < |q|
    requires forall x :: x in q ==> x > 0
    requires AllPos(q)                    // ◀ R1
    ensures AllPos(q[1..])
    ensures AllPos(q[..j] + q[j + 1..])
    ensures AllPos(q + [5])
  {
  }

  // R2 · a pairwise fact, `forall a, b :: 0 <= a < b < |q| ==> q[a] <= q[b]`, changes the
  // CONTEXT when the head is taken: every element behind the head is then known to be at least
  // q[0], a bound that names the head. No fact about single elements gives that. The pairwise
  // fact itself survives removing the head (and dropping any element).
  lemma R2_pop(q: seq<int>)
    requires |q| > 0
    requires Sorted(q)                    // ◀ R2
    ensures Floor(q[0], q[1..])
    ensures Sorted(q[1..])
  {
  }

  // R3 · `%` with a constant modulus. Two times fewer than K hours apart with the same reading
  // are the same time: the verifier proves it with no step, but only with both window bounds in
  // the context. Without the lower bound, t could be now - 12. The probe: equal readings are
  // known either way; the window is what turns them into equal times.
  lemma R3_window(x: Stamp, now: int)
    requires x.r == x.t % K
    requires x.r == now % K
    requires now - K < x.t                // ◀ R3
    requires x.t < now + K
    ensures x.t == now
  {
    // ? assert x.t % K == now % K;
  }

  // R4 · decoding a reading from a known lower bound lo: lo + (r - lo) % K is the one time in
  // lo .. lo + K - 1 with reading r. `%` is Euclidean (0 <= (r - lo) % K < K even when r < lo),
  // so the decoded value is always in that range; it is the true time only when the true time is
  // there too. The step is the upper end of that window.
  lemma R4_decode(lo: int, x: Stamp)
    requires x.r == x.t % K
    requires lo <= x.t
    requires x.t < lo + K                 // ◀ R4
    ensures lo + (x.r - lo) % K == x.t
  {
    // ? assert 0 <= (x.r - lo) % K < K;
  }

  // R5 · the same fact with a modulus m that is a variable is out of reach: the verifier runs out
  // of resource on it. Keep the modulus a constant (the exercise's N), as R3 does with K.
  lemma R5_any_modulus(a: int, b: int, m: int)
    requires m > 0 && a % m == b % m
    requires b - m < a < b + m
  {
    // ? assert a == b;
  }

  // R6 · `{:induction false}` with a recursive call `R6_at(t, k - 1);` changes the CONTEXT: the
  // lemma's ensures at index k - 1, the induction hypothesis, becomes known, and with
  // GNext(t[k - 1], t[k]) (known from GTrace, the probe) it gives the ensures at k. Without the
  // call nothing is known about t[k - 1]. (`{:induction false}` keeps Dafny from trying an
  // induction of its own; the exercise's TraceSafe carries it.)
  lemma {:induction false} R6_at(t: seq<G>, k: int)
    requires GTrace(t) && 0 <= k < |t|
    ensures t[k].x % 2 == 0
  {
    if k > 0 {
      // ? assert GNext(t[k - 1], t[k]);
      R6_at(t, k - 1);                    // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a queue with a moving floor. QInv says every element is at least lo (by index,
  // R1) and the pairwise Sorted (R2). Pop makes the old head the new floor; Drop loses any
  // element; Push appends an element at least as big as every other and the floor. Without
  // Sorted, QInv is still true after Drop and Push, but Pop cannot keep it: the floor moves up to
  // q[0], and nothing says the rest is at least q[0].
  ghost predicate QInv(lo: int, q: seq<int>)
  {
    && Floor(lo, q)
    && Sorted(q)                          // ◀ W1
  }

  lemma W1_pop(lo: int, q: seq<int>)
    requires QInv(lo, q) && |q| > 0
    ensures QInv(q[0], q[1..])
  {
  }

  lemma W1_drop(lo: int, q: seq<int>, j: int)
    requires QInv(lo, q) && 0 <= j < |q|
    ensures QInv(lo, q[..j] + q[j + 1..])
  {
  }

  lemma W1_push(lo: int, q: seq<int>, x: int)
    requires QInv(lo, q) && lo <= x
    requires forall i :: 0 <= i < |q| ==> q[i] <= x
    ensures QInv(lo, q + [x])
  {
  }

  // W2 · R6 + a forall statement: the fact at every index of a trace. The forall statement proves
  // its ensures for an arbitrary k (here by R6 at k), and then the whole `forall k` is known.
  lemma {:induction false} W2_all(t: seq<G>)
    requires GTrace(t)
    ensures forall k :: 0 <= k < |t| ==> t[k].x % 2 == 0
  {
    forall k | 0 <= k < |t| ensures t[k].x % 2 == 0 {
      R6_at(t, k);                        // ◀ W2
    }
  }
}
