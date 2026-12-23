/* Guide for M113 (Stream equality from finite observations).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole declaration shows an alternative on purpose, broken or not.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M113_stream_equality_from_observations/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M113` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no gates, no stream of any T).
Assumed: E103 (a codatatype stream, corecursive functions, equality of two streams) and Dafny
basics (lemmas that call themselves, `{:induction false}`, `forall` statements, lemma calls).
*/
module M113Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // IStream<T>: an infinite sequence of T values, SCons(hd, tl). Up(n) is n, n + 1, n + 2, …, and
  // Shift(k, s) adds k to every element of s (E103). At(s, i) is the element at position i: hd at
  // 0, else At(tl, i - 1). AtUp says what Up holds at every position; it is proved like R1 (its
  // `decreases i` is explained at R2's last probe).
  codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)

  function Up(n: int): IStream<int> { SCons(n, Up(n + 1)) }

  function Shift(k: int, s: IStream<int>): IStream<int> { SCons(s.hd + k, Shift(k, s.tl)) }

  function At<T>(s: IStream<T>, i: nat): T { if i == 0 then s.hd else At(s.tl, i - 1) }

  lemma {:induction false} AtUp(n: int, i: nat)
    ensures At(Up(n), i) == n + i
    decreases i
  {
    if i > 0 { AtUp(n + 1, i - 1); }
  }

  // ==== Part R ===============================================================================

  // R1 · induction on a position i changes the CONTEXT. At(Shift(k, s), i) unfolds one step to
  // At(Shift(k, s.tl), i - 1): the same statement for the tail stream, one position earlier. The
  // recursive call at (s.tl, i - 1) adds exactly that fact. The verifier unfolds a fixed position
  // (1, 2) by itself, but not an arbitrary i. `{:induction false}` keeps Dafny from doing the
  // induction by itself, so the call is needed.
  lemma {:induction false} R1_at_shift(k: int, s: IStream<int>, i: nat)
    ensures At(Shift(k, s), i) == At(s, i) + k
  {
    // ? assert At(Shift(k, s), 1) == At(s, 1) + k;
    if i > 0 {
      R1_at_shift(k, s.tl, i - 1);                // ◀ R1
    }
  }

  // R2 · `s ==#[k] t` with k: nat (prefix equality) changes the GOAL: s and t agree on their
  // first k elements. For k == 0 it holds by itself. For k > 0 it means s.hd == t.hd and
  // s.tl ==#[k - 1] t.tl: heads now, and the tails one level shallower. So it is proved by
  // induction on k, with the recursive call at the tails and k - 1. The verifier unfolds a small
  // fixed k by itself, not an arbitrary one. Stream parameters do not count in the default
  // `decreases` (a codatatype has no well-founded order): here it is (k, n), and k goes down. Put
  // an int before k and the default starts with that int (the probe declaration below).
  lemma {:induction false} R2_prefix(k: nat, n: int)
    ensures Shift(0, Up(n)) ==#[k] Up(n)
  {
    // ? assert Shift(0, Up(n)) ==#[2] Up(n);
    if k > 0 {
      R2_prefix(k - 1, n + 1);                    // ◀ R2
    }
  }
  // ? lemma {:induction false} R2_order(n: int, k: nat) ensures Shift(0, Up(n)) ==#[k] Up(n) { if k > 0 { R2_order(n + 1, k - 1); } }

  // R3 · `assert At(s, 0) == At(t, 0);` changes the CONTEXT. A `forall` hypothesis is used only at
  // terms already in the proof that match its trigger (here At(s, i)). The goal s.hd == t.hd has
  // no At in it, so the hypothesis is never used. The assert mentions At(s, 0): the hypothesis
  // fires at i = 0, and At(s, 0) unfolds to s.hd.
  lemma R3_heads(s: IStream<int>, t: IStream<int>)
    requires forall i: nat :: At(s, i) == At(t, i)
    ensures s.hd == t.hd
  {
    // ? assert s.hd == t.hd;
    assert At(s, 0) == At(t, 0);                  // ◀ R3
  }

  // R4 · a `forall i: nat ensures Q(i) { … }` statement that shifts the position changes the
  // CONTEXT: afterwards `forall i: nat :: Q(i)` is known. Here Q(i) is the hypothesis for the
  // TAILS, At(s.tl, i) == At(t.tl, i). It is the hypothesis at i + 1, but nothing mentions
  // At(s, i + 1) until the body's assert does; then At(s, i + 1) unfolds to At(s.tl, i).
  lemma R4_tails(s: IStream<int>, t: IStream<int>)
    requires forall i: nat :: At(s, i) == At(t, i)
    ensures forall i: nat :: At(s.tl, i) == At(t.tl, i)
  {
    // ? assert At(s.tl, 0) == At(t.tl, 0);
    forall i: nat ensures At(s.tl, i) == At(t.tl, i) {
      assert At(s, i + 1) == At(t, i + 1);        // ◀ R4
    }
  }

  // R5 · `forall k: nat ensures s ==#[k] t { L(k); }` changes the CONTEXT: s and t agree on every
  // finite prefix, and from that Dafny concludes s == t (two streams that agree on every prefix are
  // equal). This is equality from finite observations: no `greatest lemma` and no hidden depth.
  // The prefix lemma L supplies each prefix; it needs no other help.
  lemma R5_shift_zero(n: int)
    ensures Shift(0, Up(n)) == Up(n)
  {
    // ? assert Shift(0, Up(n)) ==#[5] Up(n);
    forall k: nat ensures Shift(0, Up(n)) ==#[k] Up(n) { R2_prefix(k, n); }   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: a stream that holds m + i at every position i agrees with Up(m) on the
  // first k elements. For k > 0: the heads from the hypothesis at 0 (R3); the hypothesis for the
  // tail, where position i holds (m + 1) + i, from a shifting forall (R4); then the call at the
  // tails and k - 1 (R2). k comes before m, so the default `decreases` is (k, m).
  lemma {:induction false} W1_up_prefix(s: IStream<int>, k: nat, m: int)
    requires forall i: nat :: At(s, i) == m + i
    ensures s ==#[k] Up(m)
  {
    if k > 0 {
      assert At(s, 0) == m;                       // ◀ W1
      forall i: nat ensures At(s.tl, i) == m + 1 + i {
        assert At(s, i + 1) == m + i + 1;         // ◀ W1
      }
      W1_up_prefix(s.tl, k - 1, m + 1);           // ◀ W1
    }
  }

  // W2 · R5 + W1: such a stream IS Up(m), from every prefix.
  lemma W2_up_eq(s: IStream<int>, m: int)
    requires forall i: nat :: At(s, i) == m + i
    ensures s == Up(m)
  {
    forall k: nat ensures s ==#[k] Up(m) { W1_up_prefix(s, k, m); }   // ◀ W2
  }

  // W3 · R1 + W2: E103 proved Shift(k, Up(n)) == Up(n + k) by coinduction. Here it follows from
  // what one sees at each position: a `forall` statement over i whose body calls the position
  // lemmas (R1 for Shift, AtUp for Up), then W2 on the stream. A lambda applied to an argument is
  // evaluated by the verifier by itself (the probe).
  lemma W3_shift_up(k: int, n: int)
    ensures Shift(k, Up(n)) == Up(n + k)
  {
    // ? assert ((x: int) => x + k)(n) == n + k;
    forall i: nat ensures At(Shift(k, Up(n)), i) == n + k + i {
      R1_at_shift(k, Up(n), i);                   // ◀ W3
      AtUp(n, i);                                 // ◀ W3
    }
    W2_up_eq(Shift(k, Up(n)), n + k);             // ◀ W3
  }
}
