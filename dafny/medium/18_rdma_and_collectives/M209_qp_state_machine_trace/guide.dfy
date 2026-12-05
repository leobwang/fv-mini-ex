/* Guide for M209 (QP state machine: no send without RTR then RTS).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M209_qp_state_machine_trace/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M209` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a door, not a queue pair).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, sequences and slices,
`exists` and `forall`).
*/
module M209Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A door driven by commands. DStep(d, c) is the door after command c: Unlock opens the lock,
  // Lock closes it, Push opens a shut door, Pull shuts an open one; any other pair changes nothing.
  // DRun(t) is the door after the commands of t, from Locked. Like the exercise's Run, it peels off
  // the LAST command: DRun(t) is defined from DRun(t[..|t| - 1]).
  datatype Door = Locked | Shut | Open
  datatype Cmd = Unlock | Lock | Push | Pull

  function DStep(d: Door, c: Cmd): Door
  {
    match (d, c)
    case (Locked, Unlock) => Shut
    case (Shut, Lock)     => Locked
    case (Shut, Push)     => Open
    case (Open, Pull)     => Shut
    case _                => d
  }

  function DRun(t: seq<Cmd>): Door
  {
    if |t| == 0 then Locked else DStep(DRun(t[..|t| - 1]), t[|t| - 1])
  }

  // Opened(t, k): command k was a Push that met a shut door, so it opened the door.
  predicate Opened(t: seq<Cmd>, k: int)
  {
    0 <= k < |t| && t[k] == Push && DRun(t[..k]) == Shut
  }

  // OpenSince(t, k, n): command k opened the door and no Pull came after it, before position n.
  ghost predicate OpenSince(t: seq<Cmd>, k: int, n: int)
  {
    0 <= k < n <= |t| && Opened(t, k) && forall q :: k < q < n ==> t[q] != Pull
  }

  // ==== Part R ===============================================================================

  // R1 · `assert t[..n][..n - 1] == t[..n - 1];` changes the CONTEXT. DRun(t[..n]) is defined
  // from DRun(t[..n][..|t[..n]| - 1]), and the verifier does not see by itself that this prefix of
  // a prefix is t[..n - 1]. The assert makes it compare the two sequences element by element
  // (extensionality); afterwards DRun(t[..n]) unfolds to DStep(DRun(t[..n - 1]), t[n - 1]).
  lemma R1_unfold(t: seq<Cmd>, n: int)
    requires 0 < n <= |t|
    ensures DRun(t[..n]) == DStep(DRun(t[..n - 1]), t[n - 1])
  {
    // ? assert t[..n][n - 1] == t[n - 1];
    assert t[..n][..n - 1] == t[..n - 1];   // ◀ R1
  }

  // R2 · `{:induction false}` plus a recursive call `L(t, n - 1);` changes the CONTEXT. With
  // {:induction false} Dafny assumes nothing about smaller n by itself; the call is the induction
  // hypothesis: L's ensures at n - 1 becomes known. (The call needs n - 1 to satisfy L's requires,
  // and n - 1 < n for termination.)
  lemma {:induction false} R2_no_push_no_open(t: seq<Cmd>, n: int)
    requires 0 <= n <= |t|
    requires forall k :: 0 <= k < n ==> t[k] != Push
    ensures DRun(t[..n]) != Open
  {
    if n > 0 {
      // ? assert DRun(t[..n - 1]) != Open;
      R2_no_push_no_open(t, n - 1);           // ◀ R2
      assert t[..n][..n - 1] == t[..n - 1];
    }
  }

  // R3 · `k :| P(k);` changes the CONTEXT. From a known `exists k :: P(k)` it picks one such k and
  // names it; afterwards P(k) is known and nothing else about k. Here k is declared first (as 0)
  // only so that the file still resolves with the step commented out; usually you write
  // `var k :| P(k);`. (n1 stands for n + 1: inside `exists k :: OpenSince(t, k, n + 1)` the term
  // `n + 1` would leave the quantifier without a trigger, a warning, and warnings are errors.)
  lemma R3_name(t: seq<Cmd>, n: int, n1: int)
    requires 0 <= n < |t| && n1 == n + 1 && t[n] != Pull
    requires exists k :: OpenSince(t, k, n)
    ensures exists k :: OpenSince(t, k, n1)
  {
    var k := 0;
    k :| OpenSince(t, k, n);                  // ◀ R3
    // ? assert Opened(t, k);
    assert OpenSince(t, k, n1);
  }

  // R4 · `assert P(w);` before an `exists x :: P(x)` goal changes the CONTEXT. The verifier never
  // invents a witness: it tries only terms already in the proof. Asserting P at a concrete w puts
  // the term P(w) in, and the `exists` follows. Here the witness is the last command itself.
  lemma R4_witness(t: seq<Cmd>, n: int, n1: int)
    requires 0 <= n < |t| && n1 == n + 1 && t[n] == Push && DRun(t[..n]) == Shut
    ensures exists k :: OpenSince(t, k, n1)
  {
    // ? assert Opened(t, n);
    assert OpenSince(t, n, n1);               // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1 + R3 + R4: an open door was opened by some Push with no Pull since.
  //   induction on n (R2), unfold DRun one command (R1), then split on the door before the last
  //   command: it was already open (name the old witness, R3, and assert it at n), or the last
  //   command opened it (it is the witness, R4).
  lemma {:induction false} W1_open_since(t: seq<Cmd>, n: int)
    requires 0 <= n <= |t|
    ensures DRun(t[..n]) == Open ==> exists k :: OpenSince(t, k, n)
  {
    if n > 0 {
      W1_open_since(t, n - 1);
      assert t[..n][..n - 1] == t[..n - 1];   // ◀ W1
      if DRun(t[..n]) == Open {
        if DRun(t[..n - 1]) == Open {
          var k :| OpenSince(t, k, n - 1);
          assert OpenSince(t, k, n);          // ◀ W1
        } else {
          // ? assert t[n - 1] == Push;
          assert OpenSince(t, n - 1, n);      // ◀ W1
        }
      }
    }
  }

  // W2 · using W1 at one position: a Pull that changed the door met an open door, so W1's
  // implication applies there.
  lemma W2_pull_had_push(t: seq<Cmd>, n: int)
    requires 0 <= n < |t| && t[n] == Pull && DStep(DRun(t[..n]), t[n]) != DRun(t[..n])
    ensures exists k :: OpenSince(t, k, n)
  {
    // ? assert DRun(t[..n]) == Open;
    W1_open_since(t, n);                      // ◀ W2
  }
}
