/* Guide for M166 (Wait-die has no deadlock cycle).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M166_wait_die_acyclic/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M166` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers, not transactions).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices `s[1..]`, sets,
maps, tuples `.0`/`.1`).
*/
module M166Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s is a sequence of numbers. Up(s): each number is smaller than the next one. Chain(s): s has
  // at least two numbers and goes Up. Both are ghost: specs, asserts and lemmas may use them.
  ghost predicate Up(s: seq<int>) {
    forall i :: 0 <= i < |s| - 1 ==> s[i] < s[i + 1]
  }

  ghost predicate Chain(s: seq<int>) { |s| >= 2 && Up(s) }

  // Huts on a mountain. alt maps a hut's id to its altitude; D is a set of trails (x, y), each
  // from hut x down to hut y. Descending(alt, D): both ends of every trail have an altitude, and
  // every trail goes down. Linked(D, hs): each hut in the list hs has a trail in D to the next.
  predicate Descending(alt: map<nat, int>, D: set<(nat, nat)>) {
    forall e | e in D :: e.0 in alt && e.1 in alt && alt[e.0] > alt[e.1]
  }

  ghost predicate Linked(D: set<(nat, nat)>, hs: seq<nat>) {
    forall i :: 0 <= i < |hs| - 1 ==> (hs[i], hs[i + 1]) in D
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `R1_rise(s[1..]);` changes the CONTEXT: it is the induction
  // hypothesis. The lemma's ensures becomes known at s[1..], the sequence without its first
  // element: s[1..][0] is s[1], and its last element is s's last, so the call says
  // s[1] < s[|s| - 1]. Up(s) gives s[0] < s[1], and the two together give the ensures. The call
  // must satisfy the requires at s[1..] (|s| > 2 makes it long enough) and get smaller (s[1..] is
  // a slice of s, so the default measure accepts it). {:induction false} turns off Dafny's own
  // induction, so the hypothesis comes only from this call.
  lemma {:induction false} R1_rise(s: seq<int>)
    requires Chain(s)
    ensures s[0] < s[|s| - 1]
  {
    if |s| > 2 {
      R1_rise(s[1..]);                                                    // ◀ R1
      // ? assert s[1] < s[|s| - 1];
    }
  }

  // R2 · strengthening changes the GOAL. "The ends differ" cannot be proved by induction on its
  // own: the hypothesis for s[1..] says s[1] != s[|s| - 1], and with s[0] < s[1] that says
  // nothing about s[0] against the last element. The stronger statement "the first is smaller
  // than the last" (R1) carries through the induction; prove that, then derive the weak one from
  // it by one call. The recursive call below is the weak statement's own hypothesis: the probes
  // show what it gives and what it does not.
  lemma {:induction false} R2_ends_differ(s: seq<int>)
    requires Chain(s)
    ensures s[0] != s[|s| - 1]
  {
    if |s| > 2 {
      R2_ends_differ(s[1..]);
      // ? assert s[1] != s[|s| - 1];
      // ? assert s[0] != s[|s| - 1];
    }
    R1_rise(s);                                                           // ◀ R2
  }

  // R3 · mentioning a term (`assert (hs[0], hs[1]) in D;`) changes the CONTEXT. Linked and
  // Descending are forall facts, and the verifier uses a forall fact only at terms already in the
  // proof that match its trigger (the term pattern it picks from the body: for Linked, the two
  // terms hs[i] and hs[i + 1] together). Linked at i = 0 needs the pair (hs[0], hs[1]); the ensures
  // mentions only hs[0], so Linked is never used there, and so neither is Descending. Asserting
  // that the first trail is in D puts the pair into the proof: Linked proves the assert, and
  // Descending then applies to that trail.
  lemma R3_first_hut(alt: map<nat, int>, D: set<(nat, nat)>, hs: seq<nat>)
    requires Descending(alt, D) && Linked(D, hs) && |hs| >= 2
    ensures hs[0] in alt
  {
    assert (hs[0], hs[1]) in D;                                           // ◀ R3
    // ? assert hs[1] in alt && alt[hs[0]] > alt[hs[1]];
  }

  // R4 · `forall x | R(x) { L(x); }` (a forall statement) changes the CONTEXT: it proves L's
  // ensures for an arbitrary x with R(x), then knows `forall x :: R(x) ==> (L's ensures at x)`.
  // When the body is a single lemma call, Dafny takes that lemma's ensures as the conclusion, and
  // the call's requires must follow from R(x). This turns a lemma about one sequence into a fact
  // about all of them.
  lemma R4_all()
    ensures forall s :: Chain(s) ==> s[0] != s[|s| - 1]
  {
    forall s | Chain(s) { R2_ends_differ(s); }                            // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: a forall statement whose body calls the STRONG lemma directly. Its conclusion
  // is "first < last" for every chain, and the weaker ensures (the ends differ) follows from it,
  // with no lemma for the weak statement at all.
  lemma W1_all_strong()
    ensures forall s :: Chain(s) ==> s[0] != s[|s| - 1]
  {
    forall s | Chain(s) { R1_rise(s); }                                   // ◀ W1
  }
}
