/* Guide for M156 (LSM merge of two sorted runs with shadowing).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M156_lsm_merge_two_runs/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M156` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a badge register, not runs).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, sequences and
slices, datatypes, lemmas and lemma calls).
*/
module M156Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A badge register: a seq of (badge number, badge) pairs, numbers increasing. A badge is
  // Valid(level) or Revoked. Look(s, n) is what the register says about number n: Present(badge)
  // or Absent. Like the exercise's lookup, it reads from the FRONT: the first pair, then s[1..].
  datatype Badge = Valid(level: int) | Revoked
  datatype Found = Absent | Present(b: Badge)

  ghost predicate Increasing(s: seq<(int, Badge)>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i].0 < s[j].0
  }

  ghost function Look(s: seq<(int, Badge)>, n: int): Found {
    if |s| == 0 then Absent else if s[0].0 == n then Present(s[0].1) else Look(s[1..], n)
  }

  // ==== Part R ===============================================================================

  // R1 · the unread rest `s[i..]` changes the CONTEXT, with no step: a front-recursive lookup on
  // s[i..] unfolds one pair by itself. At the pair's own number it gives that pair; at any other
  // number it is the lookup on s[i + 1..]. s[0..] is s, and s[|s|..] is empty. So an invariant
  // that talks about "the rest" s[i..] moves one pair forward with no help when i becomes i + 1.
  method R1_rest(s: seq<(int, Badge)>, i: nat, n: int)
    requires i < |s|
  {
    // ? assert s[0..] == s;
    // ? assert Look(s[i..], s[i].0) == Present(s[i].1);
    // ? assert s[i].0 != n ==> Look(s[i..], n) == Look(s[i + 1..], n);
    // ? assert Look(s[|s|..], n) == Absent;
    // ? assert Look(s[i..], n) == Look(s, n);
  }

  // R2 · `assert (s + [x])[1..] == s[1..] + [x];` changes the CONTEXT. A loop builds its output at
  // the BACK (out + [x]), but Look reads from the FRONT, so a lemma about Look(s + [x], n) goes by
  // induction on s. Dafny supplies the induction by itself (the lemma at s[1..]), but that is
  // about s[1..] + [x], while unfolding Look(s + [x], n) gives (s + [x])[1..]. The assert makes
  // the verifier compare the two element by element; then they are the same term
  // (extensionality: sequences equal element by element are equal).
  lemma R2_LookAppend(s: seq<(int, Badge)>, x: (int, Badge))
    ensures forall n :: Look(s + [x], n) == if Look(s, n).Present? then Look(s, n) else if x.0 == n then Present(x.1) else Absent
  {
    if |s| > 0 {
      // ? assert (s + [x])[0] == s[0];
      assert (s + [x])[1..] == s[1..] + [x];               // ◀ R2
    }
  }

  // R3 · a lemma call `L(t, n);` changes the CONTEXT: its ensures at those arguments becomes
  // known, after its requires is proved there. R3_AllAbove has an EMPTY body: Dafny proves it by
  // induction on s by itself. That does not make its fact known anywhere else: a method that
  // needs it must still call it. The call is where you pick the arguments, here the rest after
  // pair i and pair i's own number. (The exercise's below-head lemma asks instead for a sorted,
  // NONEMPTY run with n below its first key, so an empty rest fails its requires.)
  lemma R3_AllAbove(s: seq<(int, Badge)>, n: int)
    requires forall t :: 0 <= t < |s| ==> n < s[t].0
    ensures Look(s, n) == Absent
  {}

  method R3_use(s: seq<(int, Badge)>, i: nat)
    requires Increasing(s) && i < |s|
    ensures Look(s[i + 1..], s[i].0) == Absent
  {
    // ? assert Look(s[i + 1..], s[i].0) == Absent;
    // ? R3_AllAbove(s[i..], s[i].0);
    R3_AllAbove(s[i + 1..], s[i].0);                        // ◀ R3
  }

  // R4 · `decreases a - i + b - j` changes the GOAL LIST. For a guard `i < a || j < b` Dafny
  // guesses no measure, so the loop has no termination proof until you give one. Each pass moves
  // one of the two counters, so the total distance left goes down by at least 1. It must also stay
  // >= 0, which needs the bound invariants: the guard alone does not give i <= a after a pass.
  method R4_two(a: nat, b: nat)
  {
    var i, j := 0, 0;
    while i < a || j < b
      invariant i <= a && j <= b                            // ◀ R4
      decreases a - i + b - j                               // ◀ R4
    {
      if i < a { i := i + 1; } else { j := j + 1; }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: keep only the Valid badges (drop the Revoked ones), in order. Kept(s, n) is
  // what the result must say about n. Two invariants carry the loop:
  //   - every number already in out is below the next pair's number: that keeps out Increasing
  //     when s[i] is appended;
  //   - "out, then the rest": for every n, Kept(s, n) is out's answer if out has n, and otherwise
  //     the answer of the rest s[i..] (R1 moves it to s[i + 1..]).
  // Appending s[i] calls the append lemma (R2). Skipping a Revoked s[i] calls R3: its number
  // cannot reappear in the rest s[i + 1..].
  ghost function Kept(s: seq<(int, Badge)>, n: int): Found {
    if Look(s, n).Present? && Look(s, n).b.Valid? then Look(s, n) else Absent
  }

  method W1_keep_valid(s: seq<(int, Badge)>) returns (out: seq<(int, Badge)>)
    requires Increasing(s)
    ensures Increasing(out)
    ensures forall n :: Look(out, n) == Kept(s, n)
  {
    out := [];
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant Increasing(out)
      invariant forall t :: 0 <= t < |out| && i < |s| ==> out[t].0 < s[i].0     // ◀ W1
      invariant forall n :: Kept(s, n) == if Look(out, n).Present? then Look(out, n) else Kept(s[i..], n)  // ◀ W1
    {
      if s[i].1.Valid? {
        R2_LookAppend(out, s[i]);                            // ◀ W1
        out := out + [s[i]];
      } else {
        R3_AllAbove(s[i + 1..], s[i].0);                     // ◀ W1
      }
      i := i + 1;
    }
  }
}
