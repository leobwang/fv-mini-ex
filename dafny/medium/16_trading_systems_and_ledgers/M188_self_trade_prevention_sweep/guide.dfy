/* Guide for M188 (Self-trade prevention modes).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M188_self_trade_prevention_sweep/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M188` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (parcels on a sorting belt).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, datatypes and
field access `p.kg`, sequences and slices `s[..k]`), and M184's scan loop.
*/
module M188Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A sorting belt carries parcels. A Parcel has a destination depot dest and a weight kg.
  // Weight(s) is the total weight of the parcels in s. Like the exercise's SumQ it peels off the
  // LAST element: Weight(s) is defined from Weight(s[..|s| - 1]).
  datatype Parcel = Parcel(dest: nat, kg: nat)

  function Weight(s: seq<Parcel>): nat {
    if |s| == 0 then 0 else Weight(s[..|s| - 1]) + s[|s| - 1].kg
  }

  // ==== Part R ===============================================================================

  // R1 · `break` changes the CONTEXT after the loop. The loop gets a second exit: after it, either
  // the invariants and the negated guard hold (the normal exit), or the state at the `break`. The
  // invariants are NOT checked at a `break`, and the body after it does not run on that pass.
  // A variable written only on the path to the `break` is not a loop variable: at the loop head
  // it keeps its value from before the loop, with no invariant. Here `found` is set only just
  // before `break`, so the first probe (at the head of every pass) is known.
  method R1_break(s: seq<Parcel>, d: nat) returns (i: nat, found: bool)
    ensures i <= |s|
    ensures found ==> i < |s| && s[i].dest == d
    ensures !found ==> i == |s|
  {
    i, found := 0, false;
    while i < |s|
      invariant i <= |s|
    {
      // ? assert !found;
      if s[i].dest == d {
        found := true;
        break;             // ◀ R1
      }
      i := i + 1;
    }
  }

  // R2 · splitting a sequence into two with a multiset invariant changes the GOAL LIST: the loop
  // must keep "the two outputs hold exactly the elements scanned so far",
  // multiset(a) + multiset(b) == multiset(s[..i]). Appending s[i] to a or b adds it on the left;
  // the right side grows from s[..i] to s[..i + 1], and the verifier splits that multiset only
  // after the step `assert s[..i + 1] == s[..i] + [s[i]];` writes it as a concatenation
  // (extensionality, as in M184's R5). Put the step first in the body, before i changes.
  // After the loop i == |s|, but multiset(s[..i]) is not yet multiset(s): one more step says
  // s[..i] IS s. The probe after it is R3's gap.
  method R2_split(s: seq<Parcel>, d: nat) returns (here: seq<Parcel>, away: seq<Parcel>)
    ensures multiset(here) + multiset(away) == multiset(s)
  {
    here, away := [], [];
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant multiset(here) + multiset(away) == multiset(s[..i])   // ◀ R2
    {
      assert s[..i + 1] == s[..i] + [s[i]];                           // ◀ R2
      if s[i].dest == d { here := here + [s[i]]; } else { away := away + [s[i]]; }
      i := i + 1;
    }
    assert s[..i] == s;                                             // ◀ R2
    // ? assert |here| + |away| == |s|;
  }

  // R3 · lengths are a separate invariant. A multiset equation does not hand back the lengths
  // of the sequences: after R2's loop |here| + |away| == |s| is unknown (R2's probe). If a goal
  // uses the count (here an ensures; in a book, an index such as |a| + |b|), the loop needs
  // `invariant |a| + |b| == i`. Every pass keeps it with no step.
  method R3_count(s: seq<Parcel>, d: nat) returns (here: seq<Parcel>, away: seq<Parcel>)
    ensures |here| + |away| == |s|
  {
    here, away := [], [];
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant multiset(here) + multiset(away) == multiset(s[..i])
      invariant |here| + |away| == i      // ◀ R3
    {
      assert s[..i + 1] == s[..i] + [s[i]];
      if s[i].dest == d { here := here + [s[i]]; } else { away := away + [s[i]]; }
      i := i + 1;
    }
  }

  // R4 · a running total over a last-element recursive function changes the GOAL LIST: the loop
  // keeps Weight(a) + Weight(b) == Weight(s[..i]). On the left, Weight(a + [x]) unfolds to
  // Weight(a) + x.kg by itself (the last element of a + [x] is x). On the right, Weight(s[..i + 1])
  // unfolds only after the same step as R2, so one assert serves both invariants (and the
  // exercise's two). After the loop, Weight(s[..i]) becomes Weight(s) through R2's last step.
  method R4_total(s: seq<Parcel>, d: nat) returns (here: seq<Parcel>, away: seq<Parcel>)
    ensures Weight(here) + Weight(away) == Weight(s)
  {
    here, away := [], [];
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant Weight(here) + Weight(away) == Weight(s[..i])    // ◀ R4
    {
      assert s[..i + 1] == s[..i] + [s[i]];                      // ◀ R4
      // ? assert Weight(here + [s[i]]) == Weight(here) + s[i].kg;
      if s[i].dest == d { here := here + [s[i]]; } else { away := away + [s[i]]; }
      i := i + 1;
    }
    assert s[..i] == s;                                        // ◀ R4
  }

  // R5 · a sum-append lemma by induction changes the CONTEXT of its callers: after
  // R5_append(a, b), Weight(a + b) == Weight(a) + Weight(b) is known for those a and b. Weight
  // peels off the last element, so the induction is on b: (a + b) without its last element is
  // a + (b without its last element), which the verifier sees only through an extensionality
  // step. The base case needs a + [] == a. `{:induction false}` turns off Dafny's automatic
  // induction here, so the recursive call is a step; without the attribute Dafny supplies the
  // induction hypothesis itself and the two asserts are all a body needs.
  lemma {:induction false} R5_append(a: seq<Parcel>, b: seq<Parcel>)
    ensures Weight(a + b) == Weight(a) + Weight(b)
    decreases |b|
  {
    if |b| == 0 {
      assert a + b == a;                                    // ◀ R5
    } else {
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];    // ◀ R5
      R5_append(a, b[..|b| - 1]);                           // ◀ R5
    }
  }

  // R6 · an invariant guarded by a parameter, `invariant m ==> P`, changes the GOAL LIST: P must
  // hold at every loop head only in the runs where m is true. Here, with all set, every parcel
  // is kept, so out is exactly the scanned prefix. Unguarded, P is false in the other runs (on
  // entry it holds, but a skipped parcel breaks it), and the probe shows it is not known.
  method R6_guard(s: seq<Parcel>, all: bool) returns (out: seq<Parcel>)
    ensures all ==> out == s
  {
    out := [];
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant all ==> out == s[..i]     // ◀ R6
    {
      // ? assert out == s[..i];
      if all || s[i].kg > 0 { out := out + [s[i]]; }
      i := i + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R5 at a split point: a belt cut at position i weighs the part before i plus the part
  // from i on. Call the lemma on the two slices, then say that s IS their concatenation
  // (extensionality); only both together give the equation about s itself.
  lemma W1_cut(s: seq<Parcel>, i: nat)
    requires i <= |s|
    ensures Weight(s) == Weight(s[..i]) + Weight(s[i..])
  {
    R5_append(s[..i], s[i..]);       // ◀ W1
    assert s == s[..i] + s[i..];     // ◀ W1
  }

  // W2 · R1 + R6: load parcels onto a truck from the front of the belt. In careful mode the
  // loader stops at the first parcel heavier than cap and leaves it, and everything after it,
  // on the belt; otherwise it loads only the light parcels and passes the heavy ones by. In
  // careful mode the load is the exact prefix before i (R6), and the parcel at a stop is the
  // heavy one: the `break` comes before the load changes and before i moves (R1).
  method W2_load(s: seq<Parcel>, cap: nat, careful: bool) returns (load: seq<Parcel>, stopped: bool)
    ensures careful ==> |load| <= |s| && load == s[..|load|]
    ensures careful && stopped ==> |load| < |s| && s[|load|].kg > cap
    ensures !careful ==> !stopped
  {
    load, stopped := [], false;
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant careful ==> load == s[..i]      // ◀ W2
    {
      if s[i].kg > cap {
        if careful {
          stopped := true;
          break;                                // ◀ W2
        }
      } else {
        load := load + [s[i]];
      }
      i := i + 1;
    }
  }
}
