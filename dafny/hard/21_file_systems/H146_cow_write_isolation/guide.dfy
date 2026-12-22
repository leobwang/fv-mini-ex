/* Guide for H146 (Copy-on-write write isolation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/21_file_systems/H146_cow_write_isolation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H146` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no files, no blocks, no counts).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices, sequence update
`s[i := v]`, recursive functions, `{:induction false}` and induction on a prefix as in M258).
*/
module H146Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A shop's cash drawer: cs lists the coins in it, by value. Till(cs) is the cash in the drawer.
  // Like the exercise's counting functions it peels off the LAST coin.
  function Till(cs: seq<nat>): nat
  {
    if |cs| == 0 then 0 else Till(cs[..|cs| - 1]) + cs[|cs| - 1]
  }

  // A row of drawers: Cash(ds) is the cash in all of them, peeling off the last drawer.
  function Cash(ds: seq<seq<nat>>): nat
  {
    if |ds| == 0 then 0 else Cash(ds[..|ds| - 1]) + Till(ds[|ds| - 1])
  }

  // ds with coin i of drawer r exchanged for a coin worth x. The typed `var` is needed: the
  // one-line ds[r := ds[r][i := x]] does not resolve (see the Traps in cheatsheet.md).
  function Exchange(ds: seq<seq<nat>>, r: nat, i: nat, x: nat): seq<seq<nat>>
    requires r < |ds| && i < |ds[r]|
  {
    var d: seq<nat> := ds[r][i := x];
    ds[r := d]
  }

  // Every coin's value doubled: a sequence built by a comprehension.
  function Doubled(cs: seq<nat>): seq<nat>
  {
    seq(|cs|, i requires 0 <= i < |cs| => 2 * cs[i])
  }

  // After closing: an empty drawer is "doubled" (nothing changes), a full one is left alone.
  function Close(cs: seq<nat>): seq<nat>
  {
    if Till(cs) == 0 then Doubled(cs) else cs
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix cs[..n] when the statement updates one entry changes the
  // CONTEXT: the induction hypothesis about cs[..n][i := x] becomes known, and the verifier
  // knows by itself that this is the prefix of cs[i := x] (the probe): an update keeps the
  // length, so no sequence-equation assert is needed. Here: exchanging coin i for a coin worth x
  // moves the till by x - cs[i], written with both sides added up so that no nat goes negative.
  // If i is the last coin, Till's own unfolding gives it.
  lemma {:induction false} R1_exchange(cs: seq<nat>, i: nat, x: nat)
    requires i < |cs|
    ensures Till(cs[i := x]) + cs[i] == Till(cs) + x
  {
    var n := |cs| - 1;
    if i < n {
      // ? assert cs[i := x][..n] == cs[..n][i := x];
      R1_exchange(cs[..n], i, x);                          // ◀ R1
    }
  }

  // R2 · a lemma call at an argument YOU choose changes the CONTEXT: the lemma's `ensures` at
  // that argument becomes known. R1 speaks about every replacement value x; picking one
  // (here x = 0, an empty slot) turns its equation into a fact about cs alone, with no update
  // left in the goal. The verifier never picks the value for you.
  lemma {:induction false} R2_choose(cs: seq<nat>, i: nat)
    requires i < |cs|
    ensures cs[i] <= Till(cs)
  {
    // ? assert Till(cs[i := 0]) + cs[i] == Till(cs);
    R1_exchange(cs, i, 0);                                 // ◀ R2
  }

  // R3 · `forall i | R(i) { L(i); }` (a forall statement whose body is one lemma call) changes
  // the CONTEXT: L's `ensures` becomes known at every i with R(i). An equation between two
  // sequences then closes by itself: the verifier compares lengths and then element by element,
  // and the forall statement supplies every element. Here: an empty drawer (till 0) holds only
  // zero coins, so doubling every coin changes nothing. ({:induction false} keeps Dafny's own
  // induction on cs from proving it without the step.)
  lemma {:induction false} R3_forall(cs: seq<nat>)
    requires Till(cs) == 0
    ensures Doubled(cs) == cs
  {
    // ? assert |cs| > 0 ==> cs[0] == 0;
    forall i: nat | i < |cs| { R2_choose(cs, i); }         // ◀ R3
    // ? assert forall i: nat :: i < |cs| ==> cs[i] == 0;
  }

  // R4 · `if c { … }` in a lemma changes the CONTEXT: c is known inside the branch, so a lemma
  // whose `requires` holds only there must be called there. Split the proof the way the function
  // splits (Close tests Till(cs) == 0): each branch is a separate path to the `ensures`, and the
  // branch where Close returns cs needs no step. Called before the `if`, the same call fails its
  // precondition (the probe).
  lemma R4_branch(cs: seq<nat>)
    ensures Close(cs) == cs
  {
    // ? R3_forall(cs);
    if Till(cs) == 0 {
      R3_forall(cs);                                       // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 lifted one level: exchanging one coin for a cheaper one never raises the cash of the
  // whole row. Induction on the row of drawers from the end, split on where drawer r is: if
  // r < n, the exchange happens inside ds[..n] (the probe: the verifier knows it), so the
  // induction hypothesis is the call on ds[..n]; if r is the last drawer, Cash unfolds to the
  // untouched ds[..n] plus that drawer's till, and R1 on that drawer gives its change.
  lemma {:induction false} W1_lift(ds: seq<seq<nat>>, r: nat, i: nat, x: nat)
    requires r < |ds| && i < |ds[r]| && x <= ds[r][i]
    ensures Cash(Exchange(ds, r, i, x)) <= Cash(ds)
  {
    var n := |ds| - 1;
    if r < n {
      // ? assert Exchange(ds, r, i, x)[..n] == Exchange(ds[..n], r, i, x);
      W1_lift(ds[..n], r, i, x);                           // ◀ W1
    } else {
      R1_exchange(ds[r], i, x);                            // ◀ W1
    }
  }

  // W2 · R1 + R2 twice: two different coins together are at most the till. Exchange coin i for
  // an empty slot (R1 at x = 0): the till drops by exactly cs[i]. In the NEW drawer cs[i := 0],
  // coin j is still there (j != i, the probe), so R2 at that drawer bounds it by the smaller
  // till. The second call is on the updated sequence, not on cs.
  lemma {:induction false} W2_two_coins(cs: seq<nat>, i: nat, j: nat)
    requires i < |cs| && j < |cs| && i != j
    ensures cs[i] + cs[j] <= Till(cs)
  {
    R1_exchange(cs, i, 0);                                 // ◀ W2
    // ? assert cs[i := 0][j] == cs[j];
    R2_choose(cs[i := 0], j);                              // ◀ W2
  }
}
