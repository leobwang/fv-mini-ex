// M078 | Subset sum | 15-20 min | dynamic programming, existential spec, ghost predicate, assign such that, witnesses, seq comprehension, forall statement
// GOAL
//   items: seq<nat> lists item sizes. A mask: seq<bool> chooses items: mask[k] means item k is
//   picked. Picked(items, mask) is the sum of items[k] over the k < |mask| with mask[k] (a
//   ghost function, recursive on the last bit; it needs |mask| <= |items|). Return ok == true
//   exactly when some mask of length |items| picks items summing to target. So ok == false is
//   a proof that NO subset works. Decide it with rows of booleans, rows 0..|items|, keeping only
//   the current one: entry s of row i says whether the first i items (row 0: none) have a
//   subset summing to s.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SubsetSum
  1. Below the method, declare your own ghost predicate Makes(items, i, s): some mask m with
     |m| == i has Picked(items, m) == s. It needs requires i <= |items| (Picked's requires).
     Proving a Makes fact means naming a witness mask; using one means picking it with :|.  R1, R2
  2. Below it, a lemma Step(items, i, s) with requires i < |items|: Makes at i + 1 holds exactly
     when s is made without item i, or items[i] <= s and s - items[i] is made without it.
     One `if` per known fact, each starting with var m :| … (R2):
       a mask of length i + 1: its prefix m[..i] is the witness; one assert that unfolds
       Picked(items, m) one bit names it;                                                    R4
       a mask of length i: extend it by false, or by true; one extensionality assert each.   R3
     W1 is this lemma for a frog that rests or hops.                                          W1
  3. Row 0: row := seq(target + 1, s => s == 0). With no items only s = 0 is made, and the
     verifier knows that with no step (R1's probes).                                          R1
  4. One pass per item: for i := 0 to |items|. Two invariants: the row has target + 1
     entries, and row[s] <==> Makes(items, i, s) for every s <= target (W2's requires).    W2
  5. The body builds the next row with a seq comprehension (its lambda indexes the old row, so
     it needs a requires), proves it right for every s with one forall statement that calls
     Step and carries an ensures, then sets row to it. W2 is this body for the frog.     R5, W2
  6. After the loop: ok := row[target]. Makes at |items| unfolds to the ensures by itself.  R1
  Checkpoints, with the invariants written as in H3. The forall statement without its ensures
  (the bare form forall s | … { Step(items, i, s); }): "this invariant could not be proved to
  be maintained by the loop" on the Makes invariant. Without the length invariant: three
  "index out of range", at row[s] in the Makes invariant, in the comprehension and at
  row[target]. Without the requires in the comprehension: one "index out of range", on the
  comprehension's line. Without step 2's assert for the long mask, or without either
  extensionality assert: "a postcondition could not be proved on this return path" on
  Step's ensures (reported at Step's last `if`).
*/

// BEGIN SPEC
ghost function Picked(items: seq<nat>, mask: seq<bool>): nat
  requires |mask| <= |items|
{
  if |mask| == 0 then 0
  else Picked(items, mask[..|mask| - 1]) + (if mask[|mask| - 1] then items[|mask| - 1] else 0)
}

method SubsetSum(items: seq<nat>, target: nat) returns (ok: bool)
  ensures ok <==> exists mask: seq<bool> :: |mask| == |items| && Picked(items, mask) == target
// END SPEC
{
  var row := seq(target + 1, s => s == 0);
  for i := 0 to |items|
    invariant |row| == target + 1
    invariant forall s :: 0 <= s <= target ==> (row[s] <==> Makes(items, i, s))
  {
    var c := items[i];
    var next := seq(target + 1, s requires 0 <= s <= target => row[s] || (c <= s && row[s - c]));
    // WHY: with ensures, each s is proved on its own. The bare form's conclusion is a forall whose
    // trigger is {Makes(items, i, s), Makes(items, i, s - items[i])}; the invariant's term
    // Makes(items, i + 1, s) is not in it, so that goal does not fire it (W2).
    forall s | 0 <= s <= target
      ensures next[s] <==> Makes(items, i + 1, s)
    {
      Step(items, i, s);
    }
    row := next;
  }
  ok := row[target];
}

// Makes(items, i, s): some mask of the first i items picks exactly s.
ghost predicate Makes(items: seq<nat>, i: nat, s: nat)
  requires i <= |items|
{
  exists m: seq<bool> :: |m| == i && Picked(items, m) == s
}

lemma Step(items: seq<nat>, i: nat, s: nat)
  requires i < |items|
  ensures Makes(items, i + 1, s) <==> Makes(items, i, s) || (items[i] <= s && Makes(items, i, s - items[i]))
{
  if Makes(items, i + 1, s) {
    var m :| |m| == i + 1 && Picked(items, m) == s;
    // WHY: mentions Picked(items, m[..i]), the witness for row i; the verifier never invents one
    assert Picked(items, m) == Picked(items, m[..i]) + (if m[i] then items[i] else 0);
  }
  if Makes(items, i, s) {
    var m :| |m| == i && Picked(items, m) == s;
    // WHY: Picked(items, m + [false]) unfolds to Picked(items, m) only once the prefix is seen to be m
    assert (m + [false])[..i] == m;
  }
  if items[i] <= s && Makes(items, i, s - items[i]) {
    var m :| |m| == i && Picked(items, m) == s - items[i];
    assert (m + [true])[..i] == m;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Picked is ghost, so no code can search masks; a row of booleans can. Name the row's meaning
    as a predicate Makes(items, i, s) (R1) and prove once, in a lemma, how row i + 1 follows
    from row i (W1). The loop then only rebuilds rows (W2).
H2. Step's three cases: from a mask of length i + 1 take its prefix (R2 + R4); from a mask of
    length i append false or true (R2 + R3). The loop keeps two invariants: the row's length
    and row[s] <==> Makes(items, i, s). Prove the next row with
    forall s | 0 <= s <= target ensures … { Step(items, i, s); }, as W2 does.
H3. ghost predicate Makes(items: seq<nat>, i: nat, s: nat) requires i <= |items|
      { exists m: seq<bool> :: |m| == i && Picked(items, m) == s }
    Step's ensures: Makes(items, i + 1, s) <==>
      Makes(items, i, s) || (items[i] <= s && Makes(items, i, s - items[i]))
    Step's asserts: assert Picked(items, m) == Picked(items, m[..i]) + (if m[i] then items[i] else 0);
                    assert (m + [false])[..i] == m;   and   assert (m + [true])[..i] == m;
    loop:  invariant |row| == target + 1
           invariant forall s :: 0 <= s <= target ==> (row[s] <==> Makes(items, i, s))
    body:  var c := items[i];
           var next := seq(target + 1, s requires 0 <= s <= target => row[s] || (c <= s && row[s - c]));
*/
