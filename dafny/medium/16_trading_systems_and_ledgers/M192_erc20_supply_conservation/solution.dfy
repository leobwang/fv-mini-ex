// M192 | ERC-20 supply conservation | 15-20 min | class, Valid(), modifies this, sum-update lemma, induction, map with tuple keys, trading systems
// GOAL
//   A token ledger in the style of ERC-20, Ethereum's standard interface for a fungible token
//   (every token is interchangeable, so the ledger keeps only balances), cut down to transfer,
//   approve, transferFrom, mint and burn: no events, and no overflow of Ethereum's 256-bit
//   unsigned integers (nat is unbounded). An address is an index into bal, and bal[a] is the
//   number of tokens address a holds. supply is the number of tokens in existence.
//   allow[(owner, spender)] is an allowance: how many of owner's tokens spender may still move
//   (an absent key means 0; Allowance reads it that way). Valid() is the class invariant: the
//   books balance, supply == Sum(bal). Moved(b0, b1, from, to, amt) says b1 is b0 with amt
//   tokens taken from address `from` and given to address `to` (so b1 == b0 when from == to).
//   Prove SumUpdate, which says how Sum changes when one entry changes; then write the five
//   methods. Each one that can fail returns ok == false, with nothing changed, exactly when a
//   balance or an allowance is too small; on success it has exactly the stated effect. Only
//   Mint and Burn change supply.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · SumUpdate
  1. Induction on i, following Sum's head-first shape s[0] + Sum(s[1..]): split on i == 0.      R1
  2. i == 0: the head changes and the tail s[1..] is untouched. No step: Sum unfolds one
     level on both sides by itself.
  3. i > 0: the head is untouched and the change sits in the tail, at position i - 1. One
     recursive call on the tail gives the tail's equation. Nothing else: Dafny knows
     s[i := v][1..] == s[1..][i - 1 := v] by itself (R1's probe).                              R1
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path" on the ensures. The call
  SumUpdate(s, i - 1, v) instead of the tail call: the same error (an equation about
  s[i - 1 := v] says nothing about s[i := v]).
*/

// BEGIN SPEC
function Sum(s: seq<nat>): nat {
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

lemma SumUpdate(s: seq<nat>, i: nat, v: nat)
  requires i < |s|
  ensures Sum(s[i := v]) == Sum(s) - s[i] + v
// END SPEC
{
  if i > 0 {
    SumUpdate(s[1..], i - 1, v);
  }
}

// BEGIN SPEC
predicate Moved(b0: seq<nat>, b1: seq<nat>, from: nat, to: nat, amt: nat) {
  |b1| == |b0| &&
  forall k :: 0 <= k < |b0| ==> b1[k] == b0[k] - (if k == from then amt else 0) + (if k == to then amt else 0)
}

class Token {
  var bal: seq<nat>
  var allow: map<(nat, nat), nat>
  var supply: nat

  ghost predicate Valid()
    reads this
  {
    supply == Sum(bal)
  }

  function Allowance(owner: nat, spender: nat): nat
    reads this
  {
    if (owner, spender) in allow then allow[(owner, spender)] else 0
  }
// END SPEC

  /* SKELETON · Mint
    1. Call SumUpdate on bal at `to`, with the new value, BEFORE assigning bal: a lemma call
       is about the sequence bal names at that moment.                                       R2
    2. Update bal at `to`, then add amt to supply. Valid(), the bal ensures and
       allow == old(allow) then need no step.
    Checkpoints (try each on a copy with tools/check-file <copy>). Without step 1: "a
    postcondition could not be proved on this return path" on ensures Valid(), with a related
    location at supply == Sum(bal) in Valid's body. The same call written after the bal
    update: the same error (it describes one more change to the NEW bal).
  */

// BEGIN SPEC
  method Mint(to: nat, amt: nat)
    requires Valid()
    requires to < |bal|
    modifies this
    ensures Valid()
    ensures bal == old(bal)[to := old(bal[to]) + amt]
    ensures supply == old(supply) + amt
    ensures allow == old(allow)
// END SPEC
  {
    SumUpdate(bal, to, bal[to] + amt);
    bal := bal[to := bal[to] + amt];
    supply := supply + amt;
  }

  /* SKELETON · Burn
    1. The failure path first: if bal[from] < amt, return false. Nothing has changed, so every
       ensures holds there with no step.
    2. Call SumUpdate at `from` BEFORE supply := supply - amt. Besides Valid(), its equation is
       the only reason supply >= amt: Sum is a nat, so Sum(bal) - bal[from] + (bal[from] - amt)
       is at least 0.                                                                        R2, R3
    3. Update bal at `from`, then supply, then ok := true.
    Checkpoints (try each on a copy with tools/check-file <copy>). Without the lemma call: two
    errors, "a postcondition could not be proved on this return path" on ensures Valid() and
    "value does not satisfy the subset constraints of 'nat'" at supply - amt. The guard
    bal[from] <= amt (it refuses to burn a whole balance, bal[from] = amt = 5): the
    postcondition error on ensures ok <==> amt <= old(bal[from]), at the return false.
  */

// BEGIN SPEC
  method Burn(from: nat, amt: nat) returns (ok: bool)
    requires Valid()
    requires from < |bal|
    modifies this
    ensures Valid()
    ensures ok <==> amt <= old(bal[from])
    ensures ok ==> bal == old(bal)[from := old(bal[from]) - amt] && supply == old(supply) - amt
    ensures !ok ==> bal == old(bal) && supply == old(supply)
    ensures allow == old(allow)
// END SPEC
  {
    if bal[from] < amt { return false; }
    SumUpdate(bal, from, bal[from] - amt);
    bal := bal[from := bal[from] - amt];
    supply := supply - amt;
    ok := true;
  }

  /* SKELETON · Transfer
    1. The failure path: if bal[from] < amt, return false.
    2. Two updates, one at a time: take amt from `from`, then give amt to `to`, reading
       bal[to] AFTER the first update. Each update gets its own SumUpdate call just before it.
       This order is right even when from == to.                                            R2, W1, W2
    3. ok := true. Moved, supply and allow need no step.
    Checkpoints (try each on a copy with tools/check-file <copy>). Without either SumUpdate
    call: "a postcondition could not be proved on this return path" on ensures Valid(), with
    a related location at supply == Sum(bal). Both updates in one expression,
    bal := bal[from := bal[from] - amt][to := bal[to] + amt]; (both calls adjusted to it): the
    same error on Valid(). The counterexample is from = to = 0, bal = [5], amt = 3, which gives
    [8]: the second write read the balance from before the first. Remove ensures Valid() from
    that copy and the error moves to Moved. Dafny assumes a failed ensures when it checks the
    later ones, so a later one can be hidden: with Valid() assumed, the two SumUpdate equations
    force amt == 0 when from == to, and then Moved holds.
  */

// BEGIN SPEC
  method Transfer(from: nat, to: nat, amt: nat) returns (ok: bool)
    requires Valid()
    requires from < |bal| && to < |bal|
    modifies this
    ensures Valid()
    ensures ok <==> amt <= old(bal[from])
    ensures ok ==> Moved(old(bal), bal, from, to, amt)
    ensures !ok ==> bal == old(bal)
    ensures allow == old(allow) && supply == old(supply)
// END SPEC
  {
    if bal[from] < amt { return false; }
    SumUpdate(bal, from, bal[from] - amt);
    bal := bal[from := bal[from] - amt];
    SumUpdate(bal, to, bal[to] + amt);
    bal := bal[to := bal[to] + amt];
    ok := true;
  }

  /* SKELETON · Approve
    1. One map update: the key (owner, spender) gets amt, and every other key keeps its value.
       bal and supply are untouched, so Valid() needs no step.                               R4
    Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
    postcondition could not be proved on this return path" on the allow ensures.
  */

// BEGIN SPEC
  method Approve(owner: nat, spender: nat, amt: nat)
    requires Valid()
    modifies this
    ensures Valid()
    ensures allow == old(allow)[(owner, spender) := amt]
    ensures bal == old(bal) && supply == old(supply)
// END SPEC
  {
    allow := allow[(owner, spender) := amt];
  }

  /* SKELETON · TransferFrom
    1. Read the allowance with Allowance(owner, spender), never allow[(owner, spender)]: the key
       may be absent.                                                                        R4
    2. The failure path: the allowance or owner's balance is below amt, return false.
    3. Transfer's two updates with their SumUpdate calls (owner to `to`), then the allowance
       update at (owner, spender), down by amt, then ok := true.                            R2, R4, W1
    Checkpoints (try each on a copy with tools/check-file <copy>). Reading
    allow[(owner, spender)] directly: "element might not be in domain" at that read. Without the
    allowance update: "a postcondition could not be proved on this return path" on the
    ensures ok ==> allow == …. Without a SumUpdate call: the same error on ensures Valid().
  */

// BEGIN SPEC
  method TransferFrom(spender: nat, owner: nat, to: nat, amt: nat) returns (ok: bool)
    requires Valid()
    requires owner < |bal| && to < |bal|
    modifies this
    ensures Valid()
    ensures ok <==> amt <= old(Allowance(owner, spender)) && amt <= old(bal[owner])
    ensures ok ==> Moved(old(bal), bal, owner, to, amt)
    ensures ok ==> allow == old(allow)[(owner, spender) := old(Allowance(owner, spender)) - amt]
    ensures !ok ==> bal == old(bal) && allow == old(allow)
    ensures supply == old(supply)
// END SPEC
  {
    var a := Allowance(owner, spender);
    if a < amt || bal[owner] < amt { return false; }
    SumUpdate(bal, owner, bal[owner] - amt);
    bal := bal[owner := bal[owner] - amt];
    SumUpdate(bal, to, bal[to] + amt);
    bal := bal[to := bal[to] + amt];
    allow := allow[(owner, spender) := a - amt];
    ok := true;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every method that changes bal must keep supply == Sum(bal), and Sum is recursive over the
    whole sequence: that is what SumUpdate is for. Prove it first, by induction on i (R1). Then
    each change to bal gets one SumUpdate call, made before the assignment (R2).
H2. SumUpdate: no step when i == 0; when i > 0, one call on the tail s[1..] at i - 1. Burn's
    call also gives supply >= amt (R3). Transfer and TransferFrom make two single-entry updates,
    one after the other (W1), which is right even when from == to (W2). Allowances are read
    through Allowance and written with a map update (R4).
H3. SumUpdate's i > 0 case is the one call  SumUpdate(s[1..], i - 1, v);
    Transfer's second call is  SumUpdate(bal, to, bal[to] + amt);  written AFTER
    bal := bal[from := bal[from] - amt], so that bal[to] is the balance after the first update.
    TransferFrom reads  var a := Allowance(owner, spender);  once, before its guard, and writes a - amt.
*/
