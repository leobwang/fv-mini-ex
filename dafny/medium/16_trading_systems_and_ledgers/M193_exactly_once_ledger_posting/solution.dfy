// M193 | Exactly-once posting from an at-least-once feed | 15-20 min | ghost parameter, set comprehension, seen-set loop, ledger fold with a journal, channel model, trading systems
// GOAL
//   A ledger posts money transfers. A Txn(from, to, amt) moves amt units of money (a whole number)
//   from account `from` to account `to`. A Ledger holds bal, a map<nat, int> from account to
//   balance (an absent account has balance 0, which is how Bal reads it; a balance may go
//   negative), and journal, the transfers posted so far, oldest first. Post(L, t) posts one
//   transfer: it moves the money and appends t to the journal. PostAll(L, ts) posts a whole
//   sequence in order (the last transfer is applied last). The clearing house's log is the
//   sequence of transfers it sent; transfer number n (counting from 1) is log[n - 1]. Its feed
//   delivers messages Msg(seqNo, op): op is the transfer and seqNo its number in the log.
//   SeqNos(rx) is the set of seqNos among the received messages rx. The spec fixes the channel as
//   at-least-once (duplicates, no loss, no reorder of first copies), and messages are never
//   corrupted: every received message is a faithful copy of its log entry. Write Consume: post
//   every logged transfer exactly once, in log order. The ensures pins the whole Ledger, journal
//   included, and posting the log puts each entry in the journal once, so it says L's journal IS
//   the log: no transfer missed, none posted twice. (Balances alone cannot say that: a duplicate
//   posted and then reversed leaves them right.) The journal also records order, which is why the
//   channel must deliver first copies in log order. The seqNo is the idempotency key: keep the set
//   of seqNos already posted and skip a message whose seqNo is in it. log is a ghost parameter:
//   specs and invariants may use it, code may not. FirstCopiesInOrder carries an explicit
//   {:trigger}: the verifier uses it only at a k where SeqNos(rx[..k]) already occurs (your
//   invariant on seen puts it there).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Consume
  1. State: seen, the set of seqNos already posted (start {}), L := Ledger(map[], []), and a
     while loop over rx with index i from 0.
  2. Five invariants, the bound first (Dafny checks that each invariant is well-formed, for
     example that its slices are in bounds, using only the invariants above it):
       i stays in range:                          i <= |rx|
       seen is what the loop has received:        seen == SeqNos(rx[..i])                     R1
       seen has no holes: its members are exactly 1 .. |seen|
                                                  forall j :: j in seen <==> …                R2
       seen never runs past the log:              |seen| <= |log|
       L is the log's first |seen| transfers, posted:
                                                  L == PostAll(Ledger(map[], []), log[..…])
     The second needs no step: the set of the slice grows by rx[i].seqNo by itself (R1).
  3. In the body, with m := rx[i]: skip m if its seqNo is in seen (a duplicate; no step).
     Otherwise, "no reorder of first copies" says m is the NEXT log entry: its seqNo is
     |seen| + 1, so m.op is log[|seen|]. (FirstCopiesInOrder is used at k = i with no step: its
     trigger SeqNos(rx[..i]) is in the second invariant.) Assert that equation first: it is the
     fact the branch rests on. Without it the method still verifies, with about 1.4 times the
     work, but the checkpoints below point at it.                                             R2
     Then unfold PostAll by one transfer: the R3 step at k = |seen| shows that log[..|seen| + 1]
     without its last element is log[..|seen|]. Post m.op, and add m.seqNo to seen.           R3
  4. After the loop, three steps turn the invariants into the ensures, in this order:
     make SeqNos(rx[..|rx|]) mean SeqNos(rx) (R4); use NoLoss at n = |log| by mentioning
     the term |log| in seen (R5), so |seen| == |log|; and make log[..|seen|] mean log (R4).
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the R3 step in the body:
  "this invariant could not be proved to be maintained by the loop" on the ledger invariant. Without
  the dense invariant of step 2: "assertion might not hold" at the step-3 assert and at the last
  step of step 4 (with no dense fact, seen = {2} at |seen| = 1 is not ruled out). Its one-way form
  (==> for <==>): only the first of those two. It is still true (a subset of 1 .. |seen| with |seen|
  members is all of it), but the verifier does not count. Without the bound invariant: "upper bound
  below lower bound or above length of sequence" at rx[..i] in the second invariant, and "assertion
  might not hold" at the R5 step; written below the second invariant, only the slice error.
  |seen| <= |log| written below the ledger invariant: the same slice error, at log[..|seen|]; left
  out altogether: that slice error, and at the last step of step 4 both "assertion might not hold"
  and the slice error. Without the first step of step 4: "assertion might not hold" at the R5 step.
  Without the R5 step: the same error at the last step. Without the last step: "a postcondition
  could not be proved on this return path" on the ensures. Posting every message (no seen check):
  "assertion might not hold" at the step-3 assert; log = [t] with rx = [Msg(1, t), Msg(1, t)] would
  post t twice (journal [t, t]).
*/

// BEGIN SPEC
datatype Txn = Txn(from: nat, to: nat, amt: nat)

datatype Msg = Msg(seqNo: nat, op: Txn)

datatype Ledger = Ledger(bal: map<nat, int>, journal: seq<Txn>)

function Bal(b: map<nat, int>, a: nat): int {
  if a in b then b[a] else 0
}

function Post(L: Ledger, t: Txn): Ledger {
  var b1 := L.bal[t.from := Bal(L.bal, t.from) - t.amt];
  Ledger(b1[t.to := Bal(b1, t.to) + t.amt], L.journal + [t])
}

function PostAll(L: Ledger, ts: seq<Txn>): Ledger {
  if |ts| == 0 then L else Post(PostAll(L, ts[..|ts| - 1]), ts[|ts| - 1])
}

function SeqNos(rx: seq<Msg>): set<nat> {
  set k | 0 <= k < |rx| :: rx[k].seqNo
}

// Channel model: at-least-once (duplicates, no loss, no reorder of first copies).
// Messages are never corrupted: every received message is a faithful copy of its log entry.
predicate Faithful(log: seq<Txn>, rx: seq<Msg>) {
  forall k :: 0 <= k < |rx| ==> 1 <= rx[k].seqNo <= |log| && rx[k].op == log[rx[k].seqNo - 1]
}

// No loss: every log entry arrives at least once.
predicate NoLoss(log: seq<Txn>, rx: seq<Msg>) {
  forall n :: 1 <= n <= |log| ==> n in SeqNos(rx)
}

// No reorder of first copies: a message is entry 1, or the entry before it has already arrived.
// The trigger: the verifier uses this fact only at a k where the term SeqNos(rx[..k]) occurs.
predicate FirstCopiesInOrder(rx: seq<Msg>) {
  forall k {:trigger SeqNos(rx[..k])} ::
    0 <= k < |rx| ==> (rx[k].seqNo == 1 || rx[k].seqNo - 1 in SeqNos(rx[..k]))
}

method Consume(ghost log: seq<Txn>, rx: seq<Msg>) returns (L: Ledger)
  requires Faithful(log, rx)
  requires NoLoss(log, rx)
  requires FirstCopiesInOrder(rx)
  ensures L == PostAll(Ledger(map[], []), log)
// END SPEC
{
  var seen: set<nat> := {};
  L := Ledger(map[], []);
  var i := 0;
  while i < |rx|
    invariant i <= |rx|
    invariant seen == SeqNos(rx[..i])
    invariant forall j :: j in seen <==> 1 <= j <= |seen|
    invariant |seen| <= |log|
    invariant L == PostAll(Ledger(map[], []), log[..|seen|])
  {
    var m := rx[i];
    if m.seqNo !in seen {
      // WHY: a new seqNo is the next log entry (no reorder of first copies):
      // the fact this branch rests on.
      assert m.seqNo == |seen| + 1;
      assert log[..|seen| + 1][..|seen|] == log[..|seen|];
      L := Post(L, m.op);
      seen := seen + {m.seqNo};
    }
    i := i + 1;
  }
  assert rx[..|rx|] == rx;
  // WHY: NoLoss fires only at a term in the proof; this mentions |log| in seen.
  assert |log| > 0 ==> |log| in seen;
  assert log[..|seen|] == log;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ledger can only be compared with the log through a prefix: after the loop has posted
    k transfers, L is PostAll(Ledger(map[], []), log[..k]). With an idempotency set, k is |seen|,
    and the channel model is what makes seen exactly {1, …, |seen|} (R2, W1).
H2. Invariants: the bound, seen == SeqNos(rx[..i]) (R1), the dense-set invariant (R2),
    |seen| <= |log|, and the ledger prefix. In the new-message branch: assert the seqNo is
    |seen| + 1, then the R3 step, then post. After the loop: R4, R5, R4 (W2 shows the R3 part).
H3. The two invariants that carry the proof:
      invariant forall j :: j in seen <==> 1 <= j <= |seen|
      invariant L == PostAll(Ledger(map[], []), log[..|seen|])
    After the loop:
      assert rx[..|rx|] == rx;  assert |log| > 0 ==> |log| in seen;  assert log[..|seen|] == log;
*/
