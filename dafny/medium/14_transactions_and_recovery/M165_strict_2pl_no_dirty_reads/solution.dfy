// M165 | Strict 2PL prevents dirty reads | 15-20 min | state machine, inductive invariant, strengthening an invariant, ghost predicate, forall statement, trigger, map comprehension, datatype, strict 2PL, dirty reads, transactions
// GOAL
//   Transactions (TxId, a nat) read and write keys (Key, a nat) under STRICT TWO-PHASE LOCKING
//   (strict 2PL): before reading key k a transaction needs a lock on k in mode S (shared) or X
//   (exclusive), before writing it needs X, and it gives its locks back only when it commits.
//   The lock table lt has sh[k], the set of transactions granted S on k, and ex[k], the
//   transaction granted X on k. HeldMode(lt, u, k) is what u holds on k: Some(X) if ex[k] == u,
//   else Some(S) if u is in sh[k], else None. Valid(lt): when someone holds X on k, nobody else
//   holds anything on k. CompatibleReq(lt, t, k, m): t may get mode m on k now, because every
//   OTHER holder of k holds S and m is S (with no other holder, any m). GrantS and GrantX record
//   a grant; ReleaseAll(lt, t) drops all of t's locks, keeping everyone else's.
//   The state is State(lt, dirty, dirtyReads). dirty[k] == u says the value of k was written by
//   u, which has not committed yet: an uncommitted ("dirty") value. A DIRTY READ is a read of k
//   by t while dirty[k] is another transaction u; the machine records it as the pair (t, u) in
//   dirtyReads. Init: no locks, nothing dirty, no dirty reads. A step (Step, NextStep) is one of:
//   LockS(t, k) / LockX(t, k), allowed when CompatibleReq; Read(t, k), allowed when t holds
//   some lock on k (it records a dirty read if k is dirty by another transaction); Write(t, k),
//   allowed when t holds X on k (k becomes dirty by t); Commit(t), which releases all of t's
//   locks and makes t's dirty keys clean. Next(s, s'): s' follows s by some step. Safe(s): no
//   dirty read ever happened. (Only the strict part of 2PL is modelled: after Commit(t), t may
//   lock again. The proof needs only "X is kept until Commit" and "X excludes the others".)
//   Safe is NOT inductive: Safe before a step does not give Safe after it. Write the body of the
//   ghost predicate Inv, a stronger invariant, and prove InvStep: every step keeps Inv. The
//   frozen lemmas InitInv (Init ==> Inv) and InvSafe (Inv ==> Safe) have empty bodies, so they
//   must follow from your Inv by themselves. ./check accepts your own declarations after the last
//   END SPEC. Valid and CompatibleReq quantify over all transactions and Next over all steps,
//   so they, and the predicates built on them, are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate and the lemma below have a SKELETON each: the order in which those entries are
//   used.

// BEGIN SPEC
type TxId = nat
type Key = nat

datatype Mode = S | X
datatype Option<T> = None | Some(v: T)

datatype LockTable = LockTable(sh: map<Key, set<TxId>>, ex: map<Key, TxId>)

function HeldMode(lt: LockTable, u: TxId, k: Key): Option<Mode> {
  if k in lt.ex && lt.ex[k] == u then Some(X)
  else if k in lt.sh && u in lt.sh[k] then Some(S)
  else None
}

// If u holds X on k, every other w holds nothing on k.
ghost predicate Valid(lt: LockTable) {
  forall u: TxId, w: TxId, k: Key :: HeldMode(lt, u, k) == Some(X) && w != u ==> HeldMode(lt, w, k) == None
}

// Every other holder of k holds S, and the request is S.
ghost predicate CompatibleReq(lt: LockTable, t: TxId, k: Key, m: Mode) {
  forall u: TxId :: u != t && HeldMode(lt, u, k) != None ==> HeldMode(lt, u, k) == Some(S) && m == S
}

// t joins sh[k]. (If t holds X already, HeldMode still says X.)
function GrantS(lt: LockTable, t: TxId, k: Key): LockTable {
  lt.(sh := lt.sh[k := (if k in lt.sh then lt.sh[k] else {}) + {t}])
}

// t becomes ex[k]. (An upgrader stays in sh[k]; HeldMode reads ex first.)
function GrantX(lt: LockTable, t: TxId, k: Key): LockTable {
  lt.(ex := lt.ex[k := t])
}

// t leaves every sh set, and every ex entry of t is removed.
function ReleaseAll(lt: LockTable, t: TxId): LockTable {
  LockTable(map k | k in lt.sh :: lt.sh[k] - {t},
            map k | k in lt.ex && lt.ex[k] != t :: lt.ex[k])
}

datatype State = State(lt: LockTable, dirty: map<Key, TxId>, dirtyReads: set<(TxId, TxId)>)

datatype Step = LockS(t: TxId, k: Key) | LockX(t: TxId, k: Key) | Read(t: TxId, k: Key)
              | Write(t: TxId, k: Key) | Commit(t: TxId)

ghost predicate Init(s: State) {
  s == State(LockTable(map[], map[]), map[], {})
}

ghost predicate NextStep(s: State, s': State, st: Step) {
  match st
  case LockS(t, k) =>
    CompatibleReq(s.lt, t, k, S) && s' == s.(lt := GrantS(s.lt, t, k))
  case LockX(t, k) =>
    CompatibleReq(s.lt, t, k, X) && s' == s.(lt := GrantX(s.lt, t, k))
  case Read(t, k) =>
    && HeldMode(s.lt, t, k) != None
    && s' == s.(dirtyReads := s.dirtyReads +
                  (if k in s.dirty && s.dirty[k] != t then {(t, s.dirty[k])} else {}))
  case Write(t, k) =>
    HeldMode(s.lt, t, k) == Some(X) && s' == s.(dirty := s.dirty[k := t])
  case Commit(t) =>
    s' == State(ReleaseAll(s.lt, t), map k | k in s.dirty && s.dirty[k] != t :: s.dirty[k], s.dirtyReads)
}

ghost predicate Next(s: State, s': State) {
  exists st: Step :: NextStep(s, s', st)
}

ghost predicate Safe(s: State) {
  s.dirtyReads == {}
}
// END SPEC

/* SKELETON · Inv
  Inv is a conjunction, one conjunct per line with a leading &&, so a line can be commented out.
  1. Inv must give Safe with no proof (InvSafe), so one conjunct is the safety property
     itself. With that alone, InvSafe and InitInv verify, and InvStep fails: from a state with
     no dirty read, a Read can record one. Inv must also rule out every Safe state from which a
     Read is dirty.                                                                              R1
  2. Why is no Read dirty under strict 2PL? Say k is dirty by u. Then u wrote k, so u held X on
     k, and u has not committed, so (locks go back only at Commit) it still holds X. A conjunct
     says that: every dirty key is held in X by the transaction that dirtied it. Guard the
     lookup: k in s.dirty before s.dirty[k].                                                     R1
  3. A reader t != u holds some lock on k too. Step 2 is not enough without a reason why that
     cannot be: X excludes every other holder. One of the frozen predicates above says exactly
     that, and it is the third conjunct.                                                         R1
  Checkpoints, each on a copy of the solution (Inv's body edited, InvStep as solved). Inv := the
  step-1 conjunct alone: "a postcondition could not be proved on this return path" in InvStep,
  related locations that conjunct of Inv and s.dirtyReads == {}, plus "possible violation of
  postcondition of forall statement" in InvStep (the exclusion fact is not known before the step
  either). Without the step-2 conjunct: only that postcondition error, at the step-1 conjunct.
  Without the step-3 conjunct: only the forall statement error (InvStep's forall has no old
  exclusion fact to stand on; the failed forall is then assumed, so the Read case passes).
  Without the step-1 conjunct: InvSafe fails, related location s.dirtyReads == {}. The dirty
  lookup without its guard: "element might not be in domain" at s.dirty[k] in Inv, plus
  postcondition errors in InitInv and InvStep at that conjunct (tools/check-file shows only the
  last 25 lines, which cut the domain error off: use ./check -v --scratch <copy> here). Inv :=
  true, as in the stub: InvSafe fails (and, with the solved InvStep, its forall statement fails
  too).
  Try a checkpoint on a copy: tools/check-file <copy> (./check -v --scratch <copy> prints every
  error, not only the last 25 lines).
*/

// BEGIN SPEC
ghost predicate Inv(s: State)
// END SPEC
{
  && Safe(s)
  && Valid(s.lt)
  // WHY: Safe alone is not inductive; this is what makes a Read clean (strict 2PL: the writer
  // keeps X until Commit, and Valid keeps every other transaction off k).
  && (forall k :: k in s.dirty ==> HeldMode(s.lt, s.dirty[k], k) == Some(X))
}

// BEGIN SPEC
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safe(s)
{}
// END SPEC

/* SKELETON · InvStep
  1. Safe and the dirty-keys conjunct are kept by every step with no help: the verifier unfolds
     Next, NextStep (all five cases) and the map comprehensions of Commit and ReleaseAll by
     itself. What fails is Valid(s'.lt) after LockS, LockX and Commit.                          R4
  2. Valid(s'.lt) is a forall over u, w and k. Prove it with a forall statement over those three
     (name the key j, not k), with the same range and ensures as Valid's body.                  R3
  3. In its body, help the old fact Valid(s.lt) fire: it is used only at terms HeldMode(s.lt, ..),
     and the goal mentions only HeldMode(s'.lt, ..). Mention the old state's HeldMode at the
     same two pairs (u, j) and (w, j). No case split on the step is needed: one body covers
     all five.                                                                              R2, W1
  Checkpoints, each on a copy of the solution. Empty body: "a postcondition could not be proved
  on this return path", related locations the Valid conjunct of Inv and the forall of Valid.
  Without step 3's mention: "possible violation of postcondition of forall statement" at its
  ensures. Mentioning only one of the two pairs: the same error.
  Try a checkpoint on a copy: tools/check-file <copy> (./check -v --scratch <copy> prints every
  error, not only the last 25 lines).
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  forall u: TxId, w: TxId, j: Key | HeldMode(s'.lt, u, j) == Some(X) && w != u
    ensures HeldMode(s'.lt, w, j) == None
  {
    // WHY: Valid(s.lt) fires only at HeldMode(s.lt, ..) terms; the goal has only s'.lt ones.
    var a, b := HeldMode(s.lt, u, j), HeldMode(s.lt, w, j);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safe is the conclusion, not the invariant. Ask why a Read under strict 2PL never sees
    another transaction's uncommitted write, and write each fact that reason uses as a
    conjunct (R1). Then InvStep is one forall statement for Valid (R3, W1).
H2. Three conjuncts: Safe(s); Valid(s.lt); and every dirty key k is held in X by s.dirty[k].
    In InvStep, the forall statement's body mentions HeldMode(s.lt, u, j) and
    HeldMode(s.lt, w, j) (R2).
H3. The dirty-keys conjunct:
      && (forall k :: k in s.dirty ==> HeldMode(s.lt, s.dirty[k], k) == Some(X))
    InvStep's forall statement (its body is H2's mention, one line):
      forall u: TxId, w: TxId, j: Key | HeldMode(s'.lt, u, j) == Some(X) && w != u
        ensures HeldMode(s'.lt, w, j) == None
*/
