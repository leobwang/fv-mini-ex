// M164 | Strict 2PL lock table | 15-20 min | datatypes, maps, map update, sets, ghost predicate, forall statement, assign such that, witness, lock table, strict 2PL, transactions
// GOAL
//   A lock manager gives transactions (TxId, a nat id) locks on keys (Key, a nat id), in mode S
//   (shared, for reading) or X (exclusive, for writing). Its table LockTable(sh, ex) stores, for a
//   key k, sh[k]: the set of transactions holding k in S, and ex[k]: the one transaction holding k
//   in X (a key missing from a map means nobody). The SPEC reads the table only through
//   HeldMode(lt, u, k): Some(X) when u holds k in X, else Some(S) when u holds k in S, else None;
//   your code may read lt.sh and lt.ex directly. Valid(lt): when u holds k in X, no other
//   transaction holds k at all. CompatibleReq(lt, t, k, m): t may get mode m on k now.
//   If some OTHER transaction holds k, every such holder holds S and m is S; if no other
//   transaction holds k, any m is compatible. t's own lock never blocks it, so t may upgrade its S
//   to X only as the sole holder. Upgrade(held, m) is the mode t ends with: an X already held
//   stays X. Under STRICT TWO-PHASE LOCKING (strict 2PL) a transaction takes locks as it runs and
//   releases them all at once, at its Commit or Abort; that release is M165's ReleaseAll. This
//   exercise is only the table's grant step: the locking ORDER that makes it 2PL is M165 and H097.
//   Write Acquire(lt, t, k, m): grant exactly when CompatibleReq holds, and change nothing but what
//   t holds on k. Valid and CompatibleReq are ghost (they quantify over every TxId): code cannot
//   call them. HeldMode and Upgrade are compiled. The representation is yours: whether an upgrader
//   stays in sh[k], whether an empty set may stay in sh.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes); W1 and W2 combine them.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Acquire
  1. Another transaction holds k in X (k in lt.ex, lt.ex[k] != t): deny, return lt, false.
     CompatibleReq is a forall, so "granted is false" needs the transaction that breaks it
     named: assert what HeldMode says about lt.ex[k] on k.                                        R4
  2. The other S holders: others := sh[k] - {t} (sh[k] only when k in lt.sh, else {}).
     If m == X and others != {}: deny. Pick one with `:|` and assert that it holds k.             R5
  3. Every remaining request is compatible. Prove CompatibleReq with a forall statement over
     u (u != t, holding k): its body says why u holds S, from others. When t holds X, Valid(lt)
     leaves no other holder, with no step. Put it before step 4's early return, so both granted
     exits know it.                                                                           R2, W1
  4. granted := true. If t already holds X (k in lt.ex now means lt.ex[k] == t), return lt:
     Upgrade keeps X. Otherwise m == X: put t in ex[k]; m == S: add t to sh[k] (an absent
     k starts from {}).                                                                           R1
  5. Prove Valid(lt') with a forall statement over (u, w, j): if u holds j in X in lt', then
     every w != u holds nothing on j. Split on j. Away from k both are held as in lt: mention
     both of lt's facts, u's X and w's None (Valid(lt) needs both terms). On k with m == X: w is
     not in others.                                                                       R2, R3, W2
  Checkpoints. Without the step-1 assert: "a postcondition could not be proved on this return
  path" at that return, for ensures granted <==> CompatibleReq. Without the step-2 assert: the
  same, at the second return; also when others is all of sh[k] (t blocking itself). Without the
  step-3 forall statement: the same ensures, reported at the method's opening brace (the path
  that ends the body); without the assert in its body: "possible violation of postcondition of
  forall statement". Without the step-5 forall statement: "a postcondition could not be proved
  on this return path", for ensures Valid(lt'). Inside step 5, without "w is not in others" or
  without the assert about w away from k: "possible violation of postcondition of forall
  statement"; without the assert about u: "assertion might not hold", on the assert about w.
  Adding t to sh[k] with no guard for an absent k: "element might not be in domain".
  Each ensures is reported on ONE failing path at a time: with several steps missing, fixing one
  return can make the same error appear at another (see Traps).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
datatype Mode = S | X

datatype Option<T> = None | Some(val: T)

type TxId = nat
type Key = nat

datatype LockTable = LockTable(sh: map<Key, set<TxId>>, ex: map<Key, TxId>)

function HeldMode(lt: LockTable, u: TxId, k: Key): Option<Mode> {
  if k in lt.ex && lt.ex[k] == u then Some(X)
  else if k in lt.sh && u in lt.sh[k] then Some(S)
  else None
}

ghost predicate Valid(lt: LockTable) {
  forall u: TxId, w: TxId, k: Key :: HeldMode(lt, u, k) == Some(X) && w != u ==> HeldMode(lt, w, k) == None
}

ghost predicate CompatibleReq(lt: LockTable, t: TxId, k: Key, m: Mode) {
  forall u: TxId :: u != t && HeldMode(lt, u, k) != None ==> HeldMode(lt, u, k) == Some(S) && m == S
}

function Upgrade(held: Option<Mode>, m: Mode): Mode {
  if held == Some(X) then X else m
}

method Acquire(lt: LockTable, t: TxId, k: Key, m: Mode) returns (lt': LockTable, granted: bool)
  requires Valid(lt)
  ensures Valid(lt')
  ensures granted <==> CompatibleReq(lt, t, k, m)
  ensures forall u: TxId, j: Key :: (HeldMode(lt', u, j) ==
            (if granted && u == t && j == k then Some(Upgrade(HeldMode(lt, t, k), m)) else HeldMode(lt, u, j)))
// END SPEC
{
  if k in lt.ex && lt.ex[k] != t {
    // WHY: the verifier never invents the u that breaks CompatibleReq; this assert names it.
    assert HeldMode(lt, lt.ex[k], k) == Some(X);
    return lt, false;
  }
  var others := if k in lt.sh then lt.sh[k] - {t} else {};
  if m == X && others != {} {
    // WHY: :| names one blocking S holder, so the denial has its witness term.
    var w :| w in others;
    assert HeldMode(lt, w, k) != None;
    return lt, false;
  }
  // WHY: before the early return, so both granted exits know CompatibleReq.
  forall u: TxId | u != t && HeldMode(lt, u, k) != None
    ensures HeldMode(lt, u, k) == Some(S) && m == S
  {
    if k !in lt.ex {
      assert u in others;
    }
  }
  granted := true;
  if k in lt.ex {
    return lt, true;
  }
  if m == X {
    lt' := LockTable(lt.sh, lt.ex[k := t]);
  } else {
    lt' := LockTable(lt.sh[k := (if k in lt.sh then lt.sh[k] else {}) + {t}], lt.ex);
  }
  forall u: TxId, w: TxId, j: Key | HeldMode(lt', u, j) == Some(X) && w != u
    ensures HeldMode(lt', w, j) == None
  {
    if j != k {
      // WHY: Valid(lt) is used only when both HeldMode(lt, u, j) and HeldMode(lt, w, j) appear.
      assert HeldMode(lt, u, j) == Some(X);
      assert HeldMode(lt, w, j) == None;
    } else if m == X {
      assert w !in others;
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two kinds of work. Code: decide the grant from lt.ex[k] and sh[k] - {t}, and build lt' with
    a map update (R1). Proof: the verifier does not prove a forall over every TxId about a new
    table by itself (R2), and it uses Valid(lt) only at terms you mention (R3). A denial must
    name the transaction that blocks t (R4, R5).
H2. Three exits. Denied by an X holder: assert HeldMode(lt, lt.ex[k], k) == Some(X). Denied by
    S holders: var w :| w in others; assert HeldMode(lt, w, k) != None. Granted: a forall
    statement proving CompatibleReq (W1), then one proving Valid(lt') (W2).
H3. forall u: TxId, w: TxId, j: Key | HeldMode(lt', u, j) == Some(X) && w != u
      ensures HeldMode(lt', w, j) == None
    {
      if j != k {
        assert HeldMode(lt, u, j) == Some(X);
        assert HeldMode(lt, w, j) == None;
      } else if m == X {
        assert w !in others;
      }
    }
    The granted path, before it: forall u: TxId | u != t && HeldMode(lt, u, k) != None
      ensures HeldMode(lt, u, k) == Some(S) && m == S { if k !in lt.ex { assert u in others; } }
*/
