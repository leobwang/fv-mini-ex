// H092 | Log-structured hash store: keydir, recovery, compaction | 60-90 min | append-only log, left fold, generalized induction, keydir, crash recovery, forall statement, map extensionality, set draining with :|, map comprehension, storage engine, milestones
// GOAL
//   A log-structured hash store (Bitcask, the storage engine of Riak). Keys and values are int.
//   Every write appends one record Rec(key, e) to the log, where the entry e is Put(v) (the key
//   now has value v) or Del (a tombstone: the key is deleted). LogMap(log) is the map the log
//   means: Fold applies the records first to last, starting from the empty map, with Apply
//   (a Put sets the key, a Del removes it). LastIndex(log, k) is the position of k's last
//   record, or -1 if there is none. The keydir kd maps each live key to the position of its
//   latest record. KeydirOk(log, kd) says kd is right: its keys are LogMap(log)'s, kd[k] is
//   LastIndex(log, k), and that record is a Put of k's current value. A store s holds the log
//   (durable: on disk) and the keydir (volatile: in memory); Ok(s) is KeydirOk of its two
//   fields and Abs(s) its map. Crash(s), frozen, keeps the log and empties the keydir.
//   Write four methods. Write(s, k, e) appends Rec(k, e) and keeps Ok, changing Abs as e says.
//   Get(s, k) reads k's value through the keydir (one log read; the spec cannot check that).
//   Recover(c) rebuilds the keydir from c's log alone, and gives back s exactly whenever c is
//   Crash(s) of an Ok store s. Compact(s) rewrites the log as one Put per live key (Bitcask's
//   merge) with its own keydir: the same map, |Abs(s)| records. Apply, Fold, LogMap, LastIndex,
//   KeydirOk, Ok and Abs are ghost: code cannot call them. Option is defined here (no stdlib).
//
// GUIDE
//   Entries R1–R7 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)
datatype Entry = Put(v: int) | Del
datatype Rec = Rec(key: int, e: Entry)
datatype Store = Store(log: seq<Rec>, kd: map<int, nat>)

function Crash(s: Store): Store { Store(s.log, map[]) }

ghost function Apply(m: map<int, int>, r: Rec): map<int, int>
{
  match r.e
  case Put(v) => m[r.key := v]
  case Del => m - {r.key}
}

ghost function Fold(m: map<int, int>, log: seq<Rec>): map<int, int>
  decreases |log|
{
  if |log| == 0 then m else Fold(Apply(m, log[0]), log[1..])
}

ghost function LogMap(log: seq<Rec>): map<int, int> { Fold(map[], log) }

ghost function LastIndex(log: seq<Rec>, k: int): int
  decreases |log|
{
  if |log| == 0 then -1
  else if log[|log| - 1].key == k then |log| - 1
  else LastIndex(log[..|log| - 1], k)
}

ghost predicate KeydirOk(log: seq<Rec>, kd: map<int, nat>)
{
  && kd.Keys == LogMap(log).Keys
  && forall k :: k in kd ==>
       kd[k] == LastIndex(log, k) && kd[k] < |log| && log[kd[k]] == Rec(k, Put(LogMap(log)[k]))
}

ghost predicate Ok(s: Store) { KeydirOk(s.log, s.kd) }

ghost function Abs(s: Store): map<int, int> { LogMap(s.log) }
// END SPEC

/* SKELETON · Write
  Prove the milestone LogMapSnoc first (it sits after Compact's body): every method uses it.
  1. LogMapSnoc. LogMap is Fold started at map[], and Fold moves its start map at every record,
     so an induction on LogMapSnoc itself only offers a hypothesis about the start map[], which
     the recursion never uses again. State the same fact for Fold(m, …) with ANY start m, as a
     helper lemma of your own (give it {:induction false} and decreases |log|), and prove it by
     induction on log. In the case |log| > 0: the step that lets Fold unfold on log + [r], then
     the recursive call at the moved start Apply(m, log[0]). LogMapSnoc is then one call of the
     helper at m = map[].                                                               R1, R2, W1
  2. Write: call LogMapSnoc at s.log and the new record. Then build s' from the log
     s.log + [Rec(k, e)] and the keydir updated by e: a Put points k at the new record's
     position |s.log|, a Del removes k. Ok(s') needs no further step: LastIndex unfolds on the
     appended log by itself, and LogMapSnoc gives the rest.
  Checkpoints. Without the LogMapSnoc call: "a postcondition could not be proved on this return
  path", related location the two Abs ensures (e.Put? ==> … and e.Del? ==> …), and Ok(s') with
  each of KeydirOk's two conjuncts. A Put that leaves kd unchanged, or points k at |s.log| + 1: the
  postcondition error on Ok(s'), related location KeydirOk's forall (and, for the unchanged kd,
  its first conjunct). A Del that keeps k: the same error, related location KeydirOk's first
  conjunct. LogMapSnoc proved by its own induction (the append step, then LogMapSnoc(log[1..], r)):
  the postcondition error at `if |log| > 0`. In the helper, without the append step or without
  the recursive call: the same error at its `if`.
*/

// BEGIN SPEC
method Write(s: Store, k: int, e: Entry) returns (s': Store)
  requires Ok(s)
  ensures s'.log == s.log + [Rec(k, e)]
  ensures Ok(s')
  ensures e.Put? ==> Abs(s') == Abs(s)[k := e.v]
  ensures e.Del? ==> Abs(s') == Abs(s) - {k}
// END SPEC
{
  LogMapSnoc(s.log, Rec(k, e));
  if e.Put? {
    s' := Store(s.log + [Rec(k, e)], s.kd[k := |s.log|]);
  } else {
    s' := Store(s.log + [Rec(k, e)], s.kd - {k});
  }
}

/* SKELETON · Get
  1. Code cannot call Abs or LogMap. Read through the keydir: when k is a key of s.kd, the
     record at position s.kd[k] is k's latest, and Ok(s) says it is a Put of k's current value,
     so its v is the answer. Otherwise k is not live: None. No step is needed: Ok(s) says it all.
  Checkpoints. Reading s.log[s.kd[k]].e.v without testing k in s.kd first: "element might not be
  in domain" at that line. Testing k in Abs(s) and returning Abs(s)[k]: rejected before
  verification, "assignment to non-ghost variable is not allowed in this context, because the
  statement is in a ghost context".
*/

// BEGIN SPEC
method Get(s: Store, k: int) returns (r: Option<int>)
  requires Ok(s)
  ensures k in Abs(s) ==> r == Some(Abs(s)[k])
  ensures k !in Abs(s) ==> r == None
// END SPEC
{
  if k in s.kd {
    r := Some(s.log[s.kd[k]].e.v);
  } else {
    r := None;
  }
}

/* SKELETON · Recover
  Prove the milestone KeydirUnique first: two keydirs that are both right for one log are
  equal. Their key sets agree with no step; map equality also needs the values, key by key, in
  one assert (both are LastIndex(log, k)).                                                  R5
  1. A keydir kd, starting at map[], and one loop: for i := 0 to |c.log|.
  2. Invariant: kd is right for the part of the log already scanned (the first i records),
     in KeydirOk's words. It is the keydir version of W2's running stock.                  R3
  3. Body: LogMapSnoc at the scanned part and record i; the slice step that turns
     c.log[..i] + [c.log[i]] into c.log[..i + 1]; then update kd as Write does, with i as the
     position.                                                                              R3, W2
  4. After the loop: the step that turns c.log[..|c.log|] into c.log. r is c.log with kd.    R4
  5. The last ensures is a forall over stores: a forall statement over every Ok s with
     Crash(s) == c, whose body is one KeydirUnique call at c.log, kd and s.kd. The first ensures
     needs no step after step 4.                                                            R6
  Checkpoints. Without the invariant: the postcondition error, related location
  r.log == c.log && Ok(r), and "a precondition for this call could not be proved" at the
  KeydirUnique call. Without the slice step of step 3: "this invariant could not be proved to be
  maintained by the loop", twice (related locations: KeydirOk's two conjuncts). Without the step
  of step 4: the postcondition error on r.log == c.log && Ok(r) and the precondition error at the
  KeydirUnique call. Without the forall statement: the postcondition error on the forall ensures.
  Without the assert in KeydirUnique: the postcondition error on kd1 == kd2.
*/

// BEGIN SPEC
method Recover(c: Store) returns (r: Store)
  ensures r.log == c.log && Ok(r)
  ensures forall s :: Ok(s) && Crash(s) == c ==> r == s
// END SPEC
{
  var kd: map<int, nat> := map[];
  for i := 0 to |c.log|
    invariant KeydirOk(c.log[..i], kd)
  {
    LogMapSnoc(c.log[..i], c.log[i]);
    assert c.log[..i + 1] == c.log[..i] + [c.log[i]];
    if c.log[i].e.Put? {
      kd := kd[c.log[i].key := i];
    } else {
      kd := kd - {c.log[i].key};
    }
  }
  assert c.log[..|c.log|] == c.log;
  r := Store(c.log, kd);
  forall s | Ok(s) && Crash(s) == c {
    KeydirUnique(c.log, kd, s.kd);
  }
}

/* SKELETON · Compact
  1. Drain the keys of s.kd: rest := s.kd.Keys, a new log and keydir (both empty), and a ghost
     set done of the keys already written. While rest != {}: pick a key with var k :| k in rest,
     and at the end of the body move k from rest to done.                                  R7
  2. k's value: code cannot read Abs(s), but the keydir points at k's latest record, which Ok(s)
     says is a Put of that value. Read its v, as Get does.
  3. Call LogMapSnoc at the new log and Rec(k, Put(v)) before appending that record; point the
     new keydir at it (its position is the new log's length before the append).
  4. Four invariants:
       rest and done split the keys of s.kd:        rest !! done && rest + done == …         R7
       the new keydir is right for the new log:     KeydirOk(…)
       the new log means Abs(s) on the keys done:   LogMap(…) == map q | q in done :: …     W3
       one record per key written:                  |…| == |done|                           R7
     After the loop done is all of s.kd's keys, which are Abs(s)'s keys (Ok(s)). The map
     equation and the record count then need no step.
  Checkpoints. Without the LogMapSnoc call: "this invariant could not be proved to be maintained
  by the loop" on the KeydirOk and LogMap invariants. Without the split invariant: "element
  might not be in domain" in the LogMap invariant, the maintained error on the count invariant,
  and the postcondition error on both ensures. With only its rest + done half: the maintained
  error on the count invariant (k might already be in done, so done would not grow). With only
  its rest !! done half: the domain error and both postcondition errors. Without the KeydirOk
  invariant: the postcondition error on Ok(s') && Abs(s') == Abs(s). Without the LogMap
  invariant: the same error. Without the count invariant: the postcondition error on
  |s'.log| == |Abs(s)|. Pointing kd at |log| after the append instead of before: the maintained
  error on the KeydirOk invariant.
*/

// BEGIN SPEC
method Compact(s: Store) returns (s': Store)
  requires Ok(s)
  ensures Ok(s') && Abs(s') == Abs(s)
  ensures |s'.log| == |Abs(s)|
// END SPEC
{
  var rest := s.kd.Keys;
  var log: seq<Rec> := [];
  var kd: map<int, nat> := map[];
  ghost var done: set<int> := {};
  while rest != {}
    invariant rest !! done && rest + done == s.kd.Keys
    invariant KeydirOk(log, kd)
    invariant LogMap(log) == map q | q in done :: Abs(s)[q]
    invariant |log| == |done|
  {
    var k :| k in rest;
    var v := s.log[s.kd[k]].e.v;
    LogMapSnoc(log, Rec(k, Put(v)));
    kd := kd[k := |log|];
    log := log + [Rec(k, Put(v))];
    rest := rest - {k};
    done := done + {k};
  }
  s' := Store(log, kd);
}

// MILESTONE (optional: change or delete)
// One more record: the map of the longer log is the old map with that record applied.
lemma LogMapSnoc(log: seq<Rec>, r: Rec)
  ensures LogMap(log + [r]) == Apply(LogMap(log), r)
{
  FoldSnoc(map[], log, r);
}

// The helper of Write's step 1: the same fact from any start map m.
lemma {:induction false} FoldSnoc(m: map<int, int>, log: seq<Rec>, r: Rec)
  ensures Fold(m, log + [r]) == Apply(Fold(m, log), r)
  decreases |log|
{
  if |log| > 0 {
    assert (log + [r])[1..] == log[1..] + [r];
    // WHY: the start map moves; an induction on LogMapSnoc itself is stuck at map[]
    FoldSnoc(Apply(m, log[0]), log[1..], r);
  }
}

// MILESTONE (optional: change or delete)
// The keydir is a function of the log: recovery can rebuild only one.
lemma KeydirUnique(log: seq<Rec>, kd1: map<int, nat>, kd2: map<int, nat>)
  requires KeydirOk(log, kd1) && KeydirOk(log, kd2)
  ensures kd1 == kd2
{
  assert forall k :: k in kd1 ==> kd1[k] == kd2[k];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on one fact: appending a record changes the map by that record
    (LogMapSnoc). Fold carries a start map that changes at every record, so prove it for every
    start (R2, W1). The keydir then follows each append by itself.
H2. Recover replays the log with the invariant "kd is right for the prefix" (R3, R4, W2) and
    finishes with a forall statement over KeydirUnique (R5, R6). Compact drains s.kd's keys with
    :| and a ghost set done (R7), keeping four invariants: the split, KeydirOk, the map so far
    as a comprehension over done (W3), and the record count.
H3. helper:  lemma {:induction false} FoldSnoc(m: map<int, int>, log: seq<Rec>, r: Rec)
               ensures Fold(m, log + [r]) == Apply(Fold(m, log), r)  decreases |log|
             Its case |log| > 0 is R2's body with Fold for Tally and Apply(m, log[0]) for a + s[0].
    Recover: invariant KeydirOk(c.log[..i], kd); the body and the end use R3's and R4's asserts
             at c.log, as W2 does at s.
    Compact: invariant LogMap(log) == map q | q in done :: Abs(s)[q]  (W3, with Abs(s) for m);
             the split and the count are R7's two invariants, over s.kd.Keys and the new log.
*/
