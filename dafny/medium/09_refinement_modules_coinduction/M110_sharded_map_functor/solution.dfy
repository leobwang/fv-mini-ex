// M110 | A sharding functor over any map implementation | 12-18 min | abstract import, functor, refines, map comprehension, module nesting
// GOAL
//   A sharded map spreads its keys over 4 shards, each an independent map, so operations on
//   different keys can touch different shards (in a real store: different locks or nodes).
//   MapSpec is the interface of a finite map from int keys to int values: M is the stored type,
//   Inv(m) its invariant, Interp(m) the map m stands for (the abstraction function), and Empty,
//   Put, Remove, Get the operations. Get returns an Option (None, or Some(v) with the value v);
//   Option lives in its own module Opt, so every implementation returns the same Option type.
//   MapBox implements MapSpec with a Dafny map. Sharded4 is a FUNCTOR: `import B : MapSpec`
//   makes B a parameter that stands for ANY implementation of MapSpec, and Sharded4 implements
//   MapSpec again on top of it, with M = a sequence of B.M values (the shards). H(k) < 4, the
//   shard of key k, is a parameter too. Write Inv, Interp, Empty, Put, Remove and Get. Put and
//   Remove change only shard H(k) (the frozen lemma Locality checks it), and Get should ask
//   only shard H(k) (no lemma checks that: under an Inv that keeps every key in its own shard,
//   a scan of all four shards gives the same answers). Interp takes key k from shard H(k)
//   alone, whatever the other shards hold (the frozen lemma Authority checks it for every m
//   with 4 shards, not only for those that satisfy Inv).
//   ShardedBox instantiates Sharded4 with B = MapBox and H(k) = k % 4. Sharded16 instantiates
//   it with B = ShardedBox, a sharded map whose shards are themselves sharded, and
//   H(k) = k / 4 % 4: 16 shards in all (the frozen lemma Placement checks where key 6 lands).
//   No function here may get a requires of its own (a refining function cannot add one).
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
module Opt {
  datatype Option<T> = None | Some(v: T)
}

abstract module MapSpec {
  import opened Opt

  type M

  ghost predicate Inv(m: M)

  ghost function Interp(m: M): map<int, int>

  function Empty(): M
    ensures Inv(Empty()) && Interp(Empty()) == map[]

  function Put(m: M, k: int, v: int): M
    requires Inv(m)
    ensures Inv(Put(m, k, v)) && Interp(Put(m, k, v)) == Interp(m)[k := v]

  function Remove(m: M, k: int): M
    requires Inv(m)
    ensures Inv(Remove(m, k)) && Interp(Remove(m, k)) == Interp(m) - {k}

  function Get(m: M, k: int): (r: Option<int>)
    requires Inv(m)
    ensures r.Some? == (k in Interp(m)) && (r.Some? ==> r.v == Interp(m)[k])
}

module MapBox refines MapSpec {
  type M = map<int, int>

  ghost predicate Inv(m: M) { true }

  ghost function Interp(m: M): map<int, int> { m }

  function Empty(): M { map[] }

  function Put(m: M, k: int, v: int): M { m[k := v] }

  function Remove(m: M, k: int): M { m - {k} }

  function Get(m: M, k: int): (r: Option<int>) { if k in m then Some(m[k]) else None }
}
// END SPEC

/* SKELETON · Inv
  1. Every operation indexes m[H(k)]. H's ensures gives H(k) < 4, so Inv must give the
     length: exactly 4 shards.                                                                R3
  2. B is any implementation (R1): B.Put, B.Remove and B.Get have a requires B.Inv, which only
     your Inv can supply. So Inv also says that every shard satisfies B.Inv, as TwoCounters'
     Ok does for its two counters.                                                            R1, R2
  Checkpoints. Only the length (step 2 missing): three errors, "function precondition could
  not be proved", at the B.Put, B.Remove and B.Get calls (related location: requires Inv(m) in
  MapSpec, which is B's requires here). The stub true (with the other bodies written): twelve
  errors, among them "index out of range" at every m[H(k)] and at Locality's forall.
*/

// BEGIN SPEC
abstract module Sharded4 refines MapSpec {
  import B : MapSpec

  function H(k: int): nat
    ensures H(k) < 4

  type M = seq<B.M>

  ghost predicate Inv(m: M)
// END SPEC
  {
    |m| == 4 && forall i :: 0 <= i < 4 ==> B.Inv(m[i])
  }

/* SKELETON · Interp
  1. Interp has no requires and cannot get one (a refining function cannot add preconditions),
     so every m[i] in it is guarded by something to its left that implies |m| == 4 (a length
     test, or k in Keys(m) with Keys from step 2).                                            R6
  2. Build the map with a comprehension `map k | … :: …`. Its domain must be visibly finite:
     one conjunct says that k is a key of one of the 4 shards, through a helper Keys(m), the
     union of the shards' key sets B.Interp(m[i]).Keys (Keys guards its own indexing as in
     step 1, and returns {} unless |m| == 4).                                                 R7, R6
  3. Then keep only the k that shard H(k) holds, and take the value from there. Authority
     asks exactly this of every m with 4 shards, including those where another shard also
     holds k, so a plain union of the four maps does not do.                                  R7
  Checkpoints. Without step 2 (map k | k in B.Interp(m[H(k)]) :: …): rejected before
  verification, "the result of a map comprehension must be finite, but Dafny's heuristics
  can't figure out how to produce a bounded set of values for 'k'", reported twice (the second
  with the related location "refining module" at ShardedBox). The two conjuncts swapped
  (k in B.Interp(m[H(k)]) && k in Keys(m)): finiteness is fine, but one "index out of range"
  at m[H(k)], which now has nothing to its left (step 1). Keys without the length test: five
  "index out of range" errors, four in Keys and one in Interp. Without the membership
  conjunct of step 3: four errors, "element might not be in domain" at the lookup, plus
  postcondition errors at Remove, Get and Authority (at its first ensures). The union
  if |m| == 4 then B.Interp(m[0]) + … + B.Interp(m[3]) else map[] instead of a comprehension:
  six postcondition errors (Put, Remove, Get once per side of its &&, and Authority once per
  ensures), because the + of maps lets a later shard override shard H(k). With an Inv that
  also keeps every key in its own shard, the union passes MapSpec's contracts but still gives
  Authority's two errors.
*/

// BEGIN SPEC
  ghost function Interp(m: M): map<int, int>
// END SPEC
  {
    map k | k in Keys(m) && k in B.Interp(m[H(k)]) :: B.Interp(m[H(k)])[k]
  }

  // WHY: a map comprehension needs a visibly finite domain; the guard keeps m[i] in range.
  ghost function Keys(m: M): set<int>
  {
    if |m| == 4 then B.Interp(m[0]).Keys + B.Interp(m[1]).Keys + B.Interp(m[2]).Keys + B.Interp(m[3]).Keys
    else {}
  }

/* SKELETON · Empty
  1. Four empty shards, each B's own Empty: the only B.M values Sharded4 can make come from
     B's operations (R1).                                                                     R1
  Checkpoint. The stub []: one error, "a postcondition could not be proved on this return
  path", at the body (related locations: Empty's ensures in MapSpec, and the body of your
  Inv).
*/

// BEGIN SPEC
  function Empty(): M
// END SPEC
  {
    [B.Empty(), B.Empty(), B.Empty(), B.Empty()]
  }

/* SKELETON · Put
  1. Replace shard H(k) by B.Put of it, and leave the other three shards alone: a sequence
     update s[i := x]. Shards hold B.M values, so only B's operations change them, like
     TwoCounters' Tick on its lane.                                                           R2, R3
  Checkpoints. The stub m: one error, "a postcondition could not be proved on this return
  path", at the body (related location: Put's ensures in MapSpec). Updating shard 0 instead of
  H(k): that error, plus Locality's (at its forall).
*/

// BEGIN SPEC
  function Put(m: M, k: int, v: int): M
// END SPEC
  {
    m[H(k) := B.Put(m[H(k)], k, v)]
  }

/* SKELETON · Remove
  1. As Put, with B.Remove.                                                                   R2, R3
  Checkpoint. The stub m: one error at the body (related location: Remove's ensures).
*/

// BEGIN SPEC
  function Remove(m: M, k: int): M
// END SPEC
  {
    m[H(k) := B.Remove(m[H(k)], k)]
  }

/* SKELETON · Get
  1. Ask shard H(k): B.Get's answer is already an Opt.Option, the same type Get returns.     R2
  Checkpoints. The stub None: one error, "a postcondition could not be proved on this return
  path" (related location: Get's ensures). Asking shard 0: that error twice, once per side of
  the && in Get's ensures.
*/

// BEGIN SPEC
  function Get(m: M, k: int): (r: Option<int>)
// END SPEC
  {
    B.Get(m[H(k)], k)
  }

// BEGIN SPEC
  lemma Locality(m: M, k: int, v: int)
    requires Inv(m)
    ensures |Put(m, k, v)| == 4 && |Remove(m, k)| == 4
    ensures forall i :: 0 <= i < 4 && i != H(k) ==> Put(m, k, v)[i] == m[i] && Remove(m, k)[i] == m[i]
  {}

  lemma Authority(m: M, k: int)
    requires |m| == 4
    ensures k in Interp(m) <==> k in B.Interp(m[H(k)])
    ensures k in Interp(m) ==> Interp(m)[k] == B.Interp(m[H(k)])[k]
  {}
}

module ShardedBox refines Sharded4 {
  import B = MapBox

  function H(k: int): nat { k % 4 }
}

module Sharded16 refines Sharded4 {
  import B = ShardedBox

  function H(k: int): nat { k / 4 % 4 }

  lemma Placement()
    ensures Put(Empty(), 6, 60)[1][2] == map[6 := 60]
  {}
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inside Sharded4, B is a black box known only by MapSpec's contracts (R1). Each body is one
    line of B's operations on shard H(k) (R2, R3); the real work is Inv and Interp, after
    which every frozen ensures and lemma verifies with no proof.
H2. Inv: four shards, each with B.Inv. Interp: a map comprehension bounded by the conjunct
    k in Keys(m), the union of the four shards' key sets (R7). Put that conjunct first: Keys
    returns {} unless |m| == 4, so it also guards the m[H(k)] after it (R6). The value at k
    is shard H(k)'s.
H3. Keys(m) = if |m| == 4 then B.Interp(m[0]).Keys + … + B.Interp(m[3]).Keys else {}
    Interp(m) = map k | k in Keys(m) && k in B.Interp(m[H(k)]) :: B.Interp(m[H(k)])[k]
    Put = m[H(k) := B.Put(m[H(k)], k, v)]      Get = B.Get(m[H(k)], k)
*/
