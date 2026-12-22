// M201 | LRU cache: map plus recency list | 15-20 min | seq removal lemma, induction on a sequence, per-member ensures, map key removal, ghost out-parameter, memory hierarchy
// GOAL
//   A software LRU (least recently used) cache with room for CAP = 4 entries. Its state
//   LRU(data, order) keeps the cached key -> value pairs in the map data, and the recency list
//   order: the cached keys, most recently used first, so the LAST key is the least recently used.
//   A hit is a key that is cached, a miss one that is not; to evict a key is to drop it from the
//   cache to make room. Valid(c) (a ghost predicate, E046): order holds each cached key exactly
//   once (NoDup(order), and its set of elements is data.Keys) and at most CAP keys.
//   Without(s, k) is s with every occurrence of k removed, the rest in their old order. Keys and
//   values are ints; there is no timing. Option is the file's own None | Some(val) (E028; no
//   standard library).
//   Write the bodies of the two operations. Both require and ensure Valid:
//   - Get(c, k): on a hit return Some(the value) and move k to the front of order; on a miss
//     return None and change nothing.
//   - Put(c, k, v): store v under k and move k to the front. If k is new and the cache is full
//     (|order| == CAP), first evict the least recently used key (order's last element) from both
//     data (m - {x}, E127) and order, and report it in the ghost out-parameter evicted (R5);
//     otherwise evicted is None.
//   Valid(c') needs facts about Without that the verifier does not find by itself: write a helper
//   lemma, proved by induction on s (E017), and call it.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Get and Put below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const CAP: int := 4

datatype Option<T> = None | Some(val: T)

// data: the cached key -> value pairs. order: the cached keys, most recently used first.
datatype LRU = LRU(data: map<int, int>, order: seq<int>)

ghost predicate NoDup(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
}

// The list holds each cached key exactly once, and at most CAP keys.
ghost predicate Valid(c: LRU)
{
  && NoDup(c.order)
  && (set x | x in c.order) == c.data.Keys
  && |c.order| <= CAP
}

// s with every occurrence of k removed, the other elements in their old order.
function Without(s: seq<int>, k: int): seq<int>
{
  if |s| == 0 then []
  else if s[0] == k then Without(s[1..], k)
  else [s[0]] + Without(s[1..], k)
}
// END SPEC

/* SKELETON · Get
  1. Above Get, a helper lemma about Without, stated for EVERY duplicate-free s and every k:
       lemma {:induction false} WithoutFacts(s: seq<int>, k: int)        (any name will do)
     requires NoDup(s). Each line of Valid(c') asks one thing of the new order [k] + Without(…);
     the lemma has one ensures for each, plus one more:
       the result has no duplicates (the NoDup line)                     NoDup(…)          W1
       its members, stated PER MEMBER, not as a set equality             forall x :: … <==> …
         (the set line follows from it with no step)                                      R2
       its length when k is in s (the CAP line)                          k in s ==> |…| == …
       a fourth line, which the length line's own induction needs. Without it the lemma fails
         at the length line: look at the case s[0] == k, and ask what Without does to the
         tail, which (NoDup) no longer contains k.
  2. The lemma's body: if |s| > 0, the recursive call on s[1..] (the induction hypothesis), then
     the step "the head is not in the tail": the NoDup line needs it when s[0] is kept.  R1, R3
  3. Get: if k in c.data, call the lemma at c.order and k, then return
     LRU(c.data, [k] + Without(c.order, k)) and Some(c.data[k]). Otherwise return c and None.  R4
  Checkpoints. The lemma with an empty body: four errors, "a postcondition could not be proved
  on this return path", one at each ensures (the NoDup one with a related location in NoDup's
  body). Without the recursive call: the same four. Without the step 2 assert: one error, at the
  NoDup ensures. Without the fourth ensures: two errors, at the lemma's length ensures and at
  Put's Valid(c') (related location: |c.order| <= CAP). Members as a set equality,
  (set x | x in Without(s, k)) == (set x | x in s) - {k}: four errors, at the lemma's NoDup and
  set ensures, and at Valid(c') in Get and in Put (related location: the set line of Valid). Get
  without the lemma call: three errors at Get's Valid(c'), one for each line of Valid. Without
  {:induction false} and without the recursive call, Dafny's own induction proves the lemma (the
  step 2 assert is still needed): a solution too, but the induction is then hidden.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
// The facts about Without that Valid(c') needs, for every duplicate-free s.
lemma {:induction false} WithoutFacts(s: seq<int>, k: int)
  requires NoDup(s)
  ensures NoDup(Without(s, k))
  ensures forall x :: x in Without(s, k) <==> x in s && x != k
  ensures k in s ==> |Without(s, k)| == |s| - 1
  // WHY: when s[0] == k, the length line needs this for the tail, which no longer contains k.
  ensures k !in s ==> Without(s, k) == s
{
  if |s| > 0 {
    WithoutFacts(s[1..], k);
    // WHY: NoDup(s) is used only at index terms in the proof; this puts index 0 to work, so the
    // kept head s[0] is not in Without(s[1..], k).
    assert s[0] !in s[1..];
  }
}

// BEGIN SPEC
// A hit returns the value and moves k to the front; a miss changes nothing.
method Get(c: LRU, k: int) returns (c': LRU, r: Option<int>)
  requires Valid(c)
  ensures Valid(c')
  ensures k in c.data ==> r == Some(c.data[k]) && c'.data == c.data
                          && c'.order == [k] + Without(c.order, k)
  ensures k !in c.data ==> r == None && c' == c
// END SPEC
{
  if k in c.data {
    WithoutFacts(c.order, k);
    c' := LRU(c.data, [k] + Without(c.order, k));
    r := Some(c.data[k]);
  } else {
    c', r := c, None;
  }
}

/* SKELETON · Put
  1. Split on exactly the eviction condition of the ensures: k !in c.data && |c.order| == CAP.
  2. The eviction branch: the victim is c.order's last element. The new data is c.data without
     the victim, then updated at k; the new order is [k] followed by c.order without its last
     element (c.order[..|c.order| - 1]); evicted := Some(victim). No lemma: the prefix facts are
     automatic, because the old order has no duplicates.                                R6, R5
  3. The other branch (a hit, or a new key with room): call the lemma at c.order and k, then
     return LRU(c.data[k := v], [k] + Without(c.order, k)) and None. For a new key the lemma's
     fourth line gives the length.                                                        R4, W2
  Checkpoints. Without the lemma call: three errors at Put's Valid(c'), one for each line of
  Valid. Without evicted := Some(victim): three errors, two "a postcondition could not be
  proved" (at evicted.Some? <==> … and at evicted.val == …) and "out-parameter 'evicted', which
  is subject to definite-assignment rules, might be uninitialized at this return point".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// Put stores v under k and moves k to the front. A new key in a full cache first evicts the
// least recently used key, the last one in the list, and reports it in the ghost evicted.
method Put(c: LRU, k: int, v: int) returns (c': LRU, ghost evicted: Option<int>)
  requires Valid(c)
  ensures Valid(c')
  ensures k in c'.data && c'.data[k] == v
  ensures forall j :: j in c'.data && j != k ==> j in c.data && c'.data[j] == c.data[j]
  ensures evicted.Some? <==> k !in c.data && |c.order| == CAP
  ensures evicted.Some? ==> && evicted.val == c.order[|c.order| - 1]
                            && evicted.val !in c'.data
                            && c'.order == [k] + c.order[..|c.order| - 1]
  ensures evicted.None? ==> c'.order == [k] + Without(c.order, k)
// END SPEC
{
  if k !in c.data && |c.order| == CAP {
    var victim := c.order[|c.order| - 1];
    c' := LRU((c.data - {victim})[k := v], [k] + c.order[..|c.order| - 1]);
    evicted := Some(victim);
  } else {
    WithoutFacts(c.order, k);
    c' := LRU(c.data[k := v], [k] + Without(c.order, k));
    evicted := None;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Valid(c') fails on its three lines, and each needs one fact about Without(c.order, k): no
    duplicates, which members, how long. Prove them in one helper lemma by induction on s (R1,
    W1) and call it before building the new state (R4, W2). Put's eviction branch needs no lemma
    (R6).
H2. State the members per element (R2): x in Without(s, k) exactly when x in s and x != k. After
    the recursive call, assert that s[0] is not in s[1..] (R3). The length line's induction also
    needs to know what Without does to a sequence that does not contain k.
H3. lemma {:induction false} WithoutFacts(s: seq<int>, k: int)
      requires NoDup(s)
      ensures NoDup(Without(s, k))
      ensures forall x :: x in Without(s, k) <==> x in s && x != k
      ensures k in s ==> |Without(s, k)| == |s| - 1
      ensures k !in s ==> Without(s, k) == s
    Body: if |s| > 0 { WithoutFacts(s[1..], k); assert s[0] !in s[1..]; }
    Put: if k !in c.data && |c.order| == CAP { var victim := c.order[|c.order| - 1]; … }
*/
