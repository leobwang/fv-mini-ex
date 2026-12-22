// H116 | LRU refines most-recent-k | 90-120 min | refinement in two layers, representation invariant, ghost datatype fields, induction on the prefix, set extensionality, cardinality of sequence elements, slices and positions, forall statement, milestones, memory hierarchy
// GOAL
//   A software LRU (least recently used) cache with room for cap > 0 entries, for ANY cap (M201
//   fixed it at 4). A hit is a Get of a cached key, a miss a Get of a key that is not cached;
//   to evict a key is to drop it to make room. The state Cache(cap, data, order, trace, latest)
//   keeps the cached key -> value pairs in the map data and a recency list order that is yours
//   to keep (M201's: the cached keys, most recently used first), plus two ghost fields (E061):
//   trace, every key touched by a Get hit or a Put, oldest first, and latest, the value most
//   recently Put under each key. Elems(s) is the set of elements of the sequence s, and
//   LastUse(t, k) the index of the last k in t. The frozen spec of an LRU cache of capacity
//   cap is MostRecent(t, cap): the keys k of t such that fewer than cap DIFFERENT keys were
//   used after k's last use. It has no list in it. Refines(c): data holds exactly the keys of
//   MostRecent(trace, cap), each with its latest value. Keys and values are ints; there is no
//   timing and no crash. Option is the file's own None | Some(val) (E028; no standard library).
//   Write Valid(c), the representation invariant (a ghost predicate, E046), and the bodies of
//   New, Get and Put. Each operation keeps Valid and ensures Refines, so Refines holds after
//   every sequence of operations: a Get hit returns the value and records the use, a Get miss
//   changes nothing (not even the trace), and Put stores the value and records the use,
//   evicting when it must. The MILESTONEs lay out a proof in two layers through Recency(t),
//   the list replayed from the trace. The inductive ones carry {:induction false}, which
//   turns off Dafny's automatic induction, so every induction hypothesis is a recursive call
//   you write.
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Valid, New, Get and Put below each have a SKELETON: the order in which those entries are
//   used.

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

// cap: room for cap entries. data: the cached key -> value pairs. order: the recency list.
// trace (ghost): every key touched by a Get hit or a Put, oldest first.
// latest (ghost): the value most recently Put under each key.
datatype Cache = Cache(cap: int, data: map<int, int>, order: seq<int>,
                       ghost trace: seq<int>, ghost latest: map<int, int>)

// the set of elements of s
function Elems(s: seq<int>): set<int>
{
  set x | x in s
}

// the index of the last k in t
ghost function LastUse(t: seq<int>, k: int): (i: int)
  requires k in t
  ensures 0 <= i < |t| && t[i] == k
  ensures forall j :: i < j < |t| ==> t[j] != k
{
  if t[|t| - 1] == k then |t| - 1 else LastUse(t[..|t| - 1], k)
}

// the keys of t with fewer than cap DIFFERENT keys used after their last use
ghost function MostRecent(t: seq<int>, cap: int): set<int>
{
  set k | k in t && |Elems(t[LastUse(t, k) + 1..])| < cap
}

// the cache holds exactly the keys of MostRecent, each with its latest value
ghost predicate Refines(c: Cache)
{
  && c.data.Keys == MostRecent(c.trace, c.cap)
  && (forall k :: k in c.data ==> k in c.latest && c.data[k] == c.latest[k])
}
// END SPEC

/* SKELETON · Valid
  The proof has two layers, laid out by the MILESTONEs below Valid. Layer 1: Recency(t)
  (defined below) replays the trace with M201's move-to-front, so the list order is its first
  cap keys. Layer 2: those first cap keys are exactly MostRecent(trace, cap).
  1. Valid has four lines, && one per line. Three have a role you can name:
       the list is the first cap keys of the replayed trace        order == Top(Recency(…), …)
       the cached keys are the list's keys                          a set equality, with Elems
       the values, as Refines states them                           (copy that line)
     The fourth goes FIRST, and the error on the order line names it: Top takes a nat.
  2. Milestone 1, layer 1's facts. WithoutFacts is M201's helper with NoDup moved into its
     ensures, so it applies to any list. Body: if |s| > 0, the recursive call at the tail
     s[1..] (not the prefix), then
       if NoDup(s) { assert s[0] !in s[1..]; }
     The tail's NoDup is known already; what is missing is that the head is not in the tail,
     so (by the membership line at the tail) not in Without(s[1..], k), and NoDup survives
     the cons [s[0]] + Without(s[1..], k).                                                R8
     RecencyFacts: Recency(t) has no duplicates and the same elements as t. Induction on the
     prefix p, last key x: the recursive call at p, WithoutFacts at Recency(p) and x, then
     the set step "Elems(t) is Elems(p) plus x".                                      R1, R2
  3. Milestone 2, TopCommutes: Get and Put move k to the front of the CUT list order, while
     Recency moves it to the front of the WHOLE replayed list. After cutting to n they agree.
     When n < |r|, a helper of your own (with {:induction false}) splits Without at n,
       Without(r, k) == Without(r[..n], k) + Without(r[n..], k),
     by induction through r[1..] and n - 1 with R3's slice step. Call it, then WithoutFacts
     at r[..n].                                                                           R3
  4. Milestone 3, BeforeRecency: Before(s, k) is the part of s before k. Induction on the
     prefix p, last key x. If x == k both sides are empty (no step). Otherwise: the
     recursive call at p; a helper of your own, "Before at k commutes with Without at x"
     (k != x; induction on s[1..], one line); WithoutFacts at Before(Recency(p), k); and
     the set step "the keys after k's last use in t are those in p plus x".           R1, R2
  5. Milestone 4, DistinctCard: R4, with NoDup where R4 has Inc.                           R4
  6. Milestone 5, TopIsMostRecent, the bridge: RecencyFacts at t, then two forall statements.
       For k in t: k in Top(r, n) exactly when |Elems(t[LastUse(t, k) + 1..])| < n. The body
         moves k into r by the set equality (R6), then calls a helper of your own: in a
         duplicate-free s that holds k, |Before(s, k)| < |s|, s[|Before(s, k)|] == k and
         Before(s, k) == s[..|Before(s, k)|]. Then milestones 3 and 4, at t, k and at
         Before(r, k). The index of k in r becomes the count of keys used after it.   R5, R6
       For k in Top(r, n): k in t, the other half of the set equality (R6 again).        R6
  Checkpoints (each on the finished file with one step undone).
  - Valid = true, as in the stub: six errors. "a postcondition could not be proved on this
    return path" at Refines(c') in Get (twice: related locations Refines' keys line and its
    values line) and in Put (keys line); "a precondition for this call could not be proved"
    at both TopCommutes calls (related location: n > 0); and "value does not satisfy the
    subset constraints of 'nat'" at c.cap in Get's first TopIsMostRecent call.
  - Without the first line: three errors, the first on your order line, "value does not
    satisfy the subset constraints of 'nat'" at c.cap; then the same at Get's first
    TopIsMostRecent call and the n > 0 precondition of Put's TopCommutes call.
  - Without the order line: three errors, at Refines(c') in Get and in Put (related location:
    Refines' keys line) and at Put's Valid(c') (related location: your keys line).
  - Without the keys line: four errors, at Valid(c') (related location: your order line) and
    at Refines(c') (Refines' keys line), in Get and in Put.
  - Without the values line: no error is reported. Instead "Verification out of resource" for
    Get and for Put: the verifier searches for a fact that is not there (Traps).
  - WithoutFacts without the assert (or with assert NoDup(s[1..]) in its place): one error,
    "a postcondition could not be proved on this return path" at its NoDup line (related
    location: the body of NoDup).
  - RecencyFacts without the set step: one error, at the Elems(Recency(t)) == Elems(t) half
    of its ensures. Without the WithoutFacts call: that one plus the NoDup half (related
    location: the body of NoDup).
  - TopCommutes without the split call, or without WithoutFacts at r[..n]: one error at its
    ensures. The split helper without R3's slice step: one error at its ensures.
  - BeforeRecency without the set step, or without the commute helper's call: one error at
    its ensures. DistinctCard without R4's set step: one error at its ensures.
  - TopIsMostRecent without the assert in the first forall: "a precondition for this call
    could not be proved" at the index helper's call (related location: k in s). Without the
    assert in the second: "possible violation of postcondition of forall statement" at
    ensures k in t. Without the index helper's call: that forall error at the first forall's
    ensures, and a precondition error at the DistinctCard call (related location: the body of
    NoDup).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Valid(c: Cache)
// END SPEC
{
  && c.cap > 0
  && c.order == Top(Recency(c.trace), c.cap)
  && c.data.Keys == Elems(c.order)
  && (forall k :: k in c.data ==> k in c.latest && c.data[k] == c.latest[k])
}

// ---- layer 1: Recency(t), the recency list replayed from the trace -------------------------

// no value occurs twice in s
ghost predicate NoDup(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
}

// s with every k removed, the rest in their old order (M201)
function Without(s: seq<int>, k: int): seq<int>
{
  if |s| == 0 then []
  else if s[0] == k then Without(s[1..], k)
  else [s[0]] + Without(s[1..], k)
}

// the first n elements of s (all of s if it is shorter)
function Top(s: seq<int>, n: nat): seq<int>
{
  if n < |s| then s[..n] else s
}

// every key of t once, most recently used first: each use moves its key to the front
ghost function Recency(t: seq<int>): seq<int>
{
  if |t| == 0 then [] else [t[|t| - 1]] + Without(Recency(t[..|t| - 1]), t[|t| - 1])
}

// MILESTONE (optional: change or delete)
// Milestone 1 is two lemmas: this one and RecencyFacts below it.
lemma {:induction false} WithoutFacts(s: seq<int>, k: int)
  ensures forall x :: x in Without(s, k) <==> x in s && x != k
  ensures NoDup(s) ==> NoDup(Without(s, k))
  ensures k !in s ==> Without(s, k) == s
  ensures NoDup(s) && k in s ==> |Without(s, k)| == |s| - 1
{
  if |s| > 0 {
    WithoutFacts(s[1..], k);
    if NoDup(s) { assert s[0] !in s[1..]; }
  }
}

// (milestone 1, second lemma)
lemma {:induction false} RecencyFacts(t: seq<int>)
  ensures NoDup(Recency(t)) && Elems(Recency(t)) == Elems(t)
{
  if |t| > 0 {
    var p, x := t[..|t| - 1], t[|t| - 1];
    RecencyFacts(p);
    WithoutFacts(Recency(p), x);
    assert Elems(t) == Elems(p) + {x};
  }
}

// MILESTONE (optional: change or delete)
// Moving k to the front, then keeping n keys: cutting the old list to n first changes nothing.
lemma {:induction false} TopCommutes(r: seq<int>, k: int, n: nat)
  requires NoDup(r) && n > 0
  ensures Top([k] + Without(Top(r, n), k), n) == Top([k] + Without(r, k), n)
{
  if n < |r| {
    WithoutSplit(r, k, n);
    WithoutFacts(r[..n], k);
  }
}

lemma {:induction false} WithoutSplit(r: seq<int>, k: int, n: nat)
  requires n <= |r|
  ensures Without(r, k) == Without(r[..n], k) + Without(r[n..], k)
{
  if n > 0 {
    WithoutSplit(r[1..], k, n - 1);
    assert r[1..][..n - 1] == r[..n][1..];
  }
}

// ---- layer 2: from positions in Recency(t) to the counting spec ---------------------------

// the elements of s before the first k (all of s if k is not in s)
function Before(s: seq<int>, k: int): seq<int>
{
  if |s| == 0 || s[0] == k then [] else [s[0]] + Before(s[1..], k)
}

// MILESTONE (optional: change or delete)
// The keys before k in Recency(t) are the keys used after k's last use.
lemma {:induction false} BeforeRecency(t: seq<int>, k: int)
  requires k in t
  ensures Elems(Before(Recency(t), k)) == Elems(t[LastUse(t, k) + 1..])
{
  var p, x := t[..|t| - 1], t[|t| - 1];
  if x != k {
    BeforeRecency(p, k);
    BeforeWithout(Recency(p), x, k);
    WithoutFacts(Before(Recency(p), k), x);
    assert Elems(t[LastUse(t, k) + 1..]) == Elems(p[LastUse(p, k) + 1..]) + {x};
  }
}

lemma {:induction false} BeforeWithout(s: seq<int>, x: int, k: int)
  requires k != x
  ensures Before(Without(s, x), k) == Without(Before(s, k), x)
{
  if |s| > 0 { BeforeWithout(s[1..], x, k); }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} DistinctCard(s: seq<int>)
  requires NoDup(s)
  ensures |Elems(s)| == |s|
{
  if |s| > 0 {
    DistinctCard(s[1..]);
    assert Elems(s) == {s[0]} + Elems(s[1..]);
  }
}

// MILESTONE (optional: change or delete)
// The bridge between the layers: the first n keys of Recency(t) are MostRecent(t, n).
lemma TopIsMostRecent(t: seq<int>, n: nat)
  ensures Elems(Top(Recency(t), n)) == MostRecent(t, n)
{
  var r := Recency(t);
  RecencyFacts(t);
  forall k | k in t
    ensures k in Top(r, n) <==> |Elems(t[LastUse(t, k) + 1..])| < n
  {
    assert k in Elems(t);
    BeforeIndex(r, k);
    BeforeRecency(t, k);
    DistinctCard(Before(r, k));
  }
  forall k | k in Top(r, n)
    ensures k in t
  {
    assert k in Elems(r);
  }
}

// k sits in s at index |Before(s, k)|
lemma {:induction false} BeforeIndex(s: seq<int>, k: int)
  requires NoDup(s) && k in s
  ensures |Before(s, k)| < |s| && s[|Before(s, k)|] == k
  ensures Before(s, k) == s[..|Before(s, k)|]
{
  if s[0] != k { BeforeIndex(s[1..], k); }
}

// ---- the operations ------------------------------------------------------------------------

/* SKELETON · New
  1. Return the empty cache: no keys, an empty list, an empty trace and an empty latest map.
     Every line of Valid and Refines then holds with no step (the replay of [] is []).
  Checkpoints. The empty body: five errors, "a postcondition could not be proved on this
  return path" at Valid(c), one for each line of Valid (four related locations), and one at
  Refines(c) (related location: Refines' keys line).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method New(cap: int) returns (c: Cache)
  requires cap > 0
  ensures Valid(c) && Refines(c)
  ensures c.cap == cap && c.trace == [] && c.latest == map[]
// END SPEC
{
  c := Cache(cap, map[], [], [], map[]);
}

/* SKELETON · Get
  Compiled code may write the ghost fields but never read them (E061): every compiled value
  comes from cap, data and order, and trace and latest are only carried along.
  1. First call the bridge at the OLD state: TopIsMostRecent(c.trace, c.cap). A miss returns
     c itself, and Refines(c) is not in the requires: Valid(c) gives it only through the
     bridge.                                                                              R7
  2. A hit (k in c.data): call RecencyFacts at c.trace, TopCommutes at Recency(c.trace), k
     and c.cap, and WithoutFacts at c.order and k. Then build
       c' := Cache(c.cap, c.data, [k] + Without(c.order, k), c.trace + [k], c.latest);
     with r := Some(c.data[k]), and call the bridge again, at the NEW state c'.       R7, W2
  3. A miss: c' := c and r := None.
  Checkpoints. Without step 1: one error, at Refines(c') (related location: Refines' keys
  line); only the miss path needs it. Without the TopCommutes call: one error, at Valid(c')
  (related location: Valid's order line). Without the RecencyFacts call: "a precondition for
  this call could not be proved" at the TopCommutes call (related location: the body of
  NoDup). Without the second TopIsMostRecent call, or without the WithoutFacts call: no error
  is reported, but "Verification out of resource" for Get.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// A hit returns the value and records the use; a miss changes nothing, not even the trace.
method Get(c: Cache, k: int) returns (c': Cache, r: Option<int>)
  requires Valid(c)
  ensures Valid(c') && Refines(c') && c'.cap == c.cap
  ensures k in c.data ==> && r == Some(c.data[k])
                          && c'.trace == c.trace + [k] && c'.latest == c.latest
  ensures k !in c.data ==> r == None && c' == c
// END SPEC
{
  TopIsMostRecent(c.trace, c.cap);
  if k in c.data {
    RecencyFacts(c.trace);
    TopCommutes(Recency(c.trace), k, c.cap);
    WithoutFacts(c.order, k);
    c' := Cache(c.cap, c.data, [k] + Without(c.order, k), c.trace + [k], c.latest);
    r := Some(c.data[k]);
    TopIsMostRecent(c'.trace, c'.cap);
  } else {
    c', r := c, None;
  }
}

/* SKELETON · Put
  1. The same three calls as Get's hit, before an if (both branches use them): RecencyFacts,
     TopCommutes, WithoutFacts.                                                           R7
  2. Split on whether anything must go: k in c.data || |c.order| < c.cap.
       No eviction: k goes to the front of the list (as in Get), data gets k := v.
       Eviction (k is new and the cache is full): the victim is the list's last key. Drop it
         from data (m - {x}, E126) before setting k := v, and the new list is k followed by
         the old list without its last element.
     Both branches append k to the trace and set latest[k := v].
  3. After the if, the bridge at the new state, as in Get (one call serves both branches). W2
  Checkpoints. Without step 3: one error, at Refines(c') (related location: Refines' keys
  line). Without the TopCommutes call: one error, at Valid(c') (related location: Valid's
  order line). Without the WithoutFacts call: two errors at Valid(c'), related locations
  Valid's order line and its keys line. Without the RecencyFacts call: "a precondition for
  this call could not be proved" at the TopCommutes call (related location: the body of
  NoDup).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
// Put stores v under k and records the use.
method Put(c: Cache, k: int, v: int) returns (c': Cache)
  requires Valid(c)
  ensures Valid(c') && Refines(c') && c'.cap == c.cap
  ensures c'.trace == c.trace + [k] && c'.latest == c.latest[k := v]
// END SPEC
{
  RecencyFacts(c.trace);
  TopCommutes(Recency(c.trace), k, c.cap);
  WithoutFacts(c.order, k);
  if k in c.data || |c.order| < c.cap {
    c' := Cache(c.cap, c.data[k := v], [k] + Without(c.order, k), c.trace + [k], c.latest[k := v]);
  } else {
    var victim := c.order[|c.order| - 1];
    c' := Cache(c.cap, (c.data - {victim})[k := v], [k] + c.order[..|c.order| - 1],
                c.trace + [k], c.latest[k := v]);
  }
  TopIsMostRecent(c'.trace, c'.cap);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from Valid: the list is the replayed trace cut to cap, and the bridge
    TopIsMostRecent turns that into Refines. Every recursion is an induction on the
    prefix t[..|t| - 1] (R1: RecencyFacts, BeforeRecency) or on the tail s[1..] (the
    other milestones and your helpers), closed by a set step (R2), a slice step (R3), a
    size step (R4) or a head-not-in-tail step (R8). Get and Put call the milestones
    before building the new state (R7, W2).
H2. TopCommutes needs Without split at n (R3). BeforeRecency needs Before to commute with
    Without. TopIsMostRecent needs the index of k in a duplicate-free list, |Before(s, k)|:
    there |Elems(Before(r, k))| (milestone 3) equals the index (milestone 4), so "k is among
    the first n" is "fewer than n different keys were used after k".
H3. Valid:  && c.cap > 0
            && c.order == Top(Recency(c.trace), c.cap)
            && c.data.Keys == Elems(c.order)
            && (forall k :: k in c.data ==> k in c.latest && c.data[k] == c.latest[k])
    lemma {:induction false} WithoutSplit(r: seq<int>, k: int, n: nat)
      requires n <= |r|
      ensures Without(r, k) == Without(r[..n], k) + Without(r[n..], k)
    { if n > 0 { WithoutSplit(r[1..], k, n - 1); assert r[1..][..n - 1] == r[..n][1..]; } }
    lemma {:induction false} BeforeWithout(s: seq<int>, x: int, k: int)
      requires k != x
      ensures Before(Without(s, x), k) == Without(Before(s, k), x)
    lemma {:induction false} BeforeIndex(s: seq<int>, k: int)
      requires NoDup(s) && k in s
      ensures |Before(s, k)| < |s| && s[|Before(s, k)|] == k
      ensures Before(s, k) == s[..|Before(s, k)|]
    BeforeRecency, x != k: assert Elems(t[LastUse(t, k) + 1..])
                                  == Elems(p[LastUse(p, k) + 1..]) + {x};
*/
