// H090 | Extendible hashing: bucket split under a directory | 75-120 min | maps, map comprehensions, bitstrings, seq prefix, data invariant, map refinement, opaque function, automatic induction, extendible hashing
// GOAL
//   Extendible hashing, the hash index of many databases (directory + buckets). H(k) is the 4-bit
//   hash of key k: the bits of k % 16, least significant first. The directory dir maps every
//   bitstring of length gd (the global depth, gd <= 4) to a bucket number, an index into buckets;
//   key k belongs to the bucket that dir names for the first gd bits of its hash, H(k)[..gd]. A
//   bucket holds at most 2 items (a map from key to value) and carries a prefix, a bitstring of
//   length at most gd: |prefix| is the bucket's local depth. The entries that name bucket b are
//   exactly the s with b's prefix <= s (Dafny's "is a prefix of"): 2^(gd - |prefix|) of them.
//   Inv(st) says all of this; AllBits(d) is the set of all bitstrings of length d. Abs(st) is the
//   union of all buckets' items: the map the index stores. Target(st, k) is the bucket the
//   directory names for k. Inv, Abs and Target are ghost. Write Get (look k up in Target) and
//   Insert. Insert writes k := v into Target when that bucket holds k already or has room.
//   Otherwise it may make room once: if the bucket's local depth d equals gd, double the
//   directory first (the given Double: entry s becomes s + [false] and s + [true], both pointing
//   where s did; the given DoubleInv proves its Inv); then split the bucket by bit d: its keys q
//   with H(q)[d] false stay, the others move to a new bucket appended to buckets, and the
//   directory entries that pointed to it and have bit d set now point to the new bucket; both get
//   prefix plus that bit. Insert may fail (ok false, nothing lost) only when the bucket is full,
//   k is new, and one split cannot help: d == 4, or every key in the bucket agrees with k on bit
//   d. The milestone SplitBucket is opaque: its body is known only after `reveal SplitBucket();`,
//   so Insert works from the milestones' ensures alone.
//
// GUIDE
//   Entries R1–R9 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

function H(k: int): seq<bool>
{
  var m := k % 16;
  [m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1]
}

function AllBits(d: nat): set<seq<bool>>
  ensures forall s {:trigger s in AllBits(d)} :: s in AllBits(d) <==> |s| == d
{
  if d == 0 then {[]}
  else
    var r := set s, b | s in AllBits(d - 1) && b in {false, true} :: s + [b];
    assert forall s: seq<bool> {:trigger s in r} :: |s| == d ==>
      s[..d - 1] in AllBits(d - 1) && s[d - 1] in {false, true} && s == s[..d - 1] + [s[d - 1]];
    r
}

datatype Bucket = Bucket(prefix: seq<bool>, items: map<int, int>)
datatype St = St(gd: nat, dir: map<seq<bool>, nat>, buckets: seq<Bucket>)

ghost predicate Inv(st: St) {
  && st.gd <= 4
  && st.dir.Keys == AllBits(st.gd)                                  // one entry per gd-bit string
  && (forall s :: s in st.dir ==> st.dir[s] < |st.buckets|)          // entries name buckets
  && (forall b :: 0 <= b < |st.buckets| ==> |st.buckets[b].prefix| <= st.gd) // local depth <= gd
  && (forall b, s :: 0 <= b < |st.buckets| && s in st.dir ==>
        (st.dir[s] == b <==> st.buckets[b].prefix <= s))            // s names b iff prefix <= s
  && (forall b, k :: 0 <= b < |st.buckets| && k in st.buckets[b].items ==>
        st.dir[H(k)[..st.gd]] == b)                                 // each key in its home bucket
  && (forall b :: 0 <= b < |st.buckets| ==> |st.buckets[b].items| <= 2)
}

ghost function Union(bs: seq<Bucket>): map<int, int>
{
  if |bs| == 0 then map[] else Union(bs[..|bs| - 1]) + bs[|bs| - 1].items
}

ghost function Abs(st: St): map<int, int>
{
  Union(st.buckets)
}

ghost function Target(st: St, k: int): Bucket
  requires Inv(st)
{
  st.buckets[st.dir[H(k)[..st.gd]]]
}
// END SPEC

/* SKELETON · Get
  1. Read the bucket the directory names for k: the index is dir at the first gd bits of H(k),
     in code (Target is ghost). Answer Some(its value) if k is among its items, else None.
  2. The Target ensures then needs no step. The Abs ensures needs AbsLookup at k (milestone 1).  R7
  Checkpoints. Without the AbsLookup call: one error, "a postcondition could not be proved on
  this return path", related location the ensures with Abs.
*/

// BEGIN SPEC
method Get(st: St, k: int) returns (r: Option<int>)
  requires Inv(st)
  ensures r == (if k in Target(st, k).items then Some(Target(st, k).items[k]) else None)
  ensures r == (if k in Abs(st) then Some(Abs(st)[k]) else None)
// END SPEC
{
  var bk := st.buckets[st.dir[H(k)[..st.gd]]];
  AbsLookup(st, k);
  if k in bk.items { r := Some(bk.items[k]); } else { r := None; }
}

/* SKELETON · Insert
  Prove the milestones first; they sit after Insert, in this order.
  1. AbsLookup: under Inv, k is in Abs exactly when it is in Target, with the same value. Abs is
     Union, a recursion on the bucket list, so state two helpers of your own about Union on ANY
     bs: seq<Bucket>, a key found in exactly one bucket bs[b] (in Union, with bs[b]'s value),
     and a key in no bucket (not in Union). Dafny proves both by automatic induction with an
     empty body. AbsLookup calls one in each case: is k in its Target or not. Inv's home
     conjunct says no other bucket holds k.                                                  R6
  2. SplitBucket: build the new state with comprehensions. Two filters of the old bucket's items
     by bit d (R1), the repointed directory (R3), the bucket list with the old bucket replaced
     and the new one appended. SplitInv: reveal it (R5); the size conjunct is the only one that
     needs more: CardMono on the keys for each of the two buckets (R2), in a forall over
     bucket numbers. The prefix conjunct needs no step (R4).                                R1, R2, R3, R4, R5
  3. SplitAbs: equality of maps, key by key, in a forall statement whose body calls
     AbsLookup before and after the split (R7). Reveal first.                                R5, R7
  4. SplitTarget: name the key that disagrees with k on bit d (R8), and bound the size of k's
     new bucket by CardMono against the old keys without that one. Reveal first.             R8
  5. InsertRoom: as SplitAbs, for Abs(st)[k := v]. Inv needs no step (an `assert Inv(st');`
     before the forall is optional: it halves the verifier's work).                          R7
  6. Insert. Read b and its bucket bk as Get does. Room, or k already there: InsertRoom, then
     return PutIn(st, b, k, v), true.
  7. Fail when d == 4 or every key of bk agrees with k on bit d: a compiled
     `forall q | q in bk.items :: …` test (R9), d == 4 tested first. Return st, false: the !ok
     ensures need no step.                                                                    R9
  8. s1: the doubled state St(st.gd + 1, Double(st.dir, st.gd), st.buckets) when d == st.gd,
     after the call DoubleInv(st) (its Inv, and its Abs is st's), else st. That k's bucket
     number is still b needs no step (Double's ensures). Then SplitInv, SplitAbs and SplitTarget at s1, InsertRoom at the split state,
     and return PutIn at the split state's directory entry for k.                            W2
  Checkpoints. Without InsertRoom in step 6: "a postcondition could not be proved on this
  return path", related location ok ==> Abs(st') == Abs(st)[k := v]. Without the d == 4 test:
  "index out of range" in the forall test. Without the doubling (s1 := st): "a precondition
  for this call could not be proved" at the SplitInv call (local depth < gd). Without the
  DoubleInv call: Insert still verifies at your limit, with about six times the verifier's
  work (the solution limit needs the call). Without the SplitInv call: the precondition error
  at the SplitAbs call, five times, with "this proposition could not be proved" at Inv's first
  five conjuncts. Without the SplitTarget call: the precondition error at the last InsertRoom
  call (its room requires). Without the SplitAbs or the last InsertRoom call: "Verification
  out of resource (Insert)": the verifier unfolds Union instead. In AbsLookup, without the
  helper call in the found case: the postcondition error on both ensures; in the other case:
  on the first. In SplitInv, without the reveal: the postcondition error five times, at Inv's
  first five conjuncts; without the CardMono call: "possible violation of postcondition of
  forall statement". In SplitAbs, without the reveal or either AbsLookup call: "Verification
  out of resource (SplitAbs)". In SplitTarget, without the reveal: the CardMono precondition
  error; without CardMono: "Verification out of resource (SplitTarget)". In InsertRoom,
  without AbsLookup(st, q): the forall error once; without AbsLookup(st', q): twice.
*/

// BEGIN SPEC
method Insert(st: St, k: int, v: int) returns (st': St, ok: bool)
  requires Inv(st)
  ensures Inv(st')
  ensures ok ==> Abs(st') == Abs(st)[k := v]
  ensures !ok ==> Abs(st') == Abs(st)
  ensures !ok ==> k !in Target(st, k).items && |Target(st, k).items| == 2
  ensures !ok ==> (|Target(st, k).prefix| == 4 ||
                   forall q :: q in Target(st, k).items ==>
                     H(q)[|Target(st, k).prefix|] == H(k)[|Target(st, k).prefix|])
// END SPEC
{
  var b := st.dir[H(k)[..st.gd]];
  var bk := st.buckets[b];
  if k in bk.items || |bk.items| < 2 {
    InsertRoom(st, k, v);
    return PutIn(st, b, k, v), true;
  }
  var d := |bk.prefix|;
  // WHY: d == 4 first: H(q)[4] is out of range, and a bucket of local depth 4 cannot split.
  if d == 4 || forall q | q in bk.items :: H(q)[d] == H(k)[d] {
    return st, false;
  }
  var s1 := st;
  if d == st.gd {
    DoubleInv(st);
    s1 := St(st.gd + 1, Double(st.dir, st.gd), st.buckets);
  }
  SplitInv(s1, b);
  SplitAbs(s1, b);
  SplitTarget(s1, b, k);
  var s2 := SplitBucket(s1, b);
  InsertRoom(s2, k, v);
  return PutIn(s2, s2.dir[H(k)[..s2.gd]], k, v), true;
}

// ---- GIVEN (verified; use them) --------------------------------------------------------------
// Double(dir, gd): the directory of global depth gd + 1 in which s + [false] and s + [true] both
// point where s pointed. Its ensures include the fact a caller needs: every key's entry names
// the same bucket as before. DoubleInv: the doubled state keeps Inv, and Abs (buckets unchanged).
function Double(dir: map<seq<bool>, nat>, gd: nat): map<seq<bool>, nat>
  requires gd < 4 && dir.Keys == AllBits(gd)
  ensures Double(dir, gd).Keys == AllBits(gd + 1)
  ensures forall s :: s in Double(dir, gd) ==> Double(dir, gd)[s] == dir[s[..gd]]
  ensures forall q :: Double(dir, gd)[H(q)[..gd + 1]] == dir[H(q)[..gd]]
{
  var r := map s | s in AllBits(gd + 1) :: dir[s[..gd]];
  assert forall q :: H(q)[..gd + 1][..gd] == H(q)[..gd];
  r
}

lemma DoubleInv(st: St)
  requires Inv(st) && st.gd < 4
  ensures Inv(St(st.gd + 1, Double(st.dir, st.gd), st.buckets))
  ensures Abs(St(st.gd + 1, Double(st.dir, st.gd), st.buckets)) == Abs(st)
{
}

// A subset is no larger. Dafny does not know this by itself.
lemma CardMono<T>(A: set<T>, B: set<T>)
  requires A <= B
  ensures |A| <= |B|
{
  if A != {} {
    var x :| x in A;
    CardMono(A - {x}, B - {x});
  }
}

// MILESTONE (optional: change or delete)
// Under Inv, Abs at q is what q's Target holds.
lemma UnionHas(bs: seq<Bucket>, q: int, b: int)
  requires 0 <= b < |bs| && q in bs[b].items
  requires forall c :: 0 <= c < |bs| && c != b ==> q !in bs[c].items
  ensures q in Union(bs) && Union(bs)[q] == bs[b].items[q]
{
}

lemma UnionMiss(bs: seq<Bucket>, q: int)
  requires forall c :: 0 <= c < |bs| ==> q !in bs[c].items
  ensures q !in Union(bs)
{
}

lemma AbsLookup(st: St, q: int)
  requires Inv(st)
  ensures q in Abs(st) <==> q in Target(st, q).items
  ensures q in Abs(st) ==> Abs(st)[q] == Target(st, q).items[q]
{
  var t := st.dir[H(q)[..st.gd]];
  if q in st.buckets[t].items {
    UnionHas(st.buckets, q, t);
  } else {
    UnionMiss(st.buckets, q);
  }
}

// MILESTONE (optional: change or delete; SplitInv, SplitAbs and SplitTarget use SplitBucket)
// The split of bucket b (local depth < gd), and its Inv.
opaque function SplitBucket(st: St, b: nat): St
  requires Inv(st) && b < |st.buckets| && |st.buckets[b].prefix| < st.gd
{
  var bk := st.buckets[b];
  var d := |bk.prefix|;
  var n := |st.buckets|;
  var lo := Bucket(bk.prefix + [false], map q | q in bk.items && !H(q)[d] :: bk.items[q]);
  var hi := Bucket(bk.prefix + [true], map q | q in bk.items && H(q)[d] :: bk.items[q]);
  St(st.gd, map s | s in st.dir :: if st.dir[s] == b && s[d] then n else st.dir[s],
     st.buckets[b := lo] + [hi])
}

lemma SplitInv(st: St, b: nat)
  requires Inv(st) && b < |st.buckets| && |st.buckets[b].prefix| < st.gd
  ensures Inv(SplitBucket(st, b))
{
  reveal SplitBucket();
  var st' := SplitBucket(st, b);
  forall c | 0 <= c < |st'.buckets| ensures |st'.buckets[c].items| <= 2 {
    if c == b || c == |st.buckets| { CardMono(st'.buckets[c].items.Keys, st.buckets[b].items.Keys); }
  }
}

// MILESTONE (optional: change or delete)
// The split moves items between buckets and loses none.
lemma SplitAbs(st: St, b: nat)
  requires Inv(st) && b < |st.buckets| && |st.buckets[b].prefix| < st.gd
  requires Inv(SplitBucket(st, b))
  ensures Abs(SplitBucket(st, b)) == Abs(st)
{
  reveal SplitBucket();
  var st' := SplitBucket(st, b);
  forall q ensures (q in Abs(st') <==> q in Abs(st)) && (q in Abs(st) ==> Abs(st')[q] == Abs(st)[q]) {
    AbsLookup(st, q);
    AbsLookup(st', q);
  }
}

// MILESTONE (optional: change or delete)
// If some key of bucket b disagrees with k on bit d, k's bucket after the split has room.
lemma SplitTarget(st: St, b: nat, k: int)
  requires Inv(st) && b < |st.buckets| && |st.buckets[b].prefix| < st.gd
  requires st.dir[H(k)[..st.gd]] == b
  requires exists q :: q in st.buckets[b].items && H(q)[|st.buckets[b].prefix|] != H(k)[|st.buckets[b].prefix|]
  requires Inv(SplitBucket(st, b))
  ensures k !in st.buckets[b].items ==> k !in Target(SplitBucket(st, b), k).items
  ensures |Target(SplitBucket(st, b), k).items| < 2
{
  reveal SplitBucket();
  var d := |st.buckets[b].prefix|;
  var q :| q in st.buckets[b].items && H(q)[d] != H(k)[d];
  var t := Target(SplitBucket(st, b), k);
  CardMono(t.items.Keys, st.buckets[b].items.Keys - {q});
}

// MILESTONE (optional: change or delete; InsertRoom uses PutIn)
// PutIn(st, b, k, v), given: bucket b with k := v. Into k's Target with room, it refines k := v.
function PutIn(st: St, b: nat, k: int, v: int): St
  requires b < |st.buckets|
{
  st.(buckets := st.buckets[b := st.buckets[b].(items := st.buckets[b].items[k := v])])
}

lemma InsertRoom(st: St, k: int, v: int)
  requires Inv(st)
  requires k in Target(st, k).items || |Target(st, k).items| < 2
  ensures Inv(PutIn(st, st.dir[H(k)[..st.gd]], k, v))
  ensures Abs(PutIn(st, st.dir[H(k)[..st.gd]], k, v)) == Abs(st)[k := v]
{
  var st' := PutIn(st, st.dir[H(k)[..st.gd]], k, v);
  assert Inv(st');
  forall q ensures (q in Abs(st') <==> q in Abs(st)[k := v]) && (q in Abs(st') ==> Abs(st')[q] == Abs(st)[k := v][q]) {
    AbsLookup(st, q);
    AbsLookup(st', q);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every Abs fact goes through AbsLookup: Abs at q is Target's lookup at q. So an equality of
    Abs maps is proved key by key, comparing Targets (R7). The split is a function you write
    with comprehensions (R1, R3); reveal it in the lemmas about it (R5).
H2. AbsLookup: two helpers about Union on any seq<Bucket>, proved by automatic induction (R6).
    SplitInv: only the size conjunct needs CardMono (R2). SplitTarget: `var q :| …` and CardMono
    against the old keys minus q (R8). Insert: room → InsertRoom; hopeless → return st, false;
    else DoubleInv and double if d == gd, then SplitInv, SplitAbs, SplitTarget, InsertRoom (W2).
H3. SplitBucket(st, b), with bk := st.buckets[b], d := |bk.prefix|, n := |st.buckets|:
      St(st.gd, map s | s in st.dir :: if st.dir[s] == b && s[d] then n else st.dir[s],
         st.buckets[b := Bucket(bk.prefix + [false], map q | q in bk.items && !H(q)[d] :: bk.items[q])]
           + [Bucket(bk.prefix + [true], map q | q in bk.items && H(q)[d] :: bk.items[q])])
    helpers: lemma UnionHas(bs: seq<Bucket>, q: int, b: int)
               requires 0 <= b < |bs| && q in bs[b].items
               requires forall c :: 0 <= c < |bs| && c != b ==> q !in bs[c].items
               ensures q in Union(bs) && Union(bs)[q] == bs[b].items[q]
             lemma UnionMiss(bs: seq<Bucket>, q: int)
               requires forall c :: 0 <= c < |bs| ==> q !in bs[c].items  ensures q !in Union(bs)
    SplitAbs / InsertRoom: forall q ensures (q in A <==> q in B) && (q in A ==> A[q] == B[q])
                             { AbsLookup(st, q); AbsLookup(st', q); }
*/
