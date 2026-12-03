// M035 | Rose trees: size, flatten and map | 12-18 min | nested datatype through seq, mutually recursive lemmas, seq slice extensionality
// GOAL
//   A rose tree Node(val, kids) holds a value and a sequence of any number of child trees. Size(t)
//   counts its nodes, Flatten(t) lists its values in preorder (the node's value, then each child's
//   list in order), MapRose(f, t) applies f to every value and keeps the shape, and MapSeq(f, s)
//   applies f to every element of a sequence s. Each tree function has a partner ...All on a
//   sequence of trees, and the two call each other. Prove |Flatten(t)| == Size(t) and
//   Flatten(MapRose(f, t)) == MapSeq(f, Flatten(t)). Dafny's automatic induction proves neither
//   lemma (the step goes through the partner on a sequence), so each proof makes its own calls.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · FlattenSize
  1. A companion lemma first, outside the spec regions, with {:induction false}: the same fact
     for a sequence of trees, |FlattenAll(ts)| == SizeAll(ts). The two lemmas call each other,
     as Flatten and FlattenAll do (R2's shape).                                              R2
  2. FlattenSize: Flatten(t) and Size(t) unfold one level by themselves, to [t.val] followed
     by FlattenAll(t.kids), and 1 + SizeAll(t.kids). Call the companion on t.kids.           R2
  3. The companion: the empty sequence needs nothing. If ts is nonempty, FlattenAll(ts) and
     SizeAll(ts) unfold to their first tree ts[0] and the rest ts[1..]: call FlattenSize on
     ts[0] and the companion on ts[1..].                                                     R2
  4. No decreases clauses: t.kids is smaller than t, and ts[0] and ts[1..] are smaller than
     ts, so Dafny's default measure covers the pair.                                        R1
  Checkpoints. Without the companion call in FlattenSize: one error, "a postcondition could
  not be proved on this return path", on FlattenSize's ensures. In the companion, without
  either of its two calls: the same error on the companion's ensures, at the nonempty branch.
  A companion with an empty body: the same error, at the body's opening brace. Without
  {:induction false} on the companion, it verifies without the call on ts[1..] (automatic
  induction supplies that one), but not without the call on ts[0], nor with an empty body.
*/

// BEGIN SPEC
datatype Rose<T> = Node(val: T, kids: seq<Rose<T>>)

ghost function Size<T>(t: Rose<T>): nat
{
  1 + SizeAll(t.kids)
}

ghost function SizeAll<T>(ts: seq<Rose<T>>): nat
{
  if |ts| == 0 then 0 else Size(ts[0]) + SizeAll(ts[1..])
}

ghost function Flatten<T>(t: Rose<T>): seq<T>
{
  [t.val] + FlattenAll(t.kids)
}

ghost function FlattenAll<T>(ts: seq<Rose<T>>): seq<T>
{
  if |ts| == 0 then [] else Flatten(ts[0]) + FlattenAll(ts[1..])
}

lemma FlattenSize<T>(t: Rose<T>)
  ensures |Flatten(t)| == Size(t)
// END SPEC
{
  FlattenAllSize(t.kids);
}

// WHY: Flatten and FlattenAll call each other, so the proof is a pair of lemmas that call each other.
lemma {:induction false} FlattenAllSize<T>(ts: seq<Rose<T>>)
  ensures |FlattenAll(ts)| == SizeAll(ts)
{
  if |ts| > 0 {
    FlattenSize(ts[0]);
    FlattenAllSize(ts[1..]);
  }
}

/* SKELETON · FlattenMap
  1. A helper about sequences, outside the spec regions, with {:induction false}: MapSeq of a
     concatenation is MapSeq of each part, MapSeq(f, a + b) == MapSeq(f, a) + MapSeq(f, b).
     Induction on a, the sequence MapSeq peels (W1's shape):                                R3, W1
       a empty:     the R3 step for a + b == b;                                              R3
       a nonempty:  the R3 step for the tail (a + b)[1..], then the helper on a[1..].        R3
  2. A companion lemma for a sequence of trees, as for FlattenSize:
     FlattenAll(MapAll(f, ts)) == MapSeq(f, FlattenAll(ts)).                                 R2
  3. FlattenMap: call the companion on t.kids. MapSeq of [t.val] followed by the rest
     unfolds by itself.                                                                      R2
  4. The companion, nonempty ts. The left side needs no step: FlattenAll(MapAll(f, ts))
     unfolds by itself, through [MapRose(f, ts[0])] + MapAll(f, ts[1..]), to
     Flatten(MapRose(f, ts[0])) + FlattenAll(MapAll(f, ts[1..])). FlattenMap on ts[0] and the
     companion on ts[1..] give the two parts; then the helper splits
     MapSeq(f, Flatten(ts[0]) + FlattenAll(ts[1..])) into the same two parts (W2's shape).   R2, W2
  Checkpoints. In the helper, without the step for a + b == b: "a postcondition could not be
  proved on this return path" on the helper's ensures, at the empty branch; without the tail
  step or without the call on a[1..]: the same error at the nonempty branch. (A helper
  without {:induction false} verifies without the call on a[1..]: automatic induction supplies
  it, but not the two asserts.) Without the companion call in FlattenMap: the same error on
  FlattenMap's ensures. In the companion, without any one of its three calls: the same error
  on the companion's ensures, at the nonempty branch.
*/

// BEGIN SPEC
function MapRose<T, U>(f: T -> U, t: Rose<T>): Rose<U>
{
  Node(f(t.val), MapAll(f, t.kids))
}

function MapAll<T, U>(f: T -> U, ts: seq<Rose<T>>): seq<Rose<U>>
{
  if |ts| == 0 then [] else [MapRose(f, ts[0])] + MapAll(f, ts[1..])
}

ghost function MapSeq<T, U>(f: T -> U, s: seq<T>): seq<U>
{
  if |s| == 0 then [] else [f(s[0])] + MapSeq(f, s[1..])
}

lemma FlattenMap<T, U>(f: T -> U, t: Rose<T>)
  ensures Flatten(MapRose(f, t)) == MapSeq(f, Flatten(t))
// END SPEC
{
  FlattenMapAll(f, t.kids);
}

lemma {:induction false} FlattenMapAll<T, U>(f: T -> U, ts: seq<Rose<T>>)
  ensures FlattenAll(MapAll(f, ts)) == MapSeq(f, FlattenAll(ts))
{
  if |ts| > 0 {
    FlattenMap(f, ts[0]);
    FlattenMapAll(f, ts[1..]);
    MapSeqConcat(f, Flatten(ts[0]), FlattenAll(ts[1..]));
  }
}

lemma {:induction false} MapSeqConcat<T, U>(f: T -> U, a: seq<T>, b: seq<T>)
  ensures MapSeq(f, a + b) == MapSeq(f, a) + MapSeq(f, b)
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    // WHY: MapSeq(f, a + b) unfolds to the tail (a + b)[1..]; the verifier needs it as a[1..] + b.
    assert (a + b)[1..] == a[1..] + b;
    MapSeqConcat(f, a[1..], b);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Flatten calls FlattenAll on the kids and FlattenAll calls Flatten back, so a lemma about
    Flatten needs a partner lemma about FlattenAll, and the two call each other (R2).
H2. Each companion: nothing for the empty sequence; for a nonempty one, the tree lemma on ts[0]
    and the companion on ts[1..] (R2). FlattenMap's companion also needs a helper about MapSeq
    of a concatenation, proved by induction on the first sequence with the two R3 steps (W1),
    and called as in W2.
H3. lemma {:induction false} FlattenAllSize<T>(ts: seq<Rose<T>>)
      ensures |FlattenAll(ts)| == SizeAll(ts)
    lemma {:induction false} MapSeqConcat<T, U>(f: T -> U, a: seq<T>, b: seq<T>)
      ensures MapSeq(f, a + b) == MapSeq(f, a) + MapSeq(f, b)
    lemma {:induction false} FlattenMapAll<T, U>(f: T -> U, ts: seq<Rose<T>>)
      ensures FlattenAll(MapAll(f, ts)) == MapSeq(f, FlattenAll(ts))
    its nonempty case: FlattenMap(f, ts[0]); FlattenMapAll(f, ts[1..]);
    MapSeqConcat(f, Flatten(ts[0]), FlattenAll(ts[1..]));
*/
