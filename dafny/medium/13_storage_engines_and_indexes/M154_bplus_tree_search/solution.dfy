// M154 | B+-tree search (fan-out 3) refines a sorted map | 10-15 min | datatypes, match, structural recursion, induction lemma, map union, B+-tree, storage engines [R40]
// GOAL
//   A B+-tree index keeps its (key, value) pairs only in its leaves; an inner node holds
//   separators that steer a search (keys < s go to the child left of separator s, keys >= s to
//   the right). With fan-out 3 a node is Leaf1 or Leaf2 (a leaf with 1 or 2 pairs, keys
//   increasing), Int2(c1, s1, c2) (2 children, 1 separator) or Int3(c1, s1, c2, s2, c3) (3
//   children, 2 separators). InRange(t, lo, hi) says: every key in t lies in [lo, hi), the
//   separators are strictly increasing and inside (lo, hi), and child ci holds only keys between
//   its neighbouring separators (c1 in [lo, s1), c2 in [s1, s2) or [s1, hi), c3 in [s2, hi)).
//   Interp(t) is the map the tree stands for: the union of its leaves' pairs. Write Search(t, k),
//   which returns Some(value) or None. Its two ensures pin the path: at an inner node it returns
//   what Search returns on the ONE child the separators choose. Then prove SearchCorrect: on a
//   tree with InRange, Search returns exactly what Interp says. SearchCorrect carries
//   {:induction false}, which turns off Dafny's automatic induction: a fact about a child is known
//   only where you call the lemma on it. InRange and Interp are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Search
  1. One case per constructor: `match t`, with the fields named in each pattern.          R1
  2. A leaf: compare k with its key (or keys); Some(its value) on a match, None otherwise.
  3. An inner node: choose the child by the separators, k < s1 first, and search only that
     child, Search(ci, k). A key equal to a separator goes RIGHT.                         R1
  Search's ensures check step 3 (the inner nodes); SearchCorrect checks the leaves.
  Checkpoints (with the finished proof). Sending k == s1 left (`if k <= s1`) in Int2: "a
  postcondition could not be proved on this return path" at that line of Search, related
  location the Int2 ensures. If the proof's Int2 branch says `k <= s1` too, a second error of the
  same kind appears in SearchCorrect, at that `if`. Leaving out the Leaf2 case: two errors,
  "missing case in match expression: Leaf2(_, _, _, _)" and "a postcondition could not be proved
  on this return path" at `case Leaf2(_, _, _, _) =>` in SearchCorrect.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Node =
  | Leaf1(k1: int, v1: int)
  | Leaf2(k1: int, v1: int, k2: int, v2: int)
  | Int2(c1: Node, s1: int, c2: Node)
  | Int3(c1: Node, s1: int, c2: Node, s2: int, c3: Node)

ghost predicate InRange(t: Node, lo: int, hi: int) {
  match t
  case Leaf1(k1, _) => lo <= k1 < hi
  case Leaf2(k1, _, k2, _) => lo <= k1 < k2 < hi
  case Int2(c1, s1, c2) => lo < s1 < hi && InRange(c1, lo, s1) && InRange(c2, s1, hi)
  case Int3(c1, s1, c2, s2, c3) =>
    lo < s1 < s2 < hi && InRange(c1, lo, s1) && InRange(c2, s1, s2) && InRange(c3, s2, hi)
}

ghost function Interp(t: Node): map<int, int> {
  match t
  case Leaf1(k1, v1) => map[k1 := v1]
  case Leaf2(k1, v1, k2, v2) => map[k1 := v1, k2 := v2]
  case Int2(c1, _, c2) => Interp(c1) + Interp(c2)
  case Int3(c1, _, c2, _, c3) => Interp(c1) + Interp(c2) + Interp(c3)
}

function Search(t: Node, k: int): Option<int>
  ensures t.Int2? ==> Search(t, k) == (if k < t.s1 then Search(t.c1, k) else Search(t.c2, k))
  ensures t.Int3? ==> Search(t, k) == (if k < t.s1 then Search(t.c1, k)
                                        else if k < t.s2 then Search(t.c2, k) else Search(t.c3, k))
// END SPEC
{
  match t
  case Leaf1(k1, v1) => if k == k1 then Some(v1) else None
  case Leaf2(k1, v1, k2, v2) => if k == k1 then Some(v1) else if k == k2 then Some(v2) else None
  case Int2(c1, s1, c2) => if k < s1 then Search(c1, k) else Search(c2, k)
  case Int3(c1, s1, c2, s2, c3) =>
    if k < s1 then Search(c1, k) else if k < s2 then Search(c2, k) else Search(c3, k)
}

lemma KeysInRange(t: Node, lo: int, hi: int)
  requires InRange(t, lo, hi)
  ensures forall k :: k in Interp(t) ==> lo <= k < hi
{
}

/* SKELETON · SearchCorrect
  1. First a helper lemma KeysInRange(t, lo, hi): under InRange(t, lo, hi), every key of
     Interp(t) lies in [lo, hi). Write it as an ordinary lemma, with no attribute: automatic
     induction proves it with an empty body (R3's R3_auto).                                R3
  2. `match t`. The two leaf cases need no step: Search and Interp both unfold.        R1, R2
  3. An inner node: branch on the separators exactly as Search does.
  4. In the branch that searches child ci:
       the induction hypothesis, SearchCorrect(ci, k, lo', hi'), with ci's own range
       [lo', hi') from InRange (not the node's [lo, hi));                                  R3
       KeysInRange for each OTHER child: it rules k out of them, and the map union
       then has ci's value at k. Calling KeysInRange for every child at the top of the
       case also works.                                                                R4, R2
  Dafny reports a failing ensures on one path only; fix that path and the next one appears.
  Checkpoints. Without the KeysInRange calls: one error, "a postcondition could not be proved on
  this return path" (related location: the ensures), on the Int2 branch that searches c1.
  Without the SearchCorrect calls: the same error at `case Int2(c1, s1, c2) =>`. The induction
  hypothesis at the node's range, SearchCorrect(c1, k, lo, hi): "a precondition for this call
  could not be proved", related location `requires InRange(t, lo, hi)` (reported twice, once
  for each kind of inner node c1 may be).
*/

// BEGIN SPEC
lemma {:induction false} SearchCorrect(t: Node, k: int, lo: int, hi: int)
  requires InRange(t, lo, hi)
  ensures Search(t, k) == (if k in Interp(t) then Some(Interp(t)[k]) else None)
// END SPEC
{
  match t
  case Leaf1(_, _) =>
  case Leaf2(_, _, _, _) =>
  case Int2(c1, s1, c2) =>
    // WHY: Search skips a child, so k must be ruled out of it, by that child's key range.
    KeysInRange(c1, lo, s1);
    KeysInRange(c2, s1, hi);
    if k < s1 { SearchCorrect(c1, k, lo, s1); } else { SearchCorrect(c2, k, s1, hi); }
  case Int3(c1, s1, c2, s2, c3) =>
    KeysInRange(c1, lo, s1);
    KeysInRange(c2, s1, s2);
    KeysInRange(c3, s2, hi);
    if k < s1 { SearchCorrect(c1, k, lo, s1); }
    else if k < s2 { SearchCorrect(c2, k, s1, s2); }
    else { SearchCorrect(c3, k, s2, hi); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Search is the guide's Find (R1) with four cases; its ensures already say what the inner cases
    return. SearchCorrect: one case per constructor; the leaves need no step, and each inner-node
    branch needs two kinds of lemma call, one for the child searched and one for the others.
H2. Prove the helper KeysInRange first (R3: every key of Interp(t) lies in [lo, hi)); with no
    attribute its body is empty. In each branch, call SearchCorrect on the child searched, at
    that child's range (R3), and KeysInRange on the other children (R4).
H3. lemma KeysInRange(t: Node, lo: int, hi: int)
      requires InRange(t, lo, hi) ensures forall k :: k in Interp(t) ==> lo <= k < hi {}
    case Int2(c1, s1, c2) => KeysInRange(c1, lo, s1); KeysInRange(c2, s1, hi);
      if k < s1 { SearchCorrect(c1, k, lo, s1); } else { SearchCorrect(c2, k, s1, hi); }
*/
