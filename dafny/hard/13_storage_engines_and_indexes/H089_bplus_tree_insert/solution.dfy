// H089 | B+-tree insert with splits (fan-out 3) | 75-120 min | datatypes, nested match, result datatype, map union, map update, automatic induction, balance invariant, B+-tree, storage engines, milestones
// GOAL
//   A B+-tree index keeps its (key, value) pairs only in its leaves; an inner node holds
//   separators that steer a search (keys < s go to the child left of separator s, keys >= s to
//   the right). With fan-out 3 a node is Leaf1 or Leaf2 (a leaf with 1 or 2 pairs, keys
//   increasing), Int2(c1, s1, c2) (2 children, 1 separator) or Int3(c1, s1, c2, s2, c3) (3
//   children, 2 separators). InRange(t, lo, hi) says every key in t lies in [lo, hi), the
//   separators lie strictly inside the range and increase (lo < s1 < hi, or lo < s1 < s2 < hi),
//   and each child holds only keys between its neighbouring separators (child c1 in [lo, s1),
//   c2 in [s1, s2) or [s1, hi), c3 in [s2, hi); as in M154). Interp(t) is the
//   map the tree stands for: the union of its leaves' pairs. Height(t) counts the inner levels
//   above the leaves along the first child; Balanced(t) says all children of every inner node
//   have the same Height, so every leaf is at the same depth. A Tree is Empty or Root(n); Valid
//   asks for a balanced root with keys in [0, KeyMax), KeyMax = 2^32. TInterp and TreeHeight
//   (Empty: 0 levels; Root(n): Height(n) + 1) lift Interp and Height to trees.
//   Write Insert(t, k, v): a leaf with a third key SPLITS into two leaves, and the separator
//   goes up by COPY-UP (it is the right leaf's first key and stays there, as in E114); an inner
//   node with a 4th child splits into two Int2 nodes and the middle separator goes up by PUSH-UP
//   (it leaves both halves); a split root gets a new root above it. Prove InsertCorrect: the
//   result is Valid, holds Interp(t) updated at k, and is at most one level taller. InRange,
//   Interp, Height, Balanced, Valid, TInterp and TreeHeight are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Insert and InsertCorrect below have a SKELETON: the order in which those entries are used,
//   milestones included.

/* SKELETON · Insert
  1. Ins(n, k, v) (milestone): insert into a subtree. Its result is a Grow: Fit(m), the new
     subtree in one node, or Split(l, sep, r), two nodes of the old height and the separator
     between them, for the parent to absorb. One case per constructor of n.               R3
  2. A leaf: an existing key gets the new value; a new key makes Leaf1 a Leaf2 (keys in
     order) and makes Leaf2 a Split: three sorted pairs, two leaves, and the separator is the
     right leaf's first key (copy-up, E114). Five cases for Leaf2.
  3. An inner node: pick the child by the separators (k < s1 goes to c1; then, in an Int3,
     k < s2 goes to c2; a key equal to a separator goes right), insert there, and `match` on
     the child's result.
     Fit(m): the node with m in the child's place. Split(l, s, r) into an Int2: an Int3 with
     l, s, r in the child's place. Split into an Int3: four children and three separators;
     the middle separator goes up, the two outer pairs of children form two Int2s (push-up).
     A `match` that ends one `case` of an outer `match` takes the outer match's next `case`
     as its own: put parentheses around it.                                               R3
  4. Insert: Empty becomes a one-pair leaf under Root; otherwise Ins at the root, and a Split
     root gets a new Int2 root above its two halves (the tree grows one level).
  Insert has no ensures of its own: InsertCorrect checks it. Checkpoints (with the finished
  proof). A Leaf2 split that leaves the separator out of the right leaf (push-up at a leaf, W1
  of E114): "a postcondition could not be proved on this return path" in InsMap at
  `case Leaf2(_, _, _, _) =>`, related location InsMap's ensures. A split root replaced by its
  left half, Root(l): two such errors at InsertCorrect's `case Root(n) =>`, one for the Valid
  ensures and one for the TInterp ensures. No parentheses around the inner `match` in Int2's
  else branch: rejected before verification, "member Int3 does not exist in type Grow".
*/

// BEGIN SPEC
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

ghost function Height(t: Node): nat {
  match t
  case Leaf1(_, _) => 0
  case Leaf2(_, _, _, _) => 0
  case Int2(c1, _, _) => Height(c1) + 1
  case Int3(c1, _, _, _, _) => Height(c1) + 1
}

ghost predicate Balanced(t: Node) {
  match t
  case Leaf1(_, _) => true
  case Leaf2(_, _, _, _) => true
  case Int2(c1, _, c2) => Balanced(c1) && Balanced(c2) && Height(c2) == Height(c1)
  case Int3(c1, _, c2, _, c3) =>
    Balanced(c1) && Balanced(c2) && Balanced(c3) && Height(c2) == Height(c1) && Height(c3) == Height(c1)
}

const KeyMax: int := 0x1_0000_0000

datatype Tree = Empty | Root(n: Node)

ghost predicate Valid(t: Tree) {
  match t
  case Empty => true
  case Root(n) => InRange(n, 0, KeyMax) && Balanced(n)
}

ghost function TInterp(t: Tree): map<int, int> {
  match t
  case Empty => map[]
  case Root(n) => Interp(n)
}

ghost function TreeHeight(t: Tree): nat {
  match t
  case Empty => 0
  case Root(n) => Height(n) + 1
}

function Insert(t: Tree, k: int, v: int): Tree
  requires Valid(t) && 0 <= k < KeyMax
// END SPEC
{
  match t
  case Empty => Root(Leaf1(k, v))
  case Root(n) =>
    match Ins(n, k, v)
    case Fit(m) => Root(m)
    case Split(l, s, r) => Root(Int2(l, s, r))
}

// The result of inserting into a subtree, and the map it stands for. The milestones below use
// them; change them if your design differs.
datatype Grow = Fit(n: Node) | Split(l: Node, sep: int, r: Node)

ghost function GInterp(g: Grow): map<int, int> {
  match g
  case Fit(m) => Interp(m)
  case Split(l, _, r) => Interp(l) + Interp(r)
}

// MILESTONE (optional: change or delete; InsShape and InsMap use Ins)
// Insert (k, v) into the subtree n: Fit(the new subtree) or Split(left, separator, right).
function Ins(n: Node, k: int, v: int): Grow {
  match n
  case Leaf1(k1, v1) =>
    if k == k1 then Fit(Leaf1(k1, v))
    else if k < k1 then Fit(Leaf2(k, v, k1, v1))
    else Fit(Leaf2(k1, v1, k, v))
  case Leaf2(k1, v1, k2, v2) =>
    if k == k1 then Fit(Leaf2(k1, v, k2, v2))
    else if k == k2 then Fit(Leaf2(k1, v1, k2, v))
    else if k < k1 then Split(Leaf2(k, v, k1, v1), k2, Leaf1(k2, v2))
    else if k < k2 then Split(Leaf2(k1, v1, k, v), k2, Leaf1(k2, v2))
    else Split(Leaf2(k1, v1, k2, v2), k, Leaf1(k, v))
  case Int2(c1, s1, c2) =>
    if k < s1 then
      (match Ins(c1, k, v)
       case Fit(m) => Fit(Int2(m, s1, c2))
       case Split(l, s, r) => Fit(Int3(l, s, r, s1, c2)))
    else
      (match Ins(c2, k, v)
       case Fit(m) => Fit(Int2(c1, s1, m))
       case Split(l, s, r) => Fit(Int3(c1, s1, l, s, r)))
  case Int3(c1, s1, c2, s2, c3) =>
    if k < s1 then
      (match Ins(c1, k, v)
       case Fit(m) => Fit(Int3(m, s1, c2, s2, c3))
       case Split(l, s, r) => Split(Int2(l, s, r), s1, Int2(c2, s2, c3)))
    else if k < s2 then
      (match Ins(c2, k, v)
       case Fit(m) => Fit(Int3(c1, s1, m, s2, c3))
       case Split(l, s, r) => Split(Int2(c1, s1, l), s, Int2(r, s2, c3)))
    else
      (match Ins(c3, k, v)
       case Fit(m) => Fit(Int3(c1, s1, c2, s2, m))
       case Split(l, s, r) => Split(Int2(c1, s1, c2), s2, Int2(l, s, r)))
}

/* SKELETON · InsertCorrect
  1. GrowOk(g, lo, hi, h) (milestone): what a good result of Ins on a balanced subtree of
     height h with keys in [lo, hi) is. For Fit(m): m is in range, balanced and of height h.
     For Split(l, s, r): s lies strictly inside (lo, hi), l is in [lo, s) and r in [s, hi),
     both balanced and BOTH of height h. Carrying the height is what lets a parent stay
     balanced, and why a split adds a level only at the root.                              R4
  2. InsShape (milestone, statement given): Ins keeps GrowOk. No step: with the right GrowOk,
     automatic induction proves it with its empty body (as KeysInRange in M154). If it fails,
     your GrowOk misses a fact a parent needs: compare it with InRange and Balanced at Int2
     and Int3.
  3. Helper lemmas, each with an empty body: KeysInRange(t, lo, hi) from M154 (every key of
     Interp(t) lies in [lo, hi)); the two update lemmas, (a + b)[k := v] == a[k := v] + b
     (requires k !in b) and (a + b)[k := v] == a + b[k := v] (requires nothing); and the
     regrouping lemma (a + b) + c == a + (b + c).                                       R1, R2
  4. InsMap (milestone): Ins updates the map at k. No attribute, so the induction hypothesis
     at every child comes by itself. `match n`; the leaf cases need no step. An inner node:
     branch on the separators as Ins does. In the branch that inserts into child ci, move the
     update onto ci's part of the union: Interp of an Int3 is (I1 + I2) + I3, so moving
     [k := v] onto I1 or I2 crosses `+ I3` from the left (the left update lemma; its
     requires comes from KeysInRange of the children to the right of ci), and moving it onto
     the last part is the right update lemma, which needs nothing (the right map wins).
     Then `match` on Ins(ci, k, v): Fit needs no step; in Split(l, _, r) the parent has
     regrouped l and r with their neighbours, so call the regrouping lemma on those exact
     maps (Int3's middle branch needs two calls). If a branch still fails, add the
     induction hypothesis yourself: InsMap on that child, at the child's range.  R1, R2, R3, W1
  5. InsertCorrect: `match t`. Empty needs no step. Root(n): call InsShape and InsMap at the
     root's range [0, KeyMax).
  Checkpoints. Error counts are the "finished with … N errors" line: the short ./check output
  shows only the last errors of a long report in full, ./check -v shows all of them. In InsMap
  without the KeysInRange calls: 4 errors, "a precondition for this call could not be proved" at
  each left update call, related location `requires k !in b`. Without every update call and every
  regrouping call, the KeysInRange calls kept: 1 error, "a postcondition could not be proved on
  this return path" at the first `case Split(l, _, r) =>` (Int2, inserting into c2), related
  location InsMap's ensures; with the KeysInRange calls deleted as well, the same error is
  reported at Int2's `if k < s1 {`. Without only the update calls, or only the regrouping calls:
  InsMap still verifies, at 6 to 8 times the cost. In InsertCorrect without the InsShape call: "a
  postcondition could not be proved on this return path" at `case Root(n) =>`, 5 errors, the most
  Dafny reports by default (`--error-limit 0` shows 19), the first ones on `ensures
  Valid(Insert(t, k, v))` and the last on the TreeHeight ensures: InsShape proves the height bound
  as well. Without the InsMap call: 1 error, on the TInterp ensures. A GrowOk whose Split case
  leaves out r's height: 4 errors in InsShape (related locations: the height equalities of
  Balanced) and 1 in InsertCorrect, on the Valid ensures.
*/

// MILESTONE (optional: change or delete; InsShape uses GrowOk)
// A good result of Ins on a subtree with keys in [lo, hi) and height h; Ins keeps it.
ghost predicate GrowOk(g: Grow, lo: int, hi: int, h: nat) {
  match g
  case Fit(m) => InRange(m, lo, hi) && Balanced(m) && Height(m) == h
  case Split(l, s, r) =>
    lo < s < hi && InRange(l, lo, s) && InRange(r, s, hi)
    && Balanced(l) && Balanced(r) && Height(l) == h && Height(r) == h
}

lemma InsShape(n: Node, k: int, v: int, lo: int, hi: int)
  requires InRange(n, lo, hi) && Balanced(n) && lo <= k < hi
  ensures GrowOk(Ins(n, k, v), lo, hi, Height(n))
{
}

lemma KeysInRange(t: Node, lo: int, hi: int)
  requires InRange(t, lo, hi)
  ensures forall k :: k in Interp(t) ==> lo <= k < hi
{
}

lemma UpdLeft(a: map<int, int>, b: map<int, int>, k: int, v: int)
  requires k !in b
  ensures (a + b)[k := v] == a[k := v] + b
{
}

lemma UpdRight(a: map<int, int>, b: map<int, int>, k: int, v: int)
  ensures (a + b)[k := v] == a + b[k := v]
{
}

lemma Assoc(a: map<int, int>, b: map<int, int>, c: map<int, int>)
  ensures (a + b) + c == a + (b + c)
{
}

// MILESTONE (optional: change or delete)
// Ins updates the map at k.
lemma InsMap(n: Node, k: int, v: int, lo: int, hi: int)
  requires InRange(n, lo, hi) && lo <= k < hi
  ensures GInterp(Ins(n, k, v)) == Interp(n)[k := v]
{
  match n
  case Leaf1(_, _) =>
  case Leaf2(_, _, _, _) =>
  case Int2(c1, s1, c2) =>
    if k < s1 {
      // WHY: the update moves onto the left part of a union only when k is not in the right part.
      KeysInRange(c2, s1, hi);
      UpdLeft(Interp(c1), Interp(c2), k, v);
    } else {
      UpdRight(Interp(c1), Interp(c2), k, v);
      match Ins(c2, k, v)
      case Fit(_) =>
      case Split(l, _, r) => Assoc(Interp(c1), Interp(l), Interp(r));
    }
  case Int3(c1, s1, c2, s2, c3) =>
    if k < s1 {
      KeysInRange(c2, s1, s2);
      KeysInRange(c3, s2, hi);
      UpdLeft(Interp(c1) + Interp(c2), Interp(c3), k, v);
      UpdLeft(Interp(c1), Interp(c2), k, v);
      match Ins(c1, k, v)
      case Fit(_) =>
      case Split(l, _, r) => Assoc(Interp(l) + Interp(r), Interp(c2), Interp(c3));
    } else if k < s2 {
      KeysInRange(c3, s2, hi);
      UpdLeft(Interp(c1) + Interp(c2), Interp(c3), k, v);
      UpdRight(Interp(c1), Interp(c2), k, v);
      match Ins(c2, k, v)
      case Fit(_) =>
      case Split(l, _, r) =>
        Assoc(Interp(c1), Interp(l), Interp(r));
        Assoc(Interp(c1) + Interp(l), Interp(r), Interp(c3));
    } else {
      UpdRight(Interp(c1) + Interp(c2), Interp(c3), k, v);
    }
}

// BEGIN SPEC
lemma InsertCorrect(t: Tree, k: int, v: int)
  requires Valid(t) && 0 <= k < KeyMax
  ensures Valid(Insert(t, k, v))
  ensures TInterp(Insert(t, k, v)) == TInterp(t)[k := v]
  ensures TreeHeight(Insert(t, k, v)) <= TreeHeight(t) + 1
// END SPEC
{
  match t
  case Empty =>
  case Root(n) =>
    InsShape(n, k, v, 0, KeyMax);
    InsMap(n, k, v, 0, KeyMax);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Ins returns Fit or Split, and a parent absorbs a child's Split (R3: `match` on the child's
    result). The proof splits in two: GrowOk/InsShape (the shape; automatic once GrowOk carries
    the height, R4) and InsMap (the map: one R1 call per inner branch, plus R2 calls in the
    Split cases the parent regroups; W1 is the same proof on a binary shelf index).
    InsertCorrect calls both at [0, KeyMax).
H2. A Split(l, s, r) is good exactly when Int2(l, s, r) would be a good node one level up, so
    GrowOk's Split case can be written `InRange(Int2(l, s, r), lo, hi) && Balanced(Int2(l, s,
    r)) && Height(l) == h`. InsMap: the left update lemma (with KeysInRange on the children to
    the right) or the right one moves [k := v] onto the child. Assoc is needed only in three
    Split cases: Int2 into c2, Int3 into c1 (one call each) and Int3 into c2 (two calls); the
    Int2-into-c1 and Int3-into-c3 splits and every Fit case are already grouped as the goal.
H3. lemma UpdLeft(a: map<int, int>, b: map<int, int>, k: int, v: int)
      requires k !in b ensures (a + b)[k := v] == a[k := v] + b {}
    Int2, k >= s1:  UpdRight(Interp(c1), Interp(c2), k, v);
      match Ins(c2, k, v) case Fit(_) => case Split(l, _, r) => Assoc(Interp(c1), Interp(l), Interp(r));
    Int3, s1 <= k < s2, Split(l, _, r):  Assoc(Interp(c1), Interp(l), Interp(r));
      Assoc(Interp(c1) + Interp(l), Interp(r), Interp(c3));
*/
