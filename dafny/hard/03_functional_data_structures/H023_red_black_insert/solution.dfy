// H023 | Red-black insert (Okasaki) | 60-120 min | red-black tree, nested patterns on a tuple, stepping-stone asserts, intermediate invariant, black height, strengthened induction, milestones
// GOAL
//   A red-black tree is a binary search tree whose nodes are colored: E is the empty tree, and
//   T(c, l, k, r) is a node with color c (R red or B black), left subtree l, key k and right
//   subtree r. Contents(t) is the set of its keys. BST(t): at every node the keys of l are < k
//   and those of r are > k. IsRed(t): t is a red node. BH(t), the black height, counts the black
//   nodes on the path down the left edge. BlackBal(t): at every node BH(l) == BH(r), so every
//   path down meets equally many black nodes. NoRedRed(t): no red node has a red child. RB(t):
//   BST, BlackBal, NoRedRed, and a root that is not red. Height(t) counts the nodes on the longest
//   path down. Write Member(t, x) (is x a key of t?) and Insert(t, x) (keeps RB and adds x to
//   Contents) in Okasaki's style, then prove Height(t) <= 2 * BH(t) for every RB tree. That
//   last proof needs a stronger lemma of your own; finding its statement is part of the task.
//
// GUIDE
//   Entries R1–R3 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Member
  1. The colors play no part: Member is the search of a binary search tree. `match t`: E holds
     no key. At T(_, l, k, r), compare x with k: x < k, search l; x > k, search r; x == k,
     found. BST(t) unfolds one level by itself, and the recursive call's ensures is the answer
     for that subtree, so no step is needed.
  Checkpoints. Searching the wrong side (Member(r, x) when x < k): one error, "a postcondition
  could not be proved on this return path", on `ensures Member(t, x) <==> x in Contents(t)`.
  The body `x in Contents(t)`: rejected before verification, "a call to a ghost function is
  allowed only in specification contexts".
*/

// BEGIN SPEC
datatype Color = R | B

datatype RBT = E | T(c: Color, l: RBT, k: int, r: RBT)

ghost function Contents(t: RBT): set<int>
{
  match t
  case E => {}
  case T(_, l, k, r) => Contents(l) + {k} + Contents(r)
}

ghost predicate BST(t: RBT)
{
  match t
  case E => true
  case T(_, l, k, r) =>
    BST(l) && BST(r) &&
    (forall y :: y in Contents(l) ==> y < k) &&
    (forall y :: y in Contents(r) ==> y > k)
}

function Member(t: RBT, x: int): bool
  requires BST(t)
  ensures Member(t, x) <==> x in Contents(t)
// END SPEC
{
  match t
  case E => false
  case T(_, l, k, r) => if x < k then Member(l, x) else if x > k then Member(r, x) else true
}

/* SKELETON · Insert
  Okasaki's insertion: put x in as a red leaf, repair red-red violations on the way back up,
  and color the root black at the end. The milestones below this region split the work; their
  contracts are the plan, and only their bodies are holes.
  1. Infra(t) (given with the milestones): both subtrees of t keep the red rule, so a red-red
     violation can only be at t's root, a red root with a red child. It is what Ins returns in
     general, and what BalanceL accepts from its left subtree.
  2. BalanceL(col, l, k, r): one `match (col, l)` with three cases, in this order. Two cases
     for col == B and a red l: l's LEFT child is red, then l's RIGHT child is red. Write each
     as one nested pattern that names all four subtrees and all three keys. Both return the
     same shape: a red node over two black nodes, holding the four subtrees and three keys in
     their search order (k is the largest key). The last case, `case _`, returns the node
     unchanged, T(col, l, k, r); it knows only that neither pattern matched. When col is B,
     that together with Infra(l) is NoRedRed(l); when col is R it says nothing about l, and
     nothing is needed: the contract then asks only for T(R, l, k, r).                       R1
  3. In each rotation case, before the result, one assert of BST and BlackBal on the inner red
     node (l's red child), rebuilt from the pattern's names. Its subtrees sit two levels inside
     l, and BST(l) and BlackBal(l) unfold only one level by themselves. NoRedRed needs no step:
     Infra(l) already reaches the inner node. Contents and the black heights need nothing
     either.                                                                             R2, W1
  4. BalanceR is the mirror image: `match (col, r)`, r's left child red, then r's right child
     red, result the same shape (now k is the smallest key), the same step on r's red child.
                                                                                         R1, R2
  5. Ins(t, x): E becomes the red leaf T(R, E, x, E). At T(c, a, y, b): x < y, BalanceL(c,
     Ins(a, x), y, b); x > y, BalanceR(c, a, y, Ins(b, x)); x == y, t. Ins's own ensures are
     known at the recursive calls, and they supply BalanceL's and BalanceR's requires. No step.
  6. Insert: color the root of Ins(t, x) black, with a match on Ins(t, x) that has one case,
     T(_, a, y, b). One case is enough: the result is a node, as `ensures Ins(t, x).T?` says
     (the Contents ensures, which puts x in the result, would say so too). Coloring the root
     black removes the violation Infra allows, and it keeps BH(l) == BH(r) at the root.
  Checkpoints. BalanceL's first rotation case without its step: two errors "a postcondition
  could not be proved on this return path" at that case's result, on `ensures BST(BalanceL(col,
  l, k, r)) && BlackBal(BalanceL(col, l, k, r))`, one with related location `BST(l) && BST(r) &&`
  in BST, one with `BlackBal(l) && BlackBal(r) && BH(l) == BH(r)` in BlackBal; asserting only BST
  leaves the BlackBal one. The other three rotation cases give two to five such errors, also
  pointing into both predicates; ./check shows the related locations of the last errors only,
  perhaps just the BlackBal ones (./check -v and the editor show all). Ins with `ensures
  NoRedRed(Ins(t, x))` in place of its last two ensures: the same error on that ensures, at both
  the BalanceL and the BalanceR branch (under a red node, the child's result may have a red root).
  Ins without `&& BH(Ins(t, x)) == BH(t)`: "function precondition could not be proved" at both
  calls, related location `requires BlackBal(l) && BlackBal(r) && BH(l) == BH(r)`. Insert
  returning Ins(t, x) without recoloring: the postcondition error on `ensures RB(Insert(t, x))`,
  related location `BST(t) && BlackBal(t) && NoRedRed(t) && !IsRed(t)`.
*/

// BEGIN SPEC
predicate IsRed(t: RBT)
{
  t.T? && t.c == R
}

ghost function BH(t: RBT): nat
{
  match t
  case E => 0
  case T(c, l, _, _) => BH(l) + (if c == B then 1 else 0)
}

ghost predicate BlackBal(t: RBT)
{
  match t
  case E => true
  case T(_, l, _, r) => BlackBal(l) && BlackBal(r) && BH(l) == BH(r)
}

ghost predicate NoRedRed(t: RBT)
{
  match t
  case E => true
  case T(c, l, _, r) => NoRedRed(l) && NoRedRed(r) && (c == R ==> !IsRed(l) && !IsRed(r))
}

ghost predicate RB(t: RBT)
{
  BST(t) && BlackBal(t) && NoRedRed(t) && !IsRed(t)
}

function Insert(t: RBT, x: int): RBT
  requires RB(t)
  ensures RB(Insert(t, x))
  ensures Contents(Insert(t, x)) == Contents(t) + {x}
// END SPEC
{
  match Ins(t, x)
  case T(_, a, y, b) => T(B, a, y, b)
}

// MILESTONE (optional: change or delete; BalanceL, BalanceR and Ins use Infra)
// Infra(t): t may break the red rule at its root only (both of its subtrees satisfy NoRedRed).
// BalanceL(col, l, k, r): the node T(col, l, k, r) after an insertion into l. When col is B,
// a red l with a red child is rotated into a red node over two black ones.
ghost predicate Infra(t: RBT)
{
  match t
  case E => true
  case T(_, l, _, r) => NoRedRed(l) && NoRedRed(r)
}

function BalanceL(col: Color, l: RBT, k: int, r: RBT): RBT
  requires BST(l) && BST(r)
  requires forall y :: y in Contents(l) ==> y < k
  requires forall y :: y in Contents(r) ==> y > k
  requires BlackBal(l) && BlackBal(r) && BH(l) == BH(r)
  requires Infra(l) && NoRedRed(r)
  ensures Contents(BalanceL(col, l, k, r)) == Contents(l) + {k} + Contents(r)
  ensures BST(BalanceL(col, l, k, r)) && BlackBal(BalanceL(col, l, k, r))
  ensures BH(BalanceL(col, l, k, r)) == BH(l) + (if col == B then 1 else 0)
  ensures col == B ==> NoRedRed(BalanceL(col, l, k, r))
  ensures col == R ==> BalanceL(col, l, k, r) == T(R, l, k, r)
{
  match (col, l)
  case (B, T(R, T(R, a, x, b), y, c)) =>
    // WHY: BST(l) and BlackBal(l) unfold one level; this reaches the subtrees a and b.
    assert BST(T(R, a, x, b)) && BlackBal(T(R, a, x, b));
    T(R, T(B, a, x, b), y, T(B, c, k, r))
  case (B, T(R, a, x, T(R, b, y, c))) =>
    assert BST(T(R, b, y, c)) && BlackBal(T(R, b, y, c));
    T(R, T(B, a, x, b), y, T(B, c, k, r))
  case _ => T(col, l, k, r)
}

// MILESTONE (optional: change or delete)
// BalanceR: the mirror image, after an insertion into r.
function BalanceR(col: Color, l: RBT, k: int, r: RBT): RBT
  requires BST(l) && BST(r)
  requires forall y :: y in Contents(l) ==> y < k
  requires forall y :: y in Contents(r) ==> y > k
  requires BlackBal(l) && BlackBal(r) && BH(l) == BH(r)
  requires NoRedRed(l) && Infra(r)
  ensures Contents(BalanceR(col, l, k, r)) == Contents(l) + {k} + Contents(r)
  ensures BST(BalanceR(col, l, k, r)) && BlackBal(BalanceR(col, l, k, r))
  ensures BH(BalanceR(col, l, k, r)) == BH(l) + (if col == B then 1 else 0)
  ensures col == B ==> NoRedRed(BalanceR(col, l, k, r))
  ensures col == R ==> BalanceR(col, l, k, r) == T(R, l, k, r)
{
  match (col, r)
  case (B, T(R, T(R, b, y, c), z, d)) =>
    assert BST(T(R, b, y, c)) && BlackBal(T(R, b, y, c));
    T(R, T(B, l, k, b), y, T(B, c, z, d))
  case (B, T(R, b, y, T(R, c, z, d))) =>
    assert BST(T(R, c, z, d)) && BlackBal(T(R, c, z, d));
    T(R, T(B, l, k, b), y, T(B, c, z, d))
  case _ => T(col, l, k, r)
}

// MILESTONE (optional: change or delete)
// Ins(t, x): insert x as a red leaf and rebalance on the way up. The result is a node that may be
// red with a red child (Infra); when t's root is not red, it has no red-red violation at all.
function Ins(t: RBT, x: int): RBT
  requires BST(t) && BlackBal(t) && NoRedRed(t)
  ensures Ins(t, x).T?
  ensures Contents(Ins(t, x)) == Contents(t) + {x}
  ensures BST(Ins(t, x)) && BlackBal(Ins(t, x)) && BH(Ins(t, x)) == BH(t)
  ensures Infra(Ins(t, x))
  ensures !IsRed(t) ==> NoRedRed(Ins(t, x))
{
  match t
  case E => T(R, E, x, E)
  case T(c, a, y, b) =>
    if x < y then BalanceL(c, Ins(a, x), y, b)
    else if x > y then BalanceR(c, a, y, Ins(b, x))
    else t
}

/* SKELETON · HeightBound
  1. HeightBound is too weak to be its own induction hypothesis: its requires RB says the root
     is not red, and a subtree's root may be red. Write a lemma of your own below this region
     (HeightGen, say) that is strong enough. Its requires keeps only what every subtree of an RB
     tree has (BST plays no part in heights). Its ensures is HeightBound's bound with an extra
     term that depends on the root: count how much higher than 2 * BH(t) a tree whose root is
     red can be, and allow exactly that, and nothing when the root is not red.               R3
  2. Its proof: give it {:induction false}, as R3_strong has (without the attribute Dafny may
     prove it by an induction of its own), then `match t`; E needs nothing. At T(_, l, _, r),
     call it on l and on r. Height, BH and IsRed unfold one level by themselves, and the
     arithmetic is automatic: a red root has two children that are not red (NoRedRed), and a
     black root adds 1 to the black height, which is the same on both sides (BlackBal).      R3
  3. HeightBound: one call of your lemma on t. The root is not red, so the extra term is 0.  W2
  Checkpoints. HeightBound with an empty body: "a postcondition could not be proved on this
  return path" on `ensures Height(t) <= 2 * BH(t)`, at the body's opening brace. HeightBound by
  its own induction (a match with calls on l and r): "a precondition for this call could not be
  proved" at both calls, related location `BST(t) && BlackBal(t) && NoRedRed(t) && !IsRed(t)`.
  Your lemma (with the attribute and the right extra term) without either call: the
  postcondition error on its ensures, at `case T(_, l, _, r) =>`. An extra term of 1 whatever
  the root's color (too weak, like the R3 probe): that error at the same case, and HeightBound's
  error at its opening brace.
*/

// BEGIN SPEC
ghost function Height(t: RBT): nat
{
  match t
  case E => 0
  case T(_, l, _, r) => 1 + (if Height(l) >= Height(r) then Height(l) else Height(r))
}

lemma HeightBound(t: RBT)
  requires RB(t)
  ensures Height(t) <= 2 * BH(t)
// END SPEC
{
  // WHY: RB(t) cannot be the induction hypothesis (a subtree's root may be red); HeightGen can.
  HeightGen(t);
}

// The bound for every tree that keeps the black and red rules, plus one level when the root is red.
// WHY: {:induction false}, so the two calls below are the induction hypotheses (R3).
lemma {:induction false} HeightGen(t: RBT)
  requires BlackBal(t) && NoRedRed(t)
  ensures Height(t) <= 2 * BH(t) + (if IsRed(t) then 1 else 0)
{
  match t
  case E =>
  case T(_, l, _, r) =>
    HeightGen(l);
    HeightGen(r);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Okasaki: insert a red leaf, rebalance on the way up, color the root black. Each rotation is
    a nested pattern on the tuple (col, l) or (col, r) (R1), and needs one assert on the inner
    red node (R2, W1). HeightBound needs a stronger statement than itself (R3, W2).
H2. BalanceL's two rotation cases are (B, T(R, T(R, a, x, b), y, c)) and
    (B, T(R, a, x, T(R, b, y, c))); both return T(R, T(B, a, x, b), y, T(B, c, k, r)).
    The strong lemma: lemma {:induction false} HeightGen(t: RBT)
      requires BlackBal(t) && NoRedRed(t)
      ensures Height(t) <= 2 * BH(t) + (if IsRed(t) then 1 else 0)
H3. case (B, T(R, T(R, a, x, b), y, c)) =>
      assert BST(T(R, a, x, b)) && BlackBal(T(R, a, x, b));
      T(R, T(B, a, x, b), y, T(B, c, k, r))
    Ins at T(c, a, y, b): if x < y then BalanceL(c, Ins(a, x), y, b)
                          else if x > y then BalanceR(c, a, y, Ins(b, x)) else t
    Insert: match Ins(t, x) case T(_, a, y, b) => T(B, a, y, b)
    HeightGen: match t case E => case T(_, l, _, r) => HeightGen(l); HeightGen(r);
    HeightBound: HeightGen(t);
*/
