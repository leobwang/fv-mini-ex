// H022 | AVL insert with rotations | 60-120 min | cached height, AVL invariant, smart constructor, single and double rotations, nested match, milestones
// GOAL
//   Write Contains(t, x) and Insert(t, x) on AVL trees: BSTs (at every node, left keys < key <
//   right keys) that are Balanced (every node caches its height, the number of nodes on its longest
//   path down to a Leaf, and its two children's heights differ by at most 1). Insert keeps both
//   invariants, adds x to Contents(t), the set of keys, and grows the height by 0 or 1. Contents,
//   BST and Balanced are ghost: specs and asserts may use them, code may not.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function below with a spec region has a SKELETON: the order in which those entries are
//   used, milestones included.

/* SKELETON · Contains
  1. A Leaf contains nothing. At a node, compare x with the key: equal, or descend into the one
     side where x can be (the recursive call's ensures is known by itself). No proof step:
     unlike the rotations below, the goal already names the pieces. The ensures unfolds
     `x in Contents(t)` into membership in the left set, the key or the right set, and BST's
     bound on the side you skip fires on that membership by itself.                            R2
  Checkpoints. Descending into the wrong side: one error, "a postcondition could not be proved
  on this return path", at that call, related location the `<==>` of the ensures. Writing the
  body as `x in Contents(t)`: rejected before verification, "a call to a ghost function is
  allowed only in specification contexts".
*/

// BEGIN SPEC
datatype AVL = Leaf | Node(left: AVL, key: int, right: AVL, height: nat)

function H(t: AVL): nat { if t.Leaf? then 0 else t.height }

function Max(a: nat, b: nat): nat { if a >= b then a else b }

ghost function Contents(t: AVL): set<int>
{
  match t
  case Leaf => {}
  case Node(l, k, r, _) => Contents(l) + {k} + Contents(r)
}

ghost predicate BST(t: AVL)
{
  match t
  case Leaf => true
  case Node(l, k, r, _) =>
    BST(l) && BST(r) &&
    (forall y :: y in Contents(l) ==> y < k) &&
    (forall y :: y in Contents(r) ==> y > k)
}

ghost predicate Balanced(t: AVL)
{
  match t
  case Leaf => true
  case Node(l, _, r, h) =>
    Balanced(l) && Balanced(r) && h == 1 + Max(H(l), H(r)) && -1 <= H(l) - H(r) <= 1
}

function Contains(t: AVL, x: int): bool
  requires BST(t)
  ensures Contains(t, x) <==> x in Contents(t)
// END SPEC
{
  match t
  case Leaf => false
  case Node(l, k, r, _) =>
    if x < k then Contains(l, x) else if x > k then Contains(r, x) else true
}

/* SKELETON · Insert
  1. Mk(l, k, r), the smart constructor (milestone): the node with the cached height that
     Balanced asks for at a node. Read the children's heights with H, never l.height (a Leaf
     has no height field). Its requires are what Balanced and BST check at one node
     (Ordered(l, k, r) is the BST part), so every later call is one small goal, reported at
     that call. Its body needs no proof.                                                       R1
  2. FixLeft(l, k, r) (milestone): l is two taller than r. Open l with a one-case match: l is
     not a Leaf, since its height is at least 2, and the verifier sees that by itself.         R4
  3. First thing in that case, the set equation of the node you opened: Contents(l) as the
     union of its children's Contents and its key. The requires bounds the keys of l by k only
     as a fact about `y in Contents(l)`; without the equation, the bound is not known for l's
     key or for the keys of l's children.                                                      R2
  4. If l's left child is at least as tall as l's right child, a single right rotation: l's
     key becomes the root and k moves down into the new right subtree. Put l's right child
     where the key order allows. Two Mk calls; no step beyond step 3.                          R1
  5. Otherwise l's right child is the taller one (so a Node: a one-case match again), and a
     double rotation lifts that grandchild's key to the root: three Mk calls, each new child
     built from three of the five pieces, in key order.                                    R4, W1
  6. In that case the verifier does not know what Balanced and BST say about the grandchild's
     own children (their heights, and that they are BSTs). Restate both invariants at the
     grandchild, one assert each: each is proved from l's invariants and then unfolds one more
     level. The grandchild's set equation is not needed.                                   R3, W1
  7. FixRight(l, k, r) (milestone) is the mirror image: open r, its set equation, a single left
     rotation when r's right child is at least as tall as its left child, else a double one
     through r's left child, with the two restating asserts there.                         R2, R3
  8. Insert: a Leaf becomes a one-node tree of height 1. At a node, insert into the side x
     belongs to; the recursive call's ensures is known by itself, so that side grew by 0 or 1
     and is at most 2 taller than the other. Exactly 2: rebuild with FixLeft or FixRight;
     otherwise Mk. A key already present: the tree itself. Nothing else to prove.              R1
  Checkpoints. In FixLeft without the set equation of step 3: five errors, "function
  precondition could not be proved", at the Mk calls of both rotations, related location
  `Ordered(l, k, r)` in Mk's requires and then `(forall y :: y in Contents(l) ==> y < k)` or
  `(forall y :: y in Contents(r) ==> y > k)` in Ordered. Without the Balanced assert of step 6:
  five such errors at the two inner Mk calls of the double rotation, related location
  `-1 <= H(l) - H(r) <= 1` (and once `Balanced(l)`) in Mk's requires. Without the BST assert of
  step 6: five such errors at the double rotation's line, related location `Ordered(l, k, r)`,
  then the BST lines of Ordered and of BST. Rotating once only when l's left child is strictly
  taller (step 4): one such error, at the double rotation's first inner Mk call, related
  location `-1 <= H(l) - H(r) <= 1`. In Insert, always Mk after inserting on the left (no
  FixLeft): one such error at that call, the same related location.
*/

// BEGIN SPEC
function Insert(t: AVL, x: int): AVL
  requires BST(t) && Balanced(t)
  ensures BST(Insert(t, x)) && Balanced(Insert(t, x))
  ensures Contents(Insert(t, x)) == Contents(t) + {x}
  ensures H(t) <= H(Insert(t, x)) <= H(t) + 1
// END SPEC
{
  match t
  case Leaf => Node(Leaf, x, Leaf, 1)
  case Node(l, k, r, _) =>
    if x < k then
      // WHY: the recursive call's ensures bounds H(l') by H(l) + 1, so the difference with r is at most 2.
      var l' := Insert(l, x);
      if H(l') == H(r) + 2 then FixLeft(l', k, r) else Mk(l', k, r)
    else if x > k then
      var r' := Insert(r, x);
      if H(r') == H(l) + 2 then FixRight(l, k, r') else Mk(l, k, r')
    else t
}

// Ordered(l, k, r): what BST checks at a node Node(l, k, r, _). The milestones below use it.
ghost predicate Ordered(l: AVL, k: int, r: AVL)
{
  BST(l) && BST(r) &&
  (forall y :: y in Contents(l) ==> y < k) &&
  (forall y :: y in Contents(r) ==> y > k)
}

// MILESTONE (optional: change or delete)
// The node with children l and r and key k, with its height computed.
function Mk(l: AVL, k: int, r: AVL): AVL
  requires Balanced(l) && Balanced(r) && -1 <= H(l) - H(r) <= 1 && Ordered(l, k, r)
  ensures Balanced(Mk(l, k, r)) && BST(Mk(l, k, r))
  ensures Contents(Mk(l, k, r)) == Contents(l) + {k} + Contents(r)
  ensures H(Mk(l, k, r)) == 1 + Max(H(l), H(r))
{
  Node(l, k, r, 1 + Max(H(l), H(r)))
}

// MILESTONE (optional: change or delete)
// Rebalance a node whose left child is two taller than its right: a single or double rotation.
function FixLeft(l: AVL, k: int, r: AVL): AVL
  requires Balanced(l) && Balanced(r) && Ordered(l, k, r) && H(l) == H(r) + 2
  ensures Balanced(FixLeft(l, k, r)) && BST(FixLeft(l, k, r))
  ensures Contents(FixLeft(l, k, r)) == Contents(l) + {k} + Contents(r)
  ensures H(l) <= H(FixLeft(l, k, r)) <= H(l) + 1
{
  match l
  case Node(ll, lk, lr, _) =>
    // WHY: the bounds on l's keys are facts about `y in Contents(l)`; this links lk, ll and lr to them.
    assert Contents(l) == Contents(ll) + {lk} + Contents(lr);
    if H(ll) >= H(lr) then
      Mk(ll, lk, Mk(lr, k, r))
    else
      match lr
      case Node(a, m, b, _) =>
        // WHY: the invariants of a and b are one level deeper than the verifier unfolds by itself.
        assert Balanced(lr);
        assert BST(lr);
        Mk(Mk(ll, lk, a), m, Mk(b, k, r))
}

// MILESTONE (optional: change or delete)
// The mirror image: the right child is two taller than the left.
function FixRight(l: AVL, k: int, r: AVL): AVL
  requires Balanced(l) && Balanced(r) && Ordered(l, k, r) && H(r) == H(l) + 2
  ensures Balanced(FixRight(l, k, r)) && BST(FixRight(l, k, r))
  ensures Contents(FixRight(l, k, r)) == Contents(l) + {k} + Contents(r)
  ensures H(r) <= H(FixRight(l, k, r)) <= H(r) + 1
{
  match r
  case Node(rl, rk, rr, _) =>
    assert Contents(r) == Contents(rl) + {rk} + Contents(rr);
    if H(rr) >= H(rl) then
      Mk(Mk(l, k, rl), rk, rr)
    else
      match rl
      case Node(a, m, b, _) =>
        assert Balanced(rl);
        assert BST(rl);
        Mk(Mk(l, k, a), m, Mk(b, rk, rr))
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Contains is a BST descent with no proof step. For Insert, build every node with the smart
    constructor Mk, whose requires are the local conditions of both invariants (R1). Insert
    recurses on one side, then calls FixLeft or FixRight when that side ended up two taller,
    Mk otherwise. The work is in the two rotations.
H2. FixLeft: open l (R4) and write its set equation first (R2). If l's left child is at least
    as tall as its right child, rotate once to the right; otherwise open l's right child too and
    rotate twice, after restating Balanced and BST at it (R3; W1 is the same lift on a counted
    tree).
H3. FixLeft, after `case Node(ll, lk, lr, _) =>`, the set equation
      assert Contents(l) == Contents(ll) + {lk} + Contents(lr);
    and in the double rotation, after `case Node(a, m, b, _) =>`,
      assert Balanced(lr); assert BST(lr);
    then m at the root, ll, lk and a on its left, b, k and r on its right.
*/
