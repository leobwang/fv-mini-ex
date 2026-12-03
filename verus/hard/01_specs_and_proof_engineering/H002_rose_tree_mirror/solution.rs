// H002 | Mirror a rose tree | 45-90 min | mutually recursive enums, Box, structural decreases, mutual induction, unfolding asserts
// GOAL
//   A Tree is Node(int, Box<Forest>); a Forest is Nil or Cons(tree, rest); app(a, b) is a's trees,
//   then b's. size_t/size_f count nodes; mirror_t/mirror_f reverse the children at every node.
//   Prove that mirroring keeps the size and that mirroring twice gives back the tree (or forest).
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The four lemmas below have SKELETONs: the order in which those entries are used. The first
//   also plans the four milestones at the end of the file, where the app facts are proved.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Tree {
    Node(int, Box<Forest>),
}

enum Forest {
    Nil,
    Cons(Box<Tree>, Box<Forest>),
}

spec fn size_t(t: Tree) -> nat
    decreases t,
{
    match t {
        Tree::Node(_, kids) => 1 + size_f(*kids),
    }
}

spec fn size_f(f: Forest) -> nat
    decreases f,
{
    match f {
        Forest::Nil => 0,
        Forest::Cons(t, rest) => size_t(*t) + size_f(*rest),
    }
}

spec fn app(a: Forest, b: Forest) -> Forest
    decreases a,
{
    match a {
        Forest::Nil => b,
        Forest::Cons(t, rest) => Forest::Cons(t, Box::new(app(*rest, b))),
    }
}

spec fn mirror_t(t: Tree) -> Tree
    decreases t,
{
    match t {
        Tree::Node(x, kids) => Tree::Node(x, Box::new(mirror_f(*kids))),
    }
}

spec fn mirror_f(f: Forest) -> Forest
    decreases f,
{
    match f {
        Forest::Nil => Forest::Nil,
        Forest::Cons(t, rest) => app(
            mirror_f(*rest),
            Forest::Cons(Box::new(mirror_t(*t)), Box::new(Forest::Nil)),
        ),
    }
}
// END SPEC

/* SKELETON · lemma_mirror_t_size
  The four facts form two pairs of mutually recursive lemmas: a tree lemma needs the forest lemma
  on the node's children, and a forest lemma needs the tree lemma on its first tree (R2).
  A. First the milestones at the end of the file, each by induction on its first forest (R1):
       lemma_app_nil, lemma_app_assoc, lemma_app_size: one recursive call on *rest in the Cons case.
       lemma_mirror_f_app: Nil case, mirror_f(Nil) is Nil and the goal is lemma_app_nil at
       mirror_f(b). Cons(t, rest) case: the recursive call on (*rest, b), then lemma_app_assoc at
       the three forests mirror_f(b), mirror_f(*rest) and the one-tree forest of mirror_t(*t).
  B. This lemma.
  1. After END SPEC, before `{`: decreases t,                                                     R1
  2. match t { Tree::Node(_, kids) => { … } }: size_t(mirror_t(t)) unfolds to
     1 + size_f(mirror_f(*kids)), so call the forest lemma on *kids.                              R2
  Checkpoints. Without the call: "postcondition not satisfied" on
  size_t(mirror_t(t)) == size_t(t). Without the decreases line: "recursive function must have a
  decreases clause" (nothing is verified).
*/
// BEGIN SPEC
proof fn lemma_mirror_t_size(t: Tree)
    ensures
        size_t(mirror_t(t)) == size_t(t),
// END SPEC
    decreases t,
{
    match t {
        Tree::Node(_, kids) => {
            lemma_mirror_f_size(*kids);
        },
    }
}

/* SKELETON · lemma_mirror_f_size
  1. After END SPEC: decreases f,                                                                 R1
  2. Nil: nothing to write. Cons(t, rest): mirror_f(f) is app(mirror_f(*rest), one), where one is
     the one-tree forest Forest::Cons(Box::new(mirror_t(*t)), Box::new(Forest::Nil)).
     Call lemma_app_size at (mirror_f(*rest), one), and both lemmas of the pair: the tree lemma
     on *t and this lemma on *rest.                                                               R2
  3. size_f(one) unfolds once to size_t(mirror_t(*t)) + size_f(Forest::Nil), and the last term
     is not unfolded again: assert its value.                                                     R3
  Checkpoints. Without any one of the three calls, or without the step 3 assert: "postcondition
  not satisfied" on size_f(mirror_f(f)) == size_f(f).
*/
// BEGIN SPEC
proof fn lemma_mirror_f_size(f: Forest)
    ensures
        size_f(mirror_f(f)) == size_f(f),
// END SPEC
    decreases f,
{
    match f {
        Forest::Nil => {},
        Forest::Cons(t, rest) => {
            let one = Forest::Cons(Box::new(mirror_t(*t)), Box::new(Forest::Nil));
            lemma_mirror_t_size(*t);
            lemma_mirror_f_size(*rest);
            lemma_app_size(mirror_f(*rest), one);
            // WHY: size_f(one) unfolds once, to size_t(..) + size_f(Nil); this unfolds the rest.
            assert(size_f(Forest::Nil) == 0);
        },
    }
}

/* SKELETON · lemma_mirror_t_involutive
  1. After END SPEC: decreases t,                                                                 R1
  2. Node(x, kids): mirror_t(mirror_t(t)) is Node(x, Box::new(mirror_f(mirror_f(*kids)))), so
     call the forest involution on *kids (R2). Two Nodes are equal when their fields are.         W2
  Checkpoints. Without the call: "postcondition not satisfied" on mirror_t(mirror_t(t)) == t.
*/
// BEGIN SPEC
proof fn lemma_mirror_t_involutive(t: Tree)
    ensures
        mirror_t(mirror_t(t)) == t,
// END SPEC
    decreases t,
{
    match t {
        Tree::Node(_, kids) => {
            lemma_mirror_f_involutive(*kids);
        },
    }
}

/* SKELETON · lemma_mirror_f_involutive
  1. After END SPEC: decreases f,                                                                 R1
  2. Nil: nothing to write. Cons(t, rest): with one as in lemma_mirror_f_size,
     mirror_f(mirror_f(f)) == mirror_f(app(mirror_f(*rest), one)). lemma_mirror_f_app at
     (mirror_f(*rest), one) turns it into app(mirror_f(one), mirror_f(mirror_f(*rest))).
     Call both lemmas of the pair: the tree involution on *t, this lemma on *rest.                R2
  3. What is left is app(mirror_f(one), *rest) == f. Two terms on the way are produced by an
     unfolding and stay folded; assert their values: mirror_f(Forest::Nil) (inside
     mirror_f(one)) and app(Forest::Nil, *rest) (inside app of a one-tree forest and *rest).      R3
  Checkpoints. Without the lemma_mirror_f_app call, without either call of the pair, or without
  either step 3 assert: "postcondition not satisfied" on mirror_f(mirror_f(f)) == f.
*/
// BEGIN SPEC
proof fn lemma_mirror_f_involutive(f: Forest)
    ensures
        mirror_f(mirror_f(f)) == f,
// END SPEC
    decreases f,
{
    match f {
        Forest::Nil => {},
        Forest::Cons(t, rest) => {
            let one = Forest::Cons(Box::new(mirror_t(*t)), Box::new(Forest::Nil));
            lemma_mirror_f_app(mirror_f(*rest), one);
            lemma_mirror_t_involutive(*t);
            lemma_mirror_f_involutive(*rest);
            // WHY: terms over Nil that appear only after an unfolding stay folded (fuel 1).
            assert(mirror_f(Forest::Nil) == Forest::Nil);
            assert(app(Forest::Nil, *rest) == *rest);
        },
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_app_nil(a: Forest)
    ensures
        app(a, Forest::Nil) == a,
    decreases a,
{
    match a {
        Forest::Nil => {},
        Forest::Cons(_, rest) => {
            lemma_app_nil(*rest);
        },
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_app_assoc(a: Forest, b: Forest, c: Forest)
    ensures
        app(app(a, b), c) == app(a, app(b, c)),
    decreases a,
{
    match a {
        Forest::Nil => {},
        Forest::Cons(_, rest) => {
            lemma_app_assoc(*rest, b, c);
        },
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_app_size(a: Forest, b: Forest)
    ensures
        size_f(app(a, b)) == size_f(a) + size_f(b),
    decreases a,
{
    match a {
        Forest::Nil => {},
        Forest::Cons(_, rest) => {
            lemma_app_size(*rest, b);
        },
    }
}

// MILESTONE (optional: change or delete)
// mirror_f of an append is the append of the mirrors, in the other order.
proof fn lemma_mirror_f_app(a: Forest, b: Forest)
    ensures
        mirror_f(app(a, b)) == app(mirror_f(b), mirror_f(a)),
    decreases a,
{
    match a {
        Forest::Nil => {
            lemma_app_nil(mirror_f(b));
        },
        Forest::Cons(t, rest) => {
            lemma_mirror_f_app(*rest, b);
            lemma_app_assoc(
                mirror_f(b),
                mirror_f(*rest),
                Forest::Cons(Box::new(mirror_t(*t)), Box::new(Forest::Nil)),
            );
        },
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every lemma is a structural induction (R1): decreases on its datatype argument, a match, and
    recursive calls on the Box contents *kids, *t, *rest. The tree and forest lemmas of a pair call
    each other (R2), as W2 does for neg. The size pair has the shape of W1.
H2. Milestones: app_nil, app_assoc and app_size recurse on *rest only. mirror_f_app needs
    app_nil in its Nil case and app_assoc in its Cons case. Then lemma_mirror_f_size uses
    app_size, and lemma_mirror_f_involutive uses mirror_f_app at (mirror_f(*rest), one). Where
    a term over Forest::Nil stays folded, assert its value (R3).
H3. In each Cons case let one = Forest::Cons(Box::new(mirror_t(*t)), Box::new(Forest::Nil));
    the milestone calls are at the terms the unfolding produced:
      size:          lemma_app_size(mirror_f(*rest), one);
      involution:    lemma_mirror_f_app(mirror_f(*rest), one);
      mirror_f_app:  lemma_app_assoc(mirror_f(b), mirror_f(*rest), one);   (after the call on *rest)
*/
