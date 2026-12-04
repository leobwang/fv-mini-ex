// M186 | RESOLVE_BENEATH path normalisation | 20 min | Vec<Vec<u8>> path stack, deep_view, seq literal =~=, push(clone)/pop, fold invariant on take, exists over prefixes, sandboxing
// GOAL
//   Linux openat2(dirfd, path, RESOLVE_BENEATH) refuses a path that would climb above dirfd at any
//   point. Model (lexical: no symlinks, no absolute paths, and every name is assumed to be an
//   existing directory, so "x/.." never fails at x): a path p is a Vec of components, each a
//   Vec<u8>, and p.deep_view() is its spec value, a Seq<Seq<u8>>. wf_path(s): no component of s
//   contains b'/' or a 0 byte. Component classes: "" (from "a//b") and "." are skipped, ".." goes
//   to the parent, anything else is normal. is_normal(c): c is non-empty, not "." or "..", and has
//   no b'/' and no 0 byte, so under wf_path every component that is neither skipped nor ".." is
//   normal. canonical(s): every component is normal. beneath(s) folds s from the left over a
//   stack of names, starting empty: skip, pop on "..", push a normal name; ".." on an empty stack
//   is None (an escape). delta(c) is a component's change in depth (+1 normal, -1 "..", 0
//   skipped), depth(s) the sum over s, and s.take(k) the first k components. Return None exactly
//   when some prefix p.take(k), k = 0 … p.len(), has depth < 0; otherwise Some(stack) where the
//   stack's deep view is beneath's result, is canonical, and has length depth(p). One pass over p
//   with a Vec<Vec<u8>> stack.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · resolve_beneath
  1. An empty stack st: Vec<Vec<u8>> and one loop: for i in 0..p.len().                     R5
  2. Invariants. Inside the loop the `requires` are not known (R6):
       wf_path(p.deep_view())                         restated from `requires`             R6
       the fold so far: beneath of the first i components is Some(the stack's deep view)
       the stack is canonical                         (canonical(…) of its deep view)
       the stack's length is the depth of the first i components
       every prefix p.take(k) with k <= i has depth >= 0                                    R5
         (the None side of the first ensures, as a forall, with the bound p.len() replaced
          by i; the `exists` there then has no witness when the loop ends)
  3. In the body, first, for c = &p[i]: the take(i + 1) prefix without its last component is
     the take(i) prefix (R4), and the deep view's entry i is c@ (R2). Both are needed before
     beneath, depth or step can unfold one component.                                     R2, R4
  4. Classify c with exec tests on c.len() and c[0], c[1]: "", ".", "..", normal. In the "."
     and ".." branches tell the verifier c@ is that literal (R1). On ".." with an empty stack,
     return None: the prefix take(i + 1) already has depth -1, and the verifier finds it.
     Otherwise pop. A normal c: push(c.clone()). After the pop or push, compare the stack's new
     deep view with the old one (popped or pushed, R3).                                   R1, R3
  5. After the loop, take(p.len()) is p's whole deep view (R7); return Some(st).            R7
  Checkpoints. Without the R4 step: "invariant not satisfied at end of loop body" on the fold
  invariant, and "postcondition not satisfied" on the first ensures (at the return None).
  Without the R2 step: the same two, and "assertion failed" on the R3 step after the push.
  Without the R1 step for ".": "invariant not satisfied at end of loop body" on the fold and on
  the length invariants; for "..": on the fold invariant, and the first ensures at the return
  None. Without the R3 step after the push, or after the pop: "invariant not satisfied at end of
  loop body" on the canonical invariant. Without the restated wf_path: the same. Without the
  every-prefix invariant: "postcondition not satisfied" on the first ensures. Without the R7
  step: "postcondition not satisfied" on the beneath and the length ensures.
*/
// BEGIN SPEC
spec fn is_dot(c: Seq<u8>) -> bool {
    c == seq![b'.']
}

spec fn is_dotdot(c: Seq<u8>) -> bool {
    c == seq![b'.', b'.']
}

spec fn is_skip(c: Seq<u8>) -> bool {
    c.len() == 0 || is_dot(c)
}

spec fn is_normal(c: Seq<u8>) -> bool {
    c.len() > 0 && !is_dot(c) && !is_dotdot(c) && !c.contains(b'/') && !c.contains(0u8)
}

spec fn wf_path(s: Seq<Seq<u8>>) -> bool {
    forall|k: int| #![trigger s[k]] 0 <= k < s.len() ==> !s[k].contains(b'/') && !s[k].contains(0u8)
}

spec fn canonical(s: Seq<Seq<u8>>) -> bool {
    forall|k: int| #![trigger s[k]] 0 <= k < s.len() ==> is_normal(s[k])
}

spec fn step(st: Seq<Seq<u8>>, c: Seq<u8>) -> Option<Seq<Seq<u8>>> {
    if is_skip(c) {
        Some(st)
    } else if is_dotdot(c) {
        if st.len() == 0 { None } else { Some(st.drop_last()) }
    } else {
        Some(st.push(c))
    }
}

spec fn beneath(s: Seq<Seq<u8>>) -> Option<Seq<Seq<u8>>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else {
        match beneath(s.drop_last()) {
            None => None,
            Some(st) => step(st, s.last()),
        }
    }
}

spec fn delta(c: Seq<u8>) -> int {
    if is_skip(c) { 0 } else if is_dotdot(c) { -1 } else { 1 }
}

spec fn depth(s: Seq<Seq<u8>>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { depth(s.drop_last()) + delta(s.last()) }
}

fn resolve_beneath(p: &Vec<Vec<u8>>) -> (r: Option<Vec<Vec<u8>>>)
    requires
        wf_path(p.deep_view()),
    ensures
        r is None <==> exists|k: int| 0 <= k <= p.len() && depth(#[trigger] p.deep_view().take(k)) < 0,
        r is Some ==> beneath(p.deep_view()) == Some(r->Some_0.deep_view()),
        r is Some ==> canonical(r->Some_0.deep_view()),
        r is Some ==> r->Some_0.len() == depth(p.deep_view()),
// END SPEC
{
    let mut st: Vec<Vec<u8>> = Vec::new();
    for i in 0..p.len()
        invariant
            wf_path(p.deep_view()),
            beneath(p.deep_view().take(i as int)) == Some(st.deep_view()),
            canonical(st.deep_view()),
            st.len() == depth(p.deep_view().take(i as int)),
            forall|k: int| 0 <= k <= i ==> depth(#[trigger] p.deep_view().take(k)) >= 0,
    {
        let c = &p[i];
        assert(p.deep_view().take(i + 1).drop_last() =~= p.deep_view().take(i as int));
        assert(p.deep_view()[i as int] == c@);
        if c.len() == 0 {
            // "" (from "a//b"): skipped
        } else if c.len() == 1 && c[0] == b'.' {
            assert(c@ =~= seq![b'.']);
        } else if c.len() == 2 && c[0] == b'.' && c[1] == b'.' {
            assert(c@ =~= seq![b'.', b'.']);
            if st.len() == 0 {
                return None;  // the prefix take(i + 1) has depth -1
            }
            let ghost before = st.deep_view();
            st.pop();
            assert(st.deep_view() =~= before.drop_last());
        } else {
            let ghost before = st.deep_view();
            st.push(c.clone());
            assert(st.deep_view() =~= before.push(c@));
        }
    }
    assert(p.deep_view().take(p.len() as int) =~= p.deep_view());
    Some(st)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass with a stack, like W1 (which drops words instead of popping them). The None/Some
    boundary is W2's "every prefix so far" invariant (R5), with depth in place of nest. Before
    anything unfolds one component, the body needs R4's prefix fact and R2's entry fact.
H2. Five invariants: wf_path restated (R6); beneath(first i) == Some(st's deep view); canonical
    stack; st.len() == depth(first i); every prefix k <= i has depth >= 0 (R5). Body: R4 and R2
    first; classify c by its length and bytes, with R1's =~= in the "." and ".." branches; on ".."
    with an empty stack return None; ghost-save the deep view, pop or push(c.clone()), then R3's
    =~=. After the loop, R7.
H3. invariant wf_path(p.deep_view()),
        beneath(p.deep_view().take(i as int)) == Some(st.deep_view()),
        canonical(st.deep_view()),  st.len() == depth(p.deep_view().take(i as int)),
        forall|k: int| 0 <= k <= i ==> depth(#[trigger] p.deep_view().take(k)) >= 0,
    body:  let c = &p[i];
           assert(p.deep_view().take(i + 1).drop_last() =~= p.deep_view().take(i as int));
           assert(p.deep_view()[i as int] == c@);
           … else if c.len() == 2 && c[0] == b'.' && c[1] == b'.' {
               assert(c@ =~= seq![b'.', b'.']);  if st.len() == 0 { return None; }
               let ghost before = st.deep_view();  st.pop();
               assert(st.deep_view() =~= before.drop_last()); } …
    after: assert(p.deep_view().take(p.len() as int) =~= p.deep_view());
*/
