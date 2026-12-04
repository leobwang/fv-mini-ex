// M187 | Resolve a byte path inside the root | 15-20 min | byte scan with a partial component, recursive split spec on drop_last, Vec<Vec<u8>> deep_view, =~= against a seq literal, induction by a recursive proof fn call, is_prefix_of, RESOLVE_IN_ROOT, sandbox [R50]
// GOAL
//   openat2(2) with RESOLVE_IN_ROOT, no symlinks. A directory is a list of components from the
//   real root (Seq<Seq<u8>>; a Vec<Vec<u8>> in exec code, seen through deep_view()). root is the
//   sandbox directory (canonical: every component nonempty, not "." or "..", without b'/' or
//   0u8). path is raw bytes: split(s) cuts s at every b'/' (so "a//b/" gives a, "", b, "").
//   step does one component: "" and "." stay, ".." goes to the parent but never above root (it
//   clamps, as "/.." is "/" inside a chroot), any other component is entered. in_root(root, ps)
//   applies the components of ps from root, first to last. (1) Prove virtual_root: resolving in
//   the jail is root followed by what ps resolves to from the real root / (the empty component
//   list, Seq::empty()). (2) Write resolve_in_root, one pass over the bytes, returning
//   in_root(root, split(path@)); root is a prefix of the result (is_prefix_of), so no path can
//   name anything outside the sandbox.
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn is_normal(c: Seq<u8>) -> bool {
    &&& c.len() > 0
    &&& c != seq![b'.']
    &&& c != seq![b'.', b'.']
    &&& forall|j: int| 0 <= j < c.len() ==> c[j] != b'/' && c[j] != 0u8
}

spec fn canonical(p: Seq<Seq<u8>>) -> bool {
    forall|k: int| 0 <= k < p.len() ==> is_normal(#[trigger] p[k])
}

spec fn split(s: Seq<u8>) -> Seq<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![Seq::empty()]
    } else if s.last() == b'/' {
        split(s.drop_last()).push(Seq::empty())
    } else {
        let ps = split(s.drop_last());
        ps.drop_last().push(ps.last().push(s.last()))
    }
}

spec fn step(root: Seq<Seq<u8>>, st: Seq<Seq<u8>>, c: Seq<u8>) -> Seq<Seq<u8>> {
    if c.len() == 0 || c == seq![b'.'] {
        st
    } else if c == seq![b'.', b'.'] {
        if st.len() > root.len() { st.drop_last() } else { st }
    } else {
        st.push(c)
    }
}

spec fn in_root(root: Seq<Seq<u8>>, ps: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases ps.len(),
{
    if ps.len() == 0 { root } else { step(root, in_root(root, ps.drop_last()), ps.last()) }
}
// END SPEC

/* SKELETON · virtual_root
  1. Induction on ps, peeling the LAST component (in_root is defined from ps.drop_last()):
     when ps is nonempty, call virtual_root on ps.drop_last(). That call is the induction
     hypothesis; the empty case needs nothing.                                                 R1
  2. Nothing else: the ensures is an `==` between sequences, which Verus proves entry by entry
     once the hypothesis is known (also in the ".." case, where both sides drop one entry).
  Checkpoints. The empty body: "postcondition not satisfied" on the ensures. The call without
  `if ps.len() > 0`: "could not prove termination".
*/
// BEGIN SPEC
proof fn virtual_root(root: Seq<Seq<u8>>, ps: Seq<Seq<u8>>)
    ensures
        in_root(root, ps) == root + in_root(Seq::empty(), ps),
    decreases ps.len(),
// END SPEC
{
    if ps.len() > 0 {
        virtual_root(root, ps.drop_last());
    }
}

// One RESOLVE_IN_ROOT step on the stack st, for the component c.
fn apply(st: &mut Vec<Vec<u8>>, root: &Vec<Vec<u8>>, c: Vec<u8>)
    ensures
        final(st).deep_view() == step(root.deep_view(), old(st).deep_view(), c@),
{
    if c.len() == 0 {
    } else if c.len() == 1 && c[0] == b'.' {
        assert(c@ =~= seq![b'.']);
    } else if c.len() == 2 && c[0] == b'.' && c[1] == b'.' {
        assert(c@ =~= seq![b'.', b'.']);
        if st.len() > root.len() {
            st.pop();
        }
    } else {
        st.push(c);
        // WHY: the new entry of deep_view() is a sequence built from c's bytes, not c@ itself.
        assert(st.deep_view()[st.len() - 1] =~= c@);
    }
}

/* SKELETON · resolve_in_root
  1. A helper above resolve_in_root (outside the spec) for one step on the stack:
     fn apply(st: &mut Vec<Vec<u8>>, root: &Vec<Vec<u8>>, c: Vec<u8>), whose ensures says the
     new st.deep_view() is step(root's deep_view, the old one, c@). It is all the caller will
     know about st.                                                                            R4
     Its body tests c with exec byte tests (c.len(), c[0], c[1]). In the "." and ".." branches,
     tell the verifier that c@ IS that seq! literal, with =~=.                                 R2
     ".." pops only while st is longer than root. A normal c is pushed (moved, not cloned),
     and then the pushed entry's deep_view is c@, with =~=.                                    R3
  2. In resolve_in_root: st = root.clone() (its deep_view is root's; nothing to add), an empty
     cur: Vec<u8>, and one loop: for i in 0..path.len().
  3. Invariants, with s = path@.take(i), the bytes scanned so far:                             R7
       st.deep_view() == in_root(root's deep_view, split(s).drop_last())   finished components
       cur@ == split(s).last()                                     the component being read
     (split(s) always has a last entry: Verus sees that from one unfolding.)
  4. In the body: unfold split one byte (R5), and name s in a `let ghost`. On b'/': apply cur,
     then cur = Vec::new(). Otherwise push the byte b onto cur. In each branch, one =~= that
     says drop_last undoes what split did to s (R6): on b'/' an entry was pushed,
     s.push(Seq::empty()).drop_last() is s; otherwise the last entry was replaced,
     s.drop_last().push(s.last().push(b)).drop_last() is s.drop_last().                    R5, R6
  5. After the loop: the scanned part is all of path@ (=~=, R5), apply the last cur, and call
     virtual_root on split(path@) in a proof block for the prefix clause (R8).             R5, R8
  Checkpoints. Without the R5 unfold in the body: "invariant not satisfied at end of loop body"
  on both invariants. Without either R6 assert: the same, on the st invariant only. Without the
  =~= after the loop: "postcondition not satisfied" on both ensures. Without the virtual_root
  call: "postcondition not satisfied" on the is_prefix_of ensures. In apply, without any one of
  its three =~= asserts: "postcondition not satisfied" on apply's ensures.
*/
// BEGIN SPEC
fn resolve_in_root(root: &Vec<Vec<u8>>, path: &[u8]) -> (r: Vec<Vec<u8>>)
    requires
        canonical(root.deep_view()),
    ensures
        r.deep_view() == in_root(root.deep_view(), split(path@)),
        root.deep_view().is_prefix_of(r.deep_view()),
// END SPEC
{
    let mut st = root.clone();
    let mut cur: Vec<u8> = Vec::new();
    for i in 0..path.len()
        invariant
            st.deep_view() == in_root(root.deep_view(), split(path@.take(i as int)).drop_last()),
            cur@ == split(path@.take(i as int)).last(),
    {
        assert(path@.take(i + 1).drop_last() =~= path@.take(i as int));
        let ghost s = split(path@.take(i as int));
        let b = path[i];
        if b == b'/' {
            apply(&mut st, root, cur);
            cur = Vec::new();
            assert(s.push(Seq::empty()).drop_last() =~= s);
        } else {
            cur.push(b);
            assert(s.drop_last().push(s.last().push(b)).drop_last() =~= s.drop_last());
        }
    }
    assert(path@.take(path.len() as int) =~= path@);
    apply(&mut st, root, cur);
    proof {
        virtual_root(root.deep_view(), split(path@));
    }
    st
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. virtual_root is an induction on ps from the back (R1). resolve_in_root keeps two things:
    the finished components already applied to a stack that starts as root, and the bytes of
    the component being read (W1 does this with line lengths).
H2. Invariant: the stack is in_root of all but the last entry of split(path@.take(i)), and
    cur is that last entry (R7). Each pass: unfold split one byte (R5), and one =~= per branch
    for "push, or replace the last entry, then drop_last" (R6). The one-step helper needs =~=
    on the "." and ".." literals (R2) and on the pushed entry's deep_view (R3); its ensures is
    all the caller knows (R4). The prefix clause is virtual_root, called at the end (R8).
H3. virtual_root: if ps.len() > 0 { virtual_root(root, ps.drop_last()); }
    invariant st.deep_view() == in_root(root.deep_view(), split(path@.take(i as int)).drop_last()),
        cur@ == split(path@.take(i as int)).last(),
    body: assert(path@.take(i + 1).drop_last() =~= path@.take(i as int));
        let ghost s = split(path@.take(i as int));
        on b'/': assert(s.push(Seq::empty()).drop_last() =~= s);
        else:    assert(s.drop_last().push(s.last().push(b)).drop_last() =~= s.drop_last());
*/
