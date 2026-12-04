// H103 | Symlink resolution that never escapes the root | 1-2 h | worklist loop, lexicographic decreases, remaining-computation invariant, Vec<Vec<u8>> deep_view, skip, frozen exec lookup, induction mirroring a spec fn, is_prefix_of, symlinks, sandboxing [R51]
// GOAL
//   openat2(2) with RESOLVE_IN_ROOT resolves a path as if the directory root were "/", symlinks
//   included: ".." at root stays at root, and an absolute symlink restarts at root, not at the
//   real "/". A path is a list of components (Seq<Seq<u8>>; a Vec<Vec<u8>> in exec code, seen
//   through deep_view()). "" (from "a//b") and "." are skipped (is_skip), ".." goes up one level
//   but never above root (up), anything else is a name. wf_path(s): no component contains b'/'
//   or a 0 byte; canonical(s): every component is a name (is_normal). The file tree fs is a Vec
//   of entries (full path from the real "/", node); find(fs, q) is the node of the LAST entry
//   whose path is q, and lookup is its frozen exec version. A node is Dir, File or
//   Link(target, absolute), a symlink whose target is already split into components.
//   resolve(fs, root, cur, rest, hops) does the components of rest from the directory cur: a
//   name absent from fs gives None (ENOENT); a File is the answer only as the last component,
//   else None (ENOTDIR); a Link with hops == 0 gives None (ELOOP), otherwise the target goes IN
//   FRONT of the rest of rest, from root if absolute, else from cur, with one hop less. wf_fs:
//   every link target is a wf_path. The hop budget is 8 (Linux allows 40). (1) Write
//   resolve_in_root, one loop over a work list, returning exactly resolve from root with 8
//   hops; a Some result has root as a prefix (is_prefix_of) and is canonical, so no link such
//   as "../../etc" or "/etc" reaches outside root. (2) Prove no_links_is_jail: with no links
//   in fs, a successful resolution is jail's, the plain chroot walk. Model: no mount points,
//   no magic links, no ".." races, no permissions.
//
// GUIDE
//   Entries R1–R9 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// ---- components and paths (the topic's path model) -----------------------------------------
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

// ---- the file tree ---------------------------------------------------------------------------
// A node in spec code. Link(target, absolute): a symlink whose target is already split into
// components; absolute means the target began with '/'.
pub enum Node {
    Dir,
    File,
    Link(Seq<Seq<u8>>, bool),
}

// The same node in exec code; n@ is its spec Node.
pub enum ENode {
    Dir,
    File,
    Link(Vec<Vec<u8>>, bool),
}

impl View for ENode {
    type V = Node;

    open spec fn view(&self) -> Node {
        match self {
            ENode::Dir => Node::Dir,
            ENode::File => Node::File,
            ENode::Link(t, abs) => Node::Link(t.deep_view(), *abs),
        }
    }
}

// One entry of the file tree: the node at the full path `path` (from the real "/").
pub struct Entry {
    pub path: Vec<Vec<u8>>,
    pub node: ENode,
}

// find(fs, q): the node of the LAST entry of fs whose path is q, or None.
spec fn find(fs: Seq<Entry>, q: Seq<Seq<u8>>) -> Option<Node>
    decreases fs.len(),
{
    if fs.len() == 0 {
        None
    } else if fs.last().path.deep_view() == q {
        Some(fs.last().node@)
    } else {
        find(fs.drop_last(), q)
    }
}

// Every link that find can return has a well-formed target.
spec fn wf_fs(fs: Seq<Entry>) -> bool {
    forall|q: Seq<Seq<u8>>| #[trigger] find(fs, q) matches Some(Node::Link(t, _)) ==> wf_path(t)
}

// ".." from cur, clamped at root.
spec fn up(root: Seq<Seq<u8>>, cur: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    if cur.len() > root.len() { cur.drop_last() } else { cur }
}

// RESOLVE_IN_ROOT: resolve the components rest from the directory cur, with hops symlink hops
// left. None is an error: ENOENT (absent), ENOTDIR (a File before the last component) or ELOOP.
spec fn resolve(fs: Seq<Entry>, root: Seq<Seq<u8>>, cur: Seq<Seq<u8>>, rest: Seq<Seq<u8>>, hops: nat)
    -> Option<Seq<Seq<u8>>>
    decreases hops, rest.len(),
{
    if rest.len() == 0 {
        Some(cur)
    } else if is_skip(rest[0]) {
        resolve(fs, root, cur, rest.drop_first(), hops)
    } else if is_dotdot(rest[0]) {
        resolve(fs, root, up(root, cur), rest.drop_first(), hops)
    } else {
        match find(fs, cur.push(rest[0])) {
            None => None,
            Some(Node::Dir) => resolve(fs, root, cur.push(rest[0]), rest.drop_first(), hops),
            Some(Node::File) => if rest.len() == 1 { Some(cur.push(rest[0])) } else { None },
            Some(Node::Link(t, abs)) => if hops == 0 {
                None
            } else {
                resolve(fs, root, if abs { root } else { cur }, t + rest.drop_first(), (hops - 1) as nat)
            },
        }
    }
}

// The plain chroot walk, without a file tree: every normal name is entered.
spec fn jail(root: Seq<Seq<u8>>, cur: Seq<Seq<u8>>, rest: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases rest.len(),
{
    if rest.len() == 0 {
        cur
    } else if is_skip(rest[0]) {
        jail(root, cur, rest.drop_first())
    } else if is_dotdot(rest[0]) {
        jail(root, up(root, cur), rest.drop_first())
    } else {
        jail(root, cur.push(rest[0]), rest.drop_first())
    }
}

spec fn no_links(fs: Seq<Entry>) -> bool {
    forall|q: Seq<Seq<u8>>| !(#[trigger] find(fs, q) matches Some(Node::Link(_, _)))
}

// ---- the frozen exec lookup (verified as given; you only call lookup) -----------------------
fn bytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < a.len()
        invariant
            a.len() == b.len(),
            j <= a.len(),
            forall|k: int| 0 <= k < j ==> a@[k] == b@[k],
        decreases a.len() - j,
    {
        if a[j] != b[j] {
            return false;
        }
        j += 1;
    }
    assert(a@ =~= b@);
    true
}

fn path_eq(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> (r: bool)
    ensures
        r == (a.deep_view() == b.deep_view()),
{
    if a.len() != b.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < a.len()
        invariant
            a.len() == b.len(),
            j <= a.len(),
            forall|k: int| 0 <= k < j ==> a.deep_view()[k] == b.deep_view()[k],
        decreases a.len() - j,
    {
        assert(a.deep_view()[j as int] == a[j as int]@ && b.deep_view()[j as int] == b[j as int]@);
        if !bytes_eq(&a[j], &b[j]) {
            return false;
        }
        j += 1;
    }
    assert(a.deep_view() =~= b.deep_view());
    true
}

fn lookup<'a>(fs: &'a Vec<Entry>, q: &Vec<Vec<u8>>) -> (r: Option<&'a ENode>)
    ensures
        r is None ==> find(fs@, q.deep_view()) is None,
        r is Some ==> find(fs@, q.deep_view()) == Some(r->Some_0@),
{
    let mut j = fs.len();
    assert(fs@.take(j as int) =~= fs@);
    while j > 0
        invariant
            j <= fs.len(),
            find(fs@, q.deep_view()) == find(fs@.take(j as int), q.deep_view()),
        decreases j,
    {
        assert(fs@.take(j as int).drop_last() =~= fs@.take(j - 1));
        if path_eq(&fs[j - 1].path, q) {
            return Some(&fs[j - 1].node);
        }
        j -= 1;
    }
    None
}
// END SPEC

// MILESTONE (optional: change or delete)
// The work list after a link at rest[i]: the link's target t, then the components after i.
fn splice(t: &Vec<Vec<u8>>, rest: &Vec<Vec<u8>>, i: usize) -> (nr: Vec<Vec<u8>>)
    requires
        i < rest.len(),
    ensures
        nr.deep_view() == t.deep_view() + rest.deep_view().skip(i + 1),
{
    let mut nr = t.clone();
    let mut k = i + 1;
    while k < rest.len()
        invariant
            i < k <= rest.len(),
            nr.deep_view() == t.deep_view() + rest.deep_view().subrange(i + 1, k as int),
        decreases rest.len() - k,
    {
        let ghost before = nr.deep_view();
        assert(rest.deep_view()[k as int] == rest[k as int]@);
        nr.push(rest[k].clone());
        assert(nr.deep_view() =~= before.push(rest[k as int]@));
        k += 1;
    }
    nr
}

// MILESTONE (optional: change or delete)
// From ANY directory cur under root, canonical, every successful result stays under root and is
// canonical. The exec function's last two ensures are this lemma at cur == root, hops == 8.
proof fn lemma_never_escapes(fs: Seq<Entry>, root: Seq<Seq<u8>>, cur: Seq<Seq<u8>>, rest: Seq<Seq<u8>>, hops: nat)
    requires
        wf_fs(fs),
        canonical(root),
        root.is_prefix_of(cur),
        canonical(cur),
        wf_path(rest),
    ensures
        resolve(fs, root, cur, rest, hops) is Some ==> root.is_prefix_of(resolve(fs, root, cur, rest, hops)->Some_0),
        resolve(fs, root, cur, rest, hops) is Some ==> canonical(resolve(fs, root, cur, rest, hops)->Some_0),
    decreases hops, rest.len(),
{
    if rest.len() > 0 {
        let c = rest[0];
        if is_skip(c) {
            lemma_never_escapes(fs, root, cur, rest.drop_first(), hops);
        } else if is_dotdot(c) {
            lemma_never_escapes(fs, root, up(root, cur), rest.drop_first(), hops);
        } else {
            match find(fs, cur.push(c)) {
                Some(Node::Dir) => {
                    lemma_never_escapes(fs, root, cur.push(c), rest.drop_first(), hops);
                },
                Some(Node::Link(t, abs)) => {
                    if hops > 0 {
                        lemma_never_escapes(fs, root, if abs { root } else { cur }, t + rest.drop_first(), (hops - 1) as nat);
                    }
                },
                _ => {},
            }
        }
    }
}

/* SKELETON · resolve_in_root
  1. State: cur = root.clone() (the directory reached so far), rest = path.clone() (the work
     list), i: usize = 0 (rest's first i components are done), hops: u64 = 8. One loop,
     `while i < rest.len()`. A link makes the work list LONGER, so the loop's decreases is the
     pair that resolve itself uses: hops first, then what is left of rest.                     R1
  2. Invariants:
       the three `requires`, restated (the lemma call of step 6 sits inside the loop)         R7
       i <= rest.len()
       finishing from here gives the answer: resolve from cur, with rest's deep view without
       its first i components, and hops, equals resolve from root with path and 8              R2
     Before the loop: rest's deep view skipped by 0 is the deep view itself (=~=).             R2
  3. Body, first, for rem = rest's deep view skipped by i (a `let ghost`): rem[0] is rest[i]@,
     and rem without its first component is the deep view skipped by i + 1. Then c = &rest[i].
                                                                                            R3, R5
  4. Classify c as resolve does, with exec tests on c.len(), c[0], c[1]: "", ".", "..", or a
     name. In the "." and ".." branches, say that c@ is that literal (R4). ".." pops cur only
     if cur is longer than root; after the pop, cur's deep view is the old one without its
     last entry (R6).                                                                    R4, R6
  5. A name: q = cur.clone() with c.clone() pushed; q's deep view is cur's with c@ pushed (R6).
     Then match lookup(fs, &q):
       None                return None                                          (ENOENT)
       Some(ENode::Dir)    cur = q, and on to the next component
       Some(ENode::File)   return Some(q) if c is rest's last component, else None   (ENOTDIR)
       Some(ENode::Link(t, abs))   None when hops == 0 (ELOOP); otherwise the new rest is the
                           milestone splice(t, &rest, i), cur = root.clone() when *abs, i = 0,
                           hops - 1, and the new rest skipped by 0 is itself (=~=)         R2, R6
  6. Before each `return Some(…)` (the File one and the one after the loop), call the
     milestone lemma_never_escapes at cur = root, rest = path, hops = 8 in a proof block: it
     gives the last two ensures (the walk's start is root itself).                            R9
  Milestones. splice: nr = t.clone(), then a loop over k from i + 1 that pushes
  rest[k].clone(); invariant: nr's deep view is t's followed by rest's components i + 1 to k
  (in the body: entry k of the deep view is rest[k]@, and the push's new deep view).      R5, R6
  lemma_never_escapes: one branch per case of resolve, each with a call where resolve
  recurses, and resolve's own decreases (R8). Its requires are what every step keeps: cur under
  root and canonical, rest well-formed (wf_fs makes a link's target well-formed too).         R8
  Checkpoints. Without hops in the loop's decreases: "decreases not satisfied at end of loop"
  at the while. Without the restated requires: "precondition not satisfied" at the lemma call
  in the File branch. Without the =~= before the loop: "invariant not satisfied before loop"
  on the resolve invariant. Without the rem[0] fact: "postcondition not satisfied" on the
  first ensures (at the ENOENT `return None`) and "assertion failed" on q's =~=. Without the
  drop_first fact, an R4 literal, the =~= after the pop, or the =~= after a link: "invariant
  not satisfied at end of loop body" on the resolve invariant. Without q's =~=: "postcondition
  not satisfied" on the first two ensures. Without a lemma call: "postcondition not satisfied"
  on the last two ensures at that return. In lemma_never_escapes, without any one call:
  "postcondition not satisfied" on both its ensures; with `decreases rest.len()` alone: "could
  not prove termination" at the link call. In splice, without the entry fact: "assertion
  failed" on the push's =~=; without that =~=: "invariant not satisfied at end of loop body".
*/
// BEGIN SPEC
fn resolve_in_root(fs: &Vec<Entry>, root: &Vec<Vec<u8>>, path: &Vec<Vec<u8>>) -> (r: Option<Vec<Vec<u8>>>)
    requires
        wf_fs(fs@),
        canonical(root.deep_view()),
        wf_path(path.deep_view()),
    ensures
        r is None ==> resolve(fs@, root.deep_view(), root.deep_view(), path.deep_view(), 8) is None,
        r is Some ==> resolve(fs@, root.deep_view(), root.deep_view(), path.deep_view(), 8)
            == Some(r->Some_0.deep_view()),
        r is Some ==> root.deep_view().is_prefix_of(r->Some_0.deep_view()),
        r is Some ==> canonical(r->Some_0.deep_view()),
// END SPEC
{
    let mut cur = root.clone();
    let mut rest = path.clone();
    let mut i: usize = 0;
    let mut hops: u64 = 8;
    assert(rest.deep_view().skip(0) =~= rest.deep_view());
    while i < rest.len()
        invariant
            wf_fs(fs@),
            canonical(root.deep_view()),
            wf_path(path.deep_view()),
            i <= rest.len(),
            resolve(fs@, root.deep_view(), cur.deep_view(), rest.deep_view().skip(i as int), hops as nat)
                == resolve(fs@, root.deep_view(), root.deep_view(), path.deep_view(), 8),
        // WHY: a link makes the work list longer; only the pair (hops, what is left) goes down
        decreases hops, rest.len() - i,
    {
        let ghost rem = rest.deep_view().skip(i as int);
        assert(rem[0] == rest[i as int]@);
        assert(rem.drop_first() =~= rest.deep_view().skip(i + 1));
        let c = &rest[i];
        if c.len() == 0 {
            i += 1;
        } else if c.len() == 1 && c[0] == b'.' {
            assert(c@ =~= seq![b'.']);
            i += 1;
        } else if c.len() == 2 && c[0] == b'.' && c[1] == b'.' {
            assert(c@ =~= seq![b'.', b'.']);
            if cur.len() > root.len() {
                let ghost before = cur.deep_view();
                cur.pop();
                assert(cur.deep_view() =~= before.drop_last());
            }
            i += 1;
        } else {
            let mut q = cur.clone();
            q.push(c.clone());
            assert(q.deep_view() =~= cur.deep_view().push(c@));
            match lookup(fs, &q) {
                None => {
                    return None;
                },
                Some(ENode::Dir) => {
                    cur = q;
                    i += 1;
                },
                Some(ENode::File) => {
                    if i + 1 == rest.len() {
                        proof {
                            lemma_never_escapes(fs@, root.deep_view(), root.deep_view(), path.deep_view(), 8);
                        }
                        return Some(q);
                    }
                    return None;
                },
                Some(ENode::Link(t, abs)) => {
                    if hops == 0 {
                        return None;
                    }
                    let nr = splice(t, &rest, i);
                    if *abs {
                        cur = root.clone();
                    }
                    rest = nr;
                    i = 0;
                    hops -= 1;
                    assert(rest.deep_view().skip(0) =~= rest.deep_view());
                },
            }
        }
    }
    proof {
        lemma_never_escapes(fs@, root.deep_view(), root.deep_view(), path.deep_view(), 8);
    }
    Some(cur)
}

/* SKELETON · no_links_is_jail
  1. Induction that mirrors resolve and jail at once, with the decreases given (R8). For a
     nonempty rest, one call on the next state both walks share, with rest's first component
     done: cur itself (skipped), up(root, cur) (".."), or cur with the name pushed. In the name
     case no_links rules out a Link, and the requires (the resolution is Some) rules out ENOENT
     and a File before the end, so a single call covers it.                                    R8
  2. The empty rest needs nothing: both sides are Some(cur).
  Checkpoints. The empty body: "postcondition not satisfied" on the ensures. Without any one
  of the three calls: the same.
*/
// BEGIN SPEC
proof fn no_links_is_jail(fs: Seq<Entry>, root: Seq<Seq<u8>>, cur: Seq<Seq<u8>>, rest: Seq<Seq<u8>>, hops: nat)
    requires
        no_links(fs),
        resolve(fs, root, cur, rest, hops) is Some,
    ensures
        resolve(fs, root, cur, rest, hops) == Some(jail(root, cur, rest)),
    decreases rest.len(),
// END SPEC
{
    if rest.len() > 0 {
        let c = rest[0];
        if is_skip(c) {
            no_links_is_jail(fs, root, cur, rest.drop_first(), hops);
        } else if is_dotdot(c) {
            no_links_is_jail(fs, root, up(root, cur), rest.drop_first(), hops);
        } else {
            no_links_is_jail(fs, root, cur.push(c), rest.drop_first(), hops);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The loop is W1 with words for tokens and a link for the macro: the pair (hops, what is
    left) as decreases (R1), the "finishing from here" invariant (R2), and one component
    unfolded per pass (R3, R5). Both lemmas mirror resolve (R8); the root ensures come from the
    milestone instantiated at cur = root (R9).
H2. Invariants: the three requires (R7), i <= rest.len(), and resolve from (cur, rest skipped
    by i, hops) == resolve from (root, path, 8). Body: rem[0] == rest[i]@ and
    rem.drop_first() =~= rest skipped by i + 1; seq! literals for "." and ".." (R4); a ghost
    copy and =~= after every pop or push (R6). Link: splice, restart at root if absolute, i = 0,
    hops - 1. lemma_never_escapes: decreases hops, rest.len(); in the Link case call it only
    when hops > 0.
H3. invariant wf_fs(fs@), canonical(root.deep_view()), wf_path(path.deep_view()), i <= rest.len(),
        resolve(fs@, root.deep_view(), cur.deep_view(), rest.deep_view().skip(i as int), hops as nat)
            == resolve(fs@, root.deep_view(), root.deep_view(), path.deep_view(), 8),
    decreases hops, rest.len() - i,
    body:  let ghost rem = rest.deep_view().skip(i as int);
           assert(rem[0] == rest[i as int]@);
           assert(rem.drop_first() =~= rest.deep_view().skip(i + 1));
    link:  let nr = splice(t, &rest, i);  if *abs { cur = root.clone(); }
           rest = nr;  i = 0;  hops -= 1;  assert(rest.deep_view().skip(0) =~= rest.deep_view());
    lemma_never_escapes, Link case:  if hops > 0 { lemma_never_escapes(fs, root,
           if abs { root } else { cur }, t + rest.drop_first(), (hops - 1) as nat); }
    no_links_is_jail, a name:  no_links_is_jail(fs, root, cur.push(c), rest.drop_first(), hops);
*/
