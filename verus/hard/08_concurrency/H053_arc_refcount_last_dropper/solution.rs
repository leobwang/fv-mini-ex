// H053 | Arc-style refcount: the last dropper reclaims | 1-2 h | custom PCM with receipts, validate_2, frame-preserving update, atomic invariant that owns a PPtr permission, fetch_sub, tracked_swap
// GOAL
//   Rust's Arc puts a value on the heap next to a count of its handles. Dropping a handle subtracts
//   1 from the count, and whoever brings it to 0 frees the memory. Build this for a u64 and prove
//   that the last dropper, and only the last, gets the value and the right to free the memory.
//   An RcBox has an atomic count, a heap pointer ptr, and three ghost (proof-only) fields: payload
//   (the value), total (how many handles were made; there is no clone here) and loc (the name of
//   its ghost state, a Loc). To read or free ptr you need its permission, a tracked (uncopyable)
//   PointsTo<u64>. A handle is a tracked token. A Resource<RcP> is a piece of ghost state with a
//   value() at a loc(), and all pieces at one loc fit together (their op is valid). The pieces:
//     auth(n, t)      the authority: n handles are out, of t made. It is stored with the atomic.
//     live(k)         k handles
//     dropped(j, t)   j receipts, each for a handle that was dropped and was NOT the last one of t
//   You write valid (which pieces can exist) and stored (what holds whenever nobody is in the
//   middle of an atomic operation: v is the value of count, a the value of the authority, perm
//   the permission or None). Then prove someone_was_last (t receipts for t handles cannot exist)
//   and handle_keeps_memory (while a handle exists the count is not 0 and the memory is there: no
//   use after free), and write new and drop_ref. drop_ref consumes a handle and returns Ok(value)
//   or Err(receipt). In the given program three_owners, three droppers cannot all get a receipt.
//   Memory model: sequentially consistent, and each atomic operation is one step. Safety only.
//   The spec cannot force the free: reading the value and leaking the memory verifies too. Free it
//   with into_inner.
//
// GUIDE
//   Entries R1–R8 and W1–W2: one per construct, each an experiment (toggle its step or a probe, see
//   what Verus says; R1 has only probes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each hole below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::modes::tracked_swap;
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};
use vstd::simple_pptr::{PPtr, PointsTo};
use vstd::thread::spawn;

verus! {

// A piece of the ghost state. A field that is None means "this piece does not know it".
// BEGIN SPEC
pub enum RcP {
    Ok { count: Option<nat>, live: nat, receipts: nat, total: Option<nat> },
    Bad,
}

pub open spec fn auth(n: nat, t: nat) -> RcP {
    RcP::Ok { count: Some(n), live: 0, receipts: 0, total: Some(t) }
}

pub open spec fn live(k: nat) -> RcP {
    RcP::Ok { count: None, live: k, receipts: 0, total: None }
}

pub open spec fn dropped(j: nat, t: nat) -> RcP {
    RcP::Ok { count: None, live: 0, receipts: j, total: Some(t) }
}
// END SPEC

/* SKELETON · valid, inside impl ResourceAlgebra for RcP (op is given; the law proofs stay empty)
  1. valid(self): a `match self`. Bad cannot exist.                                           R1
  2. Three limits for the other pieces, joined with &&&. Let each one speak only when the piece
     knows the fields it needs (R1):                                                          R1
       it knows the count               how many handles can be in it?
       it knows the total               how many receipts can be in it? Every receipt is for a
                                        drop that was not the last one.
       it knows the count and the total n handles are still out, and each receipt is for one that
                                        is not: how many receipts can there be?
     Other holders may have the rest of the handles and receipts, so ask "at most how many".
  Checkpoints (try them on a copy with tools/check-file <copy>), with the other holes filled.
  A wrong valid shows up in the functions below that use it. Without the first limit:
  "postcondition not satisfied" on `v >= 1` and on the `perm matches …` clause in
  handle_keeps_memory. Without the second, or one receipt too generous: "postcondition not
  satisfied" on `false` in someone_was_last. Without the third: "precondition not satisfied" on
  the update in not_last. One receipt too strict in the third: "precondition not satisfied" on the
  alloc in start_count. With "exactly" in the third: "postcondition not satisfied" at the end of
  valid_op (the clause is in vstd's algebra.rs: `old(a).valid()`), and "precondition not satisfied"
  on the update in last. With the third also demanding that a piece with a count knows the total:
  the valid_op error alone. With the total demanded of every piece: the valid_op error, and the
  same message at the end of unit_valid.
*/
impl ResourceAlgebra for RcP {
    open spec fn valid(self) -> bool {
        match self {
            RcP::Bad => false,
            RcP::Ok { count, live, receipts, total } => {
                &&& count matches Some(n) ==> live <= n
                &&& total matches Some(t) ==> receipts < t
                &&& count matches Some(n) ==> total matches Some(t) ==> n + receipts <= t
            },
        }
    }

    // Two pieces together: handles and receipts add up. Two authorities, or two different totals,
    // cannot both exist.
    // BEGIN SPEC
    open spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (
                RcP::Ok { count: c1, live: k1, receipts: j1, total: t1 },
                RcP::Ok { count: c2, live: k2, receipts: j2, total: t2 },
            ) => if (c1 is Some && c2 is Some) || (t1 is Some && t2 is Some && t1 != t2) {
                RcP::Bad
            } else {
                RcP::Ok {
                    count: if c1 is Some { c1 } else { c2 },
                    live: k1 + k2,
                    receipts: j1 + j2,
                    total: if t1 is Some { t1 } else { t2 },
                }
            },
            _ => RcP::Bad,
        }
    }
    // END SPEC

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for RcP {
    // BEGIN SPEC
    open spec fn unit() -> Self {
        RcP::Ok { count: None, live: 0, receipts: 0, total: None }
    }
    // END SPEC

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

/* SKELETON · someone_was_last
  1. One line: ask what it means that this piece exists (R2).                                 R2
  Checkpoint. Without it: "postcondition not satisfied" on `false`.
*/
// BEGIN SPEC
proof fn someone_was_last(tracked r: Resource<RcP>, t: nat)
    requires
        t >= 1,
        r.value() == dropped(t, t),
    ensures
        false,
// END SPEC
{
    r.validate();
}

/* SKELETON · stored
  1. Which value does the authority have, when the atomic holds v?                            R7
  2. For which v must the permission be in the atomic, and what is it then: whose address, which
     contents? For the other v say nothing: drop_ref needs that freedom.                      R6
  Checkpoints, with the other holes filled. Without step 1: "postcondition not satisfied" on
  `v >= 1` and on the `perm matches …` clause in handle_keeps_memory, and "precondition not
  satisfied" on the calls of last and not_last. Without step 2, or without one of the facts about
  the permission: "postcondition not satisfied" on the `perm matches …` clause of
  handle_keeps_memory, with ✘ on the missing parts. With the permission demanded for every v:
  "Cannot show invariant holds at end of block" in drop_ref. With false: "precondition not
  satisfied" on AtomicU64::new in new.
*/
// BEGIN SPEC
pub open spec fn stored(
    v: nat,
    total: nat,
    a: RcP,
    ptr: PPtr<u64>,
    payload: u64,
    perm: Option<PointsTo<u64>>,
) -> bool
// END SPEC
{
    &&& a == auth(v, total)
    &&& v >= 1 ==> (perm matches Some(p) && p.pptr() == ptr && p.is_init() && p.value() == payload)
}

// Given: the box. Its atomic stores the pair g: g.0 is the authority and g.1 the permission, or
// None. (The macro is called by its full path, so that no macro of the same name can replace it.)
// BEGIN SPEC
::vstd::prelude::struct_with_invariants!{
    pub struct RcBox {
        pub count: AtomicU64<_, (Resource<RcP>, Option<PointsTo<u64>>), _>,
        pub ptr: PPtr<u64>,
        pub payload: Ghost<u64>,
        pub total: Ghost<nat>,
        pub loc: Ghost<Loc>,
    }

    pub open spec fn wf(&self) -> bool {
        invariant on count with (ptr, payload, total, loc) is (
            v: u64,
            g: (Resource<RcP>, Option<PointsTo<u64>>),
        ) {
            &&& g.0.loc() == loc@
            &&& stored(v as nat, total@, g.0.value(), ptr, payload@, g.1)
        }
    }
}
// END SPEC

/* SKELETON · handle_keeps_memory
  a is a tracked &mut and h a tracked &, so neither can be joined or used up here.
  1. Ask what it means that a and h exist together (R4). Then your valid gives v >= 1, and your
     stored gives the rest.                                                                   R4
  Checkpoints. Without step 1, or with a.validate() alone: "postcondition not satisfied" on
  `v >= 1` and on the `perm matches …` clause. With h.validate_2(a): E0596 "cannot borrow `*h` as
  mutable". With a.join(*h): E0507 twice, "cannot move out of `*a`" and "cannot move out of `*h`".
*/
// BEGIN SPEC
proof fn handle_keeps_memory(
    tracked a: &mut Resource<RcP>,
    tracked h: &Resource<RcP>,
    v: nat,
    total: nat,
    ptr: PPtr<u64>,
    payload: u64,
    perm: Option<PointsTo<u64>>,
)
    requires
        old(a).loc() == h.loc(),
        stored(v, total, old(a).value(), ptr, payload, perm),
        h.value() == live(1),
    ensures
        *final(a) == *old(a),
        v >= 1,
        perm matches Some(p) && p.pptr() == ptr && p.is_init() && p.value() == payload,
// END SPEC
{
    a.validate_2(h);
}

/* SKELETON · start_count, not_last, last (three milestones: the ghost steps of new and drop_ref)
  start_count  Alloc ONE piece with the authority and all n handles, then split it.        R2, R3
  not_last     Join the handle into the authority, update to the new authority together with one
               receipt, split the receipt off.                                                R3
  last         Join, then update to the new authority alone.                                  R3
  Checkpoints. start_count with two allocs: "postcondition not satisfied" on
  `out.0.loc() == out.1.loc()`. not_last or last without the join (updating a alone), or not_last
  with n >= 1 in place of n >= 2, or last with a receipt as well: "precondition not satisfied" on
  the update. not_last without the update: the same error on the split. With n - 1 where a nat is
  wanted: E0308 "mismatched types".
*/
// MILESTONE (optional: change or delete). The ghost state of a new box: the authority, and all n
// handles in one piece.
proof fn start_count(n: nat) -> (tracked out: (Resource<RcP>, Resource<RcP>))
    requires
        n >= 1,
    ensures
        out.0.loc() == out.1.loc(),
        out.0.value() == auth(n, n),
        out.1.value() == live(n),
{
    let tracked both = Resource::alloc(
        RcP::Ok { count: Some(n), live: n, receipts: 0, total: Some(n) },
    );
    both.split(auth(n, n), live(n))
}

// MILESTONE (optional: change or delete). A drop that is not the last one: the handle h is used up,
// and a receipt comes out.
proof fn not_last(tracked a: Resource<RcP>, tracked h: Resource<RcP>, n: nat, t: nat) -> (tracked out:
    (Resource<RcP>, Resource<RcP>))
    requires
        a.loc() == h.loc(),
        a.value() == auth(n, t),
        h.value() == live(1),
        n >= 2,
    ensures
        out.0.loc() == a.loc(),
        out.1.loc() == a.loc(),
        out.0.value() == auth((n - 1) as nat, t),
        out.1.value() == dropped(1, t),
{
    let m = (n - 1) as nat;
    let tracked both = a.join(h);
    // WHY: frame-preserving only for n >= 2. With n == 1, all t - 1 other handles may have receipts.
    let tracked both = both.update(
        RcP::Ok { count: Some(m), live: 0, receipts: 1, total: Some(t) },
    );
    both.split(auth(m, t), dropped(1, t))
}

// MILESTONE (optional: change or delete). The last drop: the handle is used up, with no receipt.
proof fn last(tracked a: Resource<RcP>, tracked h: Resource<RcP>, t: nat) -> (tracked out: Resource<RcP>)
    requires
        a.loc() == h.loc(),
        a.value() == auth(1, t),
        h.value() == live(1),
    ensures
        out.loc() == a.loc(),
        out.value() == auth(0, t),
{
    let tracked both = a.join(h);
    both.update(auth(0, t))
}

impl RcBox {
    /* SKELETON · new
       1. Put x on the heap: an address and its permission.                                   R5
       2. Make the ghost state for n handles (start_count).                                   R8
       3. Make the atomic with the value n. It takes over the authority and the permission,
          as the pair that the box's invariant describes.                                 R8, W1
       4. Return the box, with its three ghost fields, and the handles.                       R8
       Checkpoints (try them on a copy with tools/check-file <copy>).
       With None in place of the permission, or with 0 as the first value: "precondition not
       satisfied" on AtomicU64::new. With `let (a, h) = start_count(..)` and no `tracked`: "The
       Verus types 'nat' and 'int' can only be used in ghost code".
    */
    // BEGIN SPEC
    fn new(x: u64, n: u64) -> (r: (RcBox, Tracked<Resource<RcP>>))
        requires
            n >= 1,
        ensures
            r.0.wf(),
            r.0.payload@ == x,
            r.0.total@ == n,
            r.1@.loc() == r.0.loc@,
            r.1@.value() == live(n as nat),
    // END SPEC
    {
        let (ptr, Tracked(perm)) = PPtr::new(x);
        let tracked (a, h) = start_count(n as nat);
        let ghost loc = a.loc();
        let ghost total = n as nat;
        let count = AtomicU64::new(
            Ghost((ptr, Ghost(x), Ghost(total), Ghost(loc))),
            n,
            Tracked((a, Some(perm))),
        );
        (RcBox { count, ptr, payload: Ghost(x), total: Ghost(total), loc: Ghost(loc) }, Tracked(h))
    }

    /* SKELETON · drop_ref
       1. Two empty tracked Options, for what the ghost block will hand out: the permission or
          a receipt.                                                                          R6
       2. One atomic_with_ghost! block around fetch_sub(1); name the old value.               R7
       3. First in the ghost block: the handle proves that the count is not 0.            R4, R7
       4. Then an `if` on the old value. Last: take the permission out (R6), and use up the
          handle with no receipt. Not last: use up the handle, and keep the receipt.      W1, W2
          Each branch puts the new authority back into g.0.
       5. After the block, an `if` on the value that fetch_sub returned: free the memory and
          return its value (R5), or return the receipt (R6).                              R5, R6
       Checkpoints (try them on a copy with tools/check-file <copy>).
       Without step 3: "precondition not satisfied" on the call of not_last (`n >= 2`) and on the
       atomic_with_ghost! (the count may be 0). Without taking the permission out: "precondition
       not satisfied" on into_inner and on tracked_unwrap. Without keeping the receipt:
       "precondition not satisfied" on receipt.tracked_unwrap(), and "postcondition not
       satisfied" on the Err clause. Without putting the authority back: E0382 "use of partially
       moved value".
       If step 5 decides by a separate self.count.load(), before or after the block, in place of
       the returned value: "precondition not satisfied" on both tracked_unwrap calls. Another
       thread may drop its handle in between: two threads would free the memory, or none.
       These verify, and no checkpoint catches them: reading the value with borrow, without
       freeing the memory; fetch_sub_wrapping in place of fetch_sub.
    */
    // BEGIN SPEC
    fn drop_ref(&self, Tracked(h): Tracked<Resource<RcP>>) -> (r: Result<
        u64,
        Tracked<Resource<RcP>>,
    >)
        requires
            self.wf(),
            h.loc() == self.loc@,
            h.value() == live(1),
        ensures
            r matches Ok(v) ==> v == self.payload@,
            r matches Err(t) ==> t@.loc() == self.loc@ && t@.value() == dropped(1, self.total@),
    // END SPEC
    {
        let ghost t = self.total@;
        let tracked mut perm: Option<PointsTo<u64>> = None;
        let tracked mut receipt: Option<Resource<RcP>> = None;
        let prev = atomic_with_ghost!(&self.count => fetch_sub(1); update prev -> next; ghost g => {
            // WHY: it shows prev >= 1, which fetch_sub needs, and that the memory is still there.
            handle_keeps_memory(&mut g.0, &h, prev as nat, t, self.ptr, self.payload@, g.1);
            if prev == 1 {
                tracked_swap(&mut perm, &mut g.1);
                g.0 = last(g.0, h, t);
            } else {
                let tracked (a, r) = not_last(g.0, h, prev as nat, t);
                g.0 = a;
                receipt = Some(r);
            }
        });
        if prev == 1 {
            Ok(self.ptr.into_inner(Tracked(perm.tracked_unwrap())))
        } else {
            Err(Tracked(receipt.tracked_unwrap()))
        }
    }
}

// Given: the whole program. Three handles; two new threads drop one each, and this thread drops the
// third. If all three got a receipt, someone_was_last would apply to the three receipts together,
// so somebody got the value. None means that a thread failed (join gave Err), and nothing is known.
// BEGIN SPEC
fn three_owners(x: u64) -> (r: Option<u64>)
    ensures
        r matches Some(v) ==> v == x,
{
    let (rc, Tracked(handles)) = RcBox::new(x, 3);
    let tracked (h1, rest) = handles.split(live(1), live(2));
    let tracked (h2, h3) = rest.split(live(1), live(1));
    let ghost loc = rc.loc@;
    let rc = Arc::new(rc);
    let (rc1, rc2) = (rc.clone(), rc.clone());
    let t1 = spawn(
        move || -> (o: Result<u64, Tracked<Resource<RcP>>>)
            ensures
                o matches Ok(v) ==> v == x,
                o matches Err(t) ==> t@.loc() == loc && t@.value() == dropped(1, 3),
        { rc1.drop_ref(Tracked(h1)) },
    );
    let t2 = spawn(
        move || -> (o: Result<u64, Tracked<Resource<RcP>>>)
            ensures
                o matches Ok(v) ==> v == x,
                o matches Err(t) ==> t@.loc() == loc && t@.value() == dropped(1, 3),
        { rc2.drop_ref(Tracked(h2)) },
    );
    let o3 = rc.drop_ref(Tracked(h3));
    match (t1.join(), t2.join(), o3) {
        (Ok(Ok(v)), _, _) => Some(v),
        (_, Ok(Ok(v)), _) => Some(v),
        (_, _, Ok(v)) => Some(v),
        (Ok(Err(r1)), Ok(Err(r2)), Err(r3)) => {
            proof {
                someone_was_last(r1.get().join(r2.get()).join(r3.get()), 3);
            }
            Some(0)
        },
        _ => None,
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The count and the pieces change only together, inside one atomic step (R3, R7). A handle proves
    that the count is not 0 (R4). A receipt proves that this drop was not the last one, so among t
    handles there is room for t - 1 receipts at most (R1, R2). The permission stays in the atomic
    as long as a handle is out (R6).
H2. valid: with count n, at most n handles; with total t, fewer than t receipts; with both, n and
    the receipts are together at most t (R1). stored: the authority is auth(v, total); for v >= 1
    the permission is there, for ptr, with payload in it (R6). drop_ref: fetch_sub(1); in the ghost
    block call handle_keeps_memory, then if prev == 1 tracked_swap and last, else not_last (W1).
H3. valid:    &&& count matches Some(n) ==> live <= n
              &&& total matches Some(t) ==> receipts < t
              &&& count matches Some(n) ==> total matches Some(t) ==> n + receipts <= t
    stored:   &&& a == auth(v, total)
              &&& v >= 1 ==> (perm matches Some(p) && p.pptr() == ptr && p.is_init()
                              && p.value() == payload)
    not_last: let tracked both = a.join(h);
              let tracked both = both.update(RcP::Ok { count: Some((n - 1) as nat), live: 0,
                                                       receipts: 1, total: Some(t) });
    new:      AtomicU64::new(Ghost((ptr, Ghost(x), Ghost(n as nat), Ghost(loc))), n,
                             Tracked((a, Some(perm))))
    drop_ref, the ghost block after `update prev -> next; ghost g =>`:
              handle_keeps_memory(&mut g.0, &h, prev as nat, t, self.ptr, self.payload@, g.1);
              if prev == 1 { tracked_swap(&mut perm, &mut g.1); g.0 = last(g.0, h, t); }
              else { let tracked (a, r) = not_last(g.0, h, prev as nat, t); g.0 = a;
                     receipt = Some(r); }
*/
