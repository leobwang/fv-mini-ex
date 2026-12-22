// M103 | High-water mark with lower-bound tokens | 15-20 min | atomic_with_ghost! fetch_max with update prev -> next, custom PCM Resource (update, split, validate_2), monotone ghost state, persistent tokens
// GOAL
//   Many threads record numbers in one shared atomic u64 a, which keeps the largest so far: the
//   high-water mark. It never goes down, so whoever recorded x may rely on "the mark is >= x" for
//   ever, whatever other threads do. That knowledge is a TOKEN, a proof-only object.
//   Tokens are pieces of ghost state of type Resource<Mono>. A piece has a location loc() (a Loc:
//   pieces at one loc are parts of one ghost object) and a value(). Mono says which pieces exist:
//   Ok { auth: Some(n), .. } is the authority, "the mark is n", and there is only one; its lb is a
//   lower bound on the mark, and a piece without auth is a token, "the mark has reached lb". valid
//   rejects an authority n next to a larger bound; op says what two pieces are together (one
//   auth, the larger lb), and Bad is two authorities. mark(n) is the bare authority, reached(k) a
//   token. Mono's laws are given and proved. In the specs, `v matches Mono::Ok { auth: None, .. }`
//   says that v is an Ok whose auth is None, and `v->lb` is the lb field of v (unknown for a Bad).
//   A Hwm is the atomic a, the location loc of its ghost object and a ghost number cap. wf() is an
//   invariant on a: the value v in a is at most cap, and the authority mark(v) is stored next to it.
//   Implement record (raise the mark to at least x; return a token for x) and read (load the mark,
//   and prove that it is at least the bound of a token you hold; return it with a token for the
//   value read). So reads are MONOTONIC: with the token of one read, the next cannot return less.
//   The client two_reads, at the end, uses exactly that.
//   Memory model: sequentially consistent, each atomic operation is one step, and other threads may
//   act between any two. Safety only: nothing is claimed about when other threads make progress. The
//   specs do not say either that the mark is one of the recorded numbers; wf() only bounds it by cap.
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// The macro is called by its full path, so that no macro of the same name defined elsewhere in
// this file can replace it. new_hwm is complete: it shows how a Hwm is built.
// BEGIN SPEC
pub enum Mono {
    Ok { auth: Option<nat>, lb: nat },
    Bad,
}

impl Mono {
    // the authority: the mark is n
    pub open spec fn mark(n: nat) -> Mono {
        Mono::Ok { auth: Some(n), lb: 0 }
    }

    // a token: the mark has reached k
    pub open spec fn reached(k: nat) -> Mono {
        Mono::Ok { auth: None, lb: k }
    }
}

impl ResourceAlgebra for Mono {
    open spec fn valid(self) -> bool {
        match self {
            Mono::Ok { auth: Some(n), lb } => lb <= n,
            Mono::Ok { auth: None, .. } => true,
            Mono::Bad => false,
        }
    }

    open spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (Mono::Ok { auth: x, lb: i }, Mono::Ok { auth: y, lb: j }) => if x is Some && y is Some {
                Mono::Bad
            } else {
                Mono::Ok { auth: if x is Some { x } else { y }, lb: if i >= j { i } else { j } }
            },
            _ => Mono::Bad,
        }
    }

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for Mono {
    open spec fn unit() -> Self {
        Mono::Ok { auth: None, lb: 0 }
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

::vstd::prelude::struct_with_invariants!{
    pub struct Hwm {
        pub a: AtomicU64<_, Resource<Mono>, _>,
        pub loc: Ghost<Loc>,
        pub cap: Ghost<nat>,
    }

    pub open spec fn wf(&self) -> bool {
        invariant on a with (loc, cap) is (v: u64, g: Resource<Mono>) {
            &&& g.loc() == loc@
            &&& g.value() == Mono::mark(v as nat)
            &&& v <= cap@
        }
    }
}

fn new_hwm(Ghost(cap): Ghost<nat>) -> (h: Hwm)
    ensures
        h.wf(),
        h.cap@ == cap,
{
    let tracked g = Resource::alloc(Mono::mark(0));
    let ghost l = g.loc();
    let a = AtomicU64::new(Ghost((Ghost(l), Ghost(cap))), 0, Tracked(g));
    Hwm { a, loc: Ghost(l), cap: Ghost(cap) }
}
// END SPEC

/* SKELETON · record
  1. Declare the token without a value. It gets one inside the ghost block.                    R2
  2. One atomic operation that raises the mark to x if it is lower, and leaves a higher mark
     alone, in atomic_with_ghost! with `update prev -> next`.                                  R1
  3. In the ghost block, g is the authority, mark(prev). The new token must come out of it:
       update g to a piece that is the authority of the new value and also holds the bound x;  R3
       split that piece into the bare authority of the new value and the token for x;          R4
       store the authority in g again, and the token in the variable of step 1.                W1
  4. Return the token, wrapped as Tracked(..).                                                 R2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without the update (splitting g): "precondition not satisfied" at the split.
  With an update to the bare authority, mark of the new value: the same error, now with one ✘,
  on lb.
  With store(x), or with a load, an `if` and a store: "precondition not satisfied" at the
  update. The mark may have been above x, and someone may hold a token for it.
  Without putting the authority back into g: E0382 "use of moved value".
  With a token made by Resource::alloc: "postcondition not satisfied" on `tok@.loc() == h.loc@`.
*/
// BEGIN SPEC
fn record(h: &Hwm, x: u64) -> (tok: Tracked<Resource<Mono>>)
    requires
        h.wf(),
        x <= h.cap@,
    ensures
        tok@.loc() == h.loc@,
        tok@.value() == Mono::reached(x as nat),
// END SPEC
{
    let tracked t: Resource<Mono>;
    atomic_with_ghost!(&h.a => fetch_max(x); update prev -> next; ghost g => {
        // WHY: mark(next) alone has bound 0, so it cannot be split into itself and reached(x)
        let tracked both = g.update(Mono::Ok { auth: Some(next as nat), lb: x as nat });
        let tracked (auth, tok) = both.split(Mono::mark(next as nat), Mono::reached(x as nat));
        g = auth;
        t = tok;
    });
    Tracked(t)
}

/* SKELETON · read
  1. Declare the new token without a value, as in record.                                      R2
  2. One atomic load, in atomic_with_ghost! with `returning ret`, so that the ghost block can
     name the value read.                                                                      R1
  3. In the ghost block, first compare the authority g with the token tok you hold: they exist
     together, so the bound of tok is at most the value read.                                  R5
  4. Then take the new token out of g, as in record: update, split, put the authority back. The
     mark does not change here.                                                        R3, R4, W2
  5. Return the value read and the new token.
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without step 3: "postcondition not satisfied" on `tok.value()->lb <= r.0`.
  With tok.validate_2(&g): E0596 "cannot borrow `*tok` as mutable".
  Without the update (splitting g): "precondition not satisfied" at the split.
  With the value of a second load returned (its ghost block empty): "postcondition not satisfied"
  twice, on `tok.value()->lb <= r.0` and on the clause about r.1@.value(). The mark may have moved
  between the two loads. With step 3 in the second load too, only the clause about r.1@.value()
  fails.
*/
// BEGIN SPEC
fn read(h: &Hwm, Tracked(tok): Tracked<&Resource<Mono>>) -> (r: (u64, Tracked<Resource<Mono>>))
    requires
        h.wf(),
        tok.loc() == h.loc@,
        tok.value() matches Mono::Ok { auth: None, .. },
    ensures
        tok.value()->lb <= r.0,
        r.0 <= h.cap@,
        r.1@.loc() == h.loc@,
        r.1@.value() == Mono::reached(r.0 as nat),
// END SPEC
{
    let tracked t: Resource<Mono>;
    let v = atomic_with_ghost!(&h.a => load(); returning ret; ghost g => {
        g.validate_2(tok);
        let tracked both = g.update(Mono::Ok { auth: Some(ret as nat), lb: ret as nat });
        let tracked (auth, new) = both.split(Mono::mark(ret as nat), Mono::reached(ret as nat));
        g = auth;
        t = new;
    });
    (v, Tracked(t))
}

// A client, complete. Other threads may record between any two of its lines, so the two reads may
// differ. The tokens alone prove their order.
// BEGIN SPEC
fn two_reads(h: &Hwm, x: u64) -> (r: (u64, u64))
    requires
        h.wf(),
        x <= h.cap@,
    ensures
        x <= r.0 <= r.1 <= h.cap@,
{
    let Tracked(t0) = record(h, x);
    let (first, Tracked(t1)) = read(h, Tracked(&t0));
    let (second, Tracked(t2)) = read(h, Tracked(&t1));
    (first, second)
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two threads may race, so the test "is x larger?" and the write must be one atomic operation
    (R1). A token cannot be made from nothing at h.loc: it is split off the authority g, which is
    only in reach inside the ghost block (R2, R4).
H2. split needs g's value to be exactly op of the two parts. The bare authority of n has bound 0,
    so first raise its bound with update (R3): nobody can hold a bound above n, so an authority n
    may take any bound up to n. In record n is next and the bound is x; in read both are the value
    read. In read, call validate_2 on g with tok before you change g (R5).
H3. record:  atomic_with_ghost!(&h.a => fetch_max(x); update prev -> next; ghost g => { .. })
             update to  Mono::Ok { auth: Some(next as nat), lb: x as nat }
             split into Mono::mark(next as nat) and Mono::reached(x as nat); g = the first
    read:    atomic_with_ghost!(&h.a => load(); returning ret; ghost g => { g.validate_2(tok); .. })
             then as in record, with ret for both next and x
*/
