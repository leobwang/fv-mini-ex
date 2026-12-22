// M104 | Reference-count ghost algebra | 10-15 min | impl ResourceAlgebra and PCM, authority plus counted fragments, valid, frame-preserving update, Resource alloc/split/join/validate/validate_2, ensures false
// GOAL
//   Rust's Arc keeps a run-time count of its handles. This problem builds the proof-only (ghost)
//   half of that count, a resource algebra (RA) on the carrier RcC. A piece Ok { auth, frags }
//   holds an optional authority (auth == Some(n): the count is n; at most one piece has it) and
//   frags handle tokens. auth(n) is the authority alone, frag(k) is k tokens alone, and Bad is a
//   combination that cannot exist. op(a, b), what two holders have together, is given: tokens add
//   up, and two authorities make Bad. So is unit(), the piece that holds nothing.
//   You write valid(x), which says which pieces can exist. Verus checks the RA laws; one of
//   them, valid_op, says that if op(a, b) is valid then so is a.
//   A Resource<RcC> is a tracked (proof-only, uncopyable) piece with a value() at a location
//   loc(); the pieces at one loc belong to one count and always op to a valid value. Prove:
//   new_rc (a fresh count of 1 and its token), clone_tok (count up, one new token), drop_tok
//   (consume a token, count down, and learn n >= 1: the count never goes below 0) and no_third
//   (count 1 with two tokens is impossible). Together they leave only one possible valid.
//   Ghost steps only: no thread and no atomic runs here. In an Arc, each step runs in the same
//   instant as one atomic operation on the count (sequentially consistent memory). Safety only:
//   the tokens that exist never outnumber the count, but there may be fewer of them. A token may
//   be thrown away without drop_tok; the count then stays too high, a leak, as with mem::forget,
//   and Verus accepts it.
//
// GUIDE
//   Entries R1–R6 and W1: one per construct, each with experiments (toggle a step, see the error it
//   fixes; R1 and R2 have only probes, lines to uncomment).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The algebra and each proof fn below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// BEGIN SPEC
pub enum RcC {
    Ok { auth: Option<nat>, frags: nat },
    Bad,
}

pub open spec fn auth(n: nat) -> RcC {
    RcC::Ok { auth: Some(n), frags: 0 }
}

pub open spec fn frag(k: nat) -> RcC {
    RcC::Ok { auth: None, frags: k }
}
// END SPEC

/* SKELETON · valid, inside impl ResourceAlgebra for RcC (op is given; the law proofs stay empty)
  1. valid(self), a `match self` with one arm per kind of piece (R1):                         R1
       Bad                       can it exist?
       tokens, no authority      is there any number of tokens you can refuse, seeing only
                                 this piece?
       authority n and tokens    how do the tokens in this piece compare with n? Remember that
                                 other holders may have the rest of the tokens.
  Checkpoints (try them on a copy with tools/check-file <copy>). Two groups:
  - Visible at once, among the errors of the unfilled holes below. With "exactly n tokens", with
    Bad valid, or with a limit on tokens without authority: "postcondition not satisfied" at the
    end of valid_op (the clause is in vstd's algebra.rs: `old(a).valid()`).
  - Useful only with the proof fns below filled in, so come back after no_third. With `true` for
    authority-and-tokens: the laws pass, but "postcondition not satisfied" on `n >= 1` in drop_tok
    and on `false` in no_third. With "fewer than n tokens": "precondition not satisfied" at the
    alloc in new_rc.
*/
impl ResourceAlgebra for RcC {
    open spec fn valid(self) -> bool {
        match self {
            RcC::Ok { auth: Some(n), frags } => frags <= n,
            RcC::Ok { auth: None, .. } => true,
            RcC::Bad => false,
        }
    }

    // BEGIN SPEC
    open spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (RcC::Ok { auth: x, frags: j }, RcC::Ok { auth: y, frags: k }) =>
                if x is Some && y is Some {
                    RcC::Bad
                } else {
                    RcC::Ok { auth: if x is Some { x } else { y }, frags: j + k }
                },
            _ => RcC::Bad,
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

impl PCM for RcC {
    // BEGIN SPEC
    open spec fn unit() -> Self {
        RcC::Ok { auth: None, frags: 0 }
    }
    // END SPEC

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

/* SKELETON · new_rc
  1. Allocate ONE piece that holds the authority and the token together (R2).                 R2
  2. Split it into the authority and the token: both stay at its loc (R2).                    R2
  Checkpoints. With two allocs, one per part: "postcondition not satisfied" on
  `out.0.loc() == out.1.loc()`. Allocating only auth(1) and splitting that: "precondition not
  satisfied" on the split.
*/
// BEGIN SPEC
proof fn new_rc() -> (tracked out: (Resource<RcC>, Resource<RcC>))
    ensures
        out.0.loc() == out.1.loc(),
        out.0.value() == auth(1),
        out.1.value() == frag(1),
// END SPEC
{
    let tracked both = Resource::alloc(RcC::Ok { auth: Some(1), frags: 1 });
    both.split(auth(1), frag(1))
}

/* SKELETON · clone_tok
  1. Update the authority to a piece that holds the raised count and one token (R3).          R3
  2. Split that piece into the new authority and the token (R2).                              R2
  Checkpoints. Without step 1 (splitting `a` itself): "precondition not satisfied" on the split.
  Updating to auth(n + 1) with no token in it: the update verifies, and the split gives
  "precondition not satisfied". Taking the token from Resource::alloc(frag(1)) instead:
  "postcondition not satisfied" on `out.1.loc() == a.loc()`.
*/
// BEGIN SPEC
proof fn clone_tok(tracked a: Resource<RcC>, n: nat) -> (tracked out: (Resource<RcC>, Resource<RcC>))
    requires
        a.value() == auth(n),
    ensures
        out.0.loc() == a.loc(),
        out.1.loc() == a.loc(),
        out.0.value() == auth(n + 1),
        out.1.value() == frag(1),
// END SPEC
{
    let tracked both = a.update(RcC::Ok { auth: Some(n + 1), frags: 1 });
    both.split(auth(n + 1), frag(1))
}

/* SKELETON · drop_tok
  1. Join the token into the authority (R4): one piece with count n and 1 token.              R4
  2. Validate that piece (R5): your valid turns "this piece exists" into n >= 1.              R5
  3. Update it to the lowered count with no token (R4). n - 1 is an int: write (n - 1) as nat.  R4
  Checkpoints. Without step 1 (updating `a` alone, the token unused): "precondition not
  satisfied" on the update, and "postcondition not satisfied" on `n >= 1`. Without step 2:
  "postcondition not satisfied" on `n >= 1`; the same if you validate only after the update.
  Without step 3 (returning the joined piece): "postcondition not satisfied" on
  `out.value() == auth((n - 1) as nat)`. With auth(n - 1): E0308 "mismatched types".
*/
// BEGIN SPEC
proof fn drop_tok(tracked a: Resource<RcC>, tracked f: Resource<RcC>, n: nat) -> (tracked out: Resource<RcC>)
    requires
        a.loc() == f.loc(),
        a.value() == auth(n),
        f.value() == frag(1),
    ensures
        n >= 1,
        out.loc() == a.loc(),
        out.value() == auth((n - 1) as nat),
// END SPEC
{
    let tracked both = a.join(f);
    // WHY: before the update, while the token is still in the piece.
    both.validate();
    both.update(auth((n - 1) as nat))
}

/* SKELETON · no_third
  a is a tracked &mut and f a tracked &: neither can be consumed, so no join here.
  1. Validate the two pieces together (R6). Their op has count 1 and two tokens, which your
     valid rejects, so the known fact is false and so is the goal.                            R6
  Checkpoints. Without step 1: "postcondition not satisfied" on `false`; the same with
  a.validate(); f.validate(); (each piece alone is valid). With f.validate_2(a): E0596 "cannot
  borrow `*f` as mutable". With a.join(*f): E0507 "cannot move out of `*a`"
  (and the same for `*f`).
*/
// BEGIN SPEC
proof fn no_third(tracked a: &mut Resource<RcC>, tracked f: &Resource<RcC>)
    requires
        old(a).loc() == f.loc(),
        old(a).value() == auth(1),
        f.value() == frag(2),
    ensures
        false,
// END SPEC
{
    a.validate_2(f);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. valid compares the tokens in a piece with the authority's count, when the piece has one
    (R1). The authority and its tokens change only together: raise the count and make the token
    in one update, lower the count and use up the token in one update.
H2. valid: Bad never; tokens alone always; with authority n, at most n tokens, since the other
    tokens may be held elsewhere (R1). new_rc: alloc, split (R2). clone_tok: update (R3), split
    (R2). drop_tok: join (R4), validate (R5), update (R4). no_third: validate_2 (R6).
H3. valid:     RcC::Ok { auth: Some(n), frags } => frags <= n,
    new_rc:    let tracked both = Resource::alloc(RcC::Ok { auth: Some(1), frags: 1 });
    clone_tok: let tracked both = a.update(RcC::Ok { auth: Some(n + 1), frags: 1 });
    drop_tok:  let tracked both = a.join(f);  both.validate();  both.update(..)
    no_third:  a.validate_2(f);
*/
