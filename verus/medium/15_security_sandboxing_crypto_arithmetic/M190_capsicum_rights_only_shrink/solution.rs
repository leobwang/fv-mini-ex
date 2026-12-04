// M190 | Capsicum rights only shrink | 15-20 min | #[verifier::type_invariant] body, use_type_invariant on &self and &mut self, Ghost field, by (bit_vector) subset lemmas, field write through &mut self [R55]
// GOAL
//   A Capsicum (FreeBSD) descriptor carries a rights word, one bit per operation; here a u64 mask.
//   subset(x, y), defined as x & !y == 0, says every right in x is in y. A CapFd holds an fd, its
//   rights and a ghost max (the rights new gave it). Write its type invariant inv, then new
//   (open(): any fd, any grant), limit (a simplified cap_rights_limit that intersects,
//   rights &= mask; the real call fails unless the new set is a subset), derive (a second handle,
//   rights & mask) and allows (is every right in req held?). old(self) / final(self): self at
//   entry / at return. Proved per handle: no sequence of limit/derive calls gives a handle a right
//   outside its max.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes;
//   R2's are probes to uncomment).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn subset(x: u64, y: u64) -> bool {
    x & !y == 0
}

pub struct CapFd {
    fd: u32,
    rights: u64,
    max: Ghost<u64>,
}

impl CapFd {
    pub closed spec fn fd(self) -> u32 {
        self.fd
    }

    pub closed spec fn rights(self) -> u64 {
        self.rights
    }

    pub closed spec fn max(self) -> u64 {
        self.max@
    }
}
// END SPEC

proof fn subset_refl(r: u64)
    ensures
        r & !r == 0,
{
    assert(r & !r == 0) by (bit_vector);
}

proof fn and_shrinks(r: u64, m: u64)
    ensures
        (r & m) & !r == 0,
{
    assert((r & m) & !r == 0) by (bit_vector);
}

proof fn subset_trans(a: u64, b: u64, c: u64)
    requires
        a & !b == 0,
        b & !c == 0,
    ensures
        a & !c == 0,
{
    assert(a & !c == 0) by (bit_vector) requires a & !b == 0, b & !c == 0;
}

impl CapFd {
    /* SKELETON · inv
      1. Read allows first: its second ensures says that a request inside rights() is inside
         max(). After use_type_invariant (R1) the only fact about the fields is inv, so inv
         must say that rights is a subset of max: one line, with the spec's subset.             R1
      2. Then read new, limit and derive: every struct literal (R2) and every field write
         (R5) must satisfy inv. So it must hold for rights == max == r and keep holding
         after rights & mask; nothing stronger survives limit.                              R2, R5
      Checkpoints (measured on the solution). The stub `true`: "precondition not satisfied" at
      each call of the transitivity lemma (on its `b & !c == 0`: subset(rights, max)) in limit,
      derive and allows. The too-strong `self.rights == self.max@`: "value may fail to meet its
      declared type invariant after assignment" on limit's write, "constructed value may fail
      to meet its declared type invariant" on derive's literal, and "precondition not
      satisfied" at the same three calls (rights == max does not give rights & !max == 0
      without bit_vector).
    */
    // BEGIN SPEC
    #[verifier::type_invariant]
    spec fn inv(self) -> bool
    // END SPEC
    {
        subset(self.rights, self.max@)
    }

    /* SKELETON · new
      1. Above the impl, a bit lemma on plain u64 words: r & !r == 0 for every r.               R3
      2. Call it on r in a proof block, then build CapFd { fd, rights: r, max: Ghost(r) }.
         The literal's inv goal is subset(r, r), which the lemma gave.                          R2
      Checkpoints. Without the lemma call: "constructed value may fail to meet its declared
      type invariant" on the literal.
    */
    // BEGIN SPEC
    pub fn new(fd: u32, r: u64) -> (c: CapFd)
        ensures
            c.fd() == fd,
            c.rights() == r,
            c.max() == r,
    // END SPEC
    {
        proof { subset_refl(r); }
        CapFd { fd, rights: r, max: Ghost(r) }
    }

    /* SKELETON · limit
      1. The old value's invariant: proof { use_type_invariant(&*self); }. For &mut self
         write &*self, not self.                                                                R5
      2. Two more bit lemmas above the impl: (r & m) & !r == 0, and transitivity
         (subset(a, b) and subset(b, c) give subset(a, c)), whose bit_vector assert carries
         both facts in its own `requires`.                                                  R3, R4
      3. In the same proof block, BEFORE the write: the shrink lemma on self.rights and mask,
         then transitivity on self.rights & mask, self.rights and self.max@ (the ghost max's
         value).                                                                            R4, R5
      4. The write: self.rights = self.rights & mask. Its inv goal is what step 3 proved; fd
         and max stay as they were.                                                             R5
      Checkpoints. Without the transitivity call: "value may fail to meet its declared type
      invariant after assignment" on the write. Without the shrink call: "postcondition not
      satisfied" on subset(final(self).rights(), old(self).rights()), and "precondition not
      satisfied" on the transitivity call. use_type_invariant(self) instead of &*self: "this
      type is not a datatype".
    */
    // BEGIN SPEC
    pub fn limit(&mut self, mask: u64)
        ensures
            final(self).fd() == old(self).fd(),
            final(self).max() == old(self).max(),
            final(self).rights() == old(self).rights() & mask,
            subset(final(self).rights(), old(self).rights()),
    // END SPEC
    {
        proof {
            use_type_invariant(&*self);
            and_shrinks(self.rights, mask);
            subset_trans(self.rights & mask, self.rights, self.max@);
        }
        self.rights = self.rights & mask;
    }

    /* SKELETON · derive
      1. As in limit, on &self: use_type_invariant(self), then the shrink and transitivity
         lemmas on self.rights, mask and self.max@.                                     R1, R3, R4
      2. A new literal with the same fd, rights self.rights & mask, and max: Ghost(self.max@)
         (the parent's ghost value, copied).                                                    R2
      Checkpoints. Without the transitivity call: "constructed value may fail to meet its
      declared type invariant" on the literal. Without use_type_invariant: "precondition not
      satisfied" on the transitivity call (its subset(rights, max)).
    */
    // BEGIN SPEC
    pub fn derive(&self, mask: u64) -> (c: CapFd)
        ensures
            c.fd() == self.fd(),
            c.max() == self.max(),
            c.rights() == self.rights() & mask,
            subset(c.rights(), self.rights()),
    // END SPEC
    {
        proof {
            use_type_invariant(self);
            and_shrinks(self.rights, mask);
            subset_trans(self.rights & mask, self.rights, self.max@);
        }
        CapFd { fd: self.fd, rights: self.rights & mask, max: Ghost(self.max@) }
    }

    /* SKELETON · allows
      1. use_type_invariant(self), then the exec test b = req & !self.rights == 0. The first
         ensures holds by itself: exec & and ! mean what spec & and ! mean.                 R1, R6
      2. The second ensures is an implication, and transitivity (subset(req, rights) and
         subset(rights, max)) applies only when b is true: call it under `if b` in a proof.     R6
      Checkpoints. Without the call: "postcondition not satisfied" on
      b ==> subset(req, self.max()). The call without `if b`: "precondition not satisfied"
      (subset(req, rights) is not known when b may be false).
    */
    // BEGIN SPEC
    pub fn allows(&self, req: u64) -> (b: bool)
        ensures
            b == subset(req, self.rights()),
            b ==> subset(req, self.max()),
    // END SPEC
    {
        proof { use_type_invariant(self); }
        let b = req & !self.rights == 0;
        proof {
            if b {
                subset_trans(req, self.rights, self.max@);
            }
        }
        b
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv is what allows needs: subset of rights in max (R1). limit, derive and allows start from
    the invariant of the CapFd they are handed (R1, or R5 for &mut self); new starts from nothing.
    All get their bit facts from lemmas on plain u64 words (R3, R4), called on the fields before
    the literal or the write (R2, R5). allows calls its lemma only when b holds (R6).
H2. Three lemmas: subset_refl, r & !r == 0 (for new); and_shrinks, (r & m) & !r == 0 (rights & mask
    is inside rights); and subset_trans: a & !b == 0 and b & !c == 0 give a & !c == 0, with both
    facts in the bit_vector assert's own `requires`. limit and derive call and_shrinks, then
    subset_trans on (rights & mask, rights, max@).
H3. inv: subset(self.rights, self.max@).
    limit: proof { use_type_invariant(&*self); and_shrinks(self.rights, mask);
                   subset_trans(self.rights & mask, self.rights, self.max@); }
           self.rights = self.rights & mask;
    allows: let b = req & !self.rights == 0;
            proof { if b { subset_trans(req, self.rights, self.max@); } }  b
*/
