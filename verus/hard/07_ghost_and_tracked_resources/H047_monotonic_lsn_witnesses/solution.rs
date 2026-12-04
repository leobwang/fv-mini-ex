// H047 | Monotonic log sequence numbers as a resource algebra | 30-60 min | impl ResourceAlgebra and PCM on a frozen carrier, closed spec fn valid/op/unit, unit and invalid elements, authoritative/fragment RA with max, frame-preserving update, Resource extract/update/split/validate_2, Tracked field in an exec struct
// GOAL
//   A write-ahead log numbers its records 1, 2, 3, …: its log sequence number (LSN) `lsn` is the
//   number of records appended so far, and it only grows. A reader that has seen LSN k keeps a
//   witness, and from it must be able to conclude k <= lsn at any later time, after any number
//   of appends. Build this as ghost state: a resource algebra (RA) on the frozen carrier Mono. A
//   piece Mono { auth, frag, bad } holds an optional authoritative LSN (auth == Some(n): only
//   the log holds one), a lower bound frag ("the LSN has reached frag"), and a flag bad for
//   pieces that cannot exist. head(n) is the log's piece, seen(k) a reader's witness. You write
//   valid(x) (which pieces can exist), op(a, b) (what two holders have together) and unit() (the
//   piece that changes nothing); Verus checks the RA laws: op associative and commutative,
//   op(x, unit()) == x for EVERY x (invalid ones too), a valid op(a, b) has a valid a, unit()
//   valid. A Resource<Mono> (M097, M098) is a tracked piece at a location loc(). update needs a
//   frame-preserving update: every piece c that fits next to the old value (op(old, c) valid)
//   still fits next to the new one. Log pairs the exec `lsn` with a ghost record list and the
//   Resource holding head(lsn); its wf() is frozen. Implement append, witness and
//   observed_le_current; the RA is yours to design, and these three pin down what it must mean.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The algebra and each function below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// BEGIN SPEC
struct Mono {
    auth: Option<nat>,
    frag: nat,
    bad: bool,
}

spec fn head(n: nat) -> Mono {
    Mono { auth: Some(n), frag: 0, bad: false }
}

spec fn seen(k: nat) -> Mono {
    Mono { auth: None, frag: k, bad: false }
}
// END SPEC

/* SKELETON · the algebra (impl ResourceAlgebra for Mono, impl PCM for Mono)
  Mono is private, so valid, op and unit are `closed` (inside this file their bodies are still
  known). The five law proofs can stay empty: once the design is right, Verus proves them from
  op's body. A wrong design shows up as "postcondition not satisfied" at the end of one law,
  with the clause in vstd's algebra.rs / pcm.rs and the ✔/✘ tree in your own terms.
  1. valid: what can exist. Never a bad piece, and never a witness ahead of the head: a piece
     that holds auth n has frag at most n.
  2. unit: the piece that holds nothing (no auth, the weakest bound, not bad).
  3. op, as an if-chain. The laws are stated for EVERY pair, invalid ones included, so the
     cases only a law ever sees matter as much as the merge of two valid pieces. Decide how
     op treats a unit side (R1), what it returns for a pair that cannot exist together (R2),
     and in which order those cases come. The merge of two pieces that can coexist follows
     from what the clients need (GOAL).                                                 R1 → R2
  Checkpoints (measured on the solution). With the plain field-by-field op (auth from a if
  Some else from b, frag the larger, bad if either is bad or both have an auth): "postcondition
  not satisfied" at the end of commutative, ✘ `op(old(a), old(b)).auth == op(old(b), old(a)).auth`.
  With the fixed invalid piece but no unit cases: the same at the end of op_unit,
  ✘ `op(old(self), unit()).auth == old(self).auth`. With frags added instead of merged:
  "precondition not satisfied" at the update in take_witness (raising frag to n is no longer
  frame-preserving). With valid not bounding frag by auth: "postcondition not satisfied" on
  `k <= n` in lemma_witness_bound. With `open spec fn op` (or `unit`): no verification,
  "disallowed: constructor for a non-visible datatype". With `open spec fn valid`: no
  verification, "disallowed: field expression for a non-visible datatype" at its first field
  read (`self.bad`). An open body must make sense outside this file, where Mono's fields are
  hidden, so all three are `closed`.
*/
impl ResourceAlgebra for Mono {
    closed spec fn valid(self) -> bool {
        !self.bad && (self.auth is Some ==> self.frag <= self.auth->Some_0)
    }

    closed spec fn op(a: Self, b: Self) -> Self {
        if a == (Mono { auth: None, frag: 0, bad: false }) {
            b
        } else if b == (Mono { auth: None, frag: 0, bad: false }) {
            a
        } else if a.bad || b.bad || (a.auth is Some && b.auth is Some) {
            // WHY: one fixed invalid piece, or op(a, b) and op(b, a) differ in their data
            Mono { auth: None, frag: 0, bad: true }
        } else {
            Mono {
                auth: if a.auth is Some { a.auth } else { b.auth },
                frag: if a.frag >= b.frag { a.frag } else { b.frag },
                bad: false,
            }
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
    closed spec fn unit() -> Self {
        Mono { auth: None, frag: 0, bad: false }
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

/* SKELETON · advance (MILESTONE)
  r is owned here (by value), so it can be updated and returned.
  1. Update r to head(n + 1) (R3). update's requires is that head(n) → head(n + 1) is
     frame-preserving: every piece that fits next to head(n) is (with your valid) a witness of
     at most n, so it also fits next to head(n + 1). Verus checks that from your bodies.     R3
  Checkpoints. The stub's `r`: "postcondition not satisfied" on `out.value() == head(n + 1)`.
  With `Resource::alloc(head(n + 1))`: "postcondition not satisfied" on `out.loc() == r.loc()`
  (alloc picks a new loc).
*/
// MILESTONE (optional: change or delete)
proof fn advance(tracked r: Resource<Mono>, n: nat) -> (tracked out: Resource<Mono>)
    requires
        r.value() == head(n),
    ensures
        out.loc() == r.loc(),
        out.value() == head(n + 1),
{
    r.update(head(n + 1))
}

/* SKELETON · take_witness (MILESTONE)
  1. For n > 0, head(n) is not op(head(n), seen(n)): head(n) has frag 0, the pair has frag n.
     So first update r to the piece (auth n, frag n), which is op(head(n), seen(n)) for every
     n (for n = 0 it is head(0) itself, since seen(0) is the unit). Raising frag to n is
     frame-preserving, since every frame is already a witness of at most n.                  R4
  2. Split the result into head(n) and seen(n) (R4).                                         R4
  Checkpoints. Without step 1: "precondition not satisfied" at the split (vstd's clause
  `self.value() == RA::op(left, right)`). The stub's `(r, Resource::alloc(seen(n)))`:
  "postcondition not satisfied" on `out.1.loc() == r.loc()`.
*/
// MILESTONE (optional: change or delete)
proof fn take_witness(tracked r: Resource<Mono>, n: nat) -> (tracked out: (Resource<Mono>, Resource<Mono>))
    requires
        r.value() == head(n),
    ensures
        out.0.loc() == r.loc(),
        out.1.loc() == r.loc(),
        out.0.value() == head(n),
        out.1.value() == seen(n),
{
    let tracked both = r.update(Mono { auth: Some(n), frag: n, bad: false });
    both.split(head(n), seen(n))
}

/* SKELETON · lemma_witness_bound (MILESTONE)
  a is a tracked &mut and w a tracked &: neither may be consumed.
  1. Validate the two pieces together (R5): afterwards op(a.value(), w.value()) is known valid,
     and with your op and valid that piece is (auth n, frag k) with k <= n.                  R5
  Checkpoints. The stub's empty body: "postcondition not satisfied" on `k <= n`. With
  `w.validate_2(a)`: no verification, E0596 "cannot borrow `*w` as mutable, as it is behind a
  `&` reference" (validate_2 is called on the `&mut` piece). Its help line (make w `&mut`)
  moves the error to the call in observed_le_current, E0308 "mismatched types": the caller
  holds only a `&` witness.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_witness_bound(tracked a: &mut Resource<Mono>, tracked w: &Resource<Mono>, n: nat, k: nat)
    requires
        old(a).loc() == w.loc(),
        old(a).value() == head(n),
        w.value() == seen(k),
    ensures
        *final(a) == *old(a),
        k <= n,
{
    a.validate_2(w);
}

// BEGIN SPEC
struct Log {
    lsn: u64,
    entries: Ghost<Seq<u64>>,
    r: Tracked<Resource<Mono>>,
}

impl Log {
    spec fn wf(&self) -> bool {
        &&& self.r@.value() == head(self.lsn as nat)
        &&& self.entries@.len() == self.lsn
    }

    spec fn loc(&self) -> Loc {
        self.r@.loc()
    }
}

fn new_log() -> (log: Log)
    ensures
        log.wf(),
        log.lsn == 0,
        log.entries@ == Seq::<u64>::empty(),
{
    let tracked r = Resource::alloc(head(0));
    Log { lsn: 0, entries: Ghost(Seq::empty()), r: Tracked(r) }
}
// END SPEC

/* SKELETON · append
  Outside vstd, value() and loc() of a Resource are only names: what you know about them comes
  from the ensures of its proof fns and of your milestones. The log's Resource sits in the
  Tracked field log.r, behind &mut; update takes a Resource by value, so it is moved out of
  the field first (extract, M097) and a Resource is put back before the return.
  1. `let tracked` the Resource out of log.r with .borrow_mut().extract() (W1).              W1
  2. Advance it from head(lsn) to head(lsn + 1): advance, or update directly (R3).           R3
  3. Put it back with `log.r = Tracked(..);`, then add 1 to lsn and push x onto the ghost
     entries (`log.entries = Ghost(log.entries@.push(x));`). wf() holds again (W1).          W1
  Checkpoints. Without the put-back: "postcondition not satisfied" on `final(log).wf()` and on
  `final(log).loc() == old(log).loc()` (extract leaves the field unspecified). Without the
  entries update: "postcondition not satisfied" on `final(log).wf()` and on the entries clause.
  With `log.r@.extract()`: no verification, "cannot take mutable borrow of ghost-mode place"
  (`@` is a spec copy). With `let Tracked(r) = log.r;` as step 1 (an exec statement): E0507
  "cannot move out of `log.r` which is behind a mutable reference"; its help line ("consider
  borrowing here": `&log.r`) is E0507 again, "cannot move out of a shared reference". With
  `log.r.borrow_mut().update(..)`: E0507 "cannot move out of a mutable reference" (update
  takes the Resource by value: extract first).
*/
// BEGIN SPEC
fn append(log: &mut Log, x: u64)
    requires
        old(log).wf(),
        old(log).lsn < u64::MAX,
    ensures
        final(log).wf(),
        final(log).lsn == old(log).lsn + 1,
        final(log).entries@ == old(log).entries@.push(x),
        final(log).loc() == old(log).loc(),
// END SPEC
{
    let tracked r = log.r.borrow_mut().extract();
    let tracked r = advance(r, log.lsn as nat);
    log.r = Tracked(r);
    log.lsn = log.lsn + 1;
    log.entries = Ghost(log.entries@.push(x));
}

/* SKELETON · witness
  1. Move the Resource out of log.r, as in append (W1).                                      W1
  2. Turn head(lsn) into the pair head(lsn), seen(lsn) at the same loc: take_witness, or its
     update then split (R4).                                                                 R4
  3. Put head(lsn) back into log.r (W1) and return seen(lsn) wrapped as Tracked(..).          W1
  Checkpoints. Without the put-back: "postcondition not satisfied" on `final(log).wf()` and on
  `final(log).loc() == old(log).loc()`. The stub's `Tracked(Resource::alloc(seen(0)))`:
  "postcondition not satisfied" on `w@.loc() == old(log).loc()` and on the value clause.
*/
// BEGIN SPEC
fn witness(log: &mut Log) -> (w: Tracked<Resource<Mono>>)
    requires
        old(log).wf(),
    ensures
        final(log).wf(),
        final(log).lsn == old(log).lsn,
        final(log).entries@ == old(log).entries@,
        final(log).loc() == old(log).loc(),
        w@.loc() == old(log).loc(),
        w@.value() == seen(old(log).lsn as nat),
// END SPEC
{
    let tracked r = log.r.borrow_mut().extract();
    let tracked (h, s) = take_witness(r, log.lsn as nat);
    log.r = Tracked(h);
    Tracked(s)
}

/* SKELETON · observed_le_current
  w is any witness at the log's loc, taken at some earlier time: appends since then do not
  matter, because append keeps the loc and the log still holds the only auth.
  1. In a `proof { }` block, validate the log's piece together with w through
     log.r.borrow_mut() (W2): lemma_witness_bound, or validate_2 directly (R5). Pass the LSN
     as `log.lsn as nat`. validate_2 leaves the piece unchanged, so the log is unchanged.     W2
  Checkpoints. The stub's empty body: "postcondition not satisfied" on `k <= old(log).lsn`.
  With `log.r@.validate_2(w)`: no verification, "cannot take mutable borrow of ghost-mode
  place" (`@` is a spec copy). With `log.r.borrow().validate_2(w)`: E0596 "cannot borrow data
  in a `&` reference as mutable". With `let Tracked(r) = log.r;` in exec code before the
  `proof { }` block: E0507, and its help line `&log.r` is E0507 again, as in append. The same
  line inside `proof { }` (with or without the `&`): "expression has mode spec, expected mode
  proof" on the pattern. With `log.lsn` for the nat argument: E0308 "mismatched types". With
  the call outside `proof { }`: "The Verus types 'nat' and 'int' can only be used in ghost
  code" (from the `as nat`).
*/
// BEGIN SPEC
fn observed_le_current(log: &mut Log, Tracked(w): Tracked<&Resource<Mono>>, Ghost(k): Ghost<nat>)
    requires
        old(log).wf(),
        w.loc() == old(log).loc(),
        w.value() == seen(k),
    ensures
        *final(log) == *old(log),
        k <= old(log).lsn,
// END SPEC
{
    proof {
        lemma_witness_bound(log.r.borrow_mut(), w, log.lsn as nat, k);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read the clients as requirements on the algebra: observed_le_current needs "head(n) next to
    seen(k) is invalid when k > n" (valid), witness needs head(n) to grow a seen(n) beside it
    (two bounds merge, they do not add up), append needs head(n) → head(n + 1) to be
    frame-preserving (no frame may hold an auth). The laws then decide the order of op's cases.
H2. valid: not bad, and auth Some(n) ==> frag <= n. unit: no auth, frag 0, not bad. op: the two
    unit cases first (R1), then one fixed invalid piece for a bad side or two auths (R2), then
    merge with the larger frag. advance: update (R3). take_witness: update, then split (R4).
    lemma_witness_bound: validate_2 (R5). append and witness: extract, a milestone, put back
    (W1). observed_le_current: the bound lemma through borrow_mut (W2).
H3. else if a.bad || b.bad || (a.auth is Some && b.auth is Some) { Mono { auth: None, frag: 0, bad: true } }
    take_witness: let tracked both = r.update(Mono { auth: Some(n), frag: n, bad: false });
                  both.split(head(n), seen(n))
    append:       let tracked r = log.r.borrow_mut().extract();
                  let tracked r = advance(r, log.lsn as nat);   log.r = Tracked(r);
*/
