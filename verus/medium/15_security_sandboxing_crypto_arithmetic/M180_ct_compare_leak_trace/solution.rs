// M180 | Constant-time compare, specified by its trace | 15-20 min | secret bytes behind mod privacy, ghost leakage trace, recursive trace spec, OR-of-XOR accumulator, <==> loop invariant, by (bit_vector) [R54]
// GOAL
//   Compare two secret byte strings (say, a received MAC tag and the expected one) in constant
//   time. A ct::SecretBytes keeps its bytes in a field private to mod ct: a@ (its closed view, a
//   Seq<u8>) exists only in specs and proofs, and only its length is public (exec a.len()). A
//   ct::SecretU64 is a secret word with view x@: u64. The ct fns are the trusted constant-time
//   instructions (branch-free bodies, each specified by its ensures). This problem needs zero,
//   xor, or, load and declassify_is_zero; wrapping_sub and and are part of the topic's shared
//   mod ct and are not needed here (no sub/shift trick). What an attacker observes is the
//   leakage trace leak.log(), a Seq<ct::Ev> that only ct fns can extend:
//   ct::load(a, i, leak) reads byte i as a secret word and pushes Ev::Load(i) (the address
//   touched), and ct::declassify_is_zero(x, leak), the only way to turn a secret into an exec
//   bool, returns x@ == 0 and pushes Ev::Declassify. old(leak) / final(leak) are leak at entry /
//   at return. Return r == (a@ == b@), and extend the trace by exactly ct_eq_trace(n) then one
//   Declassify, where n = a@.len() and ct_eq_trace(n) = Load(0), Load(0), Load(1), Load(1), …,
//   Load(n-1), Load(n-1): a function of the public length only. An early-exit memcmp branches
//   on the bytes, so it needs a Declassify per byte, and its trace depends on where a and b differ.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod ct {
    use vstd::prelude::*;

    pub struct SecretU64 {
        v: u64,
    }

    impl View for SecretU64 {
        type V = u64;

        closed spec fn view(&self) -> u64 {
            self.v
        }
    }

    pub fn zero() -> (r: SecretU64)
        ensures
            r@ == 0,
    {
        SecretU64 { v: 0 }
    }

    pub fn wrapping_sub(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@.wrapping_sub(y@),
    {
        SecretU64 { v: x.v.wrapping_sub(y.v) }
    }

    pub fn and(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ & y@,
    {
        SecretU64 { v: x.v & y.v }
    }

    pub fn xor(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ ^ y@,
    {
        SecretU64 { v: x.v ^ y.v }
    }

    pub fn or(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ | y@,
    {
        SecretU64 { v: x.v | y.v }
    }

    pub struct SecretBytes {
        v: Vec<u8>,
    }

    impl View for SecretBytes {
        type V = Seq<u8>;

        closed spec fn view(&self) -> Seq<u8> {
            self.v@
        }
    }

    impl SecretBytes {
        pub fn len(&self) -> (n: usize)
            ensures
                n == self@.len(),
        {
            self.v.len()
        }
    }

    pub enum Ev {
        Load(nat),
        Declassify,
    }

    pub struct Leak {
        log: Ghost<Seq<Ev>>,
    }

    impl Leak {
        pub closed spec fn log(&self) -> Seq<Ev> {
            self.log@
        }
    }

    pub fn load(a: &SecretBytes, i: usize, leak: &mut Leak) -> (r: SecretU64)
        requires
            i < a@.len(),
        ensures
            r@ == a@[i as int] as u64,
            final(leak).log() == old(leak).log().push(Ev::Load(i as nat)),
    {
        proof {
            leak.log = Ghost(leak.log@.push(Ev::Load(i as nat)));
        }
        SecretU64 { v: a.v[i] as u64 }
    }

    pub fn declassify_is_zero(x: &SecretU64, leak: &mut Leak) -> (r: bool)
        ensures
            r == (x@ == 0),
            final(leak).log() == old(leak).log().push(Ev::Declassify),
    {
        proof {
            leak.log = Ghost(leak.log@.push(Ev::Declassify));
        }
        x.v == 0
    }
}

spec fn ct_eq_trace(n: nat) -> Seq<ct::Ev>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let k = (n - 1) as nat;
        ct_eq_trace(k).push(ct::Ev::Load(k)).push(ct::Ev::Load(k))
    }
}
// END SPEC

proof fn or_xor_zero(acc: u64, x: u64, y: u64)
    ensures
        (acc | (x ^ y)) == 0 <==> (acc == 0 && x == y),
{
    assert((acc | (x ^ y)) == 0 <==> (acc == 0 && x == y)) by (bit_vector);
}

/* SKELETON · ct_eq
  1. The public length n = a.len() and a secret accumulator acc = ct::zero().                R4
  2. Above the function, a helper proof fn on plain u64 words acc, x, y: acc | (x ^ y) is zero
     exactly when acc is zero and x == y. One ensures with <==>, proved by one
     assert … by (bit_vector) of the same formula.                                           R3
  3. One loop, for i in 0..n, with these invariants:
       n == a@.len(), a@.len() == b@.len()       restated (loop isolation)
       the trace so far is the trace for the first i bytes:
         leak.log() == old(leak).log() + ct_eq_trace(…)                                      R2
       acc is zero exactly when the bytes scanned so far agree:
         acc@ == 0 <==> forall|k: int| 0 <= k < i ==> …                                      R4
  4. In the body: x = load(a, i), then y = load(b, i) (each pushes Load(i), in that order:
     R1). Call the helper on acc@, x@, y@ in a proof block BEFORE acc is overwritten, then
     acc = or(acc, xor(x, y)).                                                               R1, R4
  5. After the loop: from the acc invariant at i == n, assert that acc@ == 0 implies a@ == b@
     (R5). Then the one and only Declassify: return ct::declassify_is_zero(&acc, leak).      R5, R1
  Checkpoints. Without the helper call: "invariant not satisfied at end of loop body" on the
  acc invariant. The helper's assert without by (bit_vector): "assertion failed". Without the
  step-5 assert: "postcondition not satisfied" on r == (a@ == b@). Without the trace
  invariant: "postcondition not satisfied" on the final(leak).log() ensures. An early exit in
  the loop (if !ct::declassify_is_zero(&acc, leak) { return false; }): "postcondition not
  satisfied" on the final(leak).log() ensures "at this exit", and "invariant not satisfied at
  end of loop body" on the trace invariant (the extra Declassify).
*/
// BEGIN SPEC
fn ct_eq(a: &ct::SecretBytes, b: &ct::SecretBytes, leak: &mut ct::Leak) -> (r: bool)
    requires
        a@.len() == b@.len(),
    ensures
        r == (a@ == b@),
        final(leak).log() == old(leak).log() + ct_eq_trace(a@.len()).push(ct::Ev::Declassify),
// END SPEC
{
    let n = a.len();
    let mut acc = ct::zero();
    for i in 0..n
        invariant
            n == a@.len(),
            a@.len() == b@.len(),
            leak.log() == old(leak).log() + ct_eq_trace(i as nat),
            acc@ == 0 <==> forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
    {
        let x = ct::load(a, i, leak);
        let y = ct::load(b, i, leak);
        proof { or_xor_zero(acc@, x@, y@); }
        acc = ct::or(&acc, &ct::xor(&x, &y));
    }
    assert(acc@ == 0 ==> a@ == b@);
    ct::declassify_is_zero(&acc, leak)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The only exec bool a secret can give is declassify_is_zero, and the trace allows exactly one
    Declassify, at the end. So fold every byte difference into one secret word and declassify
    that word once: W1's plan, with xor added. The trace is just another loop invariant (R2).
H2. Invariants: the trace for the first i bytes (R2), and acc@ == 0 exactly when a and b agree
    on the first i bytes (R4). The verifier knows nothing about | and ^: a helper lemma on u64
    words, proved by bit_vector (R3), called on acc@, x@, y@ before acc is overwritten (R4).
    After the loop, one assert turns "every byte agrees" into a@ == b@ (R5).
H3. helper:  ensures (acc | (x ^ y)) == 0 <==> (acc == 0 && x == y)   (one bit_vector assert)
    invariant n == a@.len(), a@.len() == b@.len(),
              leak.log() == old(leak).log() + ct_eq_trace(i as nat),
              acc@ == 0 <==> forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
    after the loop:  assert(acc@ == 0 ==> a@ == b@);  then  ct::declassify_is_zero(&acc, leak)
*/
