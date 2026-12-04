/* Guide for M064 (Chunked reduction over a monoid).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M064_chunked_reduction_monoid/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M064` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Monoid, no mconcat, no AndU8).
Assumed: Verus basics (fn, proof fn, requires/ensures, for loops with invariants, Vec and v@,
recursive spec fns on Seq, =~=), M037 (unfolding a last-peeling spec fn with =~=, loop isolation),
M061/M062 (a trait with spec fns and method contracts, impl Trait for S) and M063 (a trait's laws
as proof fns, called as lemmas in generic code and proved in an impl). R1 and R6 recall M063.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Merge: a type with an abstract operation mix and a value blank. Its laws are proof fns
// with no body: mix_assoc (regrouping) and mix_blank (blank on the right changes nothing). Every
// impl must prove them; generic code may call them as lemmas. mix_exec and blank_exec compute mix
// and blank in exec code.
trait Merge: Sized + Copy {
    spec fn mix(p: Self, q: Self) -> Self;

    spec fn blank() -> Self;

    proof fn mix_assoc(p: Self, q: Self, s: Self)
        ensures
            Self::mix(Self::mix(p, q), s) == Self::mix(p, Self::mix(q, s)),
    ;

    proof fn mix_blank(p: Self)
        ensures
            Self::mix(p, Self::blank()) == p,
    ;

    fn mix_exec(p: Self, q: Self) -> (r: Self)
        ensures
            r == Self::mix(p, q),
    ;

    fn blank_exec() -> (r: Self)
        ensures
            r == Self::blank(),
    ;
}

// rep(x, n) = x mixed in n times: blank, then mix(…, x) n times. It peels off the LAST x.
spec fn rep<T: Merge>(x: T, n: nat) -> T
    decreases n,
{
    if n == 0 { T::blank() } else { T::mix(rep(x, (n - 1) as nat), x) }
}

// xor_all(s) = s[0] ^ s[1] ^ … ^ s[len - 1] (0 when s is empty). It peels off the LAST byte.
spec fn xor_all(s: Seq<u8>) -> u8
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { xor_all(s.drop_last()) ^ s.last() }
}

// ==== Part R ==================================================================================

// R1 · calling a law, `T::mix_assoc(a, b, c);`, changes the CONTEXT: in generic code (T is any
// Merge) nothing about mix is known until a law is called, and the call adds its ensures for
// exactly those arguments. Regrouping four values takes two calls, one per regrouping.
proof fn r1_regroup<T: Merge>(a: T, b: T, c: T, d: T)
    ensures
        T::mix(T::mix(T::mix(a, b), c), d) == T::mix(a, T::mix(b, T::mix(c, d))),
{
    // ? assert(T::mix(T::mix(a, b), c) == T::mix(a, T::mix(b, c)));
    T::mix_assoc(T::mix(a, b), c, d);  // ◀ R1
    T::mix_assoc(a, b, T::mix(c, d));  // ◀ R1
}

// R2 · a recursive proof fn is a proof by induction. `decreases n` (after the ensures) says what
// gets smaller; the recursive call on n - 1 changes the CONTEXT: it adds the claim for n - 1.
// Verus unfolds rep(blank(), n) one level by itself; with the claim for n - 1 and one law, that
// gives the claim for n.
proof fn r2_blank_rep<T: Merge>(n: nat)
    ensures
        rep(T::blank(), n) == T::blank(),
    decreases n,
{
    if n > 0 {
        // ? assert(rep(T::blank(), (n - 1) as nat) == T::blank());
        r2_blank_rep::<T>((n - 1) as nat);  // ◀ R2
        T::mix_blank(T::blank());
    }
}

// R3 · `assert(s.subrange(0, k) + s.subrange(k, s.len() as int) =~= s);` changes the CONTEXT:
// the two pieces, glued back with +, are s. The verifier compares two sequences element by
// element only when asked with =~=; afterwards any spec fn of the glued sequence is that spec fn
// of s.
proof fn r3_rejoin(s: Seq<u8>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        xor_all(s.subrange(0, k) + s.subrange(k, s.len() as int)) == xor_all(s),
{
    assert(s.subrange(0, k) + s.subrange(k, s.len() as int) =~= s);  // ◀ R3
}

// R4 · in generic exec code, `T::mix_exec(a, b)` changes the CONTEXT: its ensures ties the exec
// result to the spec value, r == T::mix(a, b). Nothing else about the result is known.
fn r4_mix3<T: Merge>(a: T, b: T, c: T) -> (r: T)
    ensures
        r == T::mix(T::mix(a, b), c),
{
    let mut r = T::mix_exec(a, b);
    // ? assert(r == T::mix(a, b));
    r = T::mix_exec(r, c);  // ◀ R4
    r
}

// R5 · a loop over lo..hi keeps `c == F(v@.subrange(lo, i))`, the fold of the part scanned so
// far (empty at i == lo). To unfold F one element, the verifier needs "the longer part without
// its last element is the shorter part": `=~=` (M037's step, now from lo instead of 0). The bound
// hi <= v.len() is restated, since the requires are not known inside the loop.
fn r5_xor_between(v: &Vec<u8>, lo: usize, hi: usize) -> (c: u8)
    requires
        lo <= hi <= v.len(),
    ensures
        c == xor_all(v@.subrange(lo as int, hi as int)),
{
    let mut c: u8 = 0;
    for i in lo..hi
        invariant
            hi <= v.len(),  // ◀ R5
            c == xor_all(v@.subrange(lo as int, i as int)),  // ◀ R5
    {
        assert(v@.subrange(lo as int, i + 1).drop_last() =~= v@.subrange(lo as int, i as int));  // ◀ R5
        c = c ^ v[i];
    }
    c
}

// R6 · a law in an impl is a proof fn whose GOAL is the trait's ensures, with the impl's spec fn
// bodies unfolded (XorU8: mix is xor of the bytes, blank is 0). For bit operations that goal is a
// bit-vector fact. `assert(F) by (bit_vector);` proves F by bit-blasting, from nothing else in the
// context, and F may mention only plain integer variables: bind the fields to locals first.
#[derive(Clone, Copy)]
struct XorU8(u8);

impl Merge for XorU8 {
    spec fn mix(p: Self, q: Self) -> Self {
        XorU8(p.0 ^ q.0)
    }

    spec fn blank() -> Self {
        XorU8(0)
    }

    proof fn mix_assoc(p: Self, q: Self, s: Self) {
        let (x, y, z) = (p.0, q.0, s.0);
        // ? assert((x ^ y) ^ z == x ^ (y ^ z));
        assert((x ^ y) ^ z == x ^ (y ^ z)) by (bit_vector);  // ◀ R6
    }

    proof fn mix_blank(p: Self) {
        let x = p.0;
        assert(x ^ 0u8 == x) by (bit_vector);  // ◀ R6
    }

    fn mix_exec(p: Self, q: Self) -> (r: Self) {
        XorU8(p.0 ^ q.0)
    }

    fn blank_exec() -> (r: Self) {
        XorU8(0)
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: mixing m copies, then n copies, is mixing the two results.
//   induction on n, the count whose last copy rep peels (R2); base case: mix_blank; step: the
//   claim for n - 1, then regroup once with mix_assoc (R1).
proof fn w1_rep_add<T: Merge>(x: T, m: nat, n: nat)
    ensures
        rep(x, m + n) == T::mix(rep(x, m), rep(x, n)),
    decreases n,
{
    if n == 0 {
        T::mix_blank(rep(x, m));  // ◀ W1
    } else {
        w1_rep_add(x, m, (n - 1) as nat);  // ◀ W1
        T::mix_assoc(rep(x, m), rep(x, (n - 1) as nat), x);  // ◀ W1
    }
}

// W2 · R4 + R5's loop: compute rep(x, n) in exec code. acc starts at blank_exec() and keeps
// acc == rep(x, i) (the copies mixed so far).
fn w2_rep_exec<T: Merge>(x: T, n: u32) -> (r: T)
    ensures
        r == rep(x, n as nat),
{
    let mut acc = T::blank_exec();
    for i in 0..n
        invariant
            acc == rep(x, i as nat),  // ◀ W2
    {
        acc = T::mix_exec(acc, x);
    }
    acc
}

// W3 · W1 + W2 + R4: a lemma called from exec code, inside `proof { … }`, changes the CONTEXT
// there. Compute the two parts separately (W2), state how they glue (W1), then mix them (R4).
fn w3_rep_two_parts<T: Merge>(x: T, m: u32, n: u32) -> (r: T)
    ensures
        r == rep(x, (m + n) as nat),
{
    let p = w2_rep_exec(x, m);
    let q = w2_rep_exec(x, n);
    proof {
        w1_rep_add(x, m as nat, n as nat);  // ◀ W3
    }
    T::mix_exec(p, q)
}

} // verus!
