/* Guide for H071 (Kogge-Stone adder at any width).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors) shows
    which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/11_hardware_arithmetic_and_isa_models/H071_parallel_prefix_adder/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H071` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no adders, no carries, no
generate/propagate pairs).
Assumed: Verus basics (spec fn, proof fn with requires/ensures, Seq with s[i], s.len(),
s.drop_first(), s.subrange(lo, hi) and s + t, if/else in proofs), and M132: induction by a proof fn
that calls itself, seq![x] + s, by (nonlinear_arith).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// p2(n) = 2^n.
pub open spec fn p2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * p2((n - 1) as nat) }
}

// lift(x, k): k levels, each adding 1 to every node. Level k is a Seq::new built on level k - 1.
pub open spec fn lift(x: Seq<int>, k: nat) -> Seq<int>
    decreases k,
{
    if k == 0 {
        x
    } else {
        let y = lift(x, (k - 1) as nat);
        Seq::new(y.len(), |i: int| y[i] + 1)
    }
}

// any(s): is some bit of s true? It peels off the FIRST element.
pub open spec fn any(s: Seq<bool>) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { s[0] || any(s.drop_first()) }
}

// neg(s): every bit of s negated.
pub open spec fn neg(s: Seq<bool>) -> Seq<bool> {
    Seq::new(s.len(), |i: int| !s[i])
}

// total(s): the sum of the entries of s, first element peeled off.
pub open spec fn total(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] + total(s.drop_first()) }
}

// width(n, k): n nodes, all 1 at level 0. Level k adds to node i the node p2(k - 1) places below
// it, where there is one. So node i counts the nodes it has gathered.
pub open spec fn width(n: nat, k: nat) -> Seq<int>
    decreases k,
{
    if k == 0 {
        Seq::new(n, |i: int| 1)
    } else {
        let y = width(n, (k - 1) as nat);
        let d = p2((k - 1) as nat);
        Seq::new(y.len(), |i: int| if i >= d { y[i] + y[i - d] } else { y[i] })
    }
}

// seen(s, f): bit i says whether f, or some bit of s below position i, is true. Built front to
// back, the flag passed on growing as bits are read.
pub open spec fn seen(s: Seq<bool>, f: bool) -> Seq<bool>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else { seq![f] + seen(s.drop_first(), f || s[0]) }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself at `(k - 1) as nat` is an induction on the level number k.
// lift(x, k) unfolds one level by itself, to a Seq::new whose length is lift(x, k - 1)'s; the
// call `r1_lift_len(x, (k - 1) as nat);` changes the CONTEXT: it adds that length (the
// hypothesis). `decreases k` makes the call's argument smaller, which `if k > 0` gives.
proof fn r1_lift_len(x: Seq<int>, k: nat)
    ensures
        lift(x, k).len() == x.len(),
    decreases k,
{
    if k > 0 {
        // ? assert(lift(x, k).len() == lift(x, (k - 1) as nat).len());
        r1_lift_len(x, (k - 1) as nat);  // ◀ R1
    }
}

// R2 · `assert((s + t).drop_first() =~= s.drop_first() + t);` changes the CONTEXT. To unfold any
// on s + t (t after s), the verifier needs "drop the first element of s + t and you get the rest
// of s, then t". It does not see that by itself; `=~=` compares element by element. With the
// hypothesis for s.drop_first() (an induction on s, t fixed) this gives any of a concatenation.
proof fn r2_any_concat(s: Seq<bool>, t: Seq<bool>)
    ensures
        any(s + t) == (any(s) || any(t)),
    decreases s.len(),
{
    if s.len() > 0 {
        r2_any_concat(s.drop_first(), t);  // ◀ R2
        assert((s + t).drop_first() =~= s.drop_first() + t);  // ◀ R2
    }
}

// R3 · `assert(!any(w.drop_first()));` changes the CONTEXT: it MENTIONS a call that an unfolding
// produced. any(w) unfolds one level by itself, to w[0] || any(w.drop_first()), but that new call
// stays folded until a line mentions it, even though w.drop_first() is empty here. Mentioned, it
// unfolds too (to false).
proof fn r3_one(x: Seq<bool>, i: int)
    requires
        0 <= i < x.len(),
    ensures
        any(x.subrange(i, i + 1)) == x[i],
{
    // ? assert(x.subrange(i, i + 1)[0] == x[i]);
    // ? assert(x.subrange(i, i + 1).drop_first().len() == 0);
    assert(!any(x.subrange(i, i + 1).drop_first()));  // ◀ R3
}

// R4 · reading Seq::new(m, f) at i gives f(i) only where 0 <= i < m is known. Node i of
// lift(x, k) is read from a Seq::new of length lift(x, k - 1).len(), so the length lemma (R1) at
// k - 1 changes the CONTEXT first: then the unfolding reaches node i of level k - 1, and the
// hypothesis at the same i finishes.
proof fn r4_lift_at(x: Seq<int>, k: nat, i: int)
    requires
        0 <= i < x.len(),
    ensures
        lift(x, k)[i] == x[i] + k,
    decreases k,
{
    if k > 0 {
        // ? assert(lift(x, k)[i] == lift(x, (k - 1) as nat)[i] + 1);
        r1_lift_len(x, (k - 1) as nat);  // ◀ R4
        r4_lift_at(x, (k - 1) as nat, i);  // ◀ R4
    }
}

// R5 · to use R2 on a window x.subrange(lo, hi), call it on the two pieces and say that the
// window IS their concatenation: `assert(x.subrange(lo, hi) =~= x.subrange(lo, mid) +
// x.subrange(mid, hi));` changes the CONTEXT. R2's ensures speak of any(piece1 + piece2), and
// without the =~= the verifier does not match that to any(x.subrange(lo, hi)).
proof fn r5_split(x: Seq<bool>, lo: int, mid: int, hi: int)
    requires
        0 <= lo <= mid <= hi <= x.len(),
    ensures
        any(x.subrange(lo, hi)) == (any(x.subrange(lo, mid)) || any(x.subrange(mid, hi))),
{
    r2_any_concat(x.subrange(lo, mid), x.subrange(mid, hi));  // ◀ R5
    assert(x.subrange(lo, hi) =~= x.subrange(lo, mid) + x.subrange(mid, hi));  // ◀ R5
}

// R6 · `assert forall|i: int| 0 <= i < m implies P(i) by { lemma(i); }` changes the CONTEXT: it
// proves P(i) for an arbitrary i, with a lemma called AT that i inside the block, and then the
// forall is known. Two sequences with the same length and equal entries are then equal, but a
// fact about a function of them (total(..), val(..)) needs that equality asserted with =~= first.
proof fn r6_lift_total(x: Seq<int>, k: nat)
    ensures
        total(lift(x, k)) == total(Seq::new(x.len(), |i: int| x[i] + k)),
{
    r1_lift_len(x, k);  // ◀ R6
    assert forall|i: int| 0 <= i < x.len() implies lift(x, k)[i] == x[i] + k by {
        r4_lift_at(x, k, i);  // ◀ R6
    }
    assert(lift(x, k) =~= Seq::new(x.len(), |i: int| x[i] + k));  // ◀ R6
}

// R7 · `assert(neg(s).drop_first() =~= neg(s.drop_first()));` changes the CONTEXT. neg builds a
// new sequence with Seq::new, so "neg of the tail" and "the tail of neg" are two different terms
// for the verifier until =~= compares them element by element. Then the unfolding of any on
// neg(s) reaches any(neg(s.drop_first())).
proof fn r7_neg_tail(s: Seq<bool>)
    requires
        s.len() > 0,
    ensures
        any(neg(s)) == (!s[0] || any(neg(s.drop_first()))),
{
    // ? assert(neg(s)[0] == !s[0]);
    assert(neg(s).drop_first() =~= neg(s.drop_first()));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R4, with offsets that double: after k levels node i of width(n, k) has gathered
// min(i + 1, 2^k) nodes. An induction on k. width's length (R1's shape) comes first, so node i of
// level k - 1 can be read (R4). Node i combines two nodes of level k - 1 where i >= d = p2(k - 1):
// the hypothesis is then needed at i AND at i - d. p2(k) == 2 * p2(k - 1) is known by itself.
proof fn w1_len(n: nat, k: nat)
    ensures
        width(n, k).len() == n,
    decreases k,
{
    if k > 0 {
        w1_len(n, (k - 1) as nat);  // ◀ W1
    }
}

proof fn w1_width(n: nat, k: nat, i: int)
    requires
        0 <= i < n,
    ensures
        width(n, k)[i] == if i + 1 <= p2(k) { i + 1 } else { p2(k) as int },
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        let d = p2(k1);
        // ? assert(p2(k) == 2 * d);
        w1_len(n, k1);  // ◀ W1
        w1_width(n, k1, i);  // ◀ W1
        if i >= d {
            w1_width(n, k1, i - d);  // ◀ W1
        }
    }
}

// W2 · R6 + R2's idea on a window: bit i of seen(s, f) is f || any(s.subrange(0, i)). An
// induction on s in which the flag changes: seen passes f || s[0] to the tail, so the hypothesis
// is called with THAT flag. The bit clause is a forall, proved per bit (R6). For i > 0, bit i is
// the tail's bit i - 1, and the window [0, i) of s, without its first element, is the window
// [0, i - 1) of the tail: say so with =~=.
proof fn w2_seen(s: Seq<bool>, f: bool)
    ensures
        seen(s, f).len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] seen(s, f)[i] == (f || any(s.subrange(0, i))),
    decreases s.len(),
{
    if s.len() > 0 {
        w2_seen(s.drop_first(), f || s[0]);  // ◀ W2
        assert forall|i: int| 0 <= i < s.len() implies #[trigger] seen(s, f)[i] == (f || any(s.subrange(0, i))) by {
            if i > 0 {
                assert(s.subrange(0, i).drop_first() =~= s.drop_first().subrange(0, i - 1));  // ◀ W2
            }
        }
    }
}

} // verus!
