// M134 | Bit-serial adder as a clocked circuit | 15-20 min | clocked-circuit model cycle/run, induction over cycles, held state, bit_vector with a variable shift, struct fields copied to plain names, u64 widening, recombining bridge
// GOAL
//   A bit-serial adder adds two words a, b: u32 with ONE full adder and a carry flip-flop, one
//   bit per clock cycle, least significant bit first, for a width w <= 32 set at reset. Its state
//   SerAdd holds a, b, w, the sum register s, the carry c (0 or 1) and the bit counter i. Bit i
//   of a word x is (x >> i) & 1, and x << i moves every bit of x up i places (zeros come in
//   below, bits past the top are lost). cycle(st) is one clock edge: while i < w, the full adder
//   takes bit i of a, bit i of b and c, its sum bit is ORed into s at position i, its carry is
//   stored in c, and i goes up by 1; once i == w the state holds. run(st, k) is the state after
//   k cycles (run(st, 0) == st), and init(a, b, w) has s = c = i = 0. low(x, m) is the low m
//   bits of x, widened to u64. Prove that after ANY number n of cycles, i == min(n, w) (written
//   if n < w { n } else { w }) and s, c hold the sum of the bits added so far:
//   s + c * 2^i == low(a, i) + low(b, i), with c * 2^i written (c as u64) << i. For w = 32 and
//   n >= 32 this says s + c * 2^32 == a + b: s is the 32-bit sum and c the carry out.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · serial_add_correct
  n and w are variables, so neither solver can expand run(init(a, b, w), n): the ordinary
  solver unfolds it one level, and the bit-vector solver stops (see Traps in the cheatsheet).
  Prove a fact that holds after EVERY cycle k, by induction over k, and use it at k = n. The
  ensures' own equation is too weak to be that fact: it does not say that s is empty above
  bit i or that c is one bit, so a cycle does not keep it.
  1. The fact about the registers (outside the spec): a spec fn over plain words
     a, b: u32, i: u64, s, c: u32, so the bit-vector solver can use it. With t the sum
     low(a, i) + low(b, i) taken as u64, it says exactly what s is (the low i bits of t) and
     what c is (the rest of t, above bit i). A mask of i low bits lives in u64.             R2
  2. Induction over cycles: a lemma about run(init(a, b, w), k) for k: nat, w <= 32,
     decreases k. It ensures that a, b and w are unchanged, that i is
     (if k < w { k } else { w as nat }), and the fact at that i on the fields s and c.
     Base k == 0: the masks are 0, a small bit_vector fact.                                 W1
     Step: the lemma at (k - 1) as nat,                                                     R1
     then copy s, c and i of run(init(a, b, w), (k - 1) as nat) into plain names.           R4
     If i < w: one bit_vector assert of the fact at (i + 1) as u64 for the cycle's new s and
     c, written in those names; its requires restate i < 32, each bit read
     (x == (a >> i) & 1u32) and the old fact. Otherwise the state holds: nothing to add.    R2
  3. In serial_add_correct: the lemma at n, copy s, c and i again, and put the parts back
     together with one bit_vector assert of the ensures' equation, the fact as its requires. R3
  Checkpoints. Without the recursive call: "postcondition not satisfied" on the induction
  lemma's ensures, and "requires not satisfied" on the old fact in the step's bit_vector
  requires. Without the step's bit_vector assert, or without the base case's: "postcondition
  not satisfied" on the induction lemma's ensures. Without i < 32, or without a bit read, in
  the step's requires: "bitvector assertion not satisfied". Without the test i < w:
  "requires not satisfied" on i < 32 (at i == w == 32 it is false). Without w unchanged in the
  lemma's ensures: "postcondition not satisfied" on its i clause. With the ensures' own
  equation as the fact: "bitvector assertion not satisfied" at the step. Without the final
  assert: "postcondition not satisfied" on the ensures. With st.s inside a bit_vector assert:
  "unsupported for bit-vector: expression conversion …", and nothing verifies. With
  run(init(a, b, w), n).s inside it: "assert_by_compute exceeded maximum recursion depth".
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
struct SerAdd {
    a: u32,
    b: u32,
    w: u32,
    s: u32,
    c: u32,
    i: u32,
}

spec fn cycle(st: SerAdd) -> SerAdd {
    if st.i < st.w {
        let x = (st.a >> st.i) & 1u32;
        let y = (st.b >> st.i) & 1u32;
        SerAdd {
            a: st.a,
            b: st.b,
            w: st.w,
            s: st.s | ((x ^ y ^ st.c) << st.i),
            c: (x & y) | (st.c & (x ^ y)),
            i: (st.i + 1) as u32,
        }
    } else {
        st
    }
}

spec fn run(st: SerAdd, k: nat) -> SerAdd
    decreases k,
{
    if k == 0 { st } else { cycle(run(st, (k - 1) as nat)) }
}

spec fn init(a: u32, b: u32, w: u32) -> SerAdd {
    SerAdd { a: a, b: b, w: w, s: 0, c: 0, i: 0 }
}

spec fn low(x: u32, n: u64) -> u64 {
    (x as u64) & (((1u64 << n) - 1u64) as u64)
}

proof fn serial_add_correct(a: u32, b: u32, w: u32, n: nat)
    requires
        w <= 32,
    ensures
        ({
            let st = run(init(a, b, w), n);
            &&& st.i == (if n < w { n } else { w as nat })
            &&& st.s as u64 + ((st.c as u64) << st.i) == low(a, st.i as u64) + low(b, st.i as u64)
        }),
// END SPEC
{
    run_inv(a, b, w, n);
    // WHY: bit_vector rejects a field of a struct variable; plain names copied from it are safe.
    let st = run(init(a, b, w), n);
    let (s, c, i) = (st.s, st.c, st.i);
    assert(s as u64 + ((c as u64) << i) == low(a, i as u64) + low(b, i as u64)) by (bit_vector)
        requires fact(a, b, i as u64, s, c);
}

// the registers after i bits, over plain words. WHY: t = low(a, i) + low(b, i) is taken in
// u64 so its carry bit survives, and s, c are pinned down exactly, which a cycle keeps.
spec fn fact(a: u32, b: u32, i: u64, s: u32, c: u32) -> bool {
    &&& s as u64 == (low(a, i) + low(b, i)) as u64 & (((1u64 << i) - 1u64) as u64)
    &&& c as u64 == (low(a, i) + low(b, i)) as u64 >> i
}

// induction over cycles, the way run recurses
proof fn run_inv(a: u32, b: u32, w: u32, k: nat)
    requires w <= 32,
    ensures
        ({
            let st = run(init(a, b, w), k);
            &&& st.a == a && st.b == b && st.w == w
            &&& st.i == (if k < w { k } else { w as nat })
            &&& fact(a, b, st.i as u64, st.s, st.c)
        }),
    decreases k,
{
    if k == 0 {
        // WHY: the ordinary solver cannot evaluate & and >> even on 0.
        assert(fact(a, b, 0, 0, 0)) by (bit_vector);
    } else {
        run_inv(a, b, w, (k - 1) as nat);
        let st = run(init(a, b, w), (k - 1) as nat);
        let (s, c, i) = (st.s, st.c, st.i);
        let (x, y) = ((a >> i) & 1u32, (b >> i) & 1u32);
        if i < w {
            // WHY: the bit-vector solver sees only these requires, in plain names (not what
            // x, y or s stand for); i < 32 keeps every shift inside the word.
            assert(fact(a, b, (i + 1) as u64, s | ((x ^ y ^ c) << i), (x & y) | (c & (x ^ y))))
                by (bit_vector)
                requires i < 32, x == (a >> i) & 1u32, y == (b >> i) & 1u32,
                    fact(a, b, i as u64, s, c);
        }
        // WHY: once i == w, cycle returns the state unchanged and the hypothesis is the fact.
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove a fact about the state after every cycle k by induction over k, the way run recurses
    (R1, W1), then use it at k = n and put the parts back together (R3).
H2. At the state's own i, with t = (low(a, i) + low(b, i)) as u64: s == t's low i bits and
    c == t >> i; plus a, b, w unchanged and i == (if k < w { k } else { w as nat }). One active
    cycle keeps it: a bit_vector assert over plain names copied from the fields (R4) that
    restates the old fact, the bit reads and i < 32 (R2). A held cycle needs nothing. The base
    case and the final step are bit_vector asserts too.
H3. spec fn fact(a: u32, b: u32, i: u64, s: u32, c: u32) -> bool {
        &&& s as u64 == (low(a, i) + low(b, i)) as u64 & (((1u64 << i) - 1u64) as u64)
        &&& c as u64 == (low(a, i) + low(b, i)) as u64 >> i
    }
    Step, with (s, c, i) the fields of run(init(a, b, w), (k - 1) as nat) and the bit reads
    x == (a >> i) & 1u32, y == (b >> i) & 1u32, when i < w:
        assert(fact(a, b, (i + 1) as u64, s | ((x ^ y ^ c) << i), (x & y) | (c & (x ^ y))))
            by (bit_vector) requires i < 32, x == …, y == …, fact(a, b, i as u64, s, c);
    Base: assert(fact(a, b, 0, 0, 0)) by (bit_vector);
    Last: with s, c, i copied from run(init(a, b, w), n), assert the ensures' equation
    by (bit_vector) requires fact(a, b, i as u64, s, c);
*/
