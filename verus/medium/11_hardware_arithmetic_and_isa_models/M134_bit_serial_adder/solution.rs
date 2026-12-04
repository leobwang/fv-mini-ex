// M134 | Bit-serial adder as a clocked circuit | 15-20 min | clocked-circuit model cycle/run, induction over cycles, bit_vector with a variable shift, struct fields kept out of bit_vector, u64 widening, recombining bridge
// GOAL
//   A bit-serial adder adds two 32-bit words a, b with ONE full adder and a carry flip-flop, one
//   bit per clock cycle, least significant bit first. Its state SerAdd holds the operands a, b,
//   the sum register s, the carry c (0 or 1) and the cycle counter i. Bit i of a word x is
//   (x >> i) & 1, and x << i moves bit 0 up to position i (zeros come in below). cycle(st) is one
//   clock edge: the full adder takes bit i of a, bit i of b and c; its sum bit is ORed into s at
//   position i, its carry is stored in c, and i goes up by 1. run(st, k) is the state after k
//   cycles (run(st, 0) == st), and init(a, b) has s = c = i = 0. low(x, n) is the low n bits of
//   x, widened to u64. Prove that after any n <= 32 cycles, c and s together hold the sum of the
//   low n bits of a and b: s + c * 2^n == low(a, n) + low(b, n), with c * 2^n written (c as u64)
//   << n. At n = 32 this says s + c * 2^32 == a + b: s is the 32-bit sum and c the carry out.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · serial_add_correct
  n is a variable, so neither solver can expand run(init(a, b), n as nat): the ordinary solver
  unfolds it one level, and bit_vector stops with "assert_by_compute exceeded maximum recursion
  depth". Prove a fact that holds after EVERY cycle k <= 32, by induction over k, and use it at
  k = n. The ensures' own equation is too weak to be that fact: it does not say that s is empty
  above bit k or that c is 0 or 1, so a cycle does not keep it.
  1. Write the fact about the two registers (outside the spec) as a spec fn of plain words
     a, b, k: u64, s, c, so the bit-vector solver can use it. With t the sum
     low(a, k) + low(b, k) taken as u64: s holds the low k bits of t, and c is t >> k. A mask
     of k low bits in u64 is ((1u64 << k) - 1u64) as u64.                                     R2
  2. One cycle keeps the fact, for i < 32. That is a bit_vector fact, and the bit-vector solver
     rejects a field of a struct variable (st.s). State it as a lemma over plain u32 words (a, b,
     the old s, c, i, the new s, c) whose requires restate every equation, i < 32 among them.  R2
  3. Induction over cycles: a lemma about run(init(a, b), k) for k: nat, k <= 32, decreasing k.
     It ensures a and b unchanged, i == k, and the fact on the fields s and c at k as u64.
     Step: call it on (k - 1) as nat,                                                         R1
     then the one-cycle lemma with the fields of run(init(a, b), (k - 1) as nat) and its cycle.  R4
     Base k == 0: the masks are 0, a small bit_vector fact.                                   W1
  4. In serial_add_correct: the lemma at n as nat. Copy s and c of run(init(a, b), n as nat)
     into plain names and put the two parts back together with one bit_vector assert of the
     ensures, the fact as its requires.                                                       R3
  Checkpoints. Without the recursive call: "postcondition not satisfied" on the induction
  lemma's ensures, and "precondition not satisfied" at the one-cycle lemma's call. Without the
  one-cycle call, or without the base case's assert: "postcondition not satisfied" on the
  induction lemma's ensures. Without i < 32 in the bit_vector requires: "bitvector assertion not
  satisfied". With the ensures' own equation as the fact: "bitvector assertion not satisfied"
  in the one-cycle lemma. Without the final assert: "postcondition not satisfied" on the
  ensures. With st.s inside a bit_vector assert (let st = run(…)): "unsupported for bit-vector:
  expression conversion …", and nothing verifies. With run(init(a, b), n as nat).s in it:
  "assert_by_compute exceeded maximum recursion depth". Try a checkpoint on a copy of this
  file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
struct SerAdd {
    a: u32,
    b: u32,
    s: u32,
    c: u32,
    i: u32,
}

spec fn cycle(st: SerAdd) -> SerAdd {
    let x = (st.a >> st.i) & 1u32;
    let y = (st.b >> st.i) & 1u32;
    SerAdd {
        a: st.a,
        b: st.b,
        s: st.s | ((x ^ y ^ st.c) << st.i),
        c: (x & y) | (st.c & (x ^ y)),
        i: (st.i + 1) as u32,
    }
}

spec fn run(st: SerAdd, k: nat) -> SerAdd
    decreases k,
{
    if k == 0 { st } else { cycle(run(st, (k - 1) as nat)) }
}

spec fn init(a: u32, b: u32) -> SerAdd {
    SerAdd { a: a, b: b, s: 0, c: 0, i: 0 }
}

spec fn low(x: u32, n: u64) -> u64 {
    (x as u64) & (((1u64 << n) - 1u64) as u64)
}

proof fn serial_add_correct(a: u32, b: u32, n: u64)
    requires
        n <= 32,
    ensures
        run(init(a, b), n as nat).s as u64 + ((run(init(a, b), n as nat).c as u64) << n)
            == low(a, n) + low(b, n),
// END SPEC
{
    run_inv(a, b, n as nat);
    // WHY: bit_vector rejects a field of a struct variable and cannot expand run at a variable
    // cycle count; plain names copied from the fields are safe.
    let s = run(init(a, b), n as nat).s;
    let c = run(init(a, b), n as nat).c;
    assert(s as u64 + ((c as u64) << n) == low(a, n) + low(b, n)) by (bit_vector)
        requires
            fact(a, b, n, s, c);
}

// k ones in the low bits, in u64 so that k = 32 fits. WHY: spec `-` is int; cast back for `&`.
spec fn mask(k: u64) -> u64 {
    ((1u64 << k) - 1u64) as u64
}

// the registers after k cycles, over plain words so bit_vector can use it. WHY: the sum
// t = low(a, k) + low(b, k) is taken in u64, so its bit k (the carry so far) is not lost; and
// s, c are pinned down exactly (s has nothing above bit k, c is one bit), which a cycle keeps.
spec fn fact(a: u32, b: u32, k: u64, s: u32, c: u32) -> bool {
    &&& s as u64 == (low(a, k) + low(b, k)) as u64 & mask(k)
    &&& c as u64 == (low(a, k) + low(b, k)) as u64 >> k
}

// one cycle keeps the fact, over plain words
proof fn step(a: u32, b: u32, s: u32, c: u32, i: u32, s2: u32, c2: u32)
    requires
        i < 32,
        fact(a, b, i as u64, s, c),
        s2 == s | ((((a >> i) & 1u32) ^ ((b >> i) & 1u32) ^ c) << i),
        c2 == (((a >> i) & 1u32) & ((b >> i) & 1u32)) | (c & (((a >> i) & 1u32) ^ ((b >> i) & 1u32))),
    ensures
        fact(a, b, (i + 1) as u64, s2, c2),
{
    // WHY: the solver sees only these requires; i < 32 keeps every shift inside the word.
    assert(fact(a, b, (i + 1) as u64, s2, c2)) by (bit_vector)
        requires
            i < 32,
            fact(a, b, i as u64, s, c),
            s2 == s | ((((a >> i) & 1u32) ^ ((b >> i) & 1u32) ^ c) << i),
            c2 == (((a >> i) & 1u32) & ((b >> i) & 1u32)) | (c & (((a >> i) & 1u32) ^ ((b >> i) & 1u32)));
}

// induction over cycles, the way run recurses
proof fn run_inv(a: u32, b: u32, k: nat)
    requires
        k <= 32,
    ensures
        run(init(a, b), k).a == a,
        run(init(a, b), k).b == b,
        run(init(a, b), k).i == k,
        fact(a, b, k as u64, run(init(a, b), k).s, run(init(a, b), k).c),
    decreases k,
{
    if k == 0 {
        // WHY: the ordinary solver cannot evaluate & and >> even on 0.
        assert(fact(a, b, 0, 0, 0)) by (bit_vector);
    } else {
        run_inv(a, b, (k - 1) as nat);
        // WHY: the ordinary solver unfolds run(init(a, b), k) to cycle(st) and checks step's
        // requires on the fields; step's ensures is then the fact at k.
        let st = run(init(a, b), (k - 1) as nat);
        step(a, b, st.s, st.c, st.i, cycle(st).s, cycle(st).c);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove a fact about the state after every cycle k <= 32 by induction over k, the way run
    recurses (R1, W1), then use it at k = n and put the parts back together (R3).
H2. After k cycles, with t = low(a, k) + low(b, k) taken as u64: s == t's low k bits and
    c == t >> k (plus a, b unchanged, i == k). One cycle keeps it: a lemma over plain u32 words
    whose bit_vector assert restates the old fact, the cycle's equations and i < 32 (R2), called
    with the state's fields (R4). The base case and the final step are bit_vector asserts.
H3. spec fn mask(k: u64) -> u64 { ((1u64 << k) - 1u64) as u64 }
    spec fn fact(a: u32, b: u32, k: u64, s: u32, c: u32) -> bool {
        &&& s as u64 == (low(a, k) + low(b, k)) as u64 & mask(k)
        &&& c as u64 == (low(a, k) + low(b, k)) as u64 >> k
    }
    The induction lemma ensures, with st = run(init(a, b), k): st.a == a, st.b == b, st.i == k,
    fact(a, b, k as u64, st.s, st.c). Its step, with st = run(init(a, b), (k - 1) as nat):
        step(a, b, st.s, st.c, st.i, cycle(st).s, cycle(st).c);
    where step's requires are i < 32, fact(a, b, i as u64, s, c), s2 == s | (… << i), c2 == …,
    and its body is one bit_vector assert of fact(a, b, (i + 1) as u64, s2, c2) with those
    requires. Base: assert(fact(a, b, 0, 0, 0)) by (bit_vector);
    Last: with s, c copied from run(init(a, b), n as nat), assert the ensures by (bit_vector)
    requires fact(a, b, n, s, c);
*/
