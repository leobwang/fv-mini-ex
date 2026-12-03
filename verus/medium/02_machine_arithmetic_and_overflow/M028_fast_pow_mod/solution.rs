// M028 | Fast modular exponentiation | 15-20 min | squaring loop, pow spec, vstd mod lemmas [R11]
// GOAL
//   Compute b^e mod m in O(log e) multiplications by repeated squaring. Since m <= 2^32 - 1,
//   every product of two values reduced mod m (below m) fits in u64 (Verus adaptation of R11:
//   overflow stays honest).
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

/* SKELETON · pow_mod
  Two helper lemmas come first (write them after pow_mod, outside the spec region). Both go by
  induction on k: the body calls the lemma itself at k - 1 when k > 0 (R1).
  1. lemma_pow_square: pow(x * x, k) == pow(x, 2 * k). After the hypothesis, pow(x, 2 * k) must
     unfold twice, to x * (x * pow(x, 2 * k - 2)): the verifier does the first level, an assert
     of the second level does the rest (R2). Then regroup x * (x * …) as (x * x) * … with one
     nonlinear_arith assert (R3). W1 is the same kind of induction step on another spec fn.
  2. lemma_pow_mod_noop: pow(x % m, k) % m == pow(x, k) % m, for m > 0. After the hypothesis, a
     chain of noop calls (R4) moves `% m` off x % m and through the product with pow(…, k - 1).
  Then pow_mod itself:
  3. r = 1, base = b % m, k = e. Before the loop, call lemma_pow_mod_noop at (b, e, m): the
     congruence invariant then holds on entry (W2 makes its invariant true on entry the same way).
  4. One loop, while k > 0 with decreases k, halving k each pass (R5). Invariants:
       1 < m <= 0xFFFF_FFFF            restated from `requires` (inside a loop they are not known)
       r < m, base < m                  bounds, so r * base and base * base fit in u64       R6
       r * base^k ≡ b^e  (mod m)        done (r) times what is left (base^k): R5's shape
                                        (the exact formula is H3)
  5. At the top of the body name the current values, `let ghost (r0, base0, k0) = (…);` and
     `let ghost m0 = m as int;`, so the proof after the update can still mention them. Prove
     r0 * base0 < m0 * m0, base0 * base0 < m0 * m0 and m0 * m0 <= 0xFFFF_FFFF * 0xFFFF_FFFF (R6).
  6. Update: if k is odd, r = r * base % m; then base = base * base % m; k = k / 2.
  7. Keep the congruence, with q = k0 / 2 and rr = r0 * base0 (k0 odd) or r0 (k0 even). First the
     exact identity r0 * base0^k0 == rr * (base0 * base0)^q: lemma_pow_square at (base0, q), plus
     one nonlinear_arith assert in the odd case (R3). Then move `% m` in and out: noop calls (R4)
     and lemma_pow_mod_noop at (base0 * base0, q, m).
  8. After the loop k == 0 and pow(base, 0) == 1, so the invariant says r % m == b^e % m. Since
     r < m, lemma_small_mod turns r % m into r (R7).
  Checkpoints. Without the call before the loop: "invariant not satisfied before loop" on the
  congruence. Without the R6 assert r0 * base0 < m0 * m0 (base0 * base0 < m0 * m0): "possible
  arithmetic underflow/overflow" on `r * base` (`base * base`); without the m0 * m0 bound, on both.
  Without the lemma_pow_square call: "invariant not satisfied at end of loop body" on the
  congruence, plus "requires not satisfied" on `p == pow(base0, 2 * q)` in the odd case's R3
  assert. Without that R3 assert, any noop call or the lemma_pow_mod_noop call after the update:
  "invariant not satisfied at end of loop body" on the congruence. Without the R7 call after the
  loop: "postcondition not satisfied". In the helper lemmas, without the recursive call, the R2
  assert, the R3 assert or any R4 call: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn pow(x: int, k: nat) -> int
    decreases k,
{
    if k == 0 { 1 } else { x * pow(x, (k - 1) as nat) }
}

fn pow_mod(b: u64, e: u64, m: u64) -> (r: u64)
    requires 1 < m <= 0xFFFF_FFFF,
    ensures r == pow(b as int, e as nat) % (m as int),
// END SPEC
{
    let mut r: u64 = 1;
    let mut base: u64 = b % m;
    let mut k: u64 = e;
    proof { lemma_pow_mod_noop(b as int, e as nat, m as int); }
    while k > 0
        invariant
            1 < m <= 0xFFFF_FFFF,
            r < m,
            base < m,
            (r * pow(base as int, k as nat)) % (m as int) == pow(b as int, e as nat) % (m as int),
        decreases k,
    {
        let ghost (r0, base0, k0) = (r as int, base as int, k as nat);
        let ghost q = (k0 / 2) as nat;
        let ghost m0 = m as int;
        proof {
            lemma_pow_square(base0, q);
            assert(r0 * base0 < m0 * m0) by (nonlinear_arith) requires 0 <= r0 < m0, 0 <= base0 < m0;
            assert(base0 * base0 < m0 * m0) by (nonlinear_arith) requires 0 <= base0 < m0;
            assert(m0 * m0 <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires 0 < m0 <= 0xFFFF_FFFF;
        }
        if k % 2 == 1 {
            r = r * base % m;
        }
        base = base * base % m;
        k = k / 2;
        proof {
            // WHY: first an exact identity r0 * base0^k0 == rr * (base0*base0)^q, then move `% m` around.
            let p = pow(base0 * base0, q);
            let rr: int = if k0 % 2 == 1 { r0 * base0 } else { r0 };
            if k0 % 2 == 1 {
                assert(r0 * pow(base0, k0) == rr * p) by (nonlinear_arith)
                    requires pow(base0, k0) == base0 * pow(base0, 2 * q), p == pow(base0, 2 * q), rr == r0 * base0;
            }
            lemma_mul_mod_noop_left(rr, pow(base as int, q), m0);
            lemma_mul_mod_noop_right(rr, pow(base as int, q), m0);
            lemma_pow_mod_noop(base0 * base0, q, m0);
            lemma_mul_mod_noop_right(rr, p, m0);
        }
    }
    proof { lemma_small_mod(r as nat, m as nat); }
    r
}

proof fn lemma_pow_square(x: int, k: nat)
    ensures pow(x * x, k) == pow(x, 2 * k),
    decreases k,
{
    if k > 0 {
        lemma_pow_square(x, (k - 1) as nat);
        assert(pow(x, (2 * k - 1) as nat) == x * pow(x, (2 * k - 2) as nat));
        assert(x * (x * pow(x, (2 * k - 2) as nat)) == (x * x) * pow(x, (2 * k - 2) as nat))
            by (nonlinear_arith);
    }
}

proof fn lemma_pow_mod_noop(x: int, k: nat, m: int)
    requires m > 0,
    ensures pow(x % m, k) % m == pow(x, k) % m,
    decreases k,
{
    if k > 0 {
        lemma_pow_mod_noop(x, (k - 1) as nat, m);
        let a = pow(x % m, (k - 1) as nat);
        let b = pow(x, (k - 1) as nat);
        // (x%m * a) % m == (x * a) % m == (x * (a % m)) % m == (x * (b % m)) % m == (x * b) % m
        lemma_mul_mod_noop_left(x, a, m);
        lemma_mul_mod_noop_right(x, a, m);
        lemma_mul_mod_noop_right(x, b, m);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Loop on k = e, e/2, e/4, ... (R5); keep r and base reduced mod m, so every product of two
    of them fits in u64 (R6). The invariant says r * base^k is congruent (mod m) to the answer.
H2. Two helper lemmas by induction on k (R1): pow(x*x, k) == pow(x, 2k), regrouping with a
    nonlinear_arith assert (R3, as in W1); and pow(x % m, k) % m == pow(x, k) % m, with the
    mul_mod_noop lemmas (R4). In the loop, show r*base^k == rr * (base*base)^(k/2) exactly
    (rr = r*base if k odd, else r), then move the `% m` reductions in and out with the noop
    lemmas. After the loop, lemma_small_mod (R7). Products stay < m*m <= (2^32-1)^2.
H3. invariant 1 < m <= 0xFFFF_FFFF, r < m, base < m,
        (r * pow(base as int, k as nat)) % (m as int) == pow(b as int, e as nat) % (m as int),
    proof fn lemma_pow_mod_noop(x: int, k: nat, m: int) requires m > 0
        ensures pow(x % m, k) % m == pow(x, k) % m decreases k
*/
