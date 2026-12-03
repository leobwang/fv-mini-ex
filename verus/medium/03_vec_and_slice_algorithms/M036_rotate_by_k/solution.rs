// M036 | Rotate by k | 15-20 min | % indexing, usize vs int, vstd div_mod lemmas
// GOAL
//   Return the left rotation of v by k: r[i] == v[(i + k) % n], where n = v.len() > 0.
//   k may be huge (any usize), so compute indices without overflowing.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

/* SKELETON · rotate
  1. n = v.len() and s = k % n. Exec `%` on usize cannot overflow, and the verifier knows s < n
     by itself. From here on k appears only in proofs, never in exec arithmetic.               R2
  2. A new Vec r and one loop: for i in 0..n.                                                  R6
  3. Invariants. Values computed before the loop are forgotten inside it, so restate them (R5):
       n == v.len(), s == k % n                    restated from before the loop               R5
       r.len() == i                                where the next push lands                   R6
       every entry pushed so far is right:  forall|j: int| 0 <= j < i ==> r[j] == …            R6
         (the second postcondition, with the bound v.len() replaced by i)
  4. In the body: idx, the slot (i + s) % n, computed so that no intermediate passes the usize
     range: compare i with n - s first, compute i + s only on the branch where i < n - s
     guarantees it fits, subtract on the other; never compute i + k.                           R4
  5. A proof block showing idx == (i + k) % n: replace k by s inside the remainder (R2), then
     per branch: i + s is already below n (R1); or i + s - n is one lap less (R3, then R1).
  6. Push v[idx]. After the loop the invariants at i = n are the postconditions.                R6
  Checkpoints. Without the R2 call, or any R1 or R3 call: "invariant not satisfied at end of loop
  body" on the entries invariant. Without the restated s == k % n: the same error, and
  "possible arithmetic underflow/overflow" on n - s. Without the restated n == v.len():
  "precondition not satisfied" at v[idx]. With idx = (i + s) % n or (i + k) % n: "possible arithmetic underflow/overflow".
*/
// BEGIN SPEC
fn rotate(v: &Vec<u64>, k: usize) -> (r: Vec<u64>)
    requires v.len() > 0,
    ensures
        r.len() == v.len(),
        forall|i: int| 0 <= i < v.len() ==> r[i] == v[(i + k) % (v.len() as int)],
// END SPEC
{
    let n = v.len();
    let s = k % n;
    let mut r: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            n == v.len(),
            s == k % n,
            r.len() == i,
            forall|j: int| 0 <= j < i ==> r[j] == v[(j + k) % (n as int)],
    {
        // WHY: i + s may not fit in usize, so branch on i < n - s instead of computing it.
        let idx = if i < n - s { i + s } else { i - (n - s) };
        proof {
            lemma_add_mod_noop_right(i as int, k as int, n as int);
            if i < n - s {
                lemma_small_mod((i + s) as nat, n as nat);
            } else {
                lemma_mod_sub_multiples_vanish(i + s, n as int);
                lemma_small_mod((i + s - n) as nat, n as nat);
            }
        }
        r.push(v[idx]);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Let s = k % n (R2). Then (i + k) % n == (i + s) % n, and since i, s < n, that is either i + s
    or i + s - n (R1, R3). Compute it with a branch on i < n - s, adding i + s only where that
    guarantees it fits; never compute `i + k` (R4).
H2. Exec: idx = if i < n - s { i + s } else { i - (n - s) } never overflows (R4; W1's p + (m - d)).
    Proof, in W1's shape: one R2 call replaces k by k % n inside the mod, then per branch R1, or
    R3 then R1. Invariants: n == v.len() and s == k % n restated (R5); r.len() == i and every
    pushed entry right (R6).
H3. proof { lemma_add_mod_noop_right(i as int, k as int, n as int);
            if i < n - s { lemma_small_mod((i + s) as nat, n as nat); }
            else { lemma_mod_sub_multiples_vanish(i + s, n as int);
                   lemma_small_mod((i + s - n) as nat, n as nat); } }
    invariant n == v.len(), s == k % n, r.len() == i,
        forall|j: int| 0 <= j < i ==> r[j] == v[(j + k) % (n as int)],
*/
