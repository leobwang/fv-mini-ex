// M015 | Powers-of-two table | 10-15 min | proof block in a loop, lemma call, by (compute), overflow
// GOAL
//   Build the table t[i] == 2^i for i < n (n <= 64) in a u64 Vec, doubling as you go.
//   The hard part is convincing Verus that `p * 2` never overflows.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · pow2_table
  1. Start: an empty Vec t, the next power p: u64 = 1 and a counter i: usize = 0, then one
     `while i < n` loop with `decreases n - i` (Verus requires a decreases clause on a while loop).
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R2):
       i <= n, n <= 64                       restated; with i + 1 < n it gives i <= 62          R2
       t.len() == i                          where the next push lands                          R1
       every entry pushed so far is right:   forall|j: int| 0 <= j < i ==> t[j] == …            R1
         (the second postcondition, with the bound n replaced by i)
       p is the next power, but only while another entry is still needed:  i < n ==> p == …    R3
  3. In the body: push p (R1). Then, only if another entry is still needed (i + 1 < n), double
     p. Before `p = p * 2` show p <= 2^62 in a proof block: a call of lemma_pow2_mono bounds
     pow2(i) by pow2(62) (R4), and `by (compute)` gives the value of pow2(62) (R5), as in W1.
     Then i += 1.
  4. After the loop the invariants at i == n are the postconditions: nothing more to add.
  Checkpoints. Without the lemma call, or without the `by (compute)` assert: "possible
  arithmetic underflow/overflow" on `p = p * 2`. Without the i + 1 < n guard (doubling on every
  pass), or without n <= 64 in the invariant: "precondition not satisfied" on the lemma call (it
  needs i <= 62). With p == pow2(i as nat) instead of the conditional R3 invariant: "invariant
  not satisfied at end of loop body" on that invariant. Without `decreases`: "loop must have a
  decreases clause".
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
    decreases b,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}

fn pow2_table(n: usize) -> (t: Vec<u64>)
    requires n <= 64,
    ensures
        t.len() == n,
        forall|i: int| 0 <= i < n ==> t[i] == pow2(i as nat),
// END SPEC
{
    let mut t: Vec<u64> = Vec::new();
    let mut p: u64 = 1;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n <= 64,
            t.len() == i,
            i < n ==> p == pow2(i as nat),
            forall|j: int| 0 <= j < i ==> t[j] == pow2(j as nat),
        decreases n - i,
    {
        t.push(p);
        if i + 1 < n {
            proof {
                // WHY: i <= 62 here, so 2 * pow2(i) <= 2^63 fits in u64.
                lemma_pow2_mono(i as nat, 62);
                assert(pow2(62) == 0x4000_0000_0000_0000) by (compute);
            }
            p = p * 2;
        }
        i += 1;
    }
    t
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep p == pow2(i) and push p each round (R1). Only double p when another entry is still
    needed (R3); otherwise the last doubling (2^63 * 2) would overflow.
H2. Invariants: the length and the entries pushed so far (R1), n <= 64 restated (R2), and the
    conditional i < n ==> p == pow2(i) (R3). Before `p = p * 2` you need p <= 2^62: get it from
    lemma_pow2_mono (R4) plus the concrete value of pow2(62), computed with `by (compute)` (R5),
    the two combined as in W1.
H3. invariant  i <= n, n <= 64, t.len() == i, i < n ==> p == pow2(i as nat),
               forall|j: int| 0 <= j < i ==> t[j] == pow2(j as nat)
    and before doubling:  proof { lemma_pow2_mono(i as nat, 62);
                                  assert(pow2(62) == 0x4000_0000_0000_0000) by (compute); }
*/
