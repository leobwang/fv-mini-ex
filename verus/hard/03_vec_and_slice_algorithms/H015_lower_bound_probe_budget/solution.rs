// H015 | Lower-bound search within a probe budget | 30-50 min | Tracked<&mut T> budget, module privacy, closed spec fn, halving recursion, induction lemma, partition-point window
// GOAL
//   M043's lower bound again, but the array can only be read through a paid probe. The module
//   oracle hides a SortedArray a: a.view() is its contents (a Seq<u64>), a.len() its length,
//   and a.probe(i, Tracked(p)) returns a.view()[i] and spends one unit of the probe budget p.
//   p is a Probes token passed as Tracked<&mut Probes>: a ghost argument that only the verifier
//   sees, with p.left() units left. old(p) is p at the call, final(p) at the return. Outside
//   oracle no code can read a's field, look inside view() or left(), or make or refill a budget.
//   probes_needed(n) is 0 for n == 0 and 1 + probes_needed(n / 2) otherwise: the number of
//   binary digits of n. sorted(t) says t never goes down (t[i] <= t[j] whenever i < j). Given
//   probes_needed(n) probes for n = a.view().len(), return the r of M043: every entry left of
//   r is < key and every entry from r on is >= key. A binary search that probes the middle,
//   mid = lo + (hi - lo) / 2, fits the budget; a linear scan runs out once n >= 3.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.
//   Checkpoint experiments edit this file in place. To try one on a copy instead, run
//   `tools/guide_sync.py --verify FILE` (tools/check-file rejects a copy as "not a problem file").

use vstd::prelude::*;

verus! {

/* SKELETON · lower_bound
  1. Read the contract. a.view() and p.left() are closed spec fns of the module oracle: outside
     it they are only names, and every fact about them comes from the ensures of a.len() and
     a.probe(..) (R1). `requires` uses a bare p (the budget on entry); after each
     a.probe(mid, Tracked(p)), p.left() is one smaller (R2).                                R1 R2
  2. M043's bisection: n = a.len(), a window lo = 0, hi = n, one loop `while lo < hi` with
     `decreases hi - lo`. Each pass probes mid = lo + (hi - lo) / 2 once. Below key: lo = mid + 1;
     otherwise hi = mid.
  3. Invariants. Inside the loop the `requires` and the fact n == a.view().len() are not known:
       clause                                  gloss                                       tag
       n == a.view().len()                     the length, from a.len()'s ensures          R1
       sorted(a.view())                        restated from `requires`                    M043
       lo <= hi <= n                           the window lies inside the array            M043
       forall|i: int| 0 <= i < lo ==> …        everything left of lo is < key              M043
       forall|i: int| hi <= i < n ==> …        everything from hi on is >= key             M043
       ★ the budget covers the window: p.left() is at least probes_needed of the window's
         size                                                                              R3 W1
     ★ = the creative part. The probe needs p.left() > 0, and the next pass needs the budget
     minus one to cover the next window.
  4. Why the budget minus one covers the next window, for w = hi - lo >= 1. The left window,
     mid - lo, is exactly w / 2, so probes_needed(w) unfolds to 1 + probes_needed(w / 2) by
     itself (R4). The right window, hi - mid - 1, can be one smaller than w / 2. With this
     invariant that needs the milestones: lemma_probes_mono (probes_needed never goes down, an
     induction on a halving recursion, R5) and lemma_halve (a window of size at most w / 2 costs
     one probe less). Call lemma_halve in a proof block before moving lo (W2 W3).          R4 R5 W3
     Another invariant needs no milestone: a ghost counter c (`let ghost mut c: nat = n as nat;`,
     then `proof { c = c / 2; }` at the end of each pass) with hi - lo <= c and
     p.left() >= probes_needed(c). Both new windows are at most w / 2 <= c / 2, and each pass
     unfolds probes_needed(c) once. Either route verifies; the guide follows the first.
  5. After the loop lo == hi: the two regions are the ensures at r = lo.
  Checkpoints. Without the budget invariant: "precondition not satisfied" on
  a.probe(mid, Tracked(p)), pointing at the oracle's `old(p).left() > 0`. Without the
  lemma_halve call: "invariant not satisfied at end of loop body" on the budget invariant. With
  an empty lemma_probes_mono (or lemma_halve) body: "postcondition not satisfied" on that
  lemma's ensures. Without n == a.view().len(): "invariant not satisfied at end of loop body"
  on the left region, and "precondition not satisfied" on the probe, pointing at the oracle's
  `i < self.view().len()`. A "recommendation not met" note may appear next to these errors; it
  is not an extra error.
*/
// BEGIN SPEC
pub mod oracle {
    use vstd::prelude::*;

    // A budget of probes. Its field is private: code outside this module cannot build one.
    pub tracked struct Probes {
        ghost n: nat,
    }

    impl Probes {
        pub closed spec fn left(&self) -> nat {
            self.n
        }
    }

    // A sorted array that is read only through probe. Its field is private.
    pub struct SortedArray {
        data: Vec<u64>,
    }

    impl SortedArray {
        pub closed spec fn view(&self) -> Seq<u64> {
            self.data@
        }

        pub fn len(&self) -> (r: usize)
            ensures
                r == self.view().len(),
        {
            self.data.len()
        }

        pub fn probe(&self, i: usize, Tracked(p): Tracked<&mut Probes>) -> (x: u64)
            requires
                i < self.view().len(),
                old(p).left() > 0,
            ensures
                x == self.view()[i as int],
                final(p).left() == old(p).left() - 1,
        {
            proof {
                p.n = (p.n - 1) as nat;
            }
            self.data[i]
        }
    }
}

use oracle::{Probes, SortedArray};

spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

spec fn probes_needed(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { 1 + probes_needed(n / 2) }
}

fn lower_bound(a: &SortedArray, key: u64, Tracked(p): Tracked<&mut Probes>) -> (r: usize)
    requires
        sorted(a.view()),
        p.left() >= probes_needed(a.view().len()),
    ensures
        r <= a.view().len(),
        forall|i: int| 0 <= i < r ==> a.view()[i] < key,
        forall|i: int| r <= i < a.view().len() ==> key <= a.view()[i],
// END SPEC
{
    let n = a.len();
    let mut lo: usize = 0;
    let mut hi: usize = n;
    while lo < hi
        invariant
            n == a.view().len(),
            sorted(a.view()),
            lo <= hi <= n,
            // WHY: the budget left must pay for every probe the window that is left can need.
            p.left() >= probes_needed((hi - lo) as nat),
            forall|i: int| 0 <= i < lo ==> a.view()[i] < key,
            forall|i: int| hi <= i < n ==> key <= a.view()[i],
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let x = a.probe(mid, Tracked(p));
        if x < key {
            // WHY: hi - mid - 1 is one less than (hi - lo) / 2 when hi - lo is even, so the
            // one-level unfolding of probes_needed(hi - lo) does not cover it; hi = mid below
            // leaves exactly (hi - lo) / 2 and needs no lemma.
            proof {
                lemma_halve((hi - lo) as nat, (hi - mid - 1) as nat);
            }
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

// MILESTONE (optional: change or delete)
// probes_needed never goes down: a smaller window never needs more probes.
proof fn lemma_probes_mono(m: nat, w: nat)
    requires
        m <= w,
    ensures
        probes_needed(m) <= probes_needed(w),
    decreases w,
{
    if m > 0 {
        // WHY: m <= w gives m / 2 <= w / 2, and both definitions unfold one level here.
        lemma_probes_mono(m / 2, w / 2);
    }
}

// MILESTONE (optional: change or delete)
// A window of size at most w / 2 needs at least one probe fewer than a window of size w.
proof fn lemma_halve(w: nat, m: nat)
    requires
        w >= 1,
        m <= w / 2,
    ensures
        probes_needed(m) + 1 <= probes_needed(w),
{
    lemma_probes_mono(m, w / 2);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from M043's loop and add one invariant: the budget left covers the window that is left,
    p.left() >= probes_needed((hi - lo) as nat) (R3, W1). The probe needs p.left() > 0, which
    the unfolding of probes_needed at a nonzero size gives (R4).
H2. Going left (hi = mid), the window is exactly (hi - lo) / 2 and nothing more is needed. Going
    right, it is hi - mid - 1 <= (hi - lo) / 2: call lemma_halve on it first, as W3 calls
    w2_drop_two. lemma_halve unfolds probes_needed(w) once and calls lemma_probes_mono on w / 2.
    lemma_probes_mono is an induction (R5) that shrinks both arguments at once.
H3. invariant n == a.view().len(), sorted(a.view()), lo <= hi <= n,
        p.left() >= probes_needed((hi - lo) as nat),
        forall|i: int| 0 <= i < lo ==> a.view()[i] < key,
        forall|i: int| hi <= i < n ==> key <= a.view()[i],
    body: let mid = lo + (hi - lo) / 2; let x = a.probe(mid, Tracked(p));
        if x < key { proof { lemma_halve((hi - lo) as nat, (hi - mid - 1) as nat); } lo = mid + 1; }
        else { hi = mid; }
    lemma_probes_mono: if m > 0 { lemma_probes_mono(m / 2, w / 2); }
    lemma_halve: lemma_probes_mono(m, w / 2);
*/
