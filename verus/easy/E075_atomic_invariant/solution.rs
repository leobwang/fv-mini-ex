// E075 | Atomic invariant | 2-3 min | AtomicInvariant, open_atomic_invariant!, PAtomicU64, PermissionU64
// GOAL
//   `at: PAtomicU64` is an atomic u64 shared between threads. Its value is reached only through a
//   ghost permission `perm: PermissionU64` (perm.view().value is the value, perm.view().patomic the
//   atomic it belongs to). The permission sits inside `inv: AtomicInvariant<K, PermissionU64, Pred>`,
//   a shareable ghost box whose content always satisfies Pred::inv(inv.constant(), content). Here
//   K = (int, int) and the constant k = (atomic id, parity): the box holds at's permission and
//   promises value % 2 == k.1. k.1 is ghost, so exec code cannot read it. Implement `read` (return
//   the value) and `bump` (add 2, wrapping at 2^64, and return the previous value); each result
//   must have parity k.1.
//   The check does not see the values, only their parity: a read that returns value % 2 passes too,
//   and so does a bump that only loads. Do the two atomic operations named above.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};

verus! {

/* SKELETON · read
  1. Declare the result before the block, so the block can assign it: `let r;`.
  2. Open the invariant: open_atomic_invariant!(inv => perm => { … }). Inside the block, perm is
     the permission and Pred::inv(k, perm) is known: perm is for `at`, its value has parity k.1. R1
  3. Inside, one atomic operation: load the value with the permission, assign it to r.         R1, R2
  4. After the block, return r: the load's result is tied to perm's value, so its parity is known.
  Checkpoints. Without the load (r = 0 instead): "postcondition not satisfied" on the ensures.
  With a second load in the same block: "open_atomic_invariant cannot contain more than one
  atomic operation".
*/
// BEGIN SPEC
pub struct ParityPred;

impl InvariantPredicate<(int, int), PermissionU64> for ParityPred {
    open spec fn inv(k: (int, int), perm: PermissionU64) -> bool {
        perm.view().patomic == k.0 && perm.view().value as int % 2 == k.1
    }
}

fn read(
    at: &PAtomicU64,
    Tracked(inv): Tracked<&AtomicInvariant<(int, int), PermissionU64, ParityPred>>,
) -> (r: u64)
    requires inv.constant().0 == at.id(),
    ensures r as int % 2 == inv.constant().1,
// END SPEC
{
    let r;
    open_atomic_invariant!(inv => perm => {
        r = at.load(Tracked(&perm));
    });
    r
}

/* SKELETON · bump
  1. The shape of read: a result variable, then one open_atomic_invariant! block.               R1
  2. Inside, one atomic write through `Tracked(&mut perm)`: fetch_add_wrapping by 2. It returns
     the previous value, and afterwards perm holds the new one.                                 R3
  3. At the end of the block perm must satisfy the invariant again. Adding 2 keeps the parity,
     also when the sum wraps past 2^64 (an even number), and the verifier sees that by itself.  R3
  Checkpoints. Adding 1 instead of 2: "Cannot show invariant holds at end of block". With
  fetch_add (the non-wrapping one) instead: "precondition not satisfied", since nothing bounds
  the value below u64::MAX - 1.
*/
// BEGIN SPEC
fn bump(
    at: &PAtomicU64,
    Tracked(inv): Tracked<&AtomicInvariant<(int, int), PermissionU64, ParityPred>>,
) -> (prev: u64)
    requires inv.constant().0 == at.id(),
    ensures prev as int % 2 == inv.constant().1,
// END SPEC
{
    let prev;
    open_atomic_invariant!(inv => perm => {
        prev = at.fetch_add_wrapping(Tracked(&mut perm), 2);
    });
    prev
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The parity k.1 is known only inside open_atomic_invariant!, about the permission it hands
    you (R1). A value carried out of the block keeps what was known about it there.
H2. Each function opens the invariant once and does exactly one atomic operation on its
    permission: a load for read (R1, R2), fetch_add_wrapping by 2 for bump (R3). Assign the
    operation's result to a variable declared before the block, and return it.
H3. let r; open_atomic_invariant!(inv => perm => { r = at.load(Tracked(&perm)); }); r
    proves read. bump has the same form, with at.fetch_add_wrapping(Tracked(&mut perm), 2).
*/
