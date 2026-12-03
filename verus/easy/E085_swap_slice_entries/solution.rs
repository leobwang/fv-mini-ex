// E085 | Swap two slice entries | 1-3 min | slice write s[i] = x, &mut [u64], slice view s@, Seq::update chain
// GOAL
//   Swap entries i and j of the slice s in place (i, j < s.len(); i == j is allowed). old(s)@ and
//   final(s)@ are s's contents on entry and on return, and q.update(k, x) is the sequence q with
//   entry k replaced by x. So final(s)@ is old(s)@ with entry i set to old entry j, then entry j
//   set to old entry i. `s.swap(i, j)` is not supported by Verus at this pin.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · swap_entries
  Read the spec first: the requires write s bare (s.len() there is the length on entry), and
  the ensures is an update chain over old(s)@ (R3).
  1. Save s[i]'s entry value in a temporary before anything overwrites it: the last write needs
     it, and exec code cannot read old(s).                                                      R2
  2. Write s[j]'s value into s[i] (the first update of the chain).                              R1
  3. Write the temporary into s[j] (the second update). When i == j both updates write the
     same value, so no special case is needed.                                                  R1 R3
  Checkpoints. Without step 3: "postcondition not satisfied" on the ensures. Without the
  temporary (`s[i] = s[j]; s[j] = s[i];`): the same error, since s[i] already holds s[j]'s
  value. Deleting only the `let` is a Rust error (cannot find value), not a Verus one.
*/
// BEGIN SPEC
fn swap_entries(s: &mut [u64], i: usize, j: usize)
    requires
        i < s.len(),
        j < s.len(),
    ensures
        final(s)@ == old(s)@.update(i as int, old(s)@[j as int]).update(j as int, old(s)@[i as int]),
// END SPEC
{
    let t = s[i];
    s[i] = s[j];
    s[j] = t;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Plain Rust works, but `s.swap(i, j)` is not supported by Verus: write the entries yourself
    with `s[k] = x;` (R1).
H2. The first write destroys one of the two entry values. Save it in a temporary first (R2),
    then write s[i], then s[j], in the order of the update chain (R3).
H3. let t = s[i]; then s[i] = s[j]; the last write puts t into s[j].
*/
