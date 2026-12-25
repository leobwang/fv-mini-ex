// E058 | Disjoint map union | 1-2 min | map union m1 + m2, disjointness !!, .Keys
// GOAL
//   Two maps m1 and m2 from int to int have disjoint key sets: m1.Keys !! m2.Keys says no key
//   is in both. Write the body of Merge(m1, m2): one map that holds every entry of m1 and every
//   entry of m2, each key with its own value. One expression.
//
// GUIDE
//   Entry R1: the one construct, an experiment (toggle its step, see the error it fixes); W1 adds
//   the disjointness `!!`.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Merge
  1. Dafny's map union m1 + m2 has every key of either map. On a key in both, the RIGHT map's
     value wins, so every entry of m2 survives.                                                R1
  2. Every entry of m1 survives too: the requires says no key of m1 is a key of m2, so nothing
     overrides it. With disjoint keys the order of + does not matter.                          W1
  Checkpoints. The stub m1: one error, "a postcondition could not be proved on this return
  path", on ensures Merge(m1, m2).Keys == m1.Keys + m2.Keys. The other order, m2 + m1, also
  verifies. On a copy with the requires deleted, m1 + m2 gives the same error on the ensures
  about m1's values: m2 would win on a shared key.
*/

// BEGIN SPEC
function Merge(m1: map<int, int>, m2: map<int, int>): map<int, int>
  requires m1.Keys !! m2.Keys
  ensures Merge(m1, m2).Keys == m1.Keys + m2.Keys
  ensures forall k :: k in m1 ==> Merge(m1, m2)[k] == m1[k]
  ensures forall k :: k in m2 ==> Merge(m1, m2)[k] == m2[k]
// END SPEC
{
  m1 // TODO
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Dafny has a union operator for maps, as it has for sets (R1).
H2. The union holds every key of both maps; on a shared key one side's value wins (R1). Here no key
    is shared (`!!`), so no entry is overridden, whichever map comes first (W1).
H3. m1 + m2
*/
