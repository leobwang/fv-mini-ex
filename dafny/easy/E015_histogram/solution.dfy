// E015 | Histogram increment | 1-3 min | map
// GOAL
//   Return the map m with the count for key k increased by one (absent keys count as 0).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Inc
  1. The body is ONE expression (E003): m with the entry at k replaced, a map update m[k := …].
     The update alone gives "k is a key", and every other key keeps its presence and value.     R1
  2. The new value at k is the old count plus one, where an absent key counts as 0. A lookup
     m[k] is allowed only where k in m is known: guard it with a conditional expression, so the
     then-arm may use m[k] and the else-arm handles the absent key.                            R2
     (Or put the conditional outside, as W1 does, and update in both arms.)                    W1
  Checkpoints. The stub body m: two errors, "a postcondition could not be proved on this return
  path", on ensures k in Inc(m, k) and on the ensures about Inc(m, k)[k]. m[k := 1]: one such
  error, on the ensures about Inc(m, k)[k]. m[k := m[k] + 1] (no guard): one error, "element
  might not be in domain", at the lookup m[k].
*/

// BEGIN SPEC
function Inc(m: map<int, nat>, k: int): map<int, nat>
  ensures k in Inc(m, k)
  ensures Inc(m, k)[k] == (if k in m then m[k] else 0) + 1
  ensures forall j :: j != k ==> (j in Inc(m, k) <==> j in m)
  ensures forall j :: j != k && j in m ==> Inc(m, k)[j] == m[j]
// END SPEC
{
  m[k := if k in m then m[k] + 1 else 1]
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The result is m with one entry changed: a single map update at k (R1). The other three
    ensures then hold by themselves.
H2. The new value depends on whether k is already a key: a conditional expression with the guard
    k in m, so that m[k] is looked up only in the then-arm (R2).
H3. m[k := if k in m then … else …]   (then-arm: the old count plus one; else-arm: a first count)
*/
