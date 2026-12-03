// E033 | Array of squares | 1-2 min | new, fresh, initializer
// GOAL
//   Allocate and return an array holding 0, 1, 4, 9, ..., (n-1)^2.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Squares
  1. Allocate a with n entries and fill it in the same statement: new int[n]( … ), with an
     initializer, a lambda from the index i to the entry at i. The verifier then knows every
     entry, so the second ensures holds with no loop.                                       R1
  2. fresh(a) comes with the allocation; it is in the ensures so that callers know a is a new
     array, different from every array they had.                                            R2
  Checkpoints. Only `a := new int[n];`: one error, "a postcondition could not be proved on this
  return path", on the ensures about a[i]. Allocating n + 1 entries: the same error on
  a.Length == n. The empty body: "out-parameter 'a' … might be uninitialized at this return
  point", plus that postcondition error on fresh(a).
*/

// BEGIN SPEC
method Squares(n: nat) returns (a: array<int>)
  ensures fresh(a) && a.Length == n
  ensures forall i :: 0 <= i < n ==> a[i] == i * i
// END SPEC
{
  a := new int[n](i => i * i);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One statement, no loop: Dafny can allocate an array and fill it at once (R1).
H2. new int[n](f), where f is a lambda from the index to the entry; the allocation also gives
    fresh(a) and a.Length == n (R1, R2).
H3. a := new int[n](i => …);   (the entry at index i is its square)
*/
