// M063 | Newest version via a total-order trait | 15-20 min | trait proof fn laws, generic T, law calls in proof blocks, assert forall with a law, lexicographic impl
// GOAL
//   TotalOrder is a trait for types with a total preorder: le(x, y), written x.le(y) ("x is at
//   most y"), is a spec fn with no body, and the trait's proof fns are its laws (reflexive,
//   transitive, total), which every impl must prove and generic code may call. There is no
//   antisymmetry law, so despite the trait's name two different values may each be le the other
//   (a tie). leq is the exec test of le. Write newest: for any T: TotalOrder and a nonempty Vec
//   v, return an index i such that every v[j] is le v[i] (with ties, any such index will do). In
//   newest, T's le has no body: the laws are the only facts about it. (The Copy bound is only a
//   convenience: newest verifies without it.) Then implement TotalOrder for Version
//   (major.minor.patch, all u16), whose frozen le is semver precedence without pre-release tags:
//   compare major, then minor, then patch. That le is antisymmetric (a true total order), so on
//   distinct versions the newest index is unique: the frozen client checks that the contract is
//   usable, as on three distinct versions newest is known to return index 1. Version's laws
//   verify with their empty bodies, and copying le's formula into leq as one exec expression
//   also passes: the field-by-field leq (R6) is the idiom worth learning, and the real work is
//   newest.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function and the impl below each have a SKELETON: the order in which those entries are
//   used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait TotalOrder: Sized {
    spec fn le(self, other: Self) -> bool;

    proof fn le_refl(x: Self)
        ensures
            x.le(x),
    ;

    proof fn le_trans(x: Self, y: Self, z: Self)
        requires
            x.le(y),
            y.le(z),
        ensures
            x.le(z),
    ;

    proof fn le_total(x: Self, y: Self)
        ensures
            x.le(y) || y.le(x),
    ;

    fn leq(&self, other: &Self) -> (b: bool)
        ensures
            b == self.le(*other),
    ;
}
// END SPEC

/* SKELETON · newest
  The body is checked once, for an unknown T: le has no body here. A fact about le comes only
  from a law, called as T::le_refl(..), T::le_trans(..), T::le_total(..) inside proof { }, or
  from leq's ensures.                                                                          R1
  1. A best-so-far index best: usize, starting at 0, and one loop: for k in 1..v.len().
     Before the loop, v[0] must be le itself, for the invariant at k == 1.                     R1
  2. Invariants (two):
       best stays behind k: v[best] is in range in the body, and best < v.len() after the
       loop. A plain index bound, as in any best-so-far loop; no entry (see Traps).
       every element scanned so far is le v[best]: the second ensures, with v.len() replaced
       by k.                                                                                   R3
  3. Body: compare with the exec test v[best].leq(&v[k]); each branch knows the answer.        R2
       New best (v[best] le v[k]): every scanned v[j] is le v[k] by le_trans through v[best],
       one call per j, in an assert forall; v[k] is le itself; then best = k.              R3, R1
       Otherwise: leq says only "not v[best] le v[k]"; le_total turns that into
       "v[k] le v[best]".                                                                  R4, W1
  4. After the loop k == v.len(): the invariants are the ensures. Return best.
  Checkpoints. Without the call before the loop: "invariant not satisfied before loop" on the
  scanned-so-far invariant. Without the le_trans call in the assert forall: "assertion failed"
  on the assert forall. Without the le_refl call in the new-best branch, or without the
  le_total call in the other: "invariant not satisfied at end of loop body" on the
  scanned-so-far invariant. Without best < k: "precondition not satisfied" at v[best], and
  "postcondition not satisfied" on `i < v.len()`.
*/
// BEGIN SPEC
fn newest<T: TotalOrder + Copy>(v: &Vec<T>) -> (i: usize)
    requires
        v.len() > 0,
    ensures
        i < v.len(),
        forall|j: int| 0 <= j < v.len() ==> v[j].le(v[i as int]),
// END SPEC
{
    let mut best: usize = 0;
    proof {
        T::le_refl(v[0]);
    }
    for k in 1..v.len()
        invariant
            best < k,
            forall|j: int| 0 <= j < k ==> v[j].le(v[best as int]),
    {
        if v[best].leq(&v[k]) {
            proof {
                assert forall|j: int| 0 <= j < k implies v[j].le(v[k as int]) by {
                    T::le_trans(v[j], v[best as int], v[k as int]);
                }
                T::le_refl(v[k as int]);  // WHY: v[k] itself is scanned at the next k
            }
            best = k;
        } else {
            proof {
                T::le_total(v[best as int], v[k as int]);  // WHY: leq gave only "not v[best] le v[k]"
            }
        }
    }
    best
}

// BEGIN SPEC
#[derive(Clone, Copy)]
struct Version {
    major: u16,
    minor: u16,
    patch: u16,
}
// END SPEC

/* SKELETON · Version's laws and leq
  Each item has TotalOrder's contract with le replaced by Version's body below (known inside
  the impl); the impl restates no contract.                                                    R5
  1. The three laws: run the file first. le is a formula over three integer fields with no
     recursion, so Verus proves all three with the empty bodies already there. Leave them.     R5
  2. leq: the exec version of le, field by field. If the majors differ, the answer is the
     majors' comparison; else if the minors differ, the minors'; else compare the patches.
     (Pasting le's formula as one exec expression also verifies, and teaches less.)            R6
  Checkpoints. With leq left as the stub: "postcondition not satisfied", pointing at
  `b == self.le(*other)` in the trait. With only the patch test (no early return for major and
  minor): the same.
*/
impl TotalOrder for Version {
    // BEGIN SPEC
    spec fn le(self, other: Self) -> bool {
        self.major < other.major || (self.major == other.major && (self.minor < other.minor || (
        self.minor == other.minor && self.patch <= other.patch)))
    }
    // END SPEC

    proof fn le_refl(x: Self) {
    }

    proof fn le_trans(x: Self, y: Self, z: Self) {
    }

    proof fn le_total(x: Self, y: Self) {
    }

    fn leq(&self, other: &Self) -> (b: bool) {
        if self.major != other.major {
            return self.major < other.major;
        }
        if self.minor != other.minor {
            return self.minor < other.minor;
        }
        self.patch <= other.patch
    }
}

// BEGIN SPEC
fn client() {
    let v = vec![
        Version { major: 1, minor: 2, patch: 3 },
        Version { major: 1, minor: 10, patch: 0 },
        Version { major: 0, minor: 99, patch: 99 },
    ];
    let i = newest(&v);
    assert(i == 1);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. newest is the usual best-so-far loop; what is new is that every fact about le comes from a
    law call in a proof block (R1, R3, R4) or from leq (R2). W1 is one pass of the body.
    Version's laws are free; leq is R6 with three fields.
H2. Invariant: best < k, and every v[j] with j < k is le v[best]. Seed it with le_refl(v[0]).
    New best: le_trans(v[j], v[best], v[k]) for each j in an assert forall, plus le_refl(v[k]).
    Otherwise: le_total(v[best], v[k]).
H3. invariant best < k, forall|j: int| 0 <= j < k ==> v[j].le(v[best as int]),
    new best: assert forall|j: int| 0 <= j < k implies v[j].le(v[k as int]) by {
                  T::le_trans(v[j], v[best as int], v[k as int]); }
              T::le_refl(v[k as int]);
*/
