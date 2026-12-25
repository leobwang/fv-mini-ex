// E063 | Exec equality on enums | 1-2 min | derive Structural, exec == and != on enums, Copy enum in a Vec
// GOAL
//   Light is a traffic light: Red, Yellow or Green. must_stop(v, i) returns true exactly when the
//   light v[i] (entry i of the Vec v) is not Green. Write it with an exec `!=` on Light: match,
//   matches! and if are banned, so the body is one comparison. The derive line inside the spec is
//   frozen; an attribute line you add directly above `// BEGIN SPEC` also applies to Light.
// BANNED: match, matches, if, else
//
// GUIDE
//   Entry R1 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · must_stop
  1. Make exec `!=` on Light mean spec `!=`: one more derive on Light, on its own line directly
     above `// BEGIN SPEC` (attribute lines stack, so the frozen derive stays as it is).         R1
  2. The body is one expression: v[i] (Light is Copy, so this copies the entry) compared with
     Light::Green by exec `!=`.                                                                R1
  Checkpoints. Without step 1: "postcondition not satisfied" on the ensures, with ✘ on both
  directions of the <==>: the verifier knows nothing about the bool that `!=` returned.
*/
#[derive(Structural)]
// BEGIN SPEC
#[derive(PartialEq, Eq, Clone, Copy)]
enum Light { Red, Yellow, Green }

fn must_stop(v: &Vec<Light>, i: usize) -> (r: bool)
    requires i < v.len(),
    ensures r <==> v@[i as int] != Light::Green,
// END SPEC
{
    v[i] != Light::Green
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write the obvious body first and read the error: the comparison compiles, but the verifier
    knows nothing about the bool it returns (R1).
H2. Exec `!=` runs Light's PartialEq code. Derive Structural as well, and the verifier reads exec
    `==`/`!=` on Light as spec `==`/`!=` (R1). A second derive line adds to the frozen one; W1 does
    the same on a struct read out of a Vec.
H3. #[derive(Structural)] on its own line directly above `// BEGIN SPEC`; the body is
    v[i] != Light::Green
*/
