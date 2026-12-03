// E019 | Shape area | 1-3 min | datatype, match, discriminator, destructor
// GOAL
//   Compute the area of a shape with a match expression.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Area
  1. Read the ensures. Each is guarded by a discriminator (s.Square?, s.Rect?), so it is a goal
     only for shapes built by that constructor; s.side, s.w, s.h are fields (destructors).    R1, R2
  2. The body is ONE match expression on s, with one case per constructor of Shape. Each
     pattern names that constructor's fields: one name for Square, two for Rect.               R3
  3. Each case's value is built from the names its pattern bound. Inside a case the verifier
     knows s is that constructor applied to those names, so the guarded ensures is a goal
     about exactly that value.                                                                 R3
  Checkpoints. Without the Rect case: "missing case in match expression: Rect(_, _)". A Rect
  case with a wrong value (w + h): "a postcondition could not be proved on this return path"
  at that case, related location the s.Rect? ensures. `case Square => 0` (no field): Square
  becomes a name that matches every shape, so "this branch is redundant" on the Rect case, plus
  that postcondition error on both ensures; `case Square => s.side * s.side` instead gives the
  redundant warning plus "destructor 'side' can only be applied to datatype values constructed
  by 'Square'". Rect's fields bound as Rect(h, w): verifies.
*/

// BEGIN SPEC
datatype Shape = Square(side: nat) | Rect(w: nat, h: nat)

function Area(s: Shape): nat
  ensures s.Square? ==> Area(s) == s.side * s.side
  ensures s.Rect? ==> Area(s) == s.w * s.h
// END SPEC
{
  match s
  case Square(a) => a * a
  case Rect(w, h) => w * h
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Shape has two constructors, so the body needs one case for each (R3). Each ensures is
    guarded by a discriminator, so a case has to satisfy only its own ensures (R1, R2).
H2. One match expression on s. Bind the fields in the patterns (one for Square, two for Rect)
    and build each case's value from the names you bound (R3).
H3. match s  case Square(a) => a * a  case Rect(w, h) => …
*/
