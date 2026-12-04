// E120 | One path resolution step | 1-3 min | datatype, match expression, seq slice, path resolution, sandboxing
// GOAL
//   A directory is named by its path from the root "/", stored as the sequence of its component
//   names: cur = ["usr", "lib"] is /usr/lib, and cur = [] is the root / itself. A raw path is split
//   on '/', and each piece is read as a Seg: "" and "." are Dot (stay here), ".." is Up (go to the
//   parent), and any other string n is Name(n) (enter the child n). Write Step(cur, s): the
//   directory reached from cur by one Seg. Up at the root stays at the root, as in POSIX, where
//   "/.." is "/". Names are not looked up: there is no file tree and no symlink here.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Step
  1. One `match s` with a case for each of the three constructors. Name's case binds the
     component: `case Name(n) =>`.                                                          R1
  2. Dot: cur unchanged. Name(n): cur with n appended at the end.                           R1
  3. Up: the parent drops the LAST component. Slice it off only behind a test that cur is
     not the root; at the root the result is the root again (the POSIX clamp).          R2, W1
  Checkpoints. The stub cur: two errors "a postcondition could not be proved on this return
  path" at cur, related locations the third ensures (Up away from the root) and the fourth
  (Name); the Dot and Up-at-root ensures already hold. Without the root test, the slice alone
  in Up's case: "upper bound below lower bound or above length of sequence" at the slice.
  Without Name's case: "missing case in match expression: Name(_)" at the match.
*/

// BEGIN SPEC
datatype Seg = Dot | Up | Name(n: string)

function Step(cur: seq<string>, s: Seg): seq<string>
  ensures s.Dot? ==> Step(cur, s) == cur
  ensures s.Up? && |cur| == 0 ==> Step(cur, s) == []
  ensures s.Up? && |cur| > 0 ==> Step(cur, s) == cur[..|cur| - 1]
  ensures s.Name? ==> Step(cur, s) == cur + [s.n]
// END SPEC
{
  match s
  case Dot => cur
  case Up => if |cur| == 0 then [] else cur[..|cur| - 1]  // WHY: at the root the slice bound |cur| - 1 is -1
  case Name(n) => cur + [n]
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The placeholder cur is already right for Dot, and for Up at the root. Up away from the root
    and Name need their own cases (R1).
H2. match s, one case per constructor, as in W1. Up's case is an if-then-else on |cur| == 0;
    the slice that drops the last component goes in the else branch only (R2).
H3. match s  case Dot => cur  case Up => if |cur| == 0 then [] else cur[..|cur| - 1]
    case Name(n) => cur + [n]
*/
