// E004 | Leap year | 1-3 min | predicate, %, test lemma
// GOAL
//   Define IsLeap for the Gregorian calendar: divisible by 4, except centuries,
//   except centuries divisible by 400. The three lemmas check your definition: LeapTests on six
//   years, LeapPeriodic and LeapRules on every integer y.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate below has a SKELETON: the order in which those entries are used.

/* SKELETON · IsLeap
  1. The body is one boolean expression about y: no statements, no `if` needed.            R2
  2. "y is divisible by k" is y % k == 0, and "not divisible" is y % k != 0.                R3
  3. Three rules: a base rule, an exception, and an exception to the exception. Combine
     them with && and ||. Dafny rejects && and || side by side without parentheses, so
     group them (which grouping is the point of H2).                                       W1
  4. Nothing to write in the three lemmas: their empty bodies verify exactly when IsLeap
     gives the right answers on the six listed years, repeats every 400 years, and follows
     the rules on every year. They are your tests.                                        R1, W1
  Checkpoints. Only the divisible-by-4 rule: "a postcondition could not be proved on this
  return path" twice, on ensures !IsLeap(2023) && !IsLeap(1900) && !IsLeap(2100) and on the
  second ensures of LeapRules. The century exception without its 400 exception: the same error
  twice, on ensures IsLeap(2024) && IsLeap(2000) && IsLeap(1600) and on the last ensures of
  LeapRules. && and || without parentheses: a parse error, "Ambiguous use of && and ||. Use
  parentheses to disambiguate."
*/

// BEGIN SPEC
predicate IsLeap(y: int)
// END SPEC
{
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
}

// BEGIN SPEC
lemma LeapTests()
  ensures IsLeap(2024) && IsLeap(2000) && IsLeap(1600)
  ensures !IsLeap(2023) && !IsLeap(1900) && !IsLeap(2100)
{}

lemma LeapPeriodic(y: int)
  ensures IsLeap(y) == IsLeap(y + 400)
{}

lemma LeapRules(y: int)
  ensures y % 4 != 0 ==> !IsLeap(y)
  ensures y % 100 == 0 && y % 400 != 0 ==> !IsLeap(y)
  ensures y % 4 == 0 && y % 100 != 0 ==> IsLeap(y)
  ensures y % 400 == 0 ==> IsLeap(y)
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three rules, one boolean expression (R2). Which years are the exceptions to "divisible by
    4" (R3), and which years are the exceptions to those exceptions?
H2. A rule with an exception is "rule && !exception" (W1). Here the exception has an exception
    of its own, so the part after && becomes "not a century, OR divisible by 400". Put that part
    in parentheses.
H3. y % 4 == 0 && (y % 100 != 0 || …)      (the … is the 400 rule)
*/
