// M293 | A collision impulse conserves momentum and never creates energy | 15-20 min | nonlinear helper lemmas, floor division by a variable, exact division, conditional lemma call, witness as out-parameters, physics simulation [R62]
// GOAL
//   The contact solver of a physics engine, for two touching bodies on a line: body 1 on the left,
//   body 2 on the right. Body i has an integer mass m_i > 0 and an integer momentum p_i = m_i * v_i,
//   where v_i is its velocity (positive: to the right). The restitution e = en / ed, with
//   0 <= en <= ed, is the bounciness: for e = 0 the bodies stay together, for e = 1 they bounce
//   apart as fast as they met. The solver applies one impulse J >= 0: it takes J from p1 and adds it
//   to p2.
//     d = Closing(..) = m2 * p1 - m1 * p2    is m1 * m2 * (v1 - v2): positive when they approach
//     J = Impulse(..) = 0                                       if d <= 0
//                       ((ed + en) * d) / (ed * (m1 + m2))      otherwise, rounded down
//   Without rounding this is the textbook J = (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2). The
//   kinetic energy is p1^2 / (2 * m1) + p2^2 / (2 * m2); Ke2 is that value times 2 * m1 * m2, an
//   integer. Prove, and implement:
//     EnergyNeverCreated   the impulse never increases Ke2, although J is rounded.
//     EqualMassesSwap      equal masses with e = 1 that approach: J is exactly p1 - p2.
//     Resolve              returns the momenta after the impulse. Their sum is unchanged, Ke2 does
//                          not grow, and equal masses with e = 1 exchange their momenta exactly
//                          (Newton's cradle). Impulse is ghost: specs may use it, code may not.
//     RoundingUpGains      rounding DOWN matters: return one collision in which the same quotient,
//                          rounded up, creates energy. ({:isolate_assertions} makes Dafny prove
//                          each ensures in a separate run; it changes nothing you have to do.)
//   Example: m1 = 2, m2 = 1, p1 = 6, p2 = 0, e = 1/2. d = 6 and J = 18 / 6 = 3, so the momenta
//   become (3, 3), and Ke2 drops from 36 to 27.
//   Not modeled: rotation, friction, and more than one contact at a time.
//
// GUIDE
//   Entries R1–R5, W1, W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas and the method below each have a SKELETON: the order in which those entries
//   are used.

// GIVEN (proved in division_is_unique)
lemma MulLe(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
}

lemma DivModUnique(x: int, m: int, q: int, r: int)
  requires m > 0 && 0 <= r < m && x == q * m + r
  ensures x / m == q && x % m == r
{
  if q > x / m {
    MulLe(x / m + 1, q, m);
  } else if q < x / m {
    MulLe(q + 1, x / m, m);
  }
}

// BEGIN SPEC
// Masses are positive, and the restitution en / ed is between 0 and 1.
ghost predicate Params(m1: int, m2: int, en: int, ed: int)
{
  m1 > 0 && m2 > 0 && 0 <= en <= ed && ed > 0
}

// m1 * m2 * (v1 - v2): positive when the bodies approach.
ghost function Closing(p1: int, p2: int, m1: int, m2: int): int { m2 * p1 - m1 * p2 }

// The impulse, rounded down. It is 0 when the bodies do not approach.
ghost function Impulse(p1: int, p2: int, m1: int, m2: int, en: int, ed: int): int
  requires Params(m1, m2, en, ed)
{
  var d := Closing(p1, p2, m1, m2);
  if d <= 0 then 0 else ((ed + en) * d) / (ed * (m1 + m2))
}

// The kinetic energy times 2 * m1 * m2.
ghost function Ke2(p1: int, p2: int, m1: int, m2: int): int { p1 * p1 * m2 + p2 * p2 * m1 }

// j is the same quotient as in Impulse, rounded UP: the smallest j with j * q >= n.
ghost predicate RoundedUp(j: int, p1: int, p2: int, m1: int, m2: int, en: int, ed: int)
{
  var n, q := (ed + en) * Closing(p1, p2, m1, m2), ed * (m1 + m2);
  (j - 1) * q < n <= j * q
}
// END SPEC

// The impulse is small: j = ((ed + en) * d) / (ed * s) satisfies s * j <= 2 * d.
lemma ImpulseSmall(d: int, s: int, en: int, ed: int)
  requires d > 0 && s > 0 && 0 <= en <= ed && ed > 0
  ensures 0 <= ((ed + en) * d) / (ed * s)
  ensures s * (((ed + en) * d) / (ed * s)) <= 2 * d
{
  var n, q := (ed + en) * d, ed * s;
  var j := n / q;
  assert n == q * j + n % q;
  assert ed * (s * j) <= ed * (2 * d) by {
    assert q * j == ed * (s * j);
    MulLe(en, ed, d);
  }
  if s * j > 2 * d { MulLe(2 * d + 1, s * j, ed); }  // cancel ed
}

// Any small impulse, rounded or not, creates no energy: the change is j * ((m1 + m2) * j - 2 * d).
lemma SmallNoGain(p1: int, p2: int, m1: int, m2: int, j: int)
  requires j >= 0 && (m1 + m2) * j <= 2 * Closing(p1, p2, m1, m2)
  ensures Ke2(p1 - j, p2 + j, m1, m2) <= Ke2(p1, p2, m1, m2)
{
}

/* SKELETON · EnergyNeverCreated
  On paper: with d = Closing(..), s = m1 + m2 and any j, the energy changes by j * (s * j - 2 * d).
  For j >= 0 and s * j <= 2 * d that is <= 0. The verifier does not find all of this at once, so
  put the two halves into two helper lemmas of your own, above this lemma (outside the spec).
  1. If the bodies do not approach, the impulse is 0: nothing to write. Work under an if for the
     other case, and give d a name.                                                               W1
  2. Helper "the impulse is small". Only four numbers matter: d, s, en, ed. State it on them, not
     on masses and momenta: the quotient j in Impulse satisfies 0 <= j and s * j <= 2 * d. Its
     proof on paper: ed * (s * j) <= (ed + en) * d <= ed * (2 * d), then cancel ed.               R1
  3. Helper "a small impulse creates no energy", for ANY j with the two bounds of step 2, whether
     or not it is a quotient. An empty body proves it.                                            R2
  4. Call both. The ensures of the first are the requires of the second.                          W1
  Checkpoints. The empty body (the stub): one error, "Verification out of resource
  (EnergyNeverCreated)", at the lemma's name. Both calls without the if: "a precondition for this
  call could not be proved", at the first call. Step 3 without the call of step 2's helper: usually
  the same "out of resource" error, but it may verify by luck. Two more steps are for safety, and
  leaving them out may verify too: the proof inside step 2's helper (its statement is what
  matters), and the call of step 3 once step 2 is there.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma EnergyNeverCreated(p1: int, p2: int, m1: int, m2: int, en: int, ed: int)
  requires Params(m1, m2, en, ed)
  ensures var j := Impulse(p1, p2, m1, m2, en, ed);
          Ke2(p1 - j, p2 + j, m1, m2) <= Ke2(p1, p2, m1, m2)
// END SPEC
{
  var d := Closing(p1, p2, m1, m2);
  if d > 0 {
    ImpulseSmall(d, m1 + m2, en, ed);
    SmallNoGain(p1, p2, m1, m2, Impulse(p1, p2, m1, m2, en, ed));
  }
}

/* SKELETON · EqualMassesSwap
  1. Write the quotient in Impulse for m1 = m2 = m and en = ed on paper. The numerator is a
     multiple of the divisor: which one? Name the divisor q.                                      R3
  2. State that as an assert: numerator == (p1 - p2) * q.                                         R3
  3. One call of DivModUnique, with remainder 0.                                                  R3
  Checkpoints. The empty body (the stub), and steps 1 and 2 without the call: one error,
  "Verification out of resource (EqualMassesSwap)". Step 3 without step 2 may verify or run out of
  resource, so keep the assert.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma EqualMassesSwap(p1: int, p2: int, m: int, ed: int)
  requires m > 0 && ed > 0 && p1 > p2
  ensures Impulse(p1, p2, m, m, ed, ed) == p1 - p2
// END SPEC
{
  var q := ed * (m + m);
  assert (ed + ed) * (m * p1 - m * p2) == (p1 - p2) * q;
  DivModUnique((p1 - p2) * q, q, p1 - p2, 0);
}

/* SKELETON · Resolve
  1. Compute d and the impulse j with the formulas of the spec: code may not call a ghost
     function, but it may repeat its body.                                                        W2
  2. Return p1 - j and p2 + j. That the sum is unchanged needs nothing more.
  3. The energy clause: call EnergyNeverCreated.                                                  W2
  4. The last clause: call EqualMassesSwap, only in the case it speaks about.                  R4, W2
  Checkpoints. The empty body (the stub): "a postcondition could not be proved on this return
  path", twice, and "out-parameter 'q2', which is subject to definite-assignment rules, might be
  uninitialized at this return point". Without step 4, or without steps 3 and 4: one error,
  "Verification out of resource (Resolve)". Without step 3 only: usually the same error, but it may
  verify by luck. The call of step 4 without its if: "a precondition for this call could not be
  proved". The quotient without the case d <= 0: "a postcondition could not be proved on this
  return path", on q1 == p1 - Impulse(..). var j := Impulse(..); in step 1: rejected before
  verification, "ghost variables such as j are allowed only in specification contexts".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Resolve(p1: int, p2: int, m1: int, m2: int, en: int, ed: int) returns (q1: int, q2: int)
  requires Params(m1, m2, en, ed)
  ensures q1 == p1 - Impulse(p1, p2, m1, m2, en, ed)
  ensures q1 + q2 == p1 + p2
  ensures Ke2(q1, q2, m1, m2) <= Ke2(p1, p2, m1, m2)
  ensures m1 == m2 && en == ed && p1 > p2 ==> q1 == p2 && q2 == p1
// END SPEC
{
  var d := m2 * p1 - m1 * p2;
  var j := if d <= 0 then 0 else ((ed + en) * d) / (ed * (m1 + m2));
  q1, q2 := p1 - j, p2 + j;
  EnergyNeverCreated(p1, p2, m1, m2, en, ed);
  if m1 == m2 && en == ed && p1 > p2 {
    EqualMassesSwap(p1, p2, m1, ed);
  }
}

/* SKELETON · RoundingUpGains
  1. Find a collision on paper. Start from the energy change j * (s * j - 2 * d) with s = m1 + m2:
     for a gain, the rounded-up j must exceed 2 * d / s. Small numbers are enough, with p2 = 0.
  2. Assign the seven numbers to the out-parameters. The verifier evaluates the four ensures.      R5
  Checkpoints. The empty body (the stub): first the errors on the four ensures, which speak about
  unknown numbers: usually "Verification out of resource (RoundingUpGains)" for the last one (Ke2
  grows), and "a postcondition could not be proved on this return path" several times for the
  first three. Also expect "out-parameter 'p2', which is subject to definite-assignment rules,
  might be uninitialized at this return point", and the same for the other six. No lemma is
  missing here: the resource message goes away once the numbers are assigned. (./check -v dafny
  M293 prints all of these errors.)
  Numbers that are not a gain, such as 1, 0, 1, 1, 0, 1, 1: "a postcondition could not be proved on
  this return path", with the ensures they violate as the related location.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:isolate_assertions} RoundingUpGains() returns (p1: int, p2: int, m1: int, m2: int, en: int, ed: int, j: int)
  ensures Params(m1, m2, en, ed)
  ensures Closing(p1, p2, m1, m2) > 0
  ensures RoundedUp(j, p1, p2, m1, m2, en, ed)
  ensures Ke2(p1 - j, p2 + j, m1, m2) > Ke2(p1, p2, m1, m2)
// END SPEC
{
  // d = 2, and the quotient is 4 / 3: rounded down 1 (Ke2 2 -> 1), rounded up 2 (Ke2 2 -> 6).
  p1, p2, m1, m2, en, ed, j := 1, 0, 1, 2, 1, 1, 2;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "Out of resource" means that a nonlinear fact is missing, not that the statement is false. Move
    each such fact into a lemma on a few plain variables (R1, R2) and call it. EnergyNeverCreated
    is W1, EqualMassesSwap is R3, Resolve is W2, RoundingUpGains is R5.
H2. EnergyNeverCreated: one helper bounds the quotient of (ed + en) * d by ed * s (R1); the other
    has j as a parameter, with the two bounds as requires and the energy inequality as ensures
    (R2). EqualMassesSwap: the divisor is q = ed * (m + m), and the numerator is (p1 - p2) * q
    (R3). RoundingUpGains: the light body 1 runs into the resting body 2, twice as heavy, with
    e = 1. Compute d, the quotient, and j.
H3. lemma ImpulseSmall(d: int, s: int, en: int, ed: int)
      requires d > 0 && s > 0 && 0 <= en <= ed && ed > 0
      ensures 0 <= ((ed + en) * d) / (ed * s)
      ensures s * (((ed + en) * d) / (ed * s)) <= 2 * d
    lemma SmallNoGain(p1: int, p2: int, m1: int, m2: int, j: int)
      requires j >= 0 && (m1 + m2) * j <= 2 * Closing(p1, p2, m1, m2)
      ensures Ke2(p1 - j, p2 + j, m1, m2) <= Ke2(p1, p2, m1, m2)
    EqualMassesSwap: DivModUnique((p1 - p2) * q, q, p1 - p2, 0);
    Resolve: if m1 == m2 && en == ed && p1 > p2 { EqualMassesSwap(p1, p2, m1, ed); }
*/
