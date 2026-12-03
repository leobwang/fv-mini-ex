// H003 | Ackermann is monotone in both arguments | 45-90 min | lexicographic induction, lemma decreases, lemma at a computed argument, lemma chain, milestones
// GOAL
//   Ack is the Ackermann function on natural numbers, as in M005: Ack(0, n) = n + 1,
//   Ack(m, 0) = Ack(m - 1, 1), and Ack(m, n) = Ack(m - 1, Ack(m, n - 1)) otherwise. Prove
//   AckAbove: n < Ack(m, n) for all m, n; and AckMono: Ack is monotone in both arguments,
//   Ack(m1, n1) <= Ack(m2, n2) whenever m1 <= m2 and n1 <= n2. Four milestones lead from AckAbove
//   to AckMono. Every lemma is {:induction false}, and so must be every helper lemma you add or
//   change: with Dafny's automatic induction on, AckAbove and MonoN verify with an EMPTY body (it
//   supplies all their recursive calls), and a helper without the attribute that restates
//   AckAbove passes the checker while skipping half the exercise. With it off, each induction
//   hypothesis is a call you write.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//   Entries W1–W2: the R entries combined, as AckMono's milestones combine them.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

/* SKELETON · AckAbove
  1. Ack has no ensures, so the verifier knows about Ack(m, n) only what unfolding its body
     shows. Follow the body's three cases: m == 0 (nothing to write), n == 0, and both > 0.
  2. Case n == 0: Ack(m, 0) unfolds to Ack(m - 1, 1). That 1 < Ack(m - 1, 1) is the lemma
     at (m - 1, 1).                                                                            R1
  3. Case n > 0: Ack(m, n) unfolds to Ack(m - 1, v) with v = Ack(m, n - 1). Two calls:
       at (m, n - 1): n - 1 < v, so n <= v                                                    R1
       at (m - 1, v), the computed value: v < Ack(m - 1, v), which is Ack(m, n)                R1
     Write no decreases clause: the default measure (m, n) drops at all three calls,
     lexicographically (m drops, or m stays and n drops).
  Checkpoints. Empty body, or any one of the three calls missing: one error, "a postcondition
  could not be proved on this return path", on ensures n < Ack(m, n).
*/

// BEGIN SPEC
function Ack(m: nat, n: nat): nat
  decreases m, n
{
  if m == 0 then n + 1
  else if n == 0 then Ack(m - 1, 1)
  else Ack(m - 1, Ack(m, n - 1))
}

lemma {:induction false} AckAbove(m: nat, n: nat)
  ensures n < Ack(m, n)
// END SPEC
{
  if m > 0 {
    if n == 0 {
      AckAbove(m - 1, 1);
    } else {
      AckAbove(m, n - 1);
      AckAbove(m - 1, Ack(m, n - 1));   // WHY: the outer Ack(m - 1, ·) is applied to this value
    }
  }
}

/* SKELETON · AckMono
  AckMono goes through the middle term Ack(m1, n2): Ack(m1, n1) <= Ack(m1, n2) (monotone in
  the second argument), then Ack(m1, n2) <= Ack(m2, n2) (monotone in the first). The milestones
  below build those two facts; prove them in this order.
  1. Step(m, n): Ack(m, n) < Ack(m, n + 1). For m > 0, Ack(m, n + 1) unfolds to Ack(m - 1, v)
     with v = Ack(m, n): AckAbove at the computed value v.                                     R1
  2. MonoN(m, a, b): induction UP from a to b. One step is Step(m, a); the rest of the chain is
     the recursive call at a + 1, which needs a decreases clause, written between the
     signature and the {.                                                                      R2
     (Going DOWN from b, with Step(m, b - 1), also works, and needs no clause.)
  3. Diag(m, n): Ack(m, n + 1) <= Ack(m + 1, n), by induction on n. n == 0: nothing to write.
     n > 0: Ack(m + 1, n) unfolds to Ack(m, w) with w = Ack(m + 1, n - 1). Then:
       the induction hypothesis at n - 1: Ack(m, n) <= w                                       R1
       AckAbove(m, n): n < Ack(m, n); together with the line above, n + 1 <= w
       MonoN at the pair (n + 1, w): its requires is the fact just built                   R3, W2
  4. MonoM(a, b, n): induction UP from a to b, like MonoN. One step, Ack(a, n) <= Ack(a + 1, n),
     is Step(a, n) followed by Diag(a, n).                                                 R2, W2
  5. AckMono: MonoN and MonoM, meeting at Ack(m1, n2). Each call's requires follows from
     AckMono's own.                                                                            R3
  Checkpoints. AckMono with only one of its two calls: "a postcondition could not be proved on
  this return path", on AckMono's ensures. MonoN going up without its decreases: "cannot prove
  termination; try supplying a decreases clause", at the recursive call. Diag without the
  AckAbove call, or without the induction hypothesis: "a precondition for this call could not
  be proved", at the MonoN call. MonoM without the Diag call: "a postcondition could not be
  proved on this return path", on MonoM's ensures.
*/

// BEGIN SPEC
lemma {:induction false} AckMono(m1: nat, n1: nat, m2: nat, n2: nat)
  requires m1 <= m2 && n1 <= n2
  ensures Ack(m1, n1) <= Ack(m2, n2)
// END SPEC
{
  MonoN(m1, n1, n2);
  MonoM(m1, m2, n2);
}

// MILESTONE (optional: change or delete)
// One step in the second argument makes Ack strictly bigger.
lemma {:induction false} Step(m: nat, n: nat)
  ensures Ack(m, n) < Ack(m, n + 1)
{
  if m > 0 {
    AckAbove(m - 1, Ack(m, n));
  }
}

// MILESTONE (optional: change or delete)
// Ack is monotone in its second argument.
lemma {:induction false} MonoN(m: nat, a: nat, b: nat)
  requires a <= b
  ensures Ack(m, a) <= Ack(m, b)
  decreases b - a   // WHY: the induction goes up from a, so the default measure (m, a, b) fails
{
  if a < b {
    Step(m, a);
    MonoN(m, a + 1, b);
  }
}

// MILESTONE (optional: change or delete)
// Trading one in the second argument for one in the first does not make Ack smaller.
lemma {:induction false} Diag(m: nat, n: nat)
  ensures Ack(m, n + 1) <= Ack(m + 1, n)
{
  if n > 0 {
    Diag(m, n - 1);
    AckAbove(m, n);
    MonoN(m, n + 1, Ack(m + 1, n - 1));
  }
}

// MILESTONE (optional: change or delete)
// Ack is monotone in its first argument.
lemma {:induction false} MonoM(a: nat, b: nat, n: nat)
  requires a <= b
  ensures Ack(a, n) <= Ack(b, n)
  decreases b - a
{
  if a < b {
    Step(a, n);
    Diag(a, n);
    MonoM(a + 1, b, n);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold Ack once by hand in each case of its body: which smaller instances appear, and at
    which arguments? For AckMono, compare both sides with the middle term Ack(m1, n2).
H2. AckAbove: lexicographic induction, three calls, one at the computed value Ack(m, n - 1)
    (R1). Step: AckAbove at the value Ack(m, n). MonoN and MonoM: induction up with
    decreases b - a (R2). Diag: induction on n, then MonoN at (n + 1, Ack(m + 1, n - 1)), whose
    requires comes from the induction hypothesis and AckAbove(m, n) (R3, as in W2).
H3. AckAbove, n > 0:  AckAbove(m, n - 1); AckAbove(m - 1, Ack(m, n - 1));
    Diag, n > 0:  Diag(m, n - 1); AckAbove(m, n); MonoN(m, n + 1, Ack(m + 1, n - 1));
    MonoM, a < b:  Step(a, n); Diag(a, n); MonoM(a + 1, b, n);   (with decreases b - a)
    AckMono:  MonoN(m1, n1, n2); MonoM(m1, m2, n2);
*/
