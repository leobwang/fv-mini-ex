// E128 | Earliest legal ACT | 2-3 min | method, out-parameter, if statement, running maximum, optimality postcondition, cycle counter, DRAM timing, memory hierarchy
// GOAL
//   A DRAM bank opens a row with ACT (activate) and closes it with PRE (precharge). Time is a
//   nat cycle counter. JEDEC subset: one bank, two timing rules only, tRP = 4 (a PRE to the next
//   ACT) and tRC = 12 (an ACT to the next ACT), scaled-down cycle counts, not real DDR4/HBM
//   values. Bank(lastAct, lastPre) holds the cycles of the bank's last ACT and last PRE (any
//   values: either rule may be the one that binds). CanAct(b, now, t): an ACT may issue at
//   cycle t, which is not before the current cycle now and obeys both rules. It is a ghost
//   predicate (E046): specs may use it, code may not. Write EarliestAct(b, now): the first
//   cycle t >= now with CanAct, so it is legal and no earlier cycle u, now <= u < t, is.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · EarliestAct
  1. Start t at the first rule, "not before now": t := now;.                               R1
  2. Raise t to each timing bound in turn, one if statement per rule (PRE + tRP, then
     ACT + tRC, either order). After each, t is at least every bound seen so far and
     equal to one of them.                                                                 R1
  3. Nothing else to write. The first postcondition holds because t is at least every
     bound; the second because t EQUALS one of them, so every earlier u is below that
     bound and breaks its rule.                                                            R2, W1
  Checkpoints. Without one of the two if statements: "a postcondition could not be proved
  on this return path" at ensures CanAct(b, now, t), with the related location on that
  rule's line of CanAct. Starting from t := 0 instead of now: the same, on the t >= now line.
  An answer that is legal but late (adding the bounds, or <= with + 1 in the ifs): the
  same error at the second ensures, the forall. An if / else if chain that stops at the
  first bound above now: the first ensures again, on the line of the bound it skipped.
*/

// BEGIN SPEC
const tRP := 4
const tRC := 12

datatype Bank = Bank(lastAct: nat, lastPre: nat)

ghost predicate CanAct(b: Bank, now: nat, t: nat)
{
  && t >= now
  && t >= b.lastPre + tRP
  && t >= b.lastAct + tRC
}

method EarliestAct(b: Bank, now: nat) returns (t: nat)
  ensures CanAct(b, now, t)
  ensures forall u: nat :: now <= u < t ==> !CanAct(b, now, u)
// END SPEC
{
  t := now;
  if t < b.lastPre + tRP { t := b.lastPre + tRP; }
  if t < b.lastAct + tRC { t := b.lastAct + tRC; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The earliest legal cycle is the largest of three lower bounds: now, b.lastPre + tRP and
    b.lastAct + tRC. Dafny has no built-in max; compute it in t with if statements (R1).
H2. t := now; then raise t to each timing bound with one if statement each (R1). The second
    ensures needs t to EQUAL one bound, not just to exceed them all (R2, W1).
H3. t := now;
    if t < b.lastPre + tRP { t := b.lastPre + tRP; }
    (and the same line for the ACT bound)
*/
