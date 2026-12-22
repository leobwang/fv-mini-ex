// M206 | tRRD and tFAW | 15-20 min | ghost datatype field, sequence suffix invariant, running maximum, witness for a negated forall, forall statement, optimality postcondition, DRAM timing, memory hierarchy
// GOAL
//   A DRAM chip stores bits in banks; a bank is an array of rows, and ACT (activate) copies one
//   row of a bank into that bank's row buffer, where it can be read or written. A rank is a set
//   of DRAM chips that receive each command together (one chip-select signal) and act on it in
//   lockstep. Time is a nat cycle counter, and ACTs issue at increasing cycles. JEDEC, the body
//   that publishes the DRAM standards, sets many timing rules; this problem keeps two rank-wide
//   ACT rules only, in scaled-down cycle counts, not real DDR4/HBM values (DDR4: PC main memory;
//   HBM: the stacked memory on GPUs). tRRD = 2 (row-to-row activation delay): two consecutive
//   ACTs (any banks) are at least tRRD cycles apart. tFAW = 10 (four-activate window): an ACT and
//   the fourth ACT after it are at least tFAW cycles apart, so no window of tFAW cycles holds five
//   ACTs. Per-bank rules (such as E127's tRC, ACT to the next ACT in the same bank, and tRP,
//   precharge to ACT) and every other command are out of scope. ActsOK(acts) says a sequence of
//   ACT cycles obeys both rules.
//   The scheduler's state Rank(acts, last4): acts is every ACT cycle so far, oldest first. It is
//   a GHOST field, as M205's trace: specs, lemmas and ghost code may use it, compiled code may
//   not (a real controller does not store its whole history). last4 is the controller's
//   register, holding up to four of the most recent ACT cycles.
//   1. Write Valid(r) (a ghost predicate, E046): what last4 holds, plus what Activate needs to
//      know about acts. The frozen lemma Start, with its EMPTY body, checks that the empty rank
//      Rank([], []) is Valid.
//   2. Write Activate(r, now): issue the next ACT at the EARLIEST cycle t >= now at which the
//      history r.acts + [t] still obeys both rules (E127's optimality, with the bounds read from
//      last4), and return the new state, with at most four entries in last4.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, or uncomment its
//   probes where it has no step, and see what the verifier says).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Valid and Activate below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const tRRD := 2
const tFAW := 10

// acts: every ACT cycle so far, oldest first (ghost). last4: the controller's register.
datatype Rank = Rank(ghost acts: seq<nat>, last4: seq<nat>)

// One rule per line: consecutive ACTs at least tRRD apart; an ACT and the fourth one after it
// at least tFAW apart.
ghost predicate ActsOK(acts: seq<nat>)
{
  && (forall i :: 0 <= i && i + 1 < |acts| ==> acts[i + 1] >= acts[i] + tRRD)
  && (forall i :: 0 <= i && i + 4 < |acts| ==> acts[i + 4] >= acts[i] + tFAW)
}
// END SPEC

/* SKELETON · Valid
  Valid is a list of conjuncts, && one per line, each checked assuming the lines above it.
  Valid(r) is all that Activate knows about r, and Activate must give it back for r'.
  1. The register's length: the smaller of |r.acts| and 4, as an if-expression (there is no
     built-in min). It goes first: it makes the slice of step 2 well-formed.                  R1
  2. The register's contents: the last |r.last4| entries of acts, as one suffix slice,
     r.last4 == r.acts[|r.acts| - |r.last4|..]. With step 1 it puts the last ACT at the end of
     last4 and, once four are held, the fourth-back ACT at last4[0].                           R1
  3. One more line, about r.acts alone. Find it from the failing ensures: Activate must prove
     ActsOK(r'.acts) for r'.acts == r.acts + [t], and the new ACT only adds the pairs that end
     at t. What must already be true of the pairs inside r.acts?
  Checkpoints (with a finished Activate). Valid = true (the stub): four errors. Three are "a
  postcondition could not be proved on this return path": two at ensures ActsOK(r'.acts)
  (related locations: the tRRD and the tFAW line of ActsOK) and one at ensures Valid(r') &&
  |r'.last4| <= 4 (related location: |r'.last4| <= 4). The fourth is "a precondition for this
  call could not be proved" at your lemma call, with the related location on the lemma's tFAW
  requires line. Steps 1–2 only: two errors, both at ensures ActsOK(r'.acts), with the related
  locations the tRRD and the tFAW line of ActsOK. Step 2 above step 1: "lower bound out of
  range" on the slice. Step 1 weakened to |r.last4| <= 4 && |r.last4| <= |r.acts|: two errors
  at ensures Valid(r') && |r'.last4| <= 4, both with the related location your step 3 line, and
  then the tRRD line, resp. the tFAW line, of ActsOK: a register shorter than it should be makes
  Activate skip a bound.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Valid(r: Rank)
// END SPEC
{
  && ActsOK(r.acts)
  && |r.last4| == (if |r.acts| < 4 then |r.acts| else 4)
  && r.last4 == r.acts[|r.acts| - |r.last4|..]
}

// BEGIN SPEC
lemma Start()
  ensures Valid(Rank([], []))
{
}
// END SPEC

/* SKELETON · Activate
  1. Read the register only: n := |r.last4|. Code may not read the ghost r.acts.
  2. t := now; then one if per rule, as in E127, each raising t to that rule's bound when the
     bound exists: tRRD needs one ACT held (n >= 1, the last ACT r.last4[n - 1]); tFAW needs
     four (n == 4, the fourth-back ACT r.last4[0]).                                       R1, E127
  3. Above Activate, a helper lemma for the last ensures (any name will do):
       lemma TooEarly(acts: seq<nat>, u: nat)
     requires: u is below the tRRD bound or below the tFAW bound of acts (one || line per rule,
     each with its length guard, |acts| >= 1 or |acts| >= 4); ensures !ActsOK(acts + [u]).
     Body: var a := acts + [u]; then one if per rule, and in each an assert naming the broken
     pair as two entries of a: the new ACT a[|acts|] and the entry it is too close to.        R2
  4. In Activate, after t is final: a forall statement over u: nat with now <= u < t, whose
     body calls the lemma at r.acts and u.                                                R3, W1
  5. The new state: r' := Rank(r.acts + [t], the new register). The register gets t at its
     end, and first drops its oldest entry (r.last4[1..]) when it already holds four. Nothing
     else to prove: Valid(r'), ActsOK(r'.acts) and |r'.last4| <= 4 need no step.            R1
  Checkpoints (with the finished Valid). Without the tFAW if: one error, "a postcondition could
  not be proved on this return path" at ensures Valid(r') && |r'.last4| <= 4, with related
  locations your ActsOK line of Valid and the tFAW line of ActsOK. Without the tRRD if: the
  same, with the tRRD line. Without the forall statement: one error, at ensures forall u: nat ::
  now <= u < t ==> !ActsOK(r.acts + [u]). Without one assert of the lemma: one error, at the
  lemma's ensures !ActsOK(acts + [u]), pointing at that branch. Never dropping the oldest: one
  error at ensures Valid(r') && …, related location your length line. Reading r.acts in code
  (n := |r.acts|): rejected before verification, "assignment to non-ghost variable is not
  allowed in this context, because the statement is in a ghost context" at each assignment to t
  or r' inside an if on n (the plain t := now is accepted).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

lemma TooEarly(acts: seq<nat>, u: nat)
  requires || (|acts| >= 1 && u < acts[|acts| - 1] + tRRD)
           || (|acts| >= 4 && u < acts[|acts| - 4] + tFAW)
  ensures !ActsOK(acts + [u])
{
  var a := acts + [u];
  if |acts| >= 1 && u < acts[|acts| - 1] + tRRD {
    assert a[|acts|] < a[|acts| - 1] + tRRD;   // WHY: names the broken pair (R2)
  } else {
    assert a[|acts|] < a[|acts| - 4] + tFAW;
  }
}

// BEGIN SPEC
method Activate(r: Rank, now: nat) returns (r': Rank, t: nat)
  requires Valid(r)
  ensures Valid(r') && |r'.last4| <= 4
  ensures r'.acts == r.acts + [t]
  ensures t >= now
  ensures ActsOK(r'.acts)
  ensures forall u: nat :: now <= u < t ==> !ActsOK(r.acts + [u])
// END SPEC
{
  var n := |r.last4|;
  t := now;
  if n >= 1 && t < r.last4[n - 1] + tRRD { t := r.last4[n - 1] + tRRD; }
  if n == 4 && t < r.last4[0] + tFAW { t := r.last4[0] + tFAW; }
  forall u: nat | now <= u < t
    ensures !ActsOK(r.acts + [u])
  {
    TooEarly(r.acts, u);
  }
  if n < 4 {
    r' := Rank(r.acts + [t], r.last4 + [t]);
  } else {
    r' := Rank(r.acts + [t], r.last4[1..] + [t]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Valid ties the register to the history, its length and its contents (a suffix slice, R1),
    and needs one line about acts alone: ActsOK(r'.acts) cannot hold unless the old pairs were
    fine. Activate is E127's raise over the bounds the register holds, a new register (R1), and
    a forall statement (R3) for the last ensures.
H2. The new ACT at t adds just two pairs that end at t: (last ACT, t) for tRRD and (fourth-back
    ACT, t) for tFAW. !ActsOK(acts + [u]) says SOME pair breaks a rule: name that pair with an
    assert (R2), in a helper lemma with one branch per rule, and call it for every u in a forall
    statement (R3, W1).
H3. Valid: && ActsOK(r.acts)
           && |r.last4| == (if |r.acts| < 4 then |r.acts| else 4)
           && r.last4 == r.acts[|r.acts| - |r.last4|..]
    lemma TooEarly(acts: seq<nat>, u: nat)
      requires || (|acts| >= 1 && u < acts[|acts| - 1] + tRRD)
               || (|acts| >= 4 && u < acts[|acts| - 4] + tFAW)
      ensures !ActsOK(acts + [u])
    Its tRRD branch: assert a[|acts|] < a[|acts| - 1] + tRRD;
    Activate: forall u: nat | now <= u < t ensures !ActsOK(r.acts + [u]) { TooEarly(r.acts, u); }
*/
