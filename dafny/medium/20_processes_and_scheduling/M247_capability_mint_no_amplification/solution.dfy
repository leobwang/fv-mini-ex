// M247 | Capability derivation never amplifies authority | 15-20 min | state machine, local inductive invariant, map freshness, fuel-indexed recursive function, induction on fuel, decreases clause, set subset and intersection, trace induction, forall statement, capabilities, seL4 [R55]
// GOAL
//   seL4-style capabilities. A capability (cap) names a kernel object obj (an int) and carries a
//   set of rights over it, drawn from R (read), W (write) and G (grant). The CSpace cs maps cap
//   ids (ints >= 0) to caps, and St(cs) is the kernel state. Each cap records its parent: the
//   cap it was derived from, or -1 for an original cap. These links form the capability
//   derivation tree (CDT). Up(cs, c, n) follows parent links from c at most n times (n is the
//   fuel) and stops early at an original cap or at an id that is not in cs. The steps:
//   CreateOriginal(dst, obj) adds an original cap with all three rights at a fresh id dst (one
//   not in cs); Mint(src, dst, mask) adds at a fresh dst a child of src on src's object whose
//   rights are cs[src].rights * mask (set intersection, so rights can only be dropped);
//   Delete(c) removes a cap that is no cap's parent (a leaf of the CDT). Ids are reused: a
//   deleted id may be handed out again. Init: cs is empty. Next(s, s'): one step, with some
//   parameters, leads from s to s'. IsTrace(tr): tr[0] satisfies Init and every two
//   consecutive states of tr are one Next step apart. Safety(s), no amplification: for every
//   cap c in cs and every fuel n, if Up(cs, c, n) is in cs, then c's rights are a subset (<=)
//   of that ancestor's rights and both name the same obj. Prove Safe: every state of every
//   trace satisfies Safety. The steps do not keep Safety on its own, so you write Inv, a
//   stronger predicate that they do keep. seL4's CNode operations reduced to this subset: no
//   badges, no untyped memory, no Revoke, no CNode slots or guards. Each step is one atomic
//   step under the kernel lock: nothing else runs meanwhile. Up, Init, CreateOriginal, Mint,
//   Delete, Next, Safety and IsTrace are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and the lemma below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// Access rights: read, write, grant.
datatype Right = R | W | G

// A capability: its object, its rights, and the cap it was derived from (-1: an original).
datatype Cap = Cap(obj: int, rights: set<Right>, parent: int)

// The CSpace: cap id -> cap.
type CSpace = map<int, Cap>

// The kernel state.
datatype St = St(cs: CSpace)

// The ancestor reached from c by at most n parent links.
ghost function Up(cs: CSpace, c: int, n: nat): int
  decreases n
{
  if n == 0 || c !in cs || cs[c].parent == -1 then c else Up(cs, cs[c].parent, n - 1)
}

// Boot: no caps.
ghost predicate Init(s: St)
{
  s.cs == map[]
}

// A new original cap, with every right, at a fresh id.
ghost predicate CreateOriginal(s: St, s': St, dst: int, obj: int)
{
  dst >= 0 && dst !in s.cs && s' == St(s.cs[dst := Cap(obj, {R, W, G}, -1)])
}

// seL4_CNode_Mint: a child of src at a fresh id, with src's rights masked.
ghost predicate Mint(s: St, s': St, src: int, dst: int, mask: set<Right>)
{
  && src in s.cs && dst >= 0 && dst !in s.cs
  && s' == St(s.cs[dst := Cap(s.cs[src].obj, s.cs[src].rights * mask, src)])
}

// seL4_CNode_Delete of a leaf: no cap was derived from c.
ghost predicate Delete(s: St, s': St, c: int)
{
  c in s.cs && (forall k :: k in s.cs ==> s.cs[k].parent != c) && s' == St(s.cs - {c})
}

// One step of some kind, with some parameters.
ghost predicate Next(s: St, s': St)
{
  || (exists dst, obj :: CreateOriginal(s, s', dst, obj))
  || (exists src, dst, mask :: Mint(s, s', src, dst, mask))
  || (exists c :: Delete(s, s', c))
}

// No amplification: a cap never has more rights than an ancestor, and names the same object.
ghost predicate Safety(s: St)
{
  forall c, n: nat :: c in s.cs && Up(s.cs, c, n) in s.cs ==>
    s.cs[c].rights <= s.cs[Up(s.cs, c, n)].rights && s.cs[c].obj == s.cs[Up(s.cs, c, n)].obj
}

// A run from boot: Init first, then one Next step between neighbours.
ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Safety itself is a poor choice. It talks about Up, so a proof that a step keeps
  it would need lemmas on how Up changes when cs changes; and it is not even true that the
  steps keep it (question 2 below says where to look). Make Inv LOCAL instead: one forall over
  the caps of cs that compares each derived cap (parent != -1) with its DIRECT parent only,
  never with Up. Two facts about a derived cap c with parent p:
    1. c's rights are a subset of p's rights, and c's obj is p's obj.                         R2
    2. Fact 1 reads s.cs[p], which is well-formed only where p in s.cs is known. How must Inv
       speak about p in s.cs? Ask what CreateOriginal does at a fresh dst that some cap still
       names as its parent. This is the lesson of the problem; the answer is in HINTS H3.     R1
  Each step keeps a local Inv by itself: Dafny checks it inside the TraceInv helper (step 1 of
  SKELETON · Safe), with no step lemma, because Mint and CreateOriginal write only at a fresh
  id and Delete removes only a leaf.
  Checkpoints, each on a copy of the solution. Inv left `true` (the stub's): 3 errors, all in
  UpBound: "a postcondition could not be proved on this return path" twice (related locations
  the rights part and the obj part of its last ensures) and "a precondition for this call
  could not be proved" at its recursive call (related location `c in cs`). Inv := Safety: 2
  errors, the postcondition message in TraceInv (related locations Inv's body and Safety's
  forall) and the same precondition message at UpBound's recursive call. A wrong answer to
  question 2 gives the same two messages (HINTS H3 has that checkpoint).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
ghost predicate Inv(s: St)
{
  forall c :: c in s.cs && s.cs[c].parent != -1 ==>
    var p := s.cs[c].parent;
    // WHY: `&&`, not `==>`. With a dangling parent id, CreateOriginal could reuse that id for a
    // cap on another object, and the child would suddenly have an unrelated parent.
    p in s.cs && s.cs[c].rights <= s.cs[p].rights && s.cs[c].obj == s.cs[p].obj
}

/* SKELETON · Safe
  1. A helper TraceInv(tr, k) with {:induction false}: requires IsTrace(tr) && 0 <= k < |tr|,
     ensures Inv(tr[k]). Induction on k: for k > 0 the recursive call at k - 1 is the
     induction hypothesis, and IsTrace links tr[k - 1] to tr[k] by Next, so Dafny shows the
     step keeps Inv by itself: no further step. For k == 0, Init gives Inv: no step.         R4
  2. A helper UpBound(cs, c, n) with {:induction false}, the local-to-global lemma: from
     Inv(St(cs)) and c in cs, it concludes Up(cs, c, n) in cs, then what Safety says about
     this one c and n. The first conclusion is what lets the second one read
     cs[Up(cs, c, n)]. Induction on the fuel n: when n > 0 and c has a parent, the recursive
     call at c's parent with fuel n - 1, then Inv's fact 1 at c and transitivity of <= do the
     rest (no step: set reasoning is automatic). The recursive call changes c and n together,
     so write `decreases n`. (Without {:induction false} and with `decreases n`, Dafny's own
     induction proves UpBound even with an empty body. Write the call anyway: it is the proof
     you can read, and TraceInv's induction, step 1, Dafny does not do by itself.)           R3, R2
  3. A helper InvSafety(s): requires Inv(s), ensures Safety(s). Its body is one forall
     statement over c and n: nat with c in s.cs, calling UpBound. One lemma call: no
     `ensures` on the statement.                                                             R5
  4. Safe's body: one forall statement over the indices of tr. Its body makes two calls
     (TraceInv, then InvSafety), so the statement needs its own `ensures Safety(tr[i])`.  R6, W1
  Checkpoints, each on a copy of the solution. The stub (empty body): 1 error, "a
  postcondition could not be proved on this return path", related location Safe's ensures.
  TraceInv without its recursive call: 1 error, the same message in TraceInv, related
  location Inv's forall. UpBound without its recursive call: 3 errors, the same message at
  the `{` after `if`, one per conclusion. UpBound without `decreases n`: 2 errors, "cannot
  prove termination; try supplying a decreases clause" and "decreases expression at index 1
  must be bounded below by 0", both at the recursive call. Safe's forall statement without
  its `ensures`: two warnings ("the conclusion of the body of this forall statement will not
  be known outside the forall statement" and "Could not find a trigger") plus Safe's
  postcondition error.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

lemma {:induction false} TraceInv(tr: seq<St>, k: int)
  requires IsTrace(tr) && 0 <= k < |tr|
  ensures Inv(tr[k])
{
  // WHY: the induction hypothesis; Dafny checks by itself that the Next step keeps Inv.
  if k > 0 { TraceInv(tr, k - 1); }
}

lemma {:induction false} UpBound(cs: CSpace, c: int, n: nat)
  requires Inv(St(cs)) && c in cs
  ensures Up(cs, c, n) in cs
  ensures cs[c].rights <= cs[Up(cs, c, n)].rights && cs[c].obj == cs[Up(cs, c, n)].obj
  // WHY: the call below passes a different c, so the default measure (cs, c, n) fails.
  decreases n
{
  // WHY: one link up, then the hypothesis at the parent; <= is transitive with no step.
  if n > 0 && cs[c].parent != -1 { UpBound(cs, cs[c].parent, n - 1); }
}

lemma InvSafety(s: St)
  requires Inv(s)
  ensures Safety(s)
{
  forall c, n: nat | c in s.cs { UpBound(s.cs, c, n); }
}

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  // WHY: two calls in the body, so the statement states its own conclusion.
  forall i | 0 <= i < |tr| ensures Safety(tr[i]) {
    TraceInv(tr, i);
    InvSafety(tr[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety mentions Up, a walk of any length; the steps change one entry at a time. Carry a
    LOCAL invariant (each cap against its direct parent, R1, R2) and prove Safety from it at
    the end by induction on the fuel (R3, as W1 does for clue points). Safe is then R4, R5,
    R6.
H2. Inv: for every derived cap c with parent p, c's rights <= p's and the same obj, behind
    the right use of p in s.cs (question 2 of SKELETON · Inv; the answer is H3).
    TraceInv: the recursive call only. UpBound: `if n > 0 && cs[c].parent != -1 { UpBound(cs,
    cs[c].parent, n - 1); }` with `decreases n`. InvSafety: forall c, n: nat | c in s.cs.
    Safe: forall i | 0 <= i < |tr| ensures Safety(tr[i]) { … two calls … }.
H3. forall c :: c in s.cs && s.cs[c].parent != -1 ==>
      var p := s.cs[c].parent;
      p in s.cs && s.cs[c].rights <= s.cs[p].rights && s.cs[c].obj == s.cs[p].obj
    The guard is `&&`, not `==>`: a dangling parent id can be reused by CreateOriginal for a
    cap on another object. Checkpoint, the guard written as `p in s.cs ==> …`: 2 errors, the
    postcondition message in TraceInv (related locations its ensures and Inv's forall) and the
    precondition message at UpBound's recursive call.
    lemma {:induction false} UpBound(cs: CSpace, c: int, n: nat)
      requires Inv(St(cs)) && c in cs
      ensures Up(cs, c, n) in cs
      ensures cs[c].rights <= cs[Up(cs, c, n)].rights && cs[c].obj == cs[Up(cs, c, n)].obj
      decreases n
*/
