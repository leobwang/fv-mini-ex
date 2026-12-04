// M181 | Bell-LaPadula reference monitor | 15-20 min | ghost spec functions, ghost parameter, compiled bounded quantifier, compiled set comprehension, local check under an invariant, invariant for a callee's requires, done + remaining invariant, match on a request, security lattice, mandatory access control
// GOAL
//   Bell-LaPadula (BLP) mandatory access control, named subset: the simple-security property
//   and the liberal *-property only, fixed levels (tranquility), and no discretionary access
//   matrix (the per-file owner-set permissions that BLP checks on top of the levels).
//   Subjects (processes) and objects (files) are numbered by nat. Level and Flows are E122's
//   diamond: Low, two incomparable compartments Left and Right, and High; Flows(a, b) says data
//   at level a may flow into level b. cl(s) is subject s's clearance, cls(o) object o's
//   classification. The current-access set b holds Acc(s, o, m): s has o open in mode m, Read
//   (observe) or Write, which is BLP's append (a blind write: alter without observing).
//   Secure(cl, cls, b): no read up (a read object's level flows to the reader's clearance) and
//   no write down (whatever a subject reads flows into every object it writes).
//   Part 1. Decide answers Get(t): ok exactly when b + {t} is still Secure, so refusing too much
//   is as wrong as granting too much. It may assume Secure(cl, cls, b). It sees b only through
//   mine, the accesses of t's subject (Of): b is a ghost parameter, which code may not read.
//   Part 2. Serve runs a request sequence: Release(t) drops t, Get(t) adds t exactly when Decide
//   says so (as Apply says). Its ensures say that the final state is Run's, and that it is
//   Secure: BLP's Basic Security Theorem, for every state reached, since every prefix of rs is
//   itself a request sequence. The attacker picks the requests: any subject, object and mode,
//   in any order, repeats and releases of accesses never granted included.
//   Secure, Of, Apply and Run are ghost: code may not call them (an if on Secure is rejected
//   before verification), so the code tests Flows, cl and cls itself.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two methods below have SKELETONs: the order in which those entries are used.

/* SKELETON · Decide
  1. Secure(cl, cls, b) is known (the requires), so b + {t} can break only the instances of
     Secure's two clauses that contain t. mine holds every access that can share one with t
     (the second requires); the rest of b is covered by the first.                     R2, R3
  2. Split on t's mode first (if t.mode == Read … else …). For each mode list them: which
     clauses can t take part in, and paired with which accesses of mine?                      R4
  3. Compute each check in code: a single condition is one Flows test; "for every access of
     mine that ..." is one bounded forall over mine.                                          R1
  4. ok is exactly the conjunction of that mode's checks.                                     W1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" at the
  method's opening brace, related location the ensures, plus "out-parameter 'ok', which is
  subject to definite-assignment rules, might be uninitialized at this return point". Every
  wrong check gives the postcondition error alone, at the same place: a Read check without the
  clearance test, or without the test against the subject's writes; a Write check with Flows
  the wrong way round, one that also demands the writer's clearance (too strict), or one that
  forgets the mode of the other access. To see which branch is wrong, assert the ensures at
  the end of it: the error moves there, "assertion might not hold" (R4). Reading b in code:
  rejected before verification, "ghost variables such as b are allowed only in specification
  contexts". Testing if Secure(cl, cls, b + {t}): rejected too, "assignment to non-ghost
  variable is not allowed in this context, because the statement is in a ghost context".
*/

// BEGIN SPEC
datatype Level = Low | Left | Right | High

predicate Flows(a: Level, b: Level) { a == Low || b == High || a == b }

datatype Mode = Read | Write

// one current access: subject subj has object obj open in mode mode
datatype Acc = Acc(subj: nat, obj: nat, mode: Mode)

// simple security (no read up) and the liberal *-property (no write down)
ghost predicate Secure(cl: nat -> Level, cls: nat -> Level, b: set<Acc>)
{
  && (forall s, o :: Acc(s, o, Read) in b ==> Flows(cls(o), cl(s)))
  && (forall s, o1, o2 :: Acc(s, o1, Read) in b && Acc(s, o2, Write) in b ==> Flows(cls(o1), cls(o2)))
}

// the current accesses of subject s
ghost function Of(b: set<Acc>, s: nat): set<Acc>
{
  set u | u in b && u.subj == s
}

method Decide(cl: nat -> Level, cls: nat -> Level, ghost b: set<Acc>, mine: set<Acc>, t: Acc) returns (ok: bool)
  requires Secure(cl, cls, b)
  requires mine == Of(b, t.subj)
  ensures ok <==> Secure(cl, cls, b + {t})
// END SPEC
{
  if t.mode == Read {
    // WHY: Secure(cl, cls, b) covers every pair without t, and mine holds every access t can pair with
    ok := Flows(cls(t.obj), cl(t.subj))
          && forall v | v in mine && v.mode == Write :: Flows(cls(t.obj), cls(v.obj));
  } else {
    ok := forall u | u in mine && u.mode == Read :: Flows(cls(u.obj), cls(t.obj));
  }
}

/* SKELETON · Serve
  1. Start from b and one loop over the requests, for i := 0 to |rs|; in the body one case per
     request, as Apply has (match rs[i]). A Release is one line.                              R4
  2. A Get(t): build the view Decide asks for from the current state, with the same
     comprehension as Of, call Decide on it, and add t when it says yes.                       R6
  3. Two invariants, by role:
       the current state is Secure: Decide's first requires, which nothing else carries from
       one call to the next                                                                    R5
       finishing from here gives the answer: the done + remaining form of M172                 W2
  4. After the loop nothing is left to serve, and the two invariants give the two ensures.
  W2 is this method with the guide's whole-set checker in place of Decide, so it needs no view.
  Checkpoints. The view built any other way (b' itself, or filtered on the mode instead of the
  subject): "a precondition for this call could not be proved" at the Decide call, related
  location requires mine == Of(b, t.subj). The loop without the first invariant: the same
  message at the Decide call, related locations Decide's requires Secure(cl, cls, b), then a
  clause of Secure; and "a postcondition could not be proved on this return path" on
  ensures Secure(cl, cls, b'). Without the second: that postcondition error on
  ensures b' == Run(cl, cls, b, rs). The second in the prefix form (the state is Run of the
  requests served so far, from b): "this invariant could not be proved to be maintained by the
  loop" on it, and the postcondition error on ensures b' == Run(cl, cls, b, rs). A Get that
  never adds t, or a Release that keeps it: "this invariant could not be proved to be
  maintained by the loop" on the second invariant.
*/

// BEGIN SPEC
datatype Request = Get(t: Acc) | Release(t: Acc)

// what the monitor must do with one request
ghost function Apply(cl: nat -> Level, cls: nat -> Level, b: set<Acc>, r: Request): set<Acc>
{
  match r
  case Get(t) => if Secure(cl, cls, b + {t}) then b + {t} else b
  case Release(t) => b - {t}
}

// the state after serving rs from b, oldest request first
ghost function Run(cl: nat -> Level, cls: nat -> Level, b: set<Acc>, rs: seq<Request>): set<Acc>
  decreases |rs|
{
  if |rs| == 0 then b else Run(cl, cls, Apply(cl, cls, b, rs[0]), rs[1..])
}

method Serve(cl: nat -> Level, cls: nat -> Level, b: set<Acc>, rs: seq<Request>) returns (b': set<Acc>)
  requires Secure(cl, cls, b)
  ensures b' == Run(cl, cls, b, rs)
  ensures Secure(cl, cls, b')
// END SPEC
{
  b' := b;
  for i := 0 to |rs|
    invariant Secure(cl, cls, b')  // WHY: Decide's first requires; only an invariant carries it to the next pass
    invariant Run(cl, cls, b', rs[i..]) == Run(cl, cls, b, rs)
  {
    match rs[i]
    case Get(t) =>
      var mine := set u | u in b' && u.subj == t.subj;
      var ok := Decide(cl, cls, b', mine, t);
      if ok { b' := b' + {t}; }
    case Release(t) =>
      b' := b' - {t};
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Secure(cl, cls, b) already holds, so a Get can break only the instances of Secure's
    clauses that contain the new access t, and each pairs t with an access of the same
    subject: one in mine (R2, R3, W1). In Serve, Decide needs a Secure state at every call, and
    only a loop invariant carries that from one pass to the next (R5).
H2. A Read of o by s: the clearance test, and no write down from o into every object s
    already writes. A Write of o by s: no write down into o from every object s already reads.
    Each "every" is one bounded forall over mine, restricted to the other mode (R1). Serve:
    mine is Of's comprehension over the current state (R6); the two invariants of W2, with
    Secure and Run (R5, W2).
H3. Read:  ok := Flows(cls(t.obj), cl(t.subj))
                 && forall v | v in mine && v.mode == Write :: Flows(cls(t.obj), cls(v.obj));
    Write: ok := forall u | u in mine && u.mode == Read :: Flows(cls(u.obj), cls(t.obj));
    Serve: var mine := set u | u in b' && u.subj == t.subj;
           invariant Secure(cl, cls, b')  invariant Run(cl, cls, b', rs[i..]) == Run(cl, cls, b, rs)
*/
