// M162 | Swapping non-conflicting neighbours | 12-18 min | lemmas, induction, decreases, sequence extensionality, maps, forall statement, state-passing semantics, conflict serializability, transactions
// GOAL
//   A history h is a seq of operations run one at a time in order (h[i] runs at time i). An
//   operation is Read(t, k) or Write(t, k, v): transaction t (a nat id) reads key k (a nat), or
//   writes the int v to it. The database db is a map<nat, int>; Get(db, k) is db[k], or 0 for an
//   absent key. Apply(db, op) is the state after op (a Read leaves db alone). Final(db, h) is the
//   state after the whole history, and ReadsOf(db, h, t) the values t's Reads see, in order, both
//   computed front to back, handing the state on. Two operations CONFLICT when they belong to
//   different transactions, touch the same key, and at least one is a Write. Swap(h, i)
//   exchanges the neighbours h[i] and h[i + 1]. Prove SwapEquiv: when the two neighbours belong
//   to different transactions and do not conflict, the swap changes neither the final state nor
//   what any transaction reads, from every starting db. (Both requires are needed: two ops of
//   one transaction never Conflict, yet Write(t, k, 1) and Write(t, k, 2) swapped change Final.)
//   This is the step of the conflict-serializability theorem. The precedence graph of h has an
//   edge t -> u when an operation of t conflicts with a later operation of u (M161); when it has
//   no cycle, such swaps reorder h into a serial history, one transaction after another. The
//   lemma FinalAppend is given, proved.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int)

predicate Conflict(a: Op, b: Op) {
  a.t != b.t && a.k == b.k && (a.Write? || b.Write?)
}

function Get(db: map<nat, int>, k: nat): int { if k in db then db[k] else 0 }

function Apply(db: map<nat, int>, op: Op): map<nat, int> {
  match op
  case Read(_, _) => db
  case Write(_, k, v) => db[k := v]
}

function Final(db: map<nat, int>, h: seq<Op>): map<nat, int>
  decreases |h|
{
  if |h| == 0 then db else Final(Apply(db, h[0]), h[1..])
}

function ReadsOf(db: map<nat, int>, h: seq<Op>, t: nat): seq<int>
  decreases |h|
{
  if |h| == 0 then []
  else (if h[0].Read? && h[0].t == t then [Get(db, h[0].k)] else []) + ReadsOf(Apply(db, h[0]), h[1..], t)
}

function Swap(h: seq<Op>, i: nat): seq<Op>
  requires i + 1 < |h|
{
  h[..i] + [h[i + 1], h[i]] + h[i + 2..]
}
// END SPEC

// GIVEN (complete): running p + q is running p, then running q from the state p ends in.
// Its proof is the model for the helper lemma in step 1 of the SKELETON.
lemma {:induction false} FinalAppend(db: map<nat, int>, p: seq<Op>, q: seq<Op>)
  ensures Final(db, p + q) == Final(Final(db, p), q)
  decreases |p|
{
  if |p| == 0 {
    assert p + q == q;
  } else {
    assert (p + q)[1..] == p[1..] + q;
    FinalAppend(Apply(db, p[0]), p[1..], q);
  }
}

/* SKELETON · SwapEquiv
  1. A helper lemma of your own, after SwapEquiv's closing brace (./check accepts your own
     declarations after END SPEC): FinalAppend for ReadsOf. What t reads in p + q is what it reads in p, then
     what it reads in q started from the state p ENDS in (not from db).                  W1
     Prove it the way FinalAppend is proved: induction on p with decreases |p|, an assert in
     each branch, and the recursive call at the next state Apply(db, p[0]).          R1, R2
  2. In SwapEquiv, name the parts: x := h[..i], a := h[i], b := h[i + 1], r := h[i + 2..].
     Assert that h is x + ([a, b] + r), and that Swap(h, i) is x + ([b, a] + r).         R3
  3. The neighbours commute. From d := Final(db, x), applying a then b gives the same state
     as b then a: assert that equation of Apply terms. The verifier splits the Read/Write
     cases by itself (different transactions and no conflict: different keys, or no Write).
                                                                                    R4, W2
  4. The final state: FinalAppend at x and each of the two tails, [a, b] + r and [b, a] + r.
     After step 3 the two tails' runs agree by themselves.                               R2
  5. The reads: a forall statement over t, whose body calls your helper at x and each tail.
     Every t needs its own calls, so they go inside the block.                           R5
  Checkpoints. The stub {}: "a postcondition could not be proved on this return path" twice,
  one for each ensures. Without one assert of step 2, or without step 3: that error on the
  first ensures, plus "possible violation of postcondition of forall statement" on the forall
  of step 5. Without one FinalAppend call of step 4: only the postcondition error, on the
  first ensures. Without one helper call in step 5: only the forall error. The helper without
  decreases |p|: "cannot prove termination; try supplying a decreases clause" at its
  recursive call. The helper's recursive call at db instead of Apply(db, p[0]): "a
  postcondition could not be proved on this return path" in the helper's else branch. The
  helper with q started from db instead of Final(db, p) (it is then false): that error, plus
  the forall error in SwapEquiv.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma SwapEquiv(db: map<nat, int>, h: seq<Op>, i: nat)
  requires i + 1 < |h| && h[i].t != h[i + 1].t && !Conflict(h[i], h[i + 1])
  ensures Final(db, Swap(h, i)) == Final(db, h)
  ensures forall t :: ReadsOf(db, Swap(h, i), t) == ReadsOf(db, h, t)
// END SPEC
{
  var x, a, b, r := h[..i], h[i], h[i + 1], h[i + 2..];
  assert h == x + ([a, b] + r);
  assert Swap(h, i) == x + ([b, a] + r);
  var d := Final(db, x);
  // WHY: the verifier never compares two states by itself; this one equation (Read/Write cases
  // split automatically) is the whole two-operation case.
  assert Apply(Apply(d, a), b) == Apply(Apply(d, b), a);
  FinalAppend(db, x, [a, b] + r);
  FinalAppend(db, x, [b, a] + r);
  forall t ensures ReadsOf(db, Swap(h, i), t) == ReadsOf(db, h, t) {
    ReadsAppend(db, x, [a, b] + r, t);
    ReadsAppend(db, x, [b, a] + r, t);
  }
}

// ReadsAppend: what t reads in p + q is what it reads in p, then in q from the state p ends in.
lemma {:induction false} ReadsAppend(db: map<nat, int>, p: seq<Op>, q: seq<Op>, t: nat)
  ensures ReadsOf(db, p + q, t) == ReadsOf(db, p, t) + ReadsOf(Final(db, p), q, t)
  // WHY: the state db comes first and changes in the call, so the default measure fails.
  decreases |p|
{
  if |p| == 0 {
    assert p + q == q;
  } else {
    assert (p + q)[1..] == p[1..] + q;
    ReadsAppend(Apply(db, p[0]), p[1..], q, t);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three pieces: what is before the pair, the pair, what is after. Append lemmas (FinalAppend
    and your ReadsOf one, W1) cut the run at x; the pair itself needs one fact about two Applys
    (R4, W2). Splitting h needs asserts (R3), and the reads need a forall statement (R5).
H2. The helper: ReadsAppend(db, p, q, t) with ensures ReadsOf(db, p + q, t) ==
    ReadsOf(db, p, t) + ReadsOf(Final(db, p), q, t), proved like FinalAppend (R1, R2). In
    SwapEquiv: assert h == x + ([a, b] + r); the same for Swap(h, i) with [b, a]; then
    assert Apply(Apply(d, a), b) == Apply(Apply(d, b), a); with d := Final(db, x).
H3. lemma {:induction false} ReadsAppend(db: map<nat, int>, p: seq<Op>, q: seq<Op>, t: nat)
      ensures ReadsOf(db, p + q, t) == ReadsOf(db, p, t) + ReadsOf(Final(db, p), q, t)
      decreases |p|
    (body: FinalAppend's, with ReadsAppend(Apply(db, p[0]), p[1..], q, t) as the call)
    SwapEquiv, after steps 2 and 3:
      FinalAppend(db, x, [a, b] + r); FinalAppend(db, x, [b, a] + r);
      forall t ensures ReadsOf(db, Swap(h, i), t) == ReadsOf(db, h, t) {
        ReadsAppend(db, x, [a, b] + r, t); ReadsAppend(db, x, [b, a] + r, t);
      }
*/
