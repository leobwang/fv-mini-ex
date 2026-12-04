// M103 | Subset construction | 15-20 min | NFA, subset construction, set comprehension over two variables, :| witnesses, induction from a new start set, {:induction false}
// GOAL
//   An NFA (nondeterministic finite automaton) has states of type nat. delta(q, c) is the SET of
//   states it may move to from q on the character c, start is the set of start states and acc the
//   set of accepting states. Path(n, q, w, q2) says some choice of moves, reading the word w first
//   character first, leads from q to q2. NAccepts(n, w) says some path on w leads from a start
//   state to an accepting state. The subset construction follows every choice at once: it is a
//   DFA whose state is a SET of NFA states. Write StepSet(n, Q, c): every state that some state in
//   Q may move to on c. DRun(n, Q, w) applies StepSet once per character, and DAccepts(n, w) holds
//   when the set reached from n.start meets n.acc (A * B is set intersection). Prove DRunPaths:
//   q2 is in the set reached from Q exactly when some path on w leads from a state in Q to q2.
//   Then prove SubsetCorrect: the DFA and the NFA accept the same words. Sets of nat are the only
//   values, and nothing can fail. Finiteness of the state space is not modeled (a state may be
//   any nat, so the DFA has no 2^k bound): only acceptance is compared. DRunPaths carries
//   {:induction false}: Dafny would otherwise prove it with an empty body by automatic
//   induction, so your proof makes the recursive call itself. A lemma of your own without the
//   attribute would get that automatic induction back, so the word lemma is banned outside the
//   spec regions (helper functions are allowed).
// BANNED: lemma
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//   The guide's proofs are ghost methods, not lemmas (the ban covers it too): same statements,
//   and no automatic induction.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemmas below have a SKELETON: the order in which those entries are used.

/* SKELETON · StepSet
  1. One set comprehension with TWO bound variables: a state q in Q, and a state p in
     n.delta(q, c). It collects p. Each variable is bounded by a membership in the range,
     which is how Dafny knows the result is finite.                                           R1
  Checkpoints. The one-variable form set p | exists q :: q in Q && p in n.delta(q, c) is
  rejected before verification: "the result of a set comprehension must be finite, but Dafny's
  heuristics can't figure out how to produce a bounded set of values for 'p'". The stub's {}
  type-checks, but under the proofs the SKELETONs below describe it leaves one error,
  "assertion might not hold", at DRunPaths's assert that p is in StepSet(n, Q, w[0]).
*/

// BEGIN SPEC
datatype NFA = NFA(delta: (nat, char) -> set<nat>, start: set<nat>, acc: set<nat>)

predicate Path(n: NFA, q: nat, w: seq<char>, q2: nat)
  decreases |w|
{
  if |w| == 0 then q == q2 else exists p :: p in n.delta(q, w[0]) && Path(n, p, w[1..], q2)
}

predicate NAccepts(n: NFA, w: seq<char>)
{
  exists q, q2 :: q in n.start && q2 in n.acc && Path(n, q, w, q2)
}

function StepSet(n: NFA, Q: set<nat>, c: char): set<nat>
// END SPEC
{
  set q, p | q in Q && p in n.delta(q, c) :: p
}

/* SKELETON · DRunPaths
  1. Induction on w. Only |w| > 0 needs a proof: for the empty word DRun returns Q, a path
     stays where it is, and Dafny sees the equivalence by itself.
  2. |w| > 0: DRun(n, Q, w) unfolds by itself to DRun from StepSet(n, Q, w[0]) on w[1..]. Call
     DRunPaths on w[1..] with THAT set in place of Q, and the same n and q2: the induction
     hypothesis from a new start set.                                                         R2
  3. Left to right (q2 in the set ==> some path) needs nothing more.
  4. Right to left, under if exists q :: q in Q && Path(n, q, w, q2) { … }: name that q with
     :|, then name its first move p (Path(n, q, w, q2) unfolds to an exists over p).         R3
     The hypothesis now needs a witness for its exists over StepSet(n, Q, w[0]): assert that p
     is in that set.                                                                          R4
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the body's opening brace. Without the step 2 call, or with Q in place of the new
  set: the same error, reported at the start of the line if exists q :: … (the path that skips
  that if: left to right fails). Without the step 4 assert: the same error, at that if's
  opening brace. The step 2 call placed before if |w| > 0: "index out of range" at w[0].
*/

// BEGIN SPEC
function DRun(n: NFA, Q: set<nat>, w: seq<char>): set<nat>
  decreases |w|
{
  if |w| == 0 then Q else DRun(n, StepSet(n, Q, w[0]), w[1..])
}

lemma {:induction false} DRunPaths(n: NFA, Q: set<nat>, w: seq<char>, q2: nat)
  ensures q2 in DRun(n, Q, w) <==> exists q :: q in Q && Path(n, q, w, q2)
  decreases |w|
// END SPEC
{
  if |w| > 0 {
    DRunPaths(n, StepSet(n, Q, w[0]), w[1..], q2);
    if exists q :: q in Q && Path(n, q, w, q2) {
      var q :| q in Q && Path(n, q, w, q2);
      var p :| p in n.delta(q, w[0]) && Path(n, p, w[1..], q2);
      // WHY: the hypothesis's exists over StepSet(n, Q, w[0]) needs this term to find p.
      assert p in StepSet(n, Q, w[0]);
    }
  }
}

/* SKELETON · SubsetCorrect
  1. One direction per if: if DAccepts(n, w) { … } and if NAccepts(n, w) { … }.
  2. DAccepts: the intersection is not empty, so name a state q2 in it with :|. Call DRunPaths
     at n.start, w and q2. The exists of NAccepts then follows by itself.                    R3
  3. NAccepts: name its q and q2 with one :|, call DRunPaths the same way, then assert that q2
     is in the intersection: one member makes a set non-empty.                            R3, R5
     W1 is this shape for a one-letter word, with no lemma to call.
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the body's opening brace. Without the step 3 assert: the same error, at the opening
  brace of if NAccepts(n, w). Without the step 2 call: the same error, reported at the start of
  the line if NAccepts(n, w) (the path that skips that if). Without the step 3 call: "assertion
  might not hold" at the step 3 assert.
*/

// BEGIN SPEC
predicate DAccepts(n: NFA, w: seq<char>)
{
  DRun(n, n.start, w) * n.acc != {}
}

lemma SubsetCorrect(n: NFA, w: seq<char>)
  ensures DAccepts(n, w) <==> NAccepts(n, w)
// END SPEC
{
  if DAccepts(n, w) {
    var q2 :| q2 in DRun(n, n.start, w) * n.acc;
    DRunPaths(n, n.start, w, q2);
  }
  if NAccepts(n, w) {
    var q, q2 :| q in n.start && q2 in n.acc && Path(n, q, w, q2);
    DRunPaths(n, n.start, w, q2);
    assert q2 in DRun(n, n.start, w) * n.acc;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. StepSet is one set comprehension over two bound variables (R1). DRunPaths is an induction
    on w whose hypothesis is about a different set, StepSet(n, Q, w[0]) (R2). SubsetCorrect is
    DRunPaths at n.start plus :| witnesses (R3).
H2. In DRunPaths, beyond the call, only "a path ==> q2 in DRun" needs steps: name q, then its
    first move p (R3), then assert p is in StepSet(n, Q, w[0]) (R4). In SubsetCorrect, one if per direction; the
    NAccepts direction ends by asserting a member of the intersection (R5, W1).
H3. StepSet:      set q, p | q in Q && p in n.delta(q, c) :: p
    DRunPaths:    if |w| > 0 { DRunPaths(n, StepSet(n, Q, w[0]), w[1..], q2);
                    if exists q :: q in Q && Path(n, q, w, q2) { var q :| q in Q && …;
                      var p :| p in n.delta(q, w[0]) && Path(n, p, w[1..], q2);
                      assert p in StepSet(n, Q, w[0]); } }
    SubsetCorrect: if DAccepts(n, w) { var q2 :| q2 in DRun(n, n.start, w) * n.acc; call }
                   if NAccepts(n, w) { var q, q2 :| …; call; assert q2 in DRun(…) * n.acc; }
*/
