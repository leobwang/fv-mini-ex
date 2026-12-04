// M071 | Simple walks suffice | 5-10 min | walks, strong induction, lemma out-parameter, :| on a negated forall, sequence cuts
// GOAL
//   g is a directed graph given by adjacency lists: its vertices are 0 .. |g| - 1, and g[u] lists
//   the successors of u. A walk p is a nonempty sequence of vertices in which each vertex is a
//   successor of the one before it (IsWalk); WalkFromTo(g, p, s, t) adds that it starts at s and
//   ends at t. Distinct(p) says no vertex occurs twice in p (a simple walk, or path). Prove Simple:
//   from any walk from s to t, construct a simple walk q from s to t with no more vertices, by
//   cutting out the stretch between two occurrences of a repeated vertex. Simple is a lemma with
//   an out-parameter q: the walk it returns. It carries {:induction false} (Dafny's automatic
//   induction is off, so every induction hypothesis is a call you write) and decreases |p| (a
//   call on any shorter walk counts as smaller).
//
// GUIDE
//   Entries R1–R3 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Simple
  1. Start from q := p. If p is already Distinct it is the answer: nothing else to do.         R2
  2. Otherwise (if !Distinct(p) { … }) p repeats a vertex. In that branch Distinct's negated
     forall is an exists: name, by `:|`, two different positions that hold the same vertex
     (the negation of Distinct's body).                                                        R1
  3. Cut out the detour between the two visits: one of the two visits and everything between
     them, written with two slices as in R3 (pick R3's a and b yourself). Cut right, the
     verifier knows by itself that the result is again a walk from s to t and strictly shorter:
     the one new neighbour pair is an edge of p because the two visits hold the same vertex
     (R3), and if the first visit is at position 0, the cut starts at the second visit, which
     is also s. Cut one position too far and an edge or an endpoint is lost.                    R3
  4. Strong induction: assign q the result of Simple on the cut walk. Its ensures give a simple
     walk from s to t, no longer than the cut, so no longer than p.                         R2, W1
  Checkpoints. Without the recursive call (q stays p): one error, "a postcondition could not
  be proved on this return path", pointing at Distinct(q). With the `:|` outside the branch,
  before the test: "cannot establish the existence of LHS values that satisfy the such-that
  predicate". Calling Simple on p itself, or letting the two positions coincide (then the cut
  removes nothing): "decreases clause might not decrease". Cutting out both visits instead of
  one: four errors "a precondition for this call could not be proved", pointing into IsWalk
  (|p| >= 1 and the edges) and WalkFromTo (the start s and the end t).
*/

// BEGIN SPEC
ghost predicate IsWalk(g: seq<seq<nat>>, p: seq<nat>) {
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |g|) &&
  (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in g[p[i]])
}

ghost predicate WalkFromTo(g: seq<seq<nat>>, p: seq<nat>, s: nat, t: nat) {
  IsWalk(g, p) && p[0] == s && p[|p| - 1] == t
}

ghost predicate Distinct(p: seq<nat>) {
  forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]
}

lemma {:induction false} Simple(g: seq<seq<nat>>, p: seq<nat>, s: nat, t: nat) returns (q: seq<nat>)
  requires WalkFromTo(g, p, s, t)
  ensures WalkFromTo(g, q, s, t) && Distinct(q) && |q| <= |p|
  decreases |p|
// END SPEC
{
  q := p;
  if !Distinct(p) {
    // WHY: here !Distinct(p) is known, and a negated forall is an exists: `:|` can name it.
    var i, j :| 0 <= i < j < |p| && p[i] == p[j];
    // WHY: the cut has j - i fewer vertices (decreases |p|), and its one new edge,
    //      p[i - 1] -> p[j], is p's edge p[i - 1] -> p[i] because p[i] == p[j].
    q := Simple(g, p[..i] + p[j..], s, t);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A walk that is not simple visits some vertex twice. The stretch between the two visits is a
    detour from that vertex back to itself; cut it out and recurse on the shorter walk (W1 has
    the same shape on Rising sequences).
H2. q := p first (R2's base case). In the branch where Distinct(p) fails, `:|` names the two
    positions i < j (R1). Keep p up to the first visit (not including it) and p from the second
    visit on: that cut needs no proof steps (R3), and one recursive call on it, assigned to q,
    is the whole induction (R2).
H3. in that branch:  var i, j :| 0 <= i < j < |p| && p[i] == p[j];
                        q := Simple(g, p[..i] + p[j..], s, t);
*/
