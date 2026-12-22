// M199 | Tree-PLRU, 4 ways | 6-10 min | datatype update, non-recursive function unfolding, existential witness, witness built from a parameter, concrete counterexample, memory hierarchy
// GOAL
//   A set-associative cache splits its lines into SETS; an address may live only in its own set,
//   in any of the set's WAYS (slots). One set of a 4-way cache holds 4 lines, in ways 0..3 (Way:
//   an int in 0..3). When a new line must come in and the set is full, the replacement policy
//   picks a VICTIM way, whose line is evicted. True LRU (least recently used) keeps the full
//   recency order of the 4 ways. TREE-PLRU (pseudo-LRU) keeps only 3 bits P(b0, b1, b2), the
//   nodes of a binary tree over the ways: the root b0 picks a half (false: ways {0,1}, true: ways
//   {2,3}), b1 picks in {0,1} (false: 0, true: 1) and b2 picks in {2,3} (false: 2, true: 3).
//   Victim(p) follows the bits from the root.
//   On every access to way w, the two bits on w's path (the root and the bit of w's half) are set
//   to point AWAY from w; the third bit is unchanged. No timing, no addresses: one set only.
//   1. Write Access(p, w), the state after an access to w, so that the frozen lemmas verify with
//      their EMPTY bodies: AccessLocal (the bit off w's path is unchanged), AccessAway (right
//      after w is accessed, the victim is in the other half; w / 2 is the half of way w),
//      Sweeps (four access orders give a known victim from every state) and ProtectsLastTwo (the
//      victim after accessing a and then b is neither a nor b). Together they pin Access down.
//   2. Prove EveryWayEvictable: from every state, every way w becomes the victim after some two
//      accesses (no way is stuck in the cache).
//   3. Prove NotLRU: some state and three DIFFERENT ways a, b, c accessed in that order make a the
//      victim. True LRU never evicts one of the last 3 different ways of a 4-way set (it evicts
//      the fourth), so tree-PLRU is not LRU: it protects only the last 2.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes; R2 has no step, only probes to uncomment).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Access, EveryWayEvictable and NotLRU below each have a SKELETON: the order in which those
//   entries are used.

// BEGIN SPEC
type Way = w: int | 0 <= w < 4

// The three tree bits: b0 at the root, b1 over ways {0,1}, b2 over ways {2,3}.
datatype P = P(b0: bool, b1: bool, b2: bool)

// Follow the bits from the root: false goes to the lower-numbered side.
function Victim(p: P): Way
{
  if !p.b0 then (if !p.b1 then 0 else 1)
  else (if !p.b2 then 2 else 3)
}
// END SPEC

/* SKELETON · Access
  Access is one if-expression; no lemma has steps, so this is all you write for part 1.
  1. Split on w's half: if w < 2 (ways 0, 1) then … else … (ways 2, 3). Press in the guide
     has the same shape: an if with one update per branch.                                      R1
  2. Each branch is ONE datatype update p.(… := …, … := …) of the two bits on w's path. The
     third bit is not named, so it stays as in p: that is AccessLocal. (A constructor call
     works only if it passes p's third bit through; one that gives it a constant such as
     false fails AccessLocal.)                                                                  R1
  3. The root bit: the value that makes Victim go to the OTHER half (AccessAway).
     The bit of w's half: AccessAway does not decide it. Ask what a later access in the other
     half does to the root and to this bit, then what Victim picks (ProtectsLastTwo). It
     depends on which of the two ways w is: a bool expression in w, not a constant.             R1
  4. The frozen lemmas are tests of your Access with empty bodies: the verifier unfolds Access
     and Victim at every call (R2). A failing test shows as a postcondition error whose
     related location is that test's ensures line.                                              R2
  Checkpoints (with the two witness lemmas already solved). The stub (Access = p): five errors
  "a postcondition could not be proved on this return path", related locations AccessAway's
  ensures, Sweeps' first two ensures and both of ProtectsLastTwo's (the verifier assumes a
  failed ensures afterwards, so Sweeps' last two stay hidden), none in AccessLocal; plus
  "assertion might not hold" at EveryWayEvictable's assert. The bit of w's half pointing AT w:
  the same postcondition error at Sweeps' first ensures and at ProtectsLastTwo's "!= a", and
  "assertion might not hold" in both witness lemmas. A constructor call in BOTH branches that
  sets the third bit to false: AccessLocal fails at both its ensures, then Sweeps' second
  ensures, ProtectsLastTwo's "!= a" and EveryWayEvictable's assert (in one branch only:
  AccessLocal fails at that branch's ensures alone).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function Access(p: P, w: Way): P
// END SPEC
{
  // WHY: an update names only the two bits on w's path; the third keeps p's value (AccessLocal).
  if w < 2 then p.(b0 := true, b1 := w == 0)
  else p.(b0 := false, b2 := w == 2)
}

// BEGIN SPEC
lemma AccessLocal(p: P, w: Way)
  ensures w < 2 ==> Access(p, w).b2 == p.b2
  ensures w >= 2 ==> Access(p, w).b1 == p.b1
{
}

lemma AccessAway(p: P, w: Way)
  ensures Victim(Access(p, w)) / 2 != w / 2
{
}

lemma Sweeps(p: P)
  ensures Victim(Access(Access(Access(Access(p, 0), 1), 2), 3)) == 0
  ensures Victim(Access(Access(Access(Access(p, 3), 2), 1), 0)) == 3
  ensures Victim(Access(Access(Access(Access(p, 0), 2), 1), 3)) == 0
  ensures Victim(Access(Access(Access(Access(p, 1), 3), 0), 2)) == 1
{
}

lemma ProtectsLastTwo(p: P, a: Way, b: Way)
  ensures Victim(Access(Access(p, a), b)) != a
  ensures Victim(Access(Access(p, a), b)) != b
{
}
// END SPEC

/* SKELETON · EveryWayEvictable
  The witnesses a and b depend on w (and only on w: p does not matter).
  1. a: w's sibling, the other way in w's half. Accessing it points the bit of w's half
     back at w. Name it: var a: Way := if … then … else …; (a parity test on w).                R4
  2. b: a way whose access points the root at w's half and leaves the bit of w's half alone.
     Which half must it lie in? var b: Way := …;                                                R4
  3. One assert: the exists body at a and b. Access and Victim unfold by themselves (R2).   R3, W1
  Checkpoints. Without the assert (the stub, or the two vars alone): one error, "a
  postcondition could not be proved on this return path", related location the ensures exists.
  With b in w's own half (b := a): "assertion might not hold" at your assert.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma EveryWayEvictable(p: P, w: Way)
  ensures exists a: Way, b: Way :: Victim(Access(Access(p, a), b)) == w
// END SPEC
{
  var a: Way := if w % 2 == 0 then w + 1 else w - 1;
  var b: Way := if w < 2 then 2 else 0;
  assert Victim(Access(Access(p, a), b)) == w;
}

/* SKELETON · NotLRU
  Four witnesses, all literals: a state p and three different ways a, b, c.
  1. Choose them by hand. ProtectsLastTwo says b and c are safe; you want a evicted. Put a and
     b in the same half: after b, which way of that half does its bit pick? Then c in the
     other half: where does the root point after c? Any p works.                            R3, W2
  2. One assert: Victim of the three nested accesses from p equals a, written with your
     literals. The verifier then checks a != b, b != c, a != c on the literals.             R3, W2
  Checkpoints. The empty body: one error, "a postcondition could not be proved on this return
  path", related location the ensures exists. Literals for which the victim is not a: one
  error, "assertion might not hold" at your assert (the verifier then assumes it, so the
  ensures shows no error).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NotLRU()
  ensures exists p: P, a: Way, b: Way, c: Way ::
    a != b && b != c && a != c && Victim(Access(Access(Access(p, a), b), c)) == a
// END SPEC
{
  // WHY: after 0 then 1, b1 picks 0; accessing 2 then points the root back at {0,1}.
  assert Victim(Access(Access(Access(P(false, false, false), 0), 1), 2)) == 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Access is a datatype update in each of two branches (R1); the frozen lemmas then check it
    by unfolding (R2). The two witness lemmas need one assert each at the right witnesses: from
    the parameter w (R4, W1), and from literals (R3, W2).
H2. Accessing a way in {0,1} sets b0 := true (victim in {2,3}); accessing a way in {2,3} sets
    b0 := false. Accessing 0 makes b1 pick 1, accessing 1 makes b1 pick 0; the same for b2 and
    ways 2, 3. EveryWayEvictable: access w's sibling, then a way of the other half. NotLRU:
    a = 0, b = 1, c = 2 from any state.
H3. Access: if w < 2 then p.(b0 := true, b1 := w == 0) else p.(b0 := false, b2 := w == 2)
    EveryWayEvictable:
      var a: Way := if w % 2 == 0 then w + 1 else w - 1;
      var b: Way := if w < 2 then 2 else 0;
      assert Victim(Access(Access(p, a), b)) == w;
    NotLRU: assert Victim(Access(Access(Access(P(false, false, false), 0), 1), 2)) == 0;
*/
