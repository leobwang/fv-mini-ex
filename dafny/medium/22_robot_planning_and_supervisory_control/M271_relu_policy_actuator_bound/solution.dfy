// M271 | ReLU policy output stays within actuator limits | 10-15 min | lemma, {:induction false}, recursive lemma call, opaque function, forall statement, seq comprehension, interval bound propagation, robotics
// GOAL
//   A learned controller (a policy network) maps sensor readings x to one motor command; the
//   motor saturates outside [-umax, umax]. Certify the policy before a supervisor lets it drive:
//   EVERY input x inside a box of sensor ranges B gives a command in [-umax, umax]. The method is
//   interval bound propagation (IBP): push intervals instead of numbers through the network, once.
//   Weights and values are integers (fixed point). I(lo, hi) is the closed integer interval
//   lo .. hi; In(x, a) says x lies in a; InAll(x, B) says x and B have the same length and each
//   x[k] lies in B[k]. For n = |w| = |x|, Dot(w, x) = w[0] * x[0] + ... + w[n - 1] * x[n - 1],
//   peeling the first term. DotI(w, B) is the same sum over intervals, built from Scale(c, a)
//   (the interval of c * x for x in a; a negative c swaps the ends) and Add (the interval of a
//   sum). Relu(v) = max(v, 0); ReluI applies it to both ends. Shape(W, bias, n): every weight row
//   W[i] has n entries, with one bias per row. Layer(W, bias, x) is the hidden layer (neuron i
//   outputs Relu(Dot(W[i], x) + bias[i])), and LayerI the same over intervals. The policy is
//   Net(W1, b1, w2, b2, x) = Dot(w2, Layer(W1, b1, x)) + b2, with interval version NetI. Prove
//   DotSound (Dot lies in DotI), LayerSound (each hidden neuron lies in its interval), NetSound
//   (the command lies in NetI) and ActuatorBound (if NetI lies inside [-umax, umax], so does every
//   input's command). Scale is opaque: its body is hidden unless a proof writes reveal Scale(),
//   which you should not do (see Traps); the given lemma ScaleSound is the one fact about Scale to
//   use. DotSound carries {:induction false}, which turns off Dafny's automatic induction, so you
//   write the induction.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// A closed integer interval: the integers lo .. hi.
datatype I = I(lo: int, hi: int)

predicate In(x: int, a: I) { a.lo <= x <= a.hi }

// Interval sum: x in a and y in b give x + y in Add(a, b).
function Add(a: I, b: I): I { I(a.lo + b.lo, a.hi + b.hi) }

// Interval image of a under x -> c * x, split on the sign of c.
// Opaque: proofs use ScaleSound, not this body.
opaque function Scale(c: int, a: I): I
{
  if c >= 0 then I(c * a.lo, c * a.hi) else I(c * a.hi, c * a.lo)
}

// Given, already proved: the one fact about Scale.
lemma ScaleSound(c: int, x: int, a: I)
  requires In(x, a)
  ensures In(c * x, Scale(c, a))
{
  reveal Scale();
}

// Each input x[k] lies in its interval B[k].
predicate InAll(x: seq<int>, B: seq<I>)
{
  |x| == |B| && forall k :: 0 <= k < |x| ==> In(x[k], B[k])
}

// w[0] * x[0] + ... + w[n - 1] * x[n - 1], peeling the first term.
function Dot(w: seq<int>, x: seq<int>): int
  requires |w| == |x|
{
  if |w| == 0 then 0 else w[0] * x[0] + Dot(w[1..], x[1..])
}

// Dot over intervals: the same recursion, with Scale and Add.
function DotI(w: seq<int>, B: seq<I>): I
  requires |w| == |B|
{
  if |w| == 0 then I(0, 0) else Add(Scale(w[0], B[0]), DotI(w[1..], B[1..]))
}

// The rectifier max(v, 0), and the same on both ends of an interval.
function Relu(v: int): int { if v > 0 then v else 0 }

function ReluI(b: I): I { I(Relu(b.lo), Relu(b.hi)) }

// Every weight row W[i] has n entries, and there is one bias per row.
predicate Shape(W: seq<seq<int>>, bias: seq<int>, n: nat)
{
  |W| == |bias| && forall i :: 0 <= i < |W| ==> |W[i]| == n
}

// The hidden layer: neuron i outputs Relu(Dot(W[i], x) + bias[i]).
function Layer(W: seq<seq<int>>, bias: seq<int>, x: seq<int>): seq<int>
  requires Shape(W, bias, |x|)
{
  seq(|W|, i requires 0 <= i < |W| => Relu(Dot(W[i], x) + bias[i]))
}

// The hidden layer over intervals, neuron by neuron.
function LayerI(W: seq<seq<int>>, bias: seq<int>, B: seq<I>): seq<I>
  requires Shape(W, bias, |B|)
{
  seq(|W|, i requires 0 <= i < |W| => ReluI(Add(DotI(W[i], B), I(bias[i], bias[i]))))
}

// The policy: hidden layer W1, b1, then one linear output w2, b2 (the motor command).
function Net(W1: seq<seq<int>>, b1: seq<int>, w2: seq<int>, b2: int, x: seq<int>): int
  requires Shape(W1, b1, |x|) && |w2| == |W1|
{
  Dot(w2, Layer(W1, b1, x)) + b2
}

// The policy over intervals.
function NetI(W1: seq<seq<int>>, b1: seq<int>, w2: seq<int>, b2: int, B: seq<I>): I
  requires Shape(W1, b1, |B|) && |w2| == |W1|
{
  Add(DotI(w2, LayerI(W1, b1, B)), I(b2, b2))
}
// END SPEC

/* SKELETON · DotSound
  1. Induction on w: when |w| > 0, call DotSound on the tails w[1..], x[1..], B[1..]. Its
     requires hold there by themselves.                                                     R1, W1
  2. The first term: call ScaleSound at w[0], x[0], B[0]. Scale is opaque, so this call is the
     only way the verifier learns In(w[0] * x[0], Scale(w[0], B[0])).                       R2, W1
     When |w| == 0, Dot and DotI unfold to 0 and I(0, 0), with no step.
  Checkpoints. The stub's empty body: two errors "a postcondition could not be proved on this
  return path", related locations the ensures and one of the two comparisons inside In
  (a.lo <= x, then x <= a.hi). Without the ScaleSound call, or without the recursive call: the
  same two errors, reported at the `if`.
*/

// BEGIN SPEC
lemma {:induction false} DotSound(w: seq<int>, x: seq<int>, B: seq<I>)
  requires |w| == |x| && InAll(x, B)
  ensures In(Dot(w, x), DotI(w, B))
// END SPEC
{
  if |w| > 0 {
    ScaleSound(w[0], x[0], B[0]);
    DotSound(w[1..], x[1..], B[1..]);
  }
}

/* SKELETON · LayerSound
  1. One forall statement over the neurons 0 <= i < |W|, calling DotSound for the row W[i].
     The verifier unfolds Layer and LayerI (the elements of a seq comprehension), Add, ReluI
     and Relu by itself: Relu is monotone, so the bias and the rectifier need no step.       R3, W2
  Checkpoints. The stub's empty body, or one call DotSound(W[0], x, B) (under if |W| > 0)
  instead of the forall statement: "a postcondition could not be proved on this return path",
  related locations the ensures and the forall inside InAll.
*/

// BEGIN SPEC
lemma LayerSound(W: seq<seq<int>>, bias: seq<int>, x: seq<int>, B: seq<I>)
  requires InAll(x, B) && Shape(W, bias, |x|)
  ensures InAll(Layer(W, bias, x), LayerI(W, bias, B))
// END SPEC
{
  forall i | 0 <= i < |W| {
    DotSound(W[i], x, B);
  }
}

/* SKELETON · NetSound
  1. LayerSound at x and B: every hidden value lies in its interval.                        R4, W2
  2. DotSound for the output weights w2, the hidden values Layer(W1, b1, x) and their
     intervals LayerI(W1, b1, B). Its requires is step 1's ensures, so step 1 comes first.   R4, W2
  Checkpoints. Without step 1, or with the two calls swapped: "a precondition for this call
  could not be proved" on the DotSound call, related locations DotSound's requires and the
  forall inside InAll. Without step 2: two errors "a postcondition could not be proved on
  this return path", one per comparison inside In.
*/

// BEGIN SPEC
lemma NetSound(W1: seq<seq<int>>, b1: seq<int>, w2: seq<int>, b2: int, x: seq<int>, B: seq<I>)
  requires InAll(x, B) && Shape(W1, b1, |x|) && |w2| == |W1|
  ensures In(Net(W1, b1, w2, b2, x), NetI(W1, b1, w2, b2, B))
// END SPEC
{
  LayerSound(W1, b1, x, B);
  DotSound(w2, Layer(W1, b1, x), LayerI(W1, b1, B));
}

/* SKELETON · ActuatorBound
  1. One forall statement over every input x with InAll(x, B), calling NetSound. In and the
     second requires then give -umax <= Net(…) <= umax with no step.                        R3
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path", related location the ensures.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma ActuatorBound(W1: seq<seq<int>>, b1: seq<int>, w2: seq<int>, b2: int, B: seq<I>, umax: int)
  requires Shape(W1, b1, |B|) && |w2| == |W1|
  requires -umax <= NetI(W1, b1, w2, b2, B).lo && NetI(W1, b1, w2, b2, B).hi <= umax
  ensures forall x :: InAll(x, B) ==> -umax <= Net(W1, b1, w2, b2, x) <= umax
// END SPEC
{
  forall x | InAll(x, B) {
    NetSound(W1, b1, w2, b2, x, B);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each lemma is a few calls of the one before it. DotSound is an induction (W1); LayerSound
    and ActuatorBound are forall statements (R3); NetSound chains two calls (R4, W2).
H2. DotSound, when |w| > 0: the first term needs ScaleSound (Scale is opaque, R2) and the rest
    is the recursive call on the tails (R1). LayerSound: DotSound for every row W[i]. NetSound:
    LayerSound first, then DotSound on the output layer.
H3. DotSound's key line, under if |w| > 0: ScaleSound(w[0], x[0], B[0]); the recursive call
    then takes the three tails. In NetSound, the box for the output layer is LayerI(W1, b1, B).
*/
