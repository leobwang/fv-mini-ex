// M116 | Gray-code counter matches a binary counter | 10-15 min | codatatype, bv3, greatest predicate, greatest lemma, simulation relation, stream equality
// GOAL
//   The write pointer of an async FIFO crosses into another clock domain, so it is a Gray-code
//   counter: consecutive values differ in exactly one bit. Signals are Stream<T> (E104): a
//   codatatype value Cons(head, tail) that never ends, whose value at clock cycle n is Nth(s, n);
//   Map(f, s) applies f at every cycle. The hardware state HW(g, p) is a 3-bit (bv3) Gray register
//   g and a phase flip-flop p. Each cycle, Step flips bit 0 of g when p is false; when p is true
//   it flips bit 1 if bit 0 of g is set and bit 2 if it is clear (from reset, that is the bit
//   left of g's lowest set bit, and 100 wraps to 000); p toggles every cycle. GrayOut(h) is g at
//   every cycle, from state h. BinCount(b) is a plain binary counter b, b + 1, … (bv3 arithmetic
//   wraps mod 8). FromGray(g) decodes a Gray code (^ is bitwise xor, >> shifts right), Pop(x)
//   counts the 1 bits of x, and the greatest predicate OneBitSteps(s) says consecutive values of
//   s differ in exactly one bit, forever.
//   Prove Hamming1 (from reset HW(0, false), the output changes one bit per cycle) and Equiv
//   (decoded, it is the binary counter from 0). Both are plain lemmas about the reset state:
//   each needs a helper greatest lemma that you write, with {:induction false} (it stops Dafny
//   from trying the coinduction by itself, so the recursive call is yours).
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Nth<T>(s: Stream<T>, n: nat): T
{
  if n == 0 then s.head else Nth(s.tail, n - 1)
}

function Map<T, U>(f: T -> U, s: Stream<T>): Stream<U>
{
  Cons(f(s.head), Map(f, s.tail))
}

datatype HW = HW(g: bv3, p: bool)

function Step(h: HW): HW
{
  var flip: bv3 := if !h.p then 1 else if h.g & 1 == 1 then 2 else 4;
  HW(h.g ^ flip, !h.p)
}

function GrayOut(h: HW): Stream<bv3>
{
  Cons(h.g, GrayOut(Step(h)))
}

function BinCount(b: bv3): Stream<bv3>
{
  Cons(b, BinCount(b + 1))
}

function FromGray(g: bv3): bv3
{
  g ^ (g >> 1) ^ (g >> 2)
}

function Pop(x: bv3): nat
{
  (if x & 1 == 0 then 0 else 1) + (if x & 2 == 0 then 0 else 1) + (if x & 4 == 0 then 0 else 1)
}

greatest predicate OneBitSteps(s: Stream<bv3>)
{
  Pop(s.head ^ s.tail.head) == 1 && OneBitSteps(s.tail)
}
// END SPEC

/* SKELETON · Hamming1
  1. Hamming1 is about one state, the reset HW(0, false), and has no parameter a recursive call
     could change. Write a helper greatest lemma (with {:induction false}) about EVERY state h:
     ensures OneBitSteps(GrayOut(h)). Hamming1's body is one call of it at the reset state.     R2
  2. In the helper, OneBitSteps unfolds once. Its head part, Pop(h.g ^ Step(h).g) == 1, is a
     bv3 fact the verifier decides bit by bit: Step flips exactly one bit, whatever p is.       R1
  3. The tail is GrayOut at the next state Step(h): one recursive call there. No requires: the
     property holds from every state, even one that reset never reaches.                        W1
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with the related locations the ensures and "this proposition could not be
  proved" at OneBitSteps(s.tail) in the predicate's body. A helper with an empty body: the same
  error, reported in the helper instead.
*/

// BEGIN SPEC
lemma Hamming1()
  ensures OneBitSteps(GrayOut(HW(0, false)))
// END SPEC
{
  OneBitFrom(HW(0, false));
}

greatest lemma {:induction false} OneBitFrom(h: HW)
  ensures OneBitSteps(GrayOut(h))
{
  OneBitFrom(Step(h));
}

/* SKELETON · Equiv
  1. Again a helper greatest lemma, now about a PAIR of states: a Gray state h and a binary
     counter state b, with ensures Map(FromGray, GrayOut(h)) == BinCount(b). Equiv's body calls
     it at the reset states of both machines.                                                   R3
  2. The helper is false for an arbitrary pair, so it needs a requires: the simulation relation
     between the two states. It must hold at the reset pair, and one step of both machines
     (h to Step(h), b to b + 1) must keep it. Two conjuncts:
       the coupling: b is what h's register decodes to                  b == …                  R3
       the phase: p is the flag Step needs, so it says whether the count
       b is odd (whether g has an odd number of 1 bits is the same thing)  h.p == …             W2
     Without the phase, Step can flip the wrong bit, and the coupling is not kept.
  3. The body: one recursive call at the next states of both machines. The bit-level facts it
     needs (FromGray of the next g is b + 1, the phase flips with the count) are decided bit by
     bit.                                                                                   R1, W2
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", at Equiv's ensures. A helper with the coupling only: one error, "a precondition
  for this call could not be proved", at the recursive call, related location the coupling. A
  helper with no requires: "a postcondition could not be proved on this return path" in the
  helper, related locations its ensures and "this proposition could not be proved" at
  Cons(head: T, tail: Stream<T>). The phase with the wrong polarity (p says b is even): two
  errors, "a precondition for this call could not be proved" at Equiv's call (related location:
  the phase) and at the recursive call (related location: the coupling).
*/

// BEGIN SPEC
lemma Equiv()
  ensures Map(FromGray, GrayOut(HW(0, false))) == BinCount(0)
// END SPEC
{
  EquivFrom(HW(0, false), 0);
}

// WHY: the equality is false for an arbitrary pair of states. The coupling alone is not kept by
// a step: Step picks the bit to flip by p, so p must agree with the count's parity as well.
greatest lemma {:induction false} EquivFrom(h: HW, b: bv3)
  requires b == FromGray(h.g) && h.p == (b & 1 == 1)
  ensures Map(FromGray, GrayOut(h)) == BinCount(b)
{
  EquivFrom(Step(h), b + 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both lemmas are about the reset state only: write a helper greatest lemma over every state
    and call it at reset (R2). Hamming1's helper needs nothing more (W1). Equiv's helper is about
    a Gray state and a binary state, and is false unless they are related (R3).
H2. Hamming1's helper: one recursive call at Step(h), as W1_from. Equiv's helper: parameters h and
    b, requires the coupling b == FromGray(h.g) and the phase (p says b is odd), one recursive
    call at (Step(h), b + 1), as W2_from.
H3. greatest lemma {:induction false} OneBitFrom(h: HW) ensures OneBitSteps(GrayOut(h))
    { OneBitFrom(Step(h)); }                              and in Hamming1: OneBitFrom(HW(0, false));
    greatest lemma {:induction false} EquivFrom(h: HW, b: bv3)
      requires b == FromGray(h.g) && h.p == (b & 1 == 1)
      ensures Map(FromGray, GrayOut(h)) == BinCount(b)
    { EquivFrom(Step(h), b + 1); }                        and in Equiv: EquivFrom(HW(0, false), 0);
*/
