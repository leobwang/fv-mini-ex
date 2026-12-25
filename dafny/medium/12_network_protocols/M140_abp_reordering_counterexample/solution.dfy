// M140 | Alternating bit fails over a reordering network | 8-12 min | state machine, trace, counterexample, exists witness, seq prefix, set network, network protocols
// GOAL
//   The alternating-bit protocol (ABP) numbers its data messages with ONE bit, so it relies on a
//   channel that never reorders. Run it over a set network instead and show it breaks. Bit(k) is
//   k % 2 == 1 (false for even k, true for odd k). A State has input, the fixed stream the sender
//   must transfer, i, the index of the sender's current item, out, the stream the receiver has
//   delivered so far, and net. A message is D(b, v), data with bit b and value v, or A(b), an ack
//   of bit b. Channel model: SetNetwork. net is the set of every message ever sent; sending adds
//   to it, receiving needs m in net and never removes it (so messages may be lost, duplicated,
//   reordered or delayed). Init: input = [10, 20, 30], i = 0, out = [], net empty. Send: while
//   i < |input|, the sender (re)sends D(Bit(i), input[i]). Deliver(m): the receiver takes a data
//   message m; it appends m.v to out if m.b == Bit(|out|) (the bit it expects next), drops the
//   value otherwise, and acks A(m.b) either way. GetAck(m): while i < |input|, the sender takes
//   an ack m with m.b == Bit(i) and moves on to i + 1. Next(s, s'): some step leads from s to s'.
//   IsTrace(t): t[0] satisfies Init, and every two consecutive states of t are one Next step
//   apart. Safety: out is a prefix of input (out <= input), i.e. the receiver never delivers a
//   wrong value. Return a trace whose last state violates Safety.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes; R3 has no step, only probes to uncomment).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Counterexample
  1. Plan the run on paper before writing any code. The receiver remembers the past only
     through one bit, Bit(|out|), and every message ever sent stays in net, so an old copy can
     arrive at any later point. Ask: after which deliveries does the receiver expect a bit it
     has already seen, and which old data message still carries that bit? Choose the steps
     (Send, Deliver, GetAck) that bring the run there, then deliver that copy.            R2, R3
  2. Name the states s0, s1, … with `var`, as datatype literals, each one step after the one
     before. Read each step's `s' == s.(…)` for the new fields: Deliver acks even when it
     drops the value, and net only grows.                                                      R3
  3. Send has no parameter and needs nothing more. Every Deliver and GetAck step hides an
     `exists m` inside Next: assert it at its two states and the message it takes. The same
     message can be the witness of two different steps.                                        R2
  4. The last state's Safety must be refuted. When out is no longer than input, Dafny does not
     find where the prefix breaks by itself: name the index where they differ.                 R1
  5. Return the states as a sequence literal.                                                  W1
  Checkpoints. Empty body (the stub): five errors, four times "a postcondition could not be
  proved on this return path", then "out-parameter 't', which is subject to definite-assignment
  rules, might be uninitialized at this return point". Steps 1–3 and 5 without step 4: one
  error, "a postcondition could not be proved on this return path", related location the
  `!Safety(t[|t| - 1])` part of the ensures (nothing inside Safety). Without any one step-3
  assert: one error with the same message, related locations the `IsTrace(t)` part of the ensures
  and the `forall` inside IsTrace. A last state whose out ignores the old copy (out unchanged by
  the final Deliver): one error, "assertion might not hold" at that Deliver assert, related
  location the `s' == s.(…)` line of Deliver.
*/

// BEGIN SPEC
function Bit(k: int): bool { k % 2 == 1 }

datatype Msg = D(b: bool, v: int) | A(b: bool)

datatype State = State(input: seq<int>, i: nat, out: seq<int>, net: set<Msg>)

ghost predicate Init(s: State)
{
  s == State([10, 20, 30], 0, [], {})
}

ghost predicate Send(s: State, s': State)
{
  && s.i < |s.input|
  && s' == s.(net := s.net + {D(Bit(s.i), s.input[s.i])})
}

ghost predicate Deliver(s: State, s': State, m: Msg)
{
  && m in s.net
  && m.D?
  && s' == s.(out := if m.b == Bit(|s.out|) then s.out + [m.v] else s.out,
              net := s.net + {A(m.b)})
}

ghost predicate GetAck(s: State, s': State, m: Msg)
{
  && m in s.net
  && m.A?
  && s.i < |s.input|
  && m.b == Bit(s.i)
  && s' == s.(i := s.i + 1)
}

ghost predicate Next(s: State, s': State)
{
  || Send(s, s')
  || (exists m: Msg :: Deliver(s, s', m))
  || (exists m: Msg :: GetAck(s, s', m))
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}

ghost predicate Safety(s: State)
{
  s.out <= s.input
}

method Counterexample() returns (t: seq<State>)
  ensures IsTrace(t) && !Safety(t[|t| - 1])
// END SPEC
{
  var in3 := [10, 20, 30];
  var s0 := State(in3, 0, [], {});
  var s1 := State(in3, 0, [], {D(false, 10)});
  var s2 := State(in3, 0, [10], {D(false, 10), A(false)});
  var s3 := State(in3, 1, [10], {D(false, 10), A(false)});
  var s4 := State(in3, 1, [10], {D(false, 10), A(false), D(true, 20)});
  var s5 := State(in3, 1, [10, 20], {D(false, 10), A(false), D(true, 20), A(true)});
  // WHY: |out| = 2, so the receiver expects bit false again, and D(false, 10) is still in net:
  // the old copy is accepted. A FIFO channel would have delivered it before D(true, 20).
  var s6 := State(in3, 1, [10, 20, 10], {D(false, 10), A(false), D(true, 20), A(true)});
  // WHY: Next hides an `exists m` for every receive step; the verifier never picks the message.
  assert Deliver(s1, s2, D(false, 10));
  assert GetAck(s2, s3, A(false));
  assert Deliver(s4, s5, D(true, 20));
  assert Deliver(s5, s6, D(false, 10));
  // WHY: out and input both have length 3, and `!(out <= input)` is not refuted without an index.
  assert s6.out[2] != s6.input[2];
  t := [s0, s1, s2, s3, s4, s5, s6];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The receiver's whole memory is Bit(|out|), and nothing ever leaves net (R2). For which
    lengths of out does the receiver expect bit false again, and which data message with bit
    false has been in net since the first Send? R3 shows how its test reads on literals.
H2. Deliver D(false, 10) again once out = [10, 20]. Getting there takes six steps: Send,
    Deliver, GetAck, Send, Deliver, then the old D(false, 10).
    Assert the three Deliver steps and the GetAck step at their messages (R2, W1), then name
    the index where out and input differ (R1).
H3. s6 has out = [10, 20, 10] and the same net as s5;
    assert Deliver(s5, s6, D(false, 10));  assert s6.out[2] != s6.input[2];
*/
