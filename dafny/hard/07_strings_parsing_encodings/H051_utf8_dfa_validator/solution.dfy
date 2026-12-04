// H051 | UTF-8 validation by automaton | 30-45 min | byte newtype, datatype state machine, run from the front, unfolding horizon, absorbing state, strong induction, suffix-form loop invariant, frozen code with an invariant slot
// GOAL
//   Fast UTF-8 validators do not decode: they run a small automaton over the bytes and accept
//   when it ends in Accept. Prove that this agrees with decoding. A byte is an int in 0 .. 255.
//   DecodeOne(b) is M086's frozen decoder (RFC 3629, sections 3-4): it reads one character from
//   the front of b by the RFC's table of well-formed sequences (Cont: a continuation byte
//   0x80 .. 0xBF; SecondOk narrows the second byte after the lead bytes E0, ED, F0, F4) and
//   returns Some((cp, n)), n the number of bytes read, or None. Here it also ensures
//   1 <= n <= |b|. DecodeAll(b) applies DecodeOne until b is used up: it is Some exactly when b
//   is valid UTF-8. Step(st, x) is the automaton. Accept means "between characters"; Tail1,
//   Tail2, Tail3 mean that 1, 2 or 3 continuation bytes are still due; AfterE0, AfterED,
//   AfterF0, AfterF4 mean that lead byte was just read and its narrowed second byte is due;
//   Reject absorbs. Run(st, b) feeds b to the automaton from the front and returns the last
//   state. Run and DecodeAll are ghost: specs, invariants and lemmas may use them, code may not.
//     DfaAgrees: Run(Accept, b) == Accept exactly when DecodeAll(b) is Some. It carries
//       {:induction false}: Dafny's automatic induction would make its recursive call for you,
//       so here the induction hypothesis is a call you write.
//     Validate: its code is frozen (one pass that steps the automaton, then a call to
//       DfaAgrees). Write only its loop invariants, on the open line inside the while header.
//   Two milestones, RunReject and OneChar, split the proof of DfaAgrees.
//   Review rules (./check cannot enforce them): every lemma you add carries {:induction false}
//   too, and no other {:induction ...} attribute appears; Validate's open line holds only
//   `invariant` clauses (and `decreases`, if you want one), never a statement.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · DfaAgrees
  1. Milestone RunReject, after this lemma: Reject absorbs, so a run that starts in Reject ends
     in Reject. Induction on b, one byte per step: the call on b[1..] when b is nonempty.      R2
  2. Milestone OneChar(b), b nonempty: the automaton reads one character as DecodeOne does.
     When DecodeOne(b) reads n bytes, the run from Accept over b ends where the run from Accept
     over b[n..] ends; when DecodeOne(b) is None, the run over b does not end in Accept. No
     case split by hand: once the bytes are in view the verifier does the 9-state case
     analysis. Two ideas bring them into view:
       a. A character has up to four bytes, and the verifier unfolds Run only about two bytes
          deep from each Run term in the proof. Bring bytes 3 and 4 into view.            R1, W1
       b. A bad byte sends the run to Reject, and from there the run goes on over the rest of
          b, which only RunReject can follow. Follow the run past Reject.                  R2, W1
     A one-byte b needs neither idea: the default unfolding already covers it.
  3. DfaAgrees: induction on b one character at a time, not one byte. An empty b needs
     nothing. For a nonempty b, call OneChar(b); then, when DecodeOne(b) is Some, the
     induction hypothesis on the bytes after that character. Their number n varies; the
     call terminates because DecodeOne ensures n >= 1.                                        R3
  Checkpoints. An empty body: "a postcondition could not be proved on this return path" at
  the body's `{`, related location the ensures. Without the OneChar call, or without the
  recursive call: the same message, at `if DecodeOne(b).Some?`. The recursive call without
  that guard: "destructor 'value' can only be applied to datatype values constructed by
  'Some'". OneChar called where b may be empty: "a precondition for this call could not be
  proved", related location `requires |b| > 0`. In OneChar, without step 2a, or without
  step 2b: that postcondition message twice, one per ensures (Some? and None?), at the end of
  the return path that lacks the step: the body's `{` when nothing else is there, the `{` of
  an `if` when the steps sit under one. With the RunReject call on a tail too early, such as
  b[1..]: the None? ensures alone (see W1 in the cheatsheet). In RunReject, without the call:
  the same message, related location its ensures.
*/

// BEGIN SPEC
newtype byte = x: int | 0 <= x < 256

datatype Option<T> = None | Some(value: T)

predicate Cont(x: byte) { 0x80 <= x <= 0xBF }

predicate SecondOk(lead: byte, x: byte)
{
  if lead == 0xE0 then 0xA0 <= x <= 0xBF
  else if lead == 0xED then 0x80 <= x <= 0x9F
  else if lead == 0xF0 then 0x90 <= x <= 0xBF
  else if lead == 0xF4 then 0x80 <= x <= 0x8F
  else Cont(x)
}

function DecodeOne(b: seq<byte>): Option<(int, nat)>
  ensures DecodeOne(b).Some? ==> 1 <= DecodeOne(b).value.1 <= |b|
{
  if |b| == 0 then None
  else if b[0] <= 0x7F then Some((b[0] as int, 1))
  else if 0xC2 <= b[0] <= 0xDF && |b| >= 2 && Cont(b[1]) then
    Some(((b[0] as int - 0xC0) * 64 + (b[1] as int - 0x80), 2))
  else if 0xE0 <= b[0] <= 0xEF && |b| >= 3 && SecondOk(b[0], b[1]) && Cont(b[2]) then
    Some(((b[0] as int - 0xE0) * 4096 + (b[1] as int - 0x80) * 64 + (b[2] as int - 0x80), 3))
  else if 0xF0 <= b[0] <= 0xF4 && |b| >= 4 && SecondOk(b[0], b[1]) && Cont(b[2]) && Cont(b[3]) then
    Some(((b[0] as int - 0xF0) * 262144 + (b[1] as int - 0x80) * 4096
          + (b[2] as int - 0x80) * 64 + (b[3] as int - 0x80), 4))
  else None
}

ghost function DecodeAll(b: seq<byte>): Option<seq<int>>
  decreases |b|
{
  if |b| == 0 then Some([])
  else match DecodeOne(b)
    case None => None
    case Some((cp, n)) =>
      match DecodeAll(b[n..])
      case None => None
      case Some(cps) => Some([cp] + cps)
}

datatype State = Accept | Tail1 | Tail2 | Tail3 | AfterE0 | AfterED | AfterF0 | AfterF4 | Reject

function Step(st: State, x: byte): State
{
  match st
  case Accept =>
    if x <= 0x7F then Accept
    else if 0xC2 <= x <= 0xDF then Tail1
    else if x == 0xE0 then AfterE0
    else if x == 0xED then AfterED
    else if 0xE1 <= x <= 0xEF then Tail2
    else if x == 0xF0 then AfterF0
    else if 0xF1 <= x <= 0xF3 then Tail3
    else if x == 0xF4 then AfterF4
    else Reject
  case Tail1 => if Cont(x) then Accept else Reject
  case Tail2 => if Cont(x) then Tail1 else Reject
  case Tail3 => if Cont(x) then Tail2 else Reject
  case AfterE0 => if 0xA0 <= x <= 0xBF then Tail1 else Reject
  case AfterED => if 0x80 <= x <= 0x9F then Tail1 else Reject
  case AfterF0 => if 0x90 <= x <= 0xBF then Tail2 else Reject
  case AfterF4 => if 0x80 <= x <= 0x8F then Tail2 else Reject
  case Reject => Reject
}

ghost function Run(st: State, b: seq<byte>): State
  decreases |b|
{
  if |b| == 0 then st else Run(Step(st, b[0]), b[1..])
}

lemma {:induction false} DfaAgrees(b: seq<byte>)
  ensures Run(Accept, b) == Accept <==> DecodeAll(b).Some?
// END SPEC
{
  if |b| > 0 {
    OneChar(b);
    if DecodeOne(b).Some? {
      DfaAgrees(b[DecodeOne(b).value.1..]);   // n >= 1 by DecodeOne's ensures: it terminates
    }
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} RunReject(b: seq<byte>)
  ensures Run(Reject, b) == Reject
{
  if |b| > 0 {
    RunReject(b[1..]);
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} OneChar(b: seq<byte>)
  requires |b| > 0
  ensures DecodeOne(b).Some? ==> Run(Accept, b) == Run(Accept, b[DecodeOne(b).value.1..])
  ensures DecodeOne(b).None? ==> Run(Accept, b) != Accept
{
  // WHY: Run unfolds about two bytes deep from a term; this term reaches the third and fourth.
  // WHY: RunReject's fact unfolds too (Step(Reject, x) is Reject): one call covers b[1..] .. b[4..]
  if |b| >= 2 {
    assert Run(Accept, b) == Run(Step(Step(Accept, b[0]), b[1]), b[2..]);
    RunReject(b[2..]);
  }
}

/* SKELETON · Validate
  The code is frozen. Your part is the open line between `while i < a.Length` and the loop
  body: loop invariants only.
  1. A bound invariant on i, so that the slices of a in the next invariant are well-formed.   R4
  2. The invariant that carries the proof. The loop reads a from the front, and Run also reads
     from the front, so a fact about the part already read, a[..i], would need Run to peel off
     its LAST byte: it does not. Describe instead what is left, a[i..]: one equation that ties
     the current state st and the bytes not yet read to the run over the whole array. Each
     pass moves one byte from "left" into st: one unfold of Run.                            R4
  3. Nothing else. After the loop nothing is left, so st is the final state of the run over
     a[..], and the frozen DfaAgrees call turns that into the ensures.
  Checkpoints. No invariant: "a postcondition could not be proved on this return path" at
  the method's `{`, related location `ensures ok <==> DecodeAll(a[..]).Some?`. The step-2
  invariant without the bound: the same, and "lower bound out of range" at a[i..] in the
  invariant. The prefix form (st is the run from Accept over a[..i]): "this invariant could
  not be proved to be maintained by the loop" on it, and the postcondition message again.
*/

// BEGIN SPEC
method Validate(a: array<byte>) returns (ok: bool)
  ensures ok <==> DecodeAll(a[..]).Some?
{
  var st := Accept;
  var i := 0;
  while i < a.Length
  // END SPEC
    invariant 0 <= i <= a.Length
    invariant Run(st, a[i..]) == Run(Accept, a[..])
  // BEGIN SPEC
  {
    st := Step(st, a[i]);
    i := i + 1;
  }
  DfaAgrees(a[..]);
  ok := st == Accept;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three facts make DfaAgrees: Reject absorbs (RunReject, R2), the automaton reads one
    character as DecodeOne does (OneChar: R1's intermediate assert plus one RunReject call on
    a tail, as in W1), and the induction runs over characters, not bytes (R3). Validate's
    invariant is about what is left to read (R4).
H2. OneChar, under `if |b| >= 2`: assert Run(Accept, b) == Run(<state after b[0], b[1]>, b[2..]),
    then call RunReject on that same tail b[2..]. Its fact unfolds like any Run term, so it
    covers the other tails too (calls on every tail b[1..] .. b[4..] that exists also work).
    DfaAgrees: `if |b| > 0 { OneChar(b); if DecodeOne(b).Some? { … } }` with the recursive
    call inside. Validate: `0 <= i <= a.Length`, and an equation between two Runs.
H3. lemma {:induction false} RunReject(b: seq<byte>) ensures Run(Reject, b) == Reject
    { if |b| > 0 { RunReject(b[1..]); } }
    OneChar:   if |b| >= 2 {
                 assert Run(Accept, b) == Run(Step(Step(Accept, b[0]), b[1]), b[2..]);
                 RunReject(b[2..]);
               }
    DfaAgrees: if |b| > 0 { OneChar(b);
                 if DecodeOne(b).Some? { DfaAgrees(b[DecodeOne(b).value.1..]); } }
    Validate:  invariant 0 <= i <= a.Length
               invariant Run(st, a[i..]) == Run(Accept, a[..])
*/
