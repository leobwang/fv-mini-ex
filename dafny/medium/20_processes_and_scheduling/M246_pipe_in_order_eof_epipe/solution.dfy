// M246 | Pipe: in order, EOF, EPIPE | 10-15 min | state machine, ghost history fields, sequence prefix, slices, inductive invariant stronger than safety, trace induction, forall statement, processes, pipes, Linux pipe(7)
// GOAL
//   A pipe carries bytes from writers to readers through a kernel buffer, as in Linux's pipe(7)
//   reduced to this subset: both ends always O_NONBLOCK (a read or write that would block
//   returns EAGAIN instead), capacity CAP = 4 bytes, no PIPE_BUF atomicity (any write may be
//   partial, as Linux does for writes larger than PIPE_BUF), SIGPIPE ignored (a write with no
//   reader just returns EPIPE), no fork, dup or reopening (each end is open once, then closed),
//   and no zero-length reads or writes. A byte is an int. A state Pipe(buf, readers, writers,
//   written, delivered, last) has buf, the bytes in the buffer, oldest first; readers and
//   writers, how many read ends and write ends are open (here 1, then 0 once closed); written
//   and delivered, two ghost histories (proof bookkeeping that code cannot read): every byte a
//   write has put into the pipe and every byte a read has returned, in order; and last, the
//   result of the latest read or write (Res: None before any, Bytes(n) for n bytes moved, Eof,
//   EAGAIN, EPIPE). Min(a, b) is the smaller of a and b. Init: buffer and histories empty, one
//   end of each kind open, last None. The steps: Write(data), with a write end open and data
//   nonempty: EPIPE if no read end is open; otherwise the first n = Min(|data|, CAP - |buf|)
//   bytes of data go to the back of buf and of written, with result Bytes(n), or EAGAIN when
//   none fit (n <= 0). Read(k), with a read end open and k > 0 (the reader's buffer size): on
//   an empty buf, Eof when no write end is open and EAGAIN otherwise; else the first
//   m = Min(k, |buf|) bytes leave buf and go to the back of delivered, with result Bytes(m).
//   CloseRead and CloseWrite close one open end and keep last. Each step is one atomic step
//   under the pipe lock (pipe->mutex): nothing else runs meanwhile. Next(s, s'): some step,
//   with some data or k, leads from s to s'. IsTrace(tr): tr[0] satisfies Init and every two
//   consecutive states of tr are one Next step apart. Safety(s): delivered <= written (a
//   sequence prefix: readers get the written bytes in order, none skipped and none made up),
//   the buffer holds at most CAP bytes, Eof comes only once every write end is closed and
//   every written byte has been delivered, and EPIPE only when no read end is open. Prove
//   Safe: every state of every trace satisfies Safety. The steps do not keep Safety by
//   themselves, so you write Inv, a stronger predicate that they do keep. Kernel state is
//   never lost and the buffer neither loses nor reorders bytes: there is no crash model.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and the lemma below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// The pipe's capacity in bytes.
const CAP: int := 4

// The result of the latest read or write.
datatype Res = None | Bytes(n: nat) | Eof | EAGAIN | EPIPE

// A pipe: the buffered bytes, the open ends, the two ghost histories, the latest result.
datatype Pipe = Pipe(buf: seq<int>, readers: nat, writers: nat,
                     ghost written: seq<int>, ghost delivered: seq<int>, last: Res)

// The smaller of a and b.
function Min(a: int, b: int): int { if a <= b then a else b }

// pipe(2): nothing buffered or moved yet, one read end and one write end.
ghost predicate Init(s: Pipe)
{
  s == Pipe([], 1, 1, [], [], None)
}

// write(fd, data): EPIPE with no reader; else as many bytes as fit, or EAGAIN when none fit.
ghost predicate Write(s: Pipe, s': Pipe, data: seq<int>)
{
  && s.writers > 0 && |data| > 0
  && s' == if s.readers == 0 then s.(last := EPIPE)
           else
             var n := Min(|data|, CAP - |s.buf|);
             if n <= 0 then s.(last := EAGAIN)
             else s.(buf := s.buf + data[..n], written := s.written + data[..n], last := Bytes(n))
}

// read(fd, k): up to k bytes from the front; on an empty pipe Eof with no writer, else EAGAIN.
ghost predicate Read(s: Pipe, s': Pipe, k: int)
{
  && s.readers > 0 && k > 0
  && s' == if s.buf == [] then s.(last := if s.writers == 0 then Eof else EAGAIN)
           else
             var m := Min(k, |s.buf|);
             s.(buf := s.buf[m..], delivered := s.delivered + s.buf[..m], last := Bytes(m))
}

// close() on a read end.
ghost predicate CloseRead(s: Pipe, s': Pipe)
{
  s.readers > 0 && s' == s.(readers := s.readers - 1)
}

// close() on a write end.
ghost predicate CloseWrite(s: Pipe, s': Pipe)
{
  s.writers > 0 && s' == s.(writers := s.writers - 1)
}

// One step of some kind, with some data or k.
ghost predicate Next(s: Pipe, s': Pipe)
{
  || (exists data :: Write(s, s', data))
  || (exists k :: Read(s, s', k))
  || CloseRead(s, s')
  || CloseWrite(s, s')
}

// In order, bounded, no early EOF, EPIPE only without a reader.
ghost predicate Safety(s: Pipe)
{
  && s.delivered <= s.written
  && |s.buf| <= CAP
  && (s.last == Eof ==> s.writers == 0 && s.delivered == s.written)
  && (s.last == EPIPE ==> s.readers == 0)
}

// A run from pipe(2): Init first, then one Next step between neighbours.
ghost predicate IsTrace(tr: seq<Pipe>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Safety alone is not kept, because it says nothing about which bytes buf holds.
  From a state where buf holds a byte that no write put there, a Read moves it to delivered,
  and delivered <= written breaks. From a state where a written byte is in neither delivered
  nor buf, a Read on the empty buf with no writer returns Eof too early. No run reaches either
  state, but Safety does not say so. Inv's conjuncts, one line each:                     R1, R2
    1. Safety itself.
    2. One fact that says where every written byte is now. (HINTS H3)
  Dafny checks that every step keeps Inv by itself, inside Safe's helper below: Write's
  appends, Read's slices and the Eof case need no step. When Inv lacks a conjunct, the error's
  related location is the conjunct a step BROKE (a line of Safety), not the one that is
  missing: ask which step breaks it, from which state your Inv still allows.
  Checkpoints (on the solution). Inv left `true` (the stub's): 1 error, "a postcondition could
  not be proved on this return path" in Safe, related location Safe's ensures. Inv := Safety
  alone: 2 errors, the same message in TraceInv at the `{` of `if k > 0`, related locations
  TraceInv's ensures, Inv's Safety line, and one line of Safety's body each: the
  delivered <= written line and the Eof line. Without conjunct 1: the error in Safe again.
  Try a checkpoint on a copy: tools/check-file <copy>
*/
ghost predicate Inv(s: Pipe)
{
  && Safety(s)
  // WHY: the lesson. Every written byte is delivered already or still buffered, in order. Read
  // moves a front slice of buf to the back of delivered, Write appends to buf and written alike,
  // so the equation survives, and it gives delivered <= written and, with buf empty, Eof's case.
  && s.delivered + s.buf == s.written
}

/* SKELETON · Safe
  1. A helper lemma TraceInv(tr: seq<Pipe>, k: nat), with requires IsTrace(tr) && k < |tr|
     and ensures Inv(tr[k]): induction on the index k. For k > 0, the recursive call
     TraceInv(tr, k - 1) is the induction hypothesis; IsTrace gives the Next step from
     tr[k - 1] to tr[k], and Dafny shows that the step keeps Inv by itself, naming the step's
     data or read size for you: no further step. For k == 0, Init gives Inv: no step. Dafny
     does not do this induction by itself here.                                             R3
  2. Safe's body: one forall statement over the indices of tr, calling TraceInv at each. Its
     body is one lemma call, so it needs no `ensures`; Inv(tr[i]) gives Safety(tr[i]) with no
     step.                                                                                  R4
  Checkpoints (on the solution). The stub (empty body): 1 error, "a postcondition could not be
  proved on this return path", related location Safe's ensures. TraceInv without the recursive
  call: 5 errors, the same message in TraceInv, each with related locations TraceInv's ensures
  and one failing part of Inv (lines of Safety, conjunct 2). Every part fails; Dafny stops
  reporting at 5 errors per lemma, so not all are listed. The forall statement with an empty
  body: "Warning: Could not find a trigger for this quantifier" on the forall line (warnings
  fail the checker) and Safe's postcondition error; 1 error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

lemma TraceInv(tr: seq<Pipe>, k: nat)
  requires IsTrace(tr) && k < |tr|
  ensures Inv(tr[k])
{
  if k > 0 {
    // WHY: the induction hypothesis; the step from tr[k - 1] to tr[k] keeps Inv automatically.
    TraceInv(tr, k - 1);
  }
}

// BEGIN SPEC
lemma Safe(tr: seq<Pipe>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  forall i | 0 <= i < |tr| {
    TraceInv(tr, i);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety is not inductive (R1): Read moves bytes from buf to delivered, and Safety never says
    that buf holds the right ones. A byte a write accepted is either delivered already or still
    in buf, and delivered <= written leaves a rest (R2). Safe is then a trace induction (R3)
    plus a forall statement (R4).
H2. Inv: Safety, plus one equation between the three sequences written, delivered and buf. TraceInv:
    induction on the index k, one recursive call. Safe: a forall statement over the indices of tr
    that calls TraceInv.
H3. Inv's second conjunct: s.delivered + s.buf == s.written
    (s.buf == s.written[|s.delivered|..] in place of the equation works too: Safety's prefix
    supplies the rest.)
*/
