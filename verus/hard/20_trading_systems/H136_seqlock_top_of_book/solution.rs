// H136 | Seqlock top of book: no torn quote | 45-90 min | spec-level state machine with a Step enum, struct update syntax, learner-found inductive invariant, quantified invariant over word indices, =~= on Seq<int>, ghost history, induction over a run, milestones
// GOAL
//   A feed handler thread (the writer) publishes the top of book (the best bid, the highest
//   price someone will buy at, and the best ask, the lowest price someone will sell at), four
//   words [bid price, bid quantity, ask price, ask quantity] (prices in ticks, the minimum price
//   increment; quantities in lots, the unit of order size; the model takes any ints, the
//   theorem does not depend on their values), to a strategy thread (the reader) through a
//   seqlock: a counter seq next to the words. The writer makes seq odd (WBegin), writes the four words one at a time
//   (WWord), then makes seq even again (WEnd). The reader saves seq in s1 (RBegin) and copies
//   the four words one at a time into got (RWord). Then it compares seq with s1: if they
//   differ, or s1 is odd, it starts over (RRetry); otherwise it accepts got (RDone).
//   Modeled subset, a frozen spec-level state machine St: one writer, one reader, each word read
//   or write is one step, and next(s, t, st) interleaves the steps arbitrarily. No memory
//   ordering, fences or atomics. Fields: words, the four words; seq; writing, wi, pend: the
//   writer is between WBegin and WEnd, the index of the next word it writes, and the quote it
//   is writing; reading, ri, s1, got: the reader is between RBegin and RDone, the index of the
//   next word it reads, the seq it saved, the words read so far.
//   hist is a ghost history (state for the proof only): hist[n] is the n-th published quote,
//   hist[0] the initial words, and WEnd appends pend. init: seq == 0, four words, both threads
//   idle, hist == [words].
//   safe(s): once the reader has all four words, if seq still equals s1 and s1 is even, then got
//   is hist[s1 / 2], a quote that was published, never a mix of two (a torn quote). safe's
//   condition is exactly RDone's guard, so it says: every got that RDone accepts was published.
//   Prove no_torn_quote: every state of every run (init, then next steps) is safe. You write the
//   inductive invariant inv; the MILESTONEs are its three obligations and the induction.
//
// GUIDE
//   Entries R1–R8 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv, step_inv and the theorem below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct St {
    pub seq: nat,
    pub words: Seq<int>,
    pub writing: bool,
    pub wi: nat,
    pub pend: Seq<int>,
    pub reading: bool,
    pub ri: nat,
    pub s1: nat,
    pub got: Seq<int>,
    pub hist: Seq<Seq<int>>,
}

pub enum Step {
    WBegin { q: Seq<int> },
    WWord,
    WEnd,
    RBegin,
    RWord,
    RRetry,
    RDone,
}

spec fn init(s: St) -> bool {
    &&& s.seq == 0
    &&& s.words.len() == 4
    &&& !s.writing
    &&& !s.reading
    &&& s.hist == seq![s.words]
}

spec fn next(s: St, t: St, st: Step) -> bool {
    match st {
        Step::WBegin { q } => !s.writing && q.len() == 4
            && t == St { seq: s.seq + 1, writing: true, wi: 0, pend: q, ..s },
        Step::WWord => s.writing && s.wi < 4
            && t == St { words: s.words.update(s.wi as int, s.pend[s.wi as int]), wi: s.wi + 1, ..s },
        Step::WEnd => s.writing && s.wi == 4
            && t == St { seq: s.seq + 1, writing: false, hist: s.hist.push(s.pend), ..s },
        Step::RBegin => !s.reading
            && t == St { reading: true, s1: s.seq, ri: 0, got: Seq::empty(), ..s },
        Step::RWord => s.reading && s.ri < 4
            && t == St { got: s.got.push(s.words[s.ri as int]), ri: s.ri + 1, ..s },
        Step::RRetry => s.reading && s.ri == 4 && (s.seq != s.s1 || s.s1 % 2 == 1)
            && t == St { s1: s.seq, ri: 0, got: Seq::empty(), ..s },
        Step::RDone => s.reading && s.ri == 4 && s.seq == s.s1 && s.s1 % 2 == 0
            && t == St { reading: false, ..s },
    }
}

spec fn safe(s: St) -> bool {
    s.reading && s.ri == 4 && s.seq == s.s1 && s.s1 % 2 == 0
        ==> s.s1 / 2 < s.hist.len() && s.got == s.hist[(s.s1 / 2) as int]
}

spec fn run(tr: Seq<St>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|i: int| 0 <= i < steps.len() ==> next(tr[i], tr[i + 1], #[trigger] steps[i])
}
// END SPEC

/* SKELETON · inv
  The inductive invariant: init_inv, step_inv and inv_safe below must all verify. One `&&&`
  conjunct per role; the formulas are yours. Start from what inv_safe needs, then run step_inv
  and read the ✘ conjunct of inv(t): each failure is a state your inv allows and no run reaches,
  so it names a fact to add (R2). A `match` in step_inv (R6) tells you which step it was.
    shape          the four-word sequences have length 4: words always, pend while the
                   writer is busy
    count          seq counts the published quotes (the entries of hist after hist[0],
                   two bumps each) and the writer's phase: it is odd exactly while the
                   writer is between WBegin and WEnd; parity alone is not enough     R2
                   (it already implies hist.len() >= 1, since seq is a nat: no
                   separate conjunct needed)
    idle writer    the words are the last published quote
    busy writer    every word before wi is already pend's word                       R3
    stamp          a reader's s1 never runs ahead of seq                             W1
    clean read     while the reader is reading and seq still equals an even s1, got is
                   the words read so far: a prefix of words (no bound on ri is
                   needed: RWord's guard ri < 4 bounds it before each push, and
                   inv_safe only uses ri == 4). The reading part is needed too: init
                   leaves s1, ri and got unconstrained                               R5
  Checkpoints (measured on the solution, each conjunct dropped alone; try them on a copy with
  `tools/check-file <copy>`). Without the length of words: "postcondition not satisfied" on
  step_inv's `inv(t)`, and "assertion failed" on the WEnd, RWord and inv_safe asserts. Without
  count: "postcondition not satisfied" on step_inv's `inv(t)` (✘ on the clean read) and on
  inv_safe's `safe(s)` (✘ `s1 / 2 < hist.len()` and ✘ the `got ==` part). With count as parity
  only (`seq % 2 == …`, no hist): the inv_safe error alone, same ✘ lines. Without idle writer:
  "postcondition not satisfied" on inv_safe's `safe(s)` only. Without busy writer, or without
  pend's length: "assertion failed" on step_inv's WEnd assert.
  Without stamp: "postcondition not satisfied" on step_inv's `inv(t)`, ✘ on the clean read.
  Without clean read: "assertion failed" on step_inv's RWord assert, and "postcondition not
  satisfied" on inv_safe's `safe(s)`. With the clean read not guarded by `s.reading`:
  "postcondition not satisfied" on init_inv's `inv(s)` and on step_inv's `inv(t)`, ✘ on the
  clean read in both. The stub's `true`: inv_safe and the theorem fail.
*/
spec fn inv(s: St) -> bool {
    // WHY: each conjunct rules out states no run reaches; the count ties seq to hist so that
    // s1 / 2 indexes the last published quote, and the stamp stops WEnd's even bump from making
    // a reader that saved a future seq look clean.
    &&& s.words.len() == 4
    &&& s.seq == 2 * (s.hist.len() - 1) + if s.writing { 1int } else { 0int }
    &&& !s.writing ==> s.words == s.hist.last()
    &&& s.writing ==> s.pend.len() == 4
    &&& s.writing ==> forall|k: int| 0 <= k < s.wi ==> s.words[k] == s.pend[k]
    &&& s.reading ==> s.s1 <= s.seq
    &&& s.reading && s.s1 == s.seq && s.s1 % 2 == 0 ==> s.got == s.words.subrange(0, s.ri as int)
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv.
proof fn init_inv(s: St)
    requires
        init(s),
    ensures
        inv(s),
{
}

/* SKELETON · step_inv
  With the right inv, Verus proves most steps by itself. What it cannot do alone is a Seq
  equality that sits inside inv(t), where it is not compared element by element.
  1. `match st { … }` with an arm for each step that needs a line, `_ => {}` for the rest.   R6
  2. WEnd: the finished copy, words and pend, compared element by element (=~=), so that
     hist.push(pend).last() is the new words.                                                  R4
  3. RWord: when the read is still clean, got after its push is the longer prefix of words.
     Put that assert inside an `if` on t's clean-read condition (seq == s1, s1 even): on a
     read that is no longer clean the prefix fact need not hold, and the conjunct is vacuous.
     RBegin and RRetry: the empty got is the prefix of length 0.                               R5
  inv_safe: the clean read at ri == 4 gives a prefix of full length; one =~= makes it words.   R5
  Checkpoints (measured on the solution). Without the WEnd assert: "postcondition not
  satisfied" on `inv(t)`, ✘ on the idle-writer conjunct. Without the RWord assert: the same
  error, ✘ on the clean read. Without the RBegin or the RRetry assert: the same error; on the
  solution the tree marks every conjunct ✔ and adds a NOTE that the proof may be "flaky" (a
  real failure), but an inv written differently (other conjunct order, extra conjuncts) can
  give the plain ✘ on the clean read instead. Either way the missing fact is the empty-prefix
  equality. With the RWord assert outside the `if`: "assertion failed" on it. Without
  inv_safe's assert: "postcondition not satisfied" on `safe(s)`, ✘ the `got ==` part.
*/
// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv.
proof fn step_inv(s: St, t: St, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
{
    match st {
        // WHY: inv(t) needs hist.push(pend).last() == words, an equality inside inv that the
        // verifier does not compare element by element by itself.
        Step::WEnd => { assert(s.words =~= s.pend); },
        Step::RWord => {
            // WHY: the prefix fact is needed only while the read is clean; outside that case the
            // conjunct is vacuous and the assert would be false.
            if t.s1 == t.seq && t.s1 % 2 == 0 {
                assert(t.got =~= t.words.subrange(0, t.ri as int));
            }
        },
        // WHY: the empty got is the prefix of length 0, again an equality inside inv(t).
        Step::RBegin => { assert(t.got =~= t.words.subrange(0, 0)); },
        Step::RRetry => { assert(t.got =~= t.words.subrange(0, 0)); },
        _ => {},
    }
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety.
proof fn inv_safe(s: St)
    requires
        inv(s),
    ensures
        safe(s),
{
    if s.reading && s.ri == 4 && s.seq == s.s1 && s.s1 % 2 == 0 {
        assert(s.words.subrange(0, 4) =~= s.words);
    }
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every position of a run.
proof fn lemma_inv_prefix(tr: Seq<St>, steps: Seq<Step>, k: int)
    requires
        run(tr, steps),
        0 <= k < tr.len(),
    ensures
        inv(tr[k]),
    decreases k,
{
    // WHY: induction on the position: the base is the initial state, the step comes from tr[k - 1].
    if k == 0 {
        init_inv(tr[0]);
    } else {
        lemma_inv_prefix(tr, steps, k - 1);
        step_inv(tr[k - 1], tr[k], steps[k - 1]);
    }
}

/* SKELETON · no_torn_quote
  1. One `assert forall|i: int| 0 <= i < tr.len() implies safe(tr[i]) by { … }`: inside the
     block i is arbitrary and in range.                                                      R8
  2. In the block: lemma_inv_prefix at i (induction on the position: init_inv at 0, then the
     recursive call at k - 1 and step_inv from tr[k - 1], R7), then inv_safe on tr[i].     R7, R8
  Checkpoints (measured on the solution). Without the lemma_inv_prefix call: "precondition not
  satisfied" at the inv_safe call, ✘ on inv's conjuncts at `tmp%` (the argument tr[i]).
  Without the inv_safe call: "assertion failed" on the `assert forall`. In lemma_inv_prefix,
  without the recursive call: "precondition not satisfied" at the step_inv call; without the
  step_inv call: "postcondition not satisfied" on `inv(tr[k])`. The init_inv call can go:
  Verus unfolds init and inv by itself there.
*/
// BEGIN SPEC
proof fn no_torn_quote(tr: Seq<St>, steps: Seq<Step>)
    requires
        run(tr, steps),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> #[trigger] safe(tr[i]),
// END SPEC
{
    assert forall|i: int| 0 <= i < tr.len() implies #[trigger] safe(tr[i]) by {
        lemma_inv_prefix(tr, steps, i);
        // WHY: safe(tr[i]) needs the full-prefix =~= step, which lives in inv_safe.
        inv_safe(tr[i]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work backwards from safe: when the reader holds four words and seq == s1 is even, you need
    the writer idle (parity), s1 / 2 the index of the last quote (count), the words that quote
    (idle writer) and got those words (clean read). Then run step_inv and add what each failing
    step needs (R2): WEnd needs the copy loop's fact (R3), and the stamp too (W1): its second
    bump makes seq even, and a reader whose s1 is that new value would look clean.
H2. Seven conjuncts: the length of words; pend.len() == 4 while the writer is busy; seq ==
    2 * (number of published quotes after hist[0]) + 1 if busy; idle ==> words is hist.last();
    busy ==> words[k] == pend[k] for k < wi; reading ==> s1 <= seq; and reading with s1 == seq
    even ==> got is words.subrange(0, ri). step_inv is a match with =~= asserts
    in WEnd, RWord, RBegin and RRetry (R4, R5, R6); the theorem is R8's assert forall over R7's
    induction.
H3. inv(s):  &&& s.words.len() == 4
             &&& s.seq == 2 * (s.hist.len() - 1) + if s.writing { 1int } else { 0int }
             &&& !s.writing ==> s.words == s.hist.last()
             &&& s.writing ==> s.pend.len() == 4
             &&& s.writing ==> forall|k: int| 0 <= k < s.wi ==> s.words[k] == s.pend[k]
             &&& s.reading ==> s.s1 <= s.seq
             &&& s.reading && s.s1 == s.seq && s.s1 % 2 == 0
                     ==> s.got == s.words.subrange(0, s.ri as int)
    step_inv: WEnd => assert(s.words =~= s.pend); RWord => if t.s1 == t.seq && t.s1 % 2 == 0
    { assert(t.got =~= t.words.subrange(0, t.ri as int)); } RBegin, RRetry =>
    assert(t.got =~= t.words.subrange(0, 0)); inv_safe: assert(s.words.subrange(0, 4) =~= s.words);
*/
