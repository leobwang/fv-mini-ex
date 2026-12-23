/* Guide for M180 (Constant-time compare, specified by its trace).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M180_ct_compare_leak_trace/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M180` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (one buffer checked for all
zeros, not two compared).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, Seq, proof fn,
proof blocks, &mut parameters with old/final, a struct with a closed view in a module).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// mod toy: secrets and a leakage tape, like the exercise's mod ct but with other names and
// other operations (no xor; sub, and and not are not used in this guide). toy::Word keeps its
// u64 in a private field, toy::Buf its bytes: outside mod toy, exec code cannot read them, and
// w@, b@ exist only in specs and proofs. Only b.len() is public. toy::Tape is what an observer
// sees: a ghost log of toy::Obs events that only toy's fns extend. fetch(b, i, t) reads byte i
// into a secret word and logs Touch(i); open_is_zero(w, t) is the only fn that gives an exec
// bool from a secret, and it logs Open.
mod toy {
    use vstd::prelude::*;

    pub struct Word { v: u64 }

    impl View for Word {
        type V = u64;
        closed spec fn view(&self) -> Self::V { self.v }
    }

    pub fn zero() -> (r: Word) ensures r@ == 0 { Word { v: 0 } }

    pub fn sub(x: &Word, y: &Word) -> (r: Word) ensures r@ == x@.wrapping_sub(y@) {
        Word { v: x.v.wrapping_sub(y.v) }
    }

    pub fn and(x: &Word, y: &Word) -> (r: Word) ensures r@ == x@ & y@ { Word { v: x.v & y.v } }

    pub fn or(x: &Word, y: &Word) -> (r: Word) ensures r@ == x@ | y@ { Word { v: x.v | y.v } }

    pub fn not(x: &Word) -> (r: Word) ensures r@ == !x@ { Word { v: !x.v } }

    pub struct Buf { v: Vec<u8> }

    impl View for Buf {
        type V = Seq<u8>;
        closed spec fn view(&self) -> Self::V { self.v@ }
    }

    impl Buf {
        pub fn len(&self) -> (k: usize) ensures k == self@.len() { self.v.len() }
    }

    pub enum Obs { Touch(nat), Open }

    pub struct Tape { t: Ghost<Seq<Obs>> }

    impl Tape {
        pub closed spec fn log(&self) -> Seq<Obs> { self.t@ }
    }

    pub fn fetch(b: &Buf, i: usize, t: &mut Tape) -> (r: Word)
        requires i < b@.len(),
        ensures r@ == b@[i as int] as u64, final(t).log() == old(t).log().push(Obs::Touch(i as nat)),
    {
        proof { t.t = Ghost(t.t@.push(Obs::Touch(i as nat))); }
        Word { v: b.v[i] as u64 }
    }

    pub fn open_is_zero(w: &Word, t: &mut Tape) -> (r: bool)
        ensures r == (w@ == 0), final(t).log() == old(t).log().push(Obs::Open),
    {
        proof { t.t = Ghost(t.t@.push(Obs::Open)); }
        w.v == 0
    }
}

// scan(n) = Touch(0), Touch(1), …, Touch(n - 1): the trace of reading n bytes once each, in
// order. Like most recursive spec fns on sequences it builds from the end (push).
spec fn scan(n: nat) -> Seq<toy::Obs>
    decreases n,
{
    if n == 0 { Seq::empty() } else { scan((n - 1) as nat).push(toy::Obs::Touch((n - 1) as nat)) }
}

// zeros(n) = the sequence of n zero bytes.
spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |k: int| 0u8)
}

// find7(s, i) = a search for the byte 7 from index i on that stops at the first hit: whether it
// found one (.0), and its trace (.1), a Touch and an Open per byte looked at.
spec fn find7(s: Seq<u8>, i: nat) -> (bool, Seq<toy::Obs>)
    decreases s.len() - i,
{
    if i >= s.len() {
        (false, Seq::empty())
    } else if s[i as int] == 7 {
        (true, seq![toy::Obs::Touch(i), toy::Obs::Open])
    } else {
        (find7(s, i + 1).0, seq![toy::Obs::Touch(i), toy::Obs::Open] + find7(s, i + 1).1)
    }
}

// ==== Part R ==================================================================================

// R1 · a call `toy::fetch(b, i, t)` on the tape `t: &mut toy::Tape` changes the CONTEXT: its
// ensures says the new t.log() is the old one with one event pushed, and nothing else changes.
// Outside mod toy nothing else can touch the tape (its field is private), so the log is exactly
// the calls made, in order. open_is_zero is the only way to branch on a secret, and it is
// logged too.
fn r1_two_reads(b: &toy::Buf, t: &mut toy::Tape) -> (r: bool)
    requires
        b@.len() == 2,
    ensures
        r == (b@[1] == 0),
        final(t).log() == old(t).log().push(toy::Obs::Touch(0)).push(toy::Obs::Touch(1)).push(toy::Obs::Open),
{
    let _w0 = toy::fetch(b, 0, t);  // ◀ R1
    let w1 = toy::fetch(b, 1, t);
    // ? let _w2 = toy::fetch(b, 0, t);
    // ? assert(t.log().len() == old(t).log().len() + 2);
    toy::open_is_zero(&w1, t)
}

// R2 · a trace invariant `t.log() == old(t).log() + scan(i as nat)` changes the GOAL LIST: the
// trace is a loop invariant like any other, with old(t) the tape at the start of the function.
// After a pass the log is (L + scan(i)).push(e), and the invariant wants L + scan(i + 1), which
// unfolds to L + scan(i).push(e). An `==` between sequences written in an invariant or ensures is
// proved entry by entry, so that regrouping needs no step.
fn r2_scan(b: &toy::Buf, t: &mut toy::Tape)
    ensures
        final(t).log() == old(t).log() + scan(b@.len()),
{
    let n = b.len();
    for i in 0..n
        invariant
            n == b@.len(),
            t.log() == old(t).log() + scan(i as nat),  // ◀ R2
    {
        let _w = toy::fetch(b, i, t);
        // ? assert(t.log() == old(t).log() + scan(i as nat).push(toy::Obs::Touch(i as nat)));
    }
}

// R3 · `assert(F) by (bit_vector);` with an `<==>` changes the GOAL: the default solver knows
// nothing about `|` (or `^`, `&`), so even "an OR is zero exactly when both sides are" fails
// without it. bit_vector proves both directions on the 64-bit words.
proof fn r3_or_zero(x: u64, y: u64)
    ensures
        (x | y) == 0 <==> (x == 0 && y == 0),
{
    // ? assert((x | y) == 0 ==> x == 0);
    assert((x | y) == 0 <==> (x == 0 && y == 0)) by (bit_vector);  // ◀ R3
}

// R4 · an accumulator invariant `acc@ == 0 <==> forall|k: int| 0 <= k < i ==> P(k)` changes the
// GOAL LIST: acc stays zero exactly while every element scanned so far passes. Each pass needs the
// bit fact for the new acc, from a u64 lemma called in a proof block on acc@ and the new word's
// view BEFORE acc is overwritten (afterwards acc@ is the new value). bit_vector itself cannot
// mention a view, so the lemma takes plain u64 words.
fn r4_or_all(b: &toy::Buf, t: &mut toy::Tape) -> (acc: toy::Word)
    ensures
        acc@ == 0 <==> forall|k: int| 0 <= k < b@.len() ==> b@[k] == 0,
{
    let n = b.len();
    let mut acc = toy::zero();
    for i in 0..n
        invariant
            n == b@.len(),
            acc@ == 0 <==> forall|k: int| 0 <= k < i ==> b@[k] == 0,  // ◀ R4
    {
        let w = toy::fetch(b, i, t);
        proof { r3_or_zero(acc@, w@); }  // ◀ R4
        acc = toy::or(&acc, &w);
        // ? assert(acc@ == 0 ==> b@[i as int] == 0);
    }
    acc
}

// R5 · `assert(c ==> s == zeros(s.len()));` changes the CONTEXT. A sequence `==` is proved entry
// by entry only where it is written in an assert or ensures. Here the ensures has it inside
// `c == (…)`, so the direction "c, hence every entry is 0, hence s is all zeros" needs the
// equality written under the case c. The other direction (equal sequences, so equal entries) is
// automatic.
proof fn r5_all_zeros(s: Seq<u8>, c: bool)
    requires
        c <==> forall|k: int| 0 <= k < s.len() ==> s[k] == 0,
    ensures
        c == (s == zeros(s.len())),
{
    // ? assert(s == zeros(s.len()) ==> c);
    assert(c ==> s == zeros(s.len()));  // ◀ R5
}

// R6 · `reveal_with_fuel(find7, 2);` before a tuple of witnesses changes the CONTEXT. "There are
// inputs with the same answer and different traces" is a proof fn that RETURNS such inputs: its
// ensures is then about concrete sequences, and the verifier only has to unfold find7 on them. It
// unfolds a recursive spec fn one level by itself; the search that gets past byte 0 needs two.
proof fn r6_two_searches() -> (w: (Seq<u8>, Seq<u8>))
    ensures
        w.0.len() == w.1.len(),
        find7(w.0, 0).0 == find7(w.1, 0).0,
        find7(w.0, 0).1 != find7(w.1, 0).1,
{
    // ? assert(find7(seq![7u8, 0], 0).0);
    // ? assert(find7(seq![0u8, 7], 0).0);
    reveal_with_fuel(find7, 2);  // ◀ R6
    // ? return (seq![7u8, 0], seq![7u8, 1]);
    (seq![7u8, 0], seq![0u8, 7])
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R5: a constant-time "is the buffer all zeros?" (say, checking that a
// secret key was wiped): read every byte once, OR them into one secret word, open it once. The
// trace is scan(n) then one Open, whatever the bytes are. One buffer and an OR of bytes, not two
// buffers and an OR of differences: the exercise needs one more bit operation and two reads per
// index, but the same plan.
fn w1_all_zero(b: &toy::Buf, t: &mut toy::Tape) -> (r: bool)
    ensures
        r == (b@ == zeros(b@.len())),
        final(t).log() == old(t).log() + scan(b@.len()).push(toy::Obs::Open),
{
    let n = b.len();
    let mut acc = toy::zero();
    for i in 0..n
        invariant
            n == b@.len(),
            t.log() == old(t).log() + scan(i as nat),  // ◀ W1
            acc@ == 0 <==> forall|k: int| 0 <= k < i ==> b@[k] == 0,  // ◀ W1
    {
        let w = toy::fetch(b, i, t);
        proof { r3_or_zero(acc@, w@); }  // ◀ W1
        acc = toy::or(&acc, &w);
    }
    assert(acc@ == 0 ==> b@ == zeros(b@.len()));  // ◀ W1
    // ? if !toy::open_is_zero(&acc, t) { return false; }
    toy::open_is_zero(&acc, t)
}

} // verus!
