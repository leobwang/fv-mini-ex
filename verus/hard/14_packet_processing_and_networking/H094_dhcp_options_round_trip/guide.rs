/* Guide for H094 (DHCP options encode/decode round trip).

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
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H094_dhcp_options_round_trip/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H094` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a word of text ended by a
newline: no codes, no length bytes, no Vec of structs).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants and decreases,
u8/usize, slices and b@, Vec and v@, spec fn, proof fn, Seq::subrange), and M170's suffix steps.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// dbl(s) = s with every byte written twice. It looks at the FIRST byte and recurses on
// s.drop_first(), the rest of s after that byte.
pub open spec fn dbl(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 { seq![] } else { seq![s[0], s[0]] + dbl(s.drop_first()) }
}

// word(s) reads a word from the front of s: a space (32) is skipped, a newline (10) ends the
// word, any other byte belongs to it. None when s ends before a newline.
pub open spec fn word(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] == 32 {
        word(s.drop_first())
    } else if s[0] == 10 {
        Some(seq![])
    } else {
        match word(s.drop_first()) {
            Some(t) => Some(seq![s[0]] + t),
            None => None,
        }
    }
}

// put_word(w) = the bytes of w, then a newline.
pub open spec fn put_word(w: Seq<u8>) -> Seq<u8>
    decreases w.len(),
{
    if w.len() == 0 { seq![10u8] } else { seq![w[0]] + put_word(w.drop_first()) }
}

// A frame: a port number and a payload that is itself a Vec.
pub struct Frame {
    pub port: u16,
    pub payload: Vec<u8>,
}

// frames_view(v) = the frames as pairs of plain values: the payload Vec becomes its Seq view.
pub open spec fn frames_view(v: Seq<Frame>) -> Seq<(u16, Seq<u8>)> {
    v.map_values(|f: Frame| (f.port, f.payload@))
}

// ==== Part R ==================================================================================

// R1 · `assert(s.subrange(i, n).drop_first() =~= s.subrange(i + 1, n));` changes the CONTEXT.
// Unfolding dbl at the suffix s.subrange(i, n) produces dbl(s.subrange(i, n).drop_first()). That
// this is dbl of the suffix at i + 1 needs `=~=`: inside a spec fn argument the verifier does not
// compare the two sequences by itself.
proof fn r1_drop_first(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        dbl(s.subrange(i, s.len() as int)) == seq![s[i], s[i]] + dbl(s.subrange(i + 1, s.len() as int)),
{
    // ? assert(s.subrange(i, s.len() as int)[0] == s[i]);
    assert(s.subrange(i, s.len() as int).drop_first() =~= s.subrange(i + 1, s.len() as int));  // ◀ R1
}

// R2 · the invariant `f(v@) == out@ + f(v@.subrange(i, n))` changes the GOAL LIST of a loop that
// writes the output of a front-recursive spec fn f left to right: the whole output is what is
// written so far, followed by what the unread part will write. One pass appends f's first piece
// of the suffix to out; the R1 step and the start step are as in M170.
fn r2_double(v: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == dbl(v@),
{
    let n = v.len();
    let mut out: Vec<u8> = Vec::new();
    assert(v@.subrange(0, n as int) =~= v@);
    for i in 0..n
        invariant
            n == v.len(),
            dbl(v@) == out@ + dbl(v@.subrange(i as int, n as int)),  // ◀ R2
    {
        out.push(v[i]);
        out.push(v[i]);
        assert(v@.subrange(i as int, n as int).drop_first() =~= v@.subrange(i + 1, n as int));
    }
    // ? assert(dbl(v@.subrange(n as int, n as int)) == Seq::<u8>::empty());
    out
}

// R3 · a `match` on an Option inside an invariant changes the GOAL LIST of a decoder loop:
// `g(v@) == match g(rest) { Some(t) => Some(acc + t), None => None }` says that the whole answer
// is "acc, then the rest's answer" when the rest decodes, and None when it does not. Each early
// `return` then reads its answer off one unfolding of g at the rest.
fn r3_letters(v: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        match word(v@) {
            None => r is None,
            Some(w) => r matches Some(u) && u@ == w,
        },
{
    let n = v.len();
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    assert(v@.subrange(0, n as int) =~= v@);
    while i < n
        invariant
            n == v.len(),
            i <= n,
            word(v@) == match word(v@.subrange(i as int, n as int)) { Some(t) => Some(out@ + t), None => None },  // ◀ R3
        decreases n - i,
    {
        let c = v[i];
        if c == 10 {
            return Some(out);
        }
        if c != 32 {
            out.push(c);
        }
        assert(v@.subrange(i as int, n as int).drop_first() =~= v@.subrange(i + 1, n as int));
        i = i + 1;
    }
    None
}

// R4 · `v.map_values(|f: Frame| (f.port, f.payload@))` changes the CONTEXT: the view of a Vec of
// structs with a Vec field. Entry k of the view is (v[k].port, v[k].payload@), and a push onto the
// Vec pushes the new frame's pair onto the view; both are known with no step.
fn r4_push_frame(w: &mut Vec<Frame>, p: u16, d: Vec<u8>)
    ensures
        frames_view(final(w)@) == frames_view(old(w)@).push((p, d@)),
{
    let ghost before = frames_view(w@);
    w.push(Frame { port: p, payload: d });
    // ? assert(frames_view(w@)[w.len() - 1] == (p, w@[w.len() - 1].payload@));
    // ? assert(frames_view(w@).subrange(0, before.len() as int) == before);
}

// R5 · `assert((a + b).subrange(a.len() as int, (a + b).len() as int) =~= b);` changes the
// CONTEXT. A subrange of a concatenation that covers exactly one side is that side, but inside a
// spec fn argument the verifier needs `=~=` to see it.
proof fn r5_concat_subrange(a: Seq<u8>, b: Seq<u8>)
    ensures
        dbl((a + b).subrange(a.len() as int, (a + b).len() as int)) == dbl(b),
{
    // ? assert((a + b).subrange(a.len() as int, (a + b).len() as int).len() == b.len());
    assert((a + b).subrange(a.len() as int, (a + b).len() as int) =~= b);  // ◀ R5
}

// R6 · a recursive proof fn (induction) changes the CONTEXT: the call on a shorter argument gives
// the lemma's ensures for that argument, which is the induction hypothesis. `decreases` makes the
// call legal (the argument is shorter).
proof fn r6_dbl_len(s: Seq<u8>)
    ensures
        dbl(s).len() == 2 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r6_dbl_len(s.drop_first());  // ◀ R6
    }
}

// R7 · `assert((seq![c] + t).drop_first() =~= t);` changes the CONTEXT: to unfold a front-recursive
// spec fn at a list built as "one element, then t", the verifier must see that dropping the first
// element gives t back.
proof fn r7_concat_drop_first(c: u8, t: Seq<u8>)
    ensures
        dbl(seq![c] + t) == seq![c, c] + dbl(t),
{
    assert((seq![c] + t).drop_first() =~= t);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R6 + R7: decoding an encoded word gives it back, by induction on the word.
//   The word has no space and no newline. Unfold put_word once (R7 makes word see the rest),
//   then the recursive call is the hypothesis for the rest (R6).
proof fn w1_word_round_trip(w: Seq<u8>)
    requires
        forall|k: int| 0 <= k < w.len() ==> w[k] != 32 && w[k] != 10,
    ensures
        word(put_word(w)) == Some(w),
    decreases w.len(),
{
    if w.len() > 0 {
        let t = w.drop_first();
        w1_word_round_trip(t);  // ◀ W1
        assert((seq![w[0]] + put_word(t)).drop_first() =~= put_word(t));  // ◀ W1
        // ? assert(seq![w[0]] + t =~= w);
    }
}

} // verus!
