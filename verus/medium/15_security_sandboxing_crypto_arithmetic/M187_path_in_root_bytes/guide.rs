/* Guide for M187 (Resolve a byte path inside the root).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M187_path_in_root_bytes/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M187` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (line lengths, not path
components; a count, not a stack).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, slices,
spec fn, proof fn, proof blocks, old/final on a &mut parameter, M037's subrange unfolding).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tagged(pre, ws): push the words of ws onto pre, first to last (a fold that peels the LAST word).
pub open spec fn tagged(pre: Seq<Seq<u8>>, ws: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases ws.len(),
{
    if ws.len() == 0 { pre } else { tagged(pre, ws.drop_last()).push(ws.last()) }
}

// flag(c): 2 for the word "--", 1 for "-", 0 for anything else (a command-line option marker).
pub open spec fn flag(c: Seq<u8>) -> u8 {
    if c == seq![b'-', b'-'] { 2 } else if c == seq![b'-'] { 1 } else { 0 }
}

// lines(s): the length of every line of the text s, split at each b'\n'. "ab\n\nc" gives
// [2, 0, 1]; "" gives [0]. It reads s from the LAST byte: a newline starts a new line of length
// 0, any other byte makes the last line one longer.
pub open spec fn lines(s: Seq<u8>) -> Seq<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![0nat]
    } else if s.last() == b'\n' {
        lines(s.drop_last()).push(0)
    } else {
        let ls = lines(s.drop_last());
        ls.drop_last().push(ls.last() + 1)
    }
}

// nonempty(ls): how many entries of ls are > 0 (a fold that peels the LAST entry).
pub open spec fn nonempty(ls: Seq<nat>) -> nat
    decreases ls.len(),
{
    if ls.len() == 0 { 0 } else { nonempty(ls.drop_last()) + if ls.last() > 0 { 1nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · a recursive call in a proof fn changes the CONTEXT: it is the induction hypothesis. For a
// fold that peels the last element, call the lemma on ws.drop_last() under `if ws.len() > 0`;
// after the call its ensures holds for the shorter sequence, and Verus unfolds the fold one level
// by itself. The `if` is what makes `decreases ws.len()` provable.
proof fn r1_tagged_is_append(pre: Seq<Seq<u8>>, ws: Seq<Seq<u8>>)
    ensures
        tagged(pre, ws) == pre + ws,
    decreases ws.len(),
{
    if ws.len() > 0 {
        r1_tagged_is_append(pre, ws.drop_last());  // ◀ R1
    }
}

// R2 · `assert(c@ =~= seq![b'-']);` changes the CONTEXT. Exec tests on bytes (c.len() == 1,
// c[0] == b'-') tell the verifier the length and each entry, but not that c@ IS the literal
// sequence: a spec fn that compares c with a seq! literal (inside an `if`) does not get that
// equality by itself. `=~=` compares entry by entry; afterwards `c@ == seq![b'-']` is known.
// The other direction (c is NOT the literal) is automatic: a length or an entry differs.
fn r2_flag(c: &Vec<u8>) -> (k: u8)
    ensures
        k == flag(c@),
{
    if c.len() == 2 && c[0] == b'-' && c[1] == b'-' {
        assert(c@ =~= seq![b'-', b'-']);  // ◀ R2
        2
    } else if c.len() == 1 && c[0] == b'-' {
        assert(c@ =~= seq![b'-']);  // ◀ R2
        1
    } else {
        0
    }
}

// R3 · `assert(w.deep_view()[w.len() - 1] =~= c@);` changes the CONTEXT. For a Vec<Vec<u8>>,
// w.deep_view() is the Seq<Seq<u8>> of the entries' contents. After w.push(c), Verus knows the
// entries of w@, but the new entry of w.deep_view() is a sequence BUILT from c's bytes, not c@
// itself; one =~= on that entry makes them equal, and then the whole deep_view follows. Pop and
// clone need nothing (see the probes).
fn r3_push_word(w: &mut Vec<Vec<u8>>, c: Vec<u8>)
    ensures
        final(w).deep_view() == old(w).deep_view().push(c@),
{
    // ? let w2 = w.clone(); assert(w2.deep_view() == w.deep_view());
    w.push(c);
    assert(w.deep_view()[w.len() - 1] =~= c@);  // ◀ R3
}

fn r3_pop_word(w: &mut Vec<Vec<u8>>)
    requires
        old(w).len() > 0,
    ensures
        final(w).deep_view() == old(w).deep_view().drop_last(),
{
    w.pop();
    // ? assert(w.deep_view() == old(w).deep_view().drop_last());
}

// R4 · a call `f(&mut w)` changes the CONTEXT: afterwards the caller knows about w only what f's
// ensures say about final(w). A one-step helper is worth writing for that reason: its ensures
// (here, "w is the old w with c pushed") is the one fact the caller's invariant needs.
fn r4_push_dash(w: &mut Vec<Vec<u8>>)
    ensures
        final(w).deep_view() == old(w).deep_view().push(seq![b'-']),
{
    let mut c: Vec<u8> = Vec::new();
    c.push(b'-');
    assert(c@ =~= seq![b'-']);
    r4_helper(w, c);
}

fn r4_helper(w: &mut Vec<Vec<u8>>, c: Vec<u8>)
    ensures
        final(w).deep_view() == old(w).deep_view().push(c@),  // ◀ R4
        final(w).len() == old(w).len() + 1,
{
    w.push(c);
    assert(w.deep_view()[w.len() - 1] =~= c@);
}

// R5 · `assert(s.take(k + 1).drop_last() =~= s.take(k));` changes the CONTEXT (M037's R6 with
// take): lines(s.take(k + 1)) unfolds to a formula about lines(s.take(k + 1).drop_last()), and
// only after this step does the verifier know that is lines(s.take(k)). At the end of a scan,
// `assert(s.take(s.len() as int) =~= s);` turns the scanned part into the whole of s.
proof fn r5_unfold(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
        s[k] != b'\n',
    ensures
        lines(s.take(k + 1)).last() == lines(s.take(k)).last() + 1,
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));  // ◀ R5
}

// R6 · `assert(ls.push(x).drop_last() =~= ls);` changes the CONTEXT. Written directly in an
// assert, `ls.push(x).drop_last() == ls` is proved entry by entry (the probe). Needed INSIDE a
// spec fn's argument, nonempty(ls.push(x).drop_last()), it is not: say it first with =~=. The
// same holds when the last entry is replaced: ls.drop_last().push(y).drop_last() is ls.drop_last().
proof fn r6_push_then_drop(ls: Seq<nat>, x: nat)
    ensures
        nonempty(ls.push(x).drop_last()) == nonempty(ls),
{
    // ? assert(ls.push(x).drop_last() == ls);
    assert(ls.push(x).drop_last() =~= ls);  // ◀ R6
}

proof fn r6_replace_then_drop(ls: Seq<nat>, y: nat)
    ensures
        nonempty(ls.drop_last().push(y).drop_last()) == nonempty(ls.drop_last()),
{
    assert(ls.drop_last().push(y).drop_last() =~= ls.drop_last());  // ◀ R6
}

// R7 · a byte scan that builds pieces keeps the piece still being read in the invariant:
// `cur == lines(s.take(i)).last()`. lines(s.take(i)) always has a last entry (its length is at
// least 1, which Verus sees from one unfolding), so `.last()` is the partial piece: 0 just after
// a separator, one more after any other byte. The finished pieces are lines(..).drop_last().
fn r7_last_line_len(s: &[u8]) -> (n: usize)
    ensures
        n == lines(s@).last(),
{
    let mut cur: usize = 0;
    for i in 0..s.len()
        invariant
            cur == lines(s@.take(i as int)).last(),  // ◀ R7
            cur <= i,
    {
        assert(s@.take(i + 1).drop_last() =~= s@.take(i as int));
        if s[i] == b'\n' {
            cur = 0;
        } else {
            cur = cur + 1;
        }
    }
    assert(s@.take(s.len() as int) =~= s@);
    cur
}

// R8 · a lemma call in `proof { … }` inside an exec fn changes the CONTEXT: the lemma's ensures
// (here tagged(pre, ws) == pre + ws, from R1) is known for the rest of the fn. Then
// `pre.is_prefix_of(pre + ws)` needs nothing more: is_prefix_of is an open spec fn (pre is no
// longer, and pre is the first pre.len() entries), and Verus checks it entry by entry.
fn r8_prefix(pre: &Vec<Vec<u8>>, Ghost(ws): Ghost<Seq<Seq<u8>>>)
    ensures
        pre.deep_view().is_prefix_of(tagged(pre.deep_view(), ws)),
{
    // ? assert(pre.deep_view().is_prefix_of(pre.deep_view() + ws));
    proof {
        r1_tagged_is_append(pre.deep_view(), ws);  // ◀ R8
    }
}

// ==== Part W ==================================================================================

// W1 · R5 + R6 + R7: count the nonempty lines of a text in one pass. done counts the finished
// lines that are nonempty, cur is the length of the line being read.
//   invariant: done is nonempty(..) of the finished lines, cur is the last entry (R7), and
//   done + cur <= i bounds both for the `+ 1`;
//   body: unfold lines one byte (R5); in each branch one =~= about the new lines(..) then
//   drop_last (R6); after the loop: the scanned part is all of s (R5), and the last line counts.
fn w1_count_nonempty_lines(s: &[u8]) -> (n: usize)
    ensures
        n == nonempty(lines(s@)),
{
    let mut done: usize = 0;
    let mut cur: usize = 0;
    for i in 0..s.len()
        invariant
            done == nonempty(lines(s@.take(i as int)).drop_last()),  // ◀ W1
            cur == lines(s@.take(i as int)).last(),
            done + cur <= i,
    {
        assert(s@.take(i + 1).drop_last() =~= s@.take(i as int));  // ◀ W1
        let ghost ls = lines(s@.take(i as int));
        if s[i] == b'\n' {
            if cur > 0 {
                done = done + 1;
            }
            cur = 0;
            assert(ls.push(0).drop_last() =~= ls);  // ◀ W1
        } else {
            cur = cur + 1;
            assert(ls.drop_last().push(ls.last() + 1).drop_last() =~= ls.drop_last());  // ◀ W1
        }
    }
    assert(s@.take(s.len() as int) =~= s@);  // ◀ W1
    if cur > 0 { done + 1 } else { done }
}

} // verus!
