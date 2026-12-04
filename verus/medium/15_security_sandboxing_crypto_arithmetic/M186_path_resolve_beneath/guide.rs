/* Guide for M186 (RESOLVE_BENEATH path normalisation).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M186_path_resolve_beneath/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M186` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (words and brackets, no paths).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, &mut
parameters with old/final, spec fn, proof fn, Option).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A "word" is a Vec<u8> (spec: Seq<u8>); a list of words is a Vec<Vec<u8>>, whose spec value is
// v.deep_view(): a Seq<Seq<u8>> holding each word's own Seq<u8>.
// is_star(c): the word c is exactly "*" (one byte, b'*').
pub open spec fn is_star(c: Seq<u8>) -> bool {
    c == seq![b'*']
}

// unstar(s): the words of s with every "*" left out, in order. It peels off the LAST word.
pub open spec fn unstar(s: Seq<Seq<u8>>) -> Seq<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if is_star(s.last()) {
        unstar(s.drop_last())
    } else {
        unstar(s.drop_last()).push(s.last())
    }
}

// nest(b): the bracket nesting after the bytes b: b'(' adds 1, b')' takes 1 away, any other byte
// leaves it. It also peels off the LAST byte.
pub open spec fn nest(b: Seq<u8>) -> int
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else if b.last() == b'(' {
        nest(b.drop_last()) + 1
    } else if b.last() == b')' {
        nest(b.drop_last()) - 1
    } else {
        nest(b.drop_last())
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(c@ =~= seq![b'*']);` changes the CONTEXT. Exec tests on c.len() and c[0] give
// facts about the length and one entry; a spec fn that compares c@ with a literal needs the
// whole sequence. `=~=` compares element by element, and afterwards c@ == seq![b'*'] is known.
// The other direction (a failed test, so c@ is not the literal) needs no step.
fn r1_is_star(c: &Vec<u8>) -> (b: bool)
    ensures
        b == is_star(c@),
{
    if c.len() == 1 && c[0] == b'*' {
        assert(c@ =~= seq![b'*']);  // ◀ R1
        true
    } else {
        // ? assert(!is_star(c@));
        false
    }
}

// R2 · `assert(v.deep_view()[i as int] == v[i as int]@);` changes the CONTEXT. Entry i of the deep
// view is v[i]'s own deep view, which equals v[i]@ only element by element. An `==` written in an
// assert is checked that way; inside a spec fn's argument (is_star(…), a fold) it is not.
fn r2_entry(v: &Vec<Vec<u8>>, i: usize)
    requires
        i < v.len(),
    ensures
        is_star(v.deep_view()[i as int]) == is_star(v[i as int]@),
{
    // ? assert(v.deep_view()[i as int].len() == v[i as int]@.len());
    assert(v.deep_view()[i as int] == v[i as int]@);  // ◀ R2
}

// R3 · after `w.push(c.clone())` or `w.pop()`, `assert(w.deep_view() =~= before.push(c@));` (or
// `=~= before.drop_last()`) changes the CONTEXT: the deep view of the changed Vec, compared
// element by element with the old deep view `before` (a `let ghost` copy), pushed or popped.
// Needed where the deep view sits inside a spec fn's argument. After a push, the new entry
// must be mentioned first: the =~= alone fails.
fn r3_push(w: &mut Vec<Vec<u8>>, c: &Vec<u8>)
    ensures
        unstar(final(w).deep_view()) == unstar(old(w).deep_view().push(c@)),
{
    let ghost before = w.deep_view();
    w.push(c.clone());
    assert(w.deep_view()[before.len() as int] == c@);  // ◀ R3
    assert(w.deep_view() =~= before.push(c@));  // ◀ R3
}

fn r3_pop(w: &mut Vec<Vec<u8>>)
    requires
        old(w).len() > 0,
    ensures
        unstar(final(w).deep_view()) == unstar(old(w).deep_view().drop_last()),
{
    let ghost before = w.deep_view();
    w.pop();
    assert(w.deep_view() =~= before.drop_last());  // ◀ R3
}

// R4 · `assert(s.take(k + 1).drop_last() =~= s.take(k));` changes the CONTEXT. A fold that peels
// off the LAST element unfolds on s.take(k + 1) only once the verifier knows that this prefix
// without its last element is s.take(k). (s.take(k) is s.subrange(0, k): the first k entries.)
proof fn r4_unfold(s: Seq<Seq<u8>>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        unstar(s.take(k + 1)) == if is_star(s[k]) { unstar(s.take(k)) } else { unstar(s.take(k)).push(s[k]) },
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));  // ◀ R4
}

// R5 · `ensures b <==> exists|k| …` from a loop: the invariant "no k seen so far is a witness",
// `forall|k: int| 0 <= k < i ==> !P(k)`, changes the GOAL LIST. At the return after the loop it
// is the negated `exists`. At an early `return true` the verifier needs a witness term, here
// v[i], which the test in the `if` already mentions.
fn r5_find_big(v: &Vec<u8>) -> (b: bool)
    ensures
        b <==> exists|k: int| 0 <= k < v.len() && v[k] > 200,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] <= 200,  // ◀ R5
    {
        if v[i] > 200 {
            return true;
        }
    }
    // ? assert(!exists|k: int| 0 <= k < v.len() && v[k] > 200);
    false
}

// R6 · inside a loop the function's `requires` are NOT known (loop isolation): restate in the
// invariant every precondition the body needs, a forall over the entries included.
fn r6_restate(v: &Vec<Vec<u8>>) -> (n: usize)
    requires
        v.len() <= 100,
        forall|k: int| 0 <= k < v.len() ==> v[k].len() <= 100,
    ensures
        n <= 10000,
{
    let mut n: usize = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 100,
            forall|k: int| 0 <= k < v.len() ==> v[k].len() <= 100,  // ◀ R6
            n <= i * 100,
    {
        n = n + v[i].len();
    }
    n
}

// R7 · `assert(s.take(s.len() as int) =~= s);` changes the CONTEXT: after a loop whose invariant
// speaks of s.take(i), at i == s.len() it speaks of s.take(s.len()), and only `=~=` turns that
// into s itself inside a spec fn's argument.
proof fn r7_whole(s: Seq<Seq<u8>>)
    ensures
        unstar(s.take(s.len() as int)) == unstar(s),
{
    assert(s.take(s.len() as int) =~= s);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R4 + R2 + R1 + R7: drop every "*" word, building the result w with push. Invariant: w is
// the fold of the part read. Body: unfold one word (R4, R2); test for "*" (R1); push the clone.
// After the loop: the whole list (R7).
fn w1_drop_stars(v: &Vec<Vec<u8>>) -> (w: Vec<Vec<u8>>)
    ensures
        w.deep_view() == unstar(v.deep_view()),
{
    let mut w: Vec<Vec<u8>> = Vec::new();
    for i in 0..v.len()
        invariant
            w.deep_view() == unstar(v.deep_view().take(i as int)),  // ◀ W1
    {
        let c = &v[i];
        assert(v.deep_view().take(i + 1).drop_last() =~= v.deep_view().take(i as int));  // ◀ W1
        assert(v.deep_view()[i as int] == c@);  // ◀ W1
        if c.len() == 1 && c[0] == b'*' {
            assert(c@ =~= seq![b'*']);  // ◀ W1
        } else {
            w.push(c.clone());
        }
    }
    assert(v.deep_view().take(v.len() as int) =~= v.deep_view());  // ◀ W1
    w
}

// W2 · R6 + R5 + R4: a nesting limit (as a JSON parser's maximum depth): true exactly when some
// prefix of the bytes nests deeper than 8. A running h tracks nest of the part read; the bound
// v.len() <= 1000 (restated, R6) keeps h - 1 inside i64. "Every prefix so far is within the
// limit" (R5) gives the negated `exists` at the end.
fn w2_too_deep(v: &Vec<u8>) -> (b: bool)
    requires
        v.len() <= 1000,
    ensures
        b <==> exists|k: int| 0 <= k <= v.len() && nest(#[trigger] v@.take(k)) > 8,
{
    let mut h: i64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,  // ◀ W2
            h == nest(v@.take(i as int)),
            -(i as int) <= h <= 8,
            forall|k: int| 0 <= k <= i ==> nest(#[trigger] v@.take(k)) <= 8,  // ◀ W2
    {
        assert(v@.take(i + 1).drop_last() =~= v@.take(i as int));  // ◀ W2
        if v[i] == b'(' {
            h = h + 1;
        } else if v[i] == b')' {
            h = h - 1;
        }
        if h > 8 {
            // ? assert(nest(v@.take(i + 1)) > 8);
            return true;
        }
    }
    false
}

} // verus!
