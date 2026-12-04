/* Guide for H103 (Symlink resolution that never escapes the root).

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
  - From a terminal: `tools/check-file verus/hard/15_security_sandboxing_crypto_arithmetic/H103_symlink_resolve_in_root/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H103` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (token lists with macros, no paths).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn, proof fn, Option with `r is Some` and `r->Some_0`, match).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A token list is a Vec<u8> (spec: Seq<u8>), read from the FRONT.
// ones(acc, rest): 0 is skipped, 1 adds one to acc, any other token is an error (None).
pub open spec fn ones(acc: int, rest: Seq<u8>) -> Option<int>
    decreases rest.len(),
{
    if rest.len() == 0 {
        Some(acc)
    } else if rest[0] == 0 {
        ones(acc, rest.drop_first())
    } else if rest[0] == 1 {
        ones(acc + 1, rest.drop_first())
    } else {
        None
    }
}

// tally(acc, rest, fuel): like ones, but 2 is a macro. It costs one unit of fuel (None when none
// is left) and is replaced by two 1s IN FRONT of the rest, so the list can get longer.
pub open spec fn tally(acc: int, rest: Seq<u8>, fuel: nat) -> Option<int>
    decreases fuel, rest.len(),
{
    if rest.len() == 0 {
        Some(acc)
    } else if rest[0] == 0 {
        tally(acc, rest.drop_first(), fuel)
    } else if rest[0] == 1 {
        tally(acc + 1, rest.drop_first(), fuel)
    } else if rest[0] == 2 {
        if fuel == 0 { None } else { tally(acc, seq![1u8, 1u8] + rest.drop_first(), (fuel - 1) as nat) }
    } else {
        None
    }
}

// A "word" is a Vec<u8>; a list of words is a Vec<Vec<u8>>, whose spec value is p.deep_view(): a
// Seq<Seq<u8>> holding each word's own Seq<u8>. is_minus(c): the word c is exactly "-" (one byte,
// b'-'). minuses(s) counts the words of s that are "-".
pub open spec fn is_minus(c: Seq<u8>) -> bool {
    c == seq![b'-']
}

pub open spec fn minuses(s: Seq<Seq<u8>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (if is_minus(s[0]) { 1nat } else { 0nat }) + minuses(s.drop_first()) }
}

// ==== Part R ==================================================================================

// R1 · `decreases a, b` (lexicographic) on a loop changes the GOAL LIST: each pass must make the
// pair smaller in order, `a` smaller, or `a` equal and `b` smaller. So `b` may jump UP whenever
// `a` goes down, which a single measure cannot allow. Here k is refilled to 10 each time h drops.
fn r1_lex(n: u64) {
    let mut h: u64 = n;
    let mut k: u64 = 0;
    while h > 0 || k > 0
        decreases
            h,  // ◀ R1
            k,
    {
        if k > 0 {
            k = k - 1;
        } else {
            h = h - 1;
            k = 10;
        }
    }
}

// R2 · the invariant `f(state, what is left) == f(start, everything)` changes the GOAL LIST. It
// says "finishing the work from here gives the answer for the whole input". One pass does one
// step of f, so it keeps the invariant; a `return` inside the loop proves the ensures from it,
// and so does the end, where nothing is left. `s.skip(i)` is s without its first i entries.
fn r2_ones(v: &Vec<u8>) -> (r: Option<u64>)
    ensures
        r is None ==> ones(0, v@) is None,
        r is Some ==> ones(0, v@) == Some(r->Some_0 as int),
{
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    assert(v@.skip(0) =~= v@);  // ◀ R2
    while i < v.len()
        invariant
            i <= v.len(),
            acc <= i,
            ones(acc as int, v@.skip(i as int)) == ones(0, v@),  // ◀ R2
        decreases v.len() - i,
    {
        assert(v@.skip(i as int).drop_first() =~= v@.skip(i + 1));
        if v[i] == 0 {
        } else if v[i] == 1 {
            acc = acc + 1;
        } else {
            return None;
        }
        i = i + 1;
    }
    Some(acc)
}

// R3 · `assert(s.skip(i).drop_first() =~= s.skip(i + 1));` changes the CONTEXT. f unfolds on what
// is left, s.skip(i), into a call on s.skip(i).drop_first(); the invariant at i + 1 talks about
// s.skip(i + 1). The verifier does not see that these are the same sequence until `=~=` makes it
// compare them entry by entry.
fn r3_ones_skip(v: &Vec<u8>) -> (r: Option<u64>)
    ensures
        r is Some ==> ones(0, v@) == Some(r->Some_0 as int),
{
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    assert(v@.skip(0) =~= v@);
    while i < v.len()
        invariant
            i <= v.len(),
            acc <= i,
            ones(acc as int, v@.skip(i as int)) == ones(0, v@),
        decreases v.len() - i,
    {
        // ? assert(v@.skip(i as int)[0] == v[i as int]);
        assert(v@.skip(i as int).drop_first() =~= v@.skip(i + 1));  // ◀ R3
        if v[i] == 0 {
        } else if v[i] == 1 {
            acc = acc + 1;
        } else {
            return None;
        }
        i = i + 1;
    }
    Some(acc)
}

// R4 · exec byte tests, then `assert(c@ =~= seq![b'-']);` change the CONTEXT. After
// `c.len() == 1 && c[0] == b'-'` the verifier knows the length and the byte, but not that c@ IS
// the literal seq![b'-']: `=~=` compares the two entry by entry. The other direction (a failed
// test means "not that literal") it finds by itself.
fn r4_is_minus(c: &Vec<u8>) -> (b: bool)
    ensures
        b == is_minus(c@),
{
    if c.len() == 1 && c[0] == b'-' {
        assert(c@ =~= seq![b'-']);  // ◀ R4
        true
    } else {
        false
    }
}

// R5 · `assert(p.deep_view()[i] == p[i]@);` changes the CONTEXT. Entry i of a deep view is word i
// of p turned into its own Seq<u8>, but the verifier connects the two only when the fact is
// mentioned. Needed before a fact about p[i]@ (here from r4_is_minus) can reach a spec fn on
// p.deep_view(), and before p[i].clone() is pushed onto another list (R6).
fn r5_count_minus(p: &Vec<Vec<u8>>) -> (n: usize)
    ensures
        n == minuses(p.deep_view()),
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    assert(p.deep_view().skip(0) =~= p.deep_view());
    while i < p.len()
        invariant
            i <= p.len(),
            n <= i,
            n + minuses(p.deep_view().skip(i as int)) == minuses(p.deep_view()),
        decreases p.len() - i,
    {
        assert(p.deep_view().skip(i as int)[0] == p[i as int]@);  // ◀ R5
        assert(p.deep_view().skip(i as int).drop_first() =~= p.deep_view().skip(i + 1));
        if r4_is_minus(&p[i]) {
            n = n + 1;
        }
        i = i + 1;
    }
    n
}

// R6 · after `w.pop()` or `w.push(x)` on a Vec<Vec<u8>>, `assert(w.deep_view() =~= …)` changes
// the CONTEXT: it states the new deep view from the old one (saved in a `let ghost`). Without it
// the verifier knows the new w@, but not the new deep view as an argument of a spec fn. (A bare
// `==` between sequences in an ensures is compared entry by entry anyway; inside minuses(…) it
// is not.) `w.clone()` needs nothing: its deep view is known to be the original's.
fn r6_replace_top(st: &Vec<Vec<u8>>, p: &Vec<Vec<u8>>, k: usize) -> (w: Vec<Vec<u8>>)
    requires
        st.len() > 0,
        k < p.len(),
    ensures
        minuses(w.deep_view()) == minuses(st.deep_view().drop_last().push(p.deep_view()[k as int])),
{
    let mut w = st.clone();
    // ? assert(w.deep_view() == st.deep_view());
    let ghost before = w.deep_view();
    w.pop();
    // ? assert(minuses(w.deep_view()) == minuses(before.drop_last()));
    assert(w.deep_view() =~= before.drop_last());  // ◀ R6
    let ghost mid = w.deep_view();
    assert(p.deep_view()[k as int] == p[k as int]@);
    w.push(p[k].clone());
    assert(w.deep_view() =~= mid.push(p[k as int]@));  // ◀ R6
    w
}

// R7 · loop isolation changes the CONTEXT inside a loop: the function's `requires` (and every
// fact proved before the loop, a lemma call included) are NOT known there. A lemma called at a
// `return` inside the loop needs its own `requires` restated in the invariant.
proof fn lemma_big(x: u8, lim: u8)
    requires
        lim >= 3,
        x > lim,
    ensures
        x >= 4,
{
}

fn r7_restate(v: &Vec<u8>, lim: u8) -> (r: Option<usize>)
    requires
        lim >= 3,
    ensures
        r is Some ==> r->Some_0 < v.len() && v[r->Some_0 as int] >= 4,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            lim >= 3,  // ◀ R7
        decreases v.len() - i,
    {
        if v[i] > lim {
            proof {
                lemma_big(v[i as int], lim);
            }
            return Some(i);
        }
        i = i + 1;
    }
    None
}

// R8 · a proof fn that mirrors a recursive spec fn changes the GOAL LIST: one branch per case of
// the spec fn, and in every case that recurses, a call on the same arguments the spec fn
// recurses on (that call is the induction hypothesis). Its `decreases` is the spec fn's own, here
// lexicographic: the macro case lowers fuel and makes the list LONGER.
proof fn r8_tally_ge(acc: int, rest: Seq<u8>, fuel: nat)
    ensures
        tally(acc, rest, fuel) is Some ==> tally(acc, rest, fuel)->Some_0 >= acc,
    decreases
        fuel,  // ◀ R8
        rest.len(),
{
    if rest.len() > 0 {
        if rest[0] == 0 {
            r8_tally_ge(acc, rest.drop_first(), fuel);  // ◀ R8
        } else if rest[0] == 1 {
            r8_tally_ge(acc + 1, rest.drop_first(), fuel);  // ◀ R8
        } else if rest[0] == 2 && fuel > 0 {
            r8_tally_ge(acc, seq![1u8, 1u8] + rest.drop_first(), (fuel - 1) as nat);  // ◀ R8
        }
    }
}

// R9 · a claim about a FIXED start (acc == 0) is proved by calling the general lemma (any acc)
// at that start. Inducting on the fixed claim itself fails: one token later the start is acc 1,
// so the recursive call would speak about the wrong start.
proof fn r9_from_zero(s: Seq<u8>)
    ensures
        tally(0, s, 8) is Some ==> tally(0, s, 8)->Some_0 >= 0,
{
    r8_tally_ge(0, s, 8);  // ◀ R9
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: tally with a work list w that grows. A macro at w[i] is rewritten in place:
// w[i] becomes 1 and another 1 is inserted before it, so what is left is two 1s, then the rest.
//   decreases: (fuel, what is left), lexicographic (R1);  invariant: finishing from here (R2);
//   in the body: unfold one token (R3), and after the rewrite, say what is left now (=~=).
fn w1_tally(v: &Vec<u8>) -> (r: Option<u64>)
    ensures
        r is None ==> tally(0, v@, 8) is None,
        r is Some ==> tally(0, v@, 8) == Some(r->Some_0 as int),
{
    let mut w = v.clone();
    let mut i: usize = 0;
    let mut acc: u64 = 0;
    let mut fuel: u64 = 8;
    assert(w@.skip(0) =~= v@);
    while i < w.len()
        invariant
            i <= w.len(),
            acc <= i,
            tally(acc as int, w@.skip(i as int), fuel as nat) == tally(0, v@, 8),  // ◀ W1
        decreases fuel, w.len() - i,
    {
        let ghost left = w@.skip(i as int);
        assert(left.drop_first() =~= w@.skip(i + 1));  // ◀ W1
        if w[i] == 0 {
            i = i + 1;
        } else if w[i] == 1 {
            acc = acc + 1;
            i = i + 1;
        } else if w[i] == 2 {
            if fuel == 0 {
                return None;
            }
            w.set(i, 1);
            w.insert(i, 1);
            fuel = fuel - 1;
            assert(w@.skip(i as int) =~= seq![1u8, 1u8] + left.drop_first());  // ◀ W1
        } else {
            return None;
        }
    }
    Some(acc)
}

} // verus!
