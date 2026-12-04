/* Guide for M155 (Slab on one page).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M155_single_page_slab/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M155` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (tiles on a board, byte lists).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u8/u64, Vec and v@, spec fn,
proof fn), for loops that push (M037), assert forall, by (nonlinear_arith) with requires, and the
allocator pattern of E115 (a &mut self method, a Ghost<Set<nat>> field, a wf()-style predicate).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_div_by_multiple, lemma_mod_multiples_basic};
use vstd::seq_lib::lemma_seq_contains_after_push;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A board 1000 units long is cut into tiles of width w (a variable, w > 0). Tile t covers the
// units t * w .. t * w + w - 1, so it starts at t * w. A position p is a tile start when
// p % w == 0, and then it is the start of tile p / w. Sets of tile starts are Set<nat>.
// The Vec entries use plain byte lists (Vec<u8>, Seq<u8>).

// ==== Part R ==================================================================================

// R1 · inside an assert forall, `assert(s[k] == x);` changes the CONTEXT: s.contains(x) is
// "exists i with s[i] == x", and the verifier proves an exists only from a term that names the
// index. Here entry k holds 2 * k, so naming s[k] proves that 2 * k is on the list.
proof fn r1_witness(s: Seq<u8>)
    requires
        s.len() == 50,
        forall|k: int| 0 <= k < 50 ==> s[k] == 2 * k,
    ensures
        forall|k: nat| k < 50 ==> #[trigger] s.contains((2 * k) as u8),
{
    assert forall|k: nat| k < 50 implies #[trigger] s.contains((2 * k) as u8) by {
        assert(s[k as int] == (2 * k) as u8);  // ◀ R1
    }
}

// R2 · `lemma_mod_multiples_basic(t, w)` and `lemma_div_by_multiple(t, w)` change the CONTEXT:
// afterwards (t * w) % w == 0 and (t * w) / w == t are known. With a literal width (96) the
// verifier knows both by itself (the first probe). With a variable w it knows neither, and
// nonlinear_arith runs out of resources on the `%` one (the second probe). The two vstd lemmas
// (vstd::arithmetic::div_mod) take int arguments and require w > 0.
proof fn r2_divide_back(t: nat, w: nat)
    requires
        w > 0,
    ensures
        (t * w) % w == 0,
        (t * w) / w == t,
{
    // ? assert((t * 96) % 96 == 0 && (t * 96) / 96 == t);
    // ? assert((t * w) % w == 0) by (nonlinear_arith) requires w > 0;
    lemma_mod_multiples_basic(t as int, w as int);  // ◀ R2
    lemma_div_by_multiple(t as int, w as int);  // ◀ R2
}

// R3 · `assert(t * w + w <= 1000) by (nonlinear_arith) requires t < m, m == 1000nat / (w as nat), w > 0;`
// changes the CONTEXT before an exec product. m = 1000 / w is how many tiles fit, and the assert
// says tile t < m ends inside the board. nonlinear_arith may have the division in its requires.
// The exec `t * w + w` multiplies two variables, so its overflow goal needs exactly this bound:
// the verifier does not multiply bounds on t and w by itself. A literal divided by a nat in spec
// code needs a suffix: `1000nat / (w as nat)`.
fn r3_tile_end(t: u64, w: u64) -> (e: u64)
    requires
        w > 0,
        t < 1000nat / (w as nat),
    ensures
        e == t * w + w,
        e <= 1000,
{
    let ghost m = 1000nat / (w as nat);
    // ? assert(t * w + w <= 1000);
    assert(t * w + w <= 1000) by (nonlinear_arith) requires t < m, m == 1000nat / (w as nat), w > 0;  // ◀ R3
    t * w + w
}

// R4 · `assert(a * w + w <= b * w || b * w + w <= a * w) by (nonlinear_arith) requires a != b, w > 0;`
// changes the CONTEXT: two different tiles do not overlap, one ends before the other starts.
// The verifier does not multiply a != b through by w on its own.
proof fn r4_apart(a: nat, b: nat, w: nat)
    requires
        a != b,
        w > 0,
    ensures
        a * w + w <= b * w || b * w + w <= a * w,
{
    assert(a * w + w <= b * w || b * w + w <= a * w) by (nonlinear_arith) requires a != b, w > 0;  // ◀ R4
}

// R5 · a lemma call inside `assert forall|t| R(t) implies #[trigger] P(t) by { … }` changes the
// CONTEXT for every t at once: the body proves P(t) for one arbitrary t, here by calling R2's lemma
// on that t, and afterwards the forall is known. A forall over t * w needs a #[trigger]: Verus picks
// none for a term with arithmetic in it.
proof fn r5_every_tile(w: nat, marks: Set<nat>)
    requires
        w > 0,
        forall|p: nat| #[trigger] marks.contains(p) <==> p % w == 0 && p < 1000,
    ensures
        forall|t: nat| t * w < 1000 ==> #[trigger] marks.contains(t * w),
{
    assert forall|t: nat| t * w < 1000 implies #[trigger] marks.contains(t * w) by {
        lemma_mod_multiples_basic(t as int, w as int);  // ◀ R5
    }
}

// R6 · `assert(old(v)@ =~= v@.push(x));` after `let x = v.pop().unwrap();` changes the CONTEXT.
// pop says v@ is old(v)@ without its last element; this restates it as "old(v)@ is v@ with x
// pushed", which links old(v)@.contains(y) to y == x or v@.contains(y). With no_duplicates on the
// old list, x is not on the new one (the probe).
fn r6_pop(v: &mut Vec<u8>) -> (x: u8)
    requires
        old(v).len() > 0,
        old(v)@.no_duplicates(),
    ensures
        forall|y: u8| #[trigger] old(v)@.contains(y) <==> y == x || final(v)@.contains(y),
{
    let x = v.pop().unwrap();
    // ? assert(!v@.contains(x));
    assert(old(v)@ =~= v@.push(x));  // ◀ R6
    x
}

// R7 · `assert(p == t * w) by (nonlinear_arith) requires p % w == 0, p / w == t, w > 0;` changes
// the CONTEXT: it rebuilds a tile start from its tile number. nonlinear_arith knows the division
// equation p == w * (p / w) + p % w for a variable w, and it starts from its requires alone, so
// nothing else in the context can get in its way.
proof fn r7_rebuild(p: nat, t: nat, w: nat)
    requires
        w > 0,
        p % w == 0,
        p / w == t,
    ensures
        p == t * w,
{
    // ? assert(p == t * w);
    assert(p == t * w) by (nonlinear_arith) requires p % w == 0, p / w == t, w > 0;  // ◀ R7
}

// R8 · `broadcast use lemma_seq_contains_after_push;` (vstd::seq_lib) changes the CONTEXT: from
// that line on, s.push(x).contains(y) <==> x == y || s.contains(y) is known for every s, x, y
// that appear. Without it the verifier cannot show that a y not on the old list and not equal to
// x is missing from the new one.
fn r8_push(v: &mut Vec<u8>, x: u8)
    ensures
        forall|y: u8| #[trigger] final(v)@.contains(y) <==> old(v)@.contains(y) || y == x,
{
    v.push(x);
    broadcast use lemma_seq_contains_after_push;  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R2 + R5 + R7: one more tile. marks holds the starts of tiles 0 .. m - 1 and more holds
// those of tiles 0 .. m. Then more is marks with m * w inserted. R2's lemmas show that m * w is in
// more. The assert forall compares the two sets at every p, and inside it an `if` picks the one
// case the verifier cannot settle alone: p is the start of tile m, so p == m * w (R7). The
// ensures `==` between sets is then proved member by member, with no `=~=` line.
proof fn w1_grow(w: nat, m: nat, marks: Set<nat>, more: Set<nat>)
    requires
        w > 0,
        forall|p: nat| #[trigger] marks.contains(p) <==> p % w == 0 && p / w < m,
        forall|p: nat| #[trigger] more.contains(p) <==> p % w == 0 && p / w <= m,
    ensures
        more == marks.insert(m * w),
{
    lemma_mod_multiples_basic(m as int, w as int);  // ◀ W1
    lemma_div_by_multiple(m as int, w as int);  // ◀ W1
    assert forall|p: nat| #[trigger] more.contains(p) <==> marks.insert(m * w).contains(p) by {
        if p % w == 0 && p / w == m {
            assert(p == m * w) by (nonlinear_arith) requires p % w == 0, p / w == m, w > 0;  // ◀ W1
        }
    }
}

// W2 · R6 + R8: move the last byte of a onto b. Every byte that was on one of the two lists is
// still on one of them, and no new byte appears: R6 for the pop, R8 for the push.
fn w2_move(a: &mut Vec<u8>, b: &mut Vec<u8>)
    requires
        old(a).len() > 0,
    ensures
        forall|y: u8| old(a)@.contains(y) || old(b)@.contains(y) <==>
            #[trigger] final(a)@.contains(y) || #[trigger] final(b)@.contains(y),
{
    let x = a.pop().unwrap();
    b.push(x);
    assert(old(a)@ =~= a@.push(x));  // ◀ W2
    broadcast use lemma_seq_contains_after_push;  // ◀ W2
}

} // verus!
