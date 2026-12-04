/* Guide for H096 (Selective-repeat receiver with wraparound).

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
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H096_selective_repeat_receiver/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H096` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a ring of 4 flags over a ghost
set of job numbers, a u16 counter: no bytes, no stream, no 32-bit numbers, no receiver).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, loops with invariants and
decreases, Vec and v@, Seq, Set, Option, `%` by a literal, `&mut` parameters with old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A turnstile: lo is a u16 hardware counter that wraps; total is the ghost count of every pass
// since power-on. The code sees only lo.
pub struct Gate {
    pub lo: u16,
    pub total: Ghost<nat>,
}

pub open spec fn gate_ok(g: Gate) -> bool {
    g.lo == g.total@ % 0x1_0000
}

// A copier: out holds the first n entries of the ghost list src.
pub struct Copier {
    pub out: Vec<u32>,
    pub n: Ghost<nat>,
    pub src: Ghost<Seq<u32>>,
}

pub open spec fn copier_ok(c: Copier) -> bool {
    &&& c.n@ <= c.src@.len()
    &&& c.out@ == c.src@.take(c.n@ as int)
}

// A ring of 4 flags: job k's flag lives in cell k % 4. For the 4 jobs base .. base + 3, a set flag
// means the job is in the ghost set ready. lo is base as a wrapping u16, the code's view of base.
pub struct Flags {
    pub lo: u16,
    pub cells: Vec<bool>,
    pub base: Ghost<nat>,
    pub ready: Ghost<Set<int>>,
}

pub open spec fn flags_ok(f: Flags) -> bool {
    &&& f.cells.len() == 4
    &&& f.lo == f.base@ % 0x1_0000
    &&& forall|j: int| 0 <= j < 4 && #[trigger] f.cells@[(f.base@ + j) % 4] ==> f.ready@.contains(f.base@ + j)
}

// ==== Part R ==================================================================================

// R1 · a `Ghost<nat>` struct field changes the CONTEXT only when the code assigns it:
// `g.total = Ghost(g.total@ + 1);` says the ghost count moved. The u16 field moves with
// `wrapping_add`, which has no overflow goal: its value is (lo + 1) % 2^16, so lo == total % 2^16
// stays true. A plain `+ 1` on the u16 adds an overflow goal that fails at 0xFFFF.
fn r1_pass(g: &mut Gate)
    requires
        gate_ok(*old(g)),
    ensures
        gate_ok(*final(g)),
        final(g).total@ == old(g).total@ + 1,
{
    // ? g.lo = g.lo + 1;
    g.lo = g.lo.wrapping_add(1);
    g.total = Ghost(g.total@ + 1);  // ◀ R1
}

// R2 · the half-range bound is what unwraps a wrapped reading. v is the reading of some count a
// (a % 2^16 == v), and a is within 2^15 of total. Then d = (v - lo) mod 2^16 < 4 pins a down:
// a == total + d. With literal moduli the verifier does the arithmetic by itself, but only with
// the bound in the CONTEXT; without it a could be total + d - 2^16, or total + d + 2^16.
proof fn r2_unwrap(g: Gate, v: u16, a: int)
    requires
        gate_ok(g),
        a % 0x1_0000 == v,
        g.total@ - 0x8000 <= a < g.total@ + 0x8000,  // ◀ R2
        (v - g.lo) % 0x1_0000 < 4,
    ensures
        a == g.total@ + (v - g.lo) % 0x1_0000,
{
    // ? assert(a >= g.total@);
}

// R3 · an `exists` in the `requires` changes the CONTEXT: there is such an a, and the verifier
// uses it without being told which one. A `choose` names it, but is not needed when the goal
// follows by arithmetic, as here.
proof fn r3_exists(g: Gate, v: u16)
    requires
        gate_ok(g),
        exists|a: int| g.total@ <= a < g.total@ + 4 && #[trigger] (a % 0x1_0000) == v,  // ◀ R3
    ensures
        (v - g.lo) % 0x1_0000 < 4,
{
    // ? let a = choose|a: int| g.total@ <= a < g.total@ + 4 && #[trigger] (a % 0x1_0000) == v;
}

// R4 · `let ghost c0 = *c;` names the whole struct before the code changes it. A lemma about two
// struct values (before, after; here R5's) is then called on c0 and *c in a `proof` block after
// the change, and its `ensures` joins the CONTEXT. The lemma's `requires` relate the two (one entry pushed,
// n one higher); the code's own effects prove them.
fn r4_copy_one(c: &mut Copier, x: u32)
    requires
        copier_ok(*old(c)),
        old(c).n@ < old(c).src@.len(),
        old(c).src@[old(c).n@ as int] == x,
    ensures
        copier_ok(*final(c)),
{
    let ghost c0 = *c;
    c.out.push(x);
    c.n = Ghost(c.n@ + 1);
    proof { r5_take_push(c0, *c); }  // ◀ R4
}

// R5 · `assert(t.push(x) =~= s.take(n + 1));` changes the CONTEXT: a pushed prefix is the longer
// prefix, compared element by element. Without it the two spellings are different terms.
proof fn r5_take_push(c0: Copier, c1: Copier)
    requires
        copier_ok(c0),
        c0.n@ < c0.src@.len(),
        c1.out@ == c0.out@.push(c0.src@[c0.n@ as int]),
        c1.n@ == c0.n@ + 1,
        c1.src@ == c0.src@,
    ensures
        copier_ok(c1),
{
    assert(c1.out@ =~= c1.src@.take(c1.n@ as int));  // ◀ R5
}

// R6 · a `forall` in the CONTEXT is used only at a term of the shape of its trigger, here
// f.cells@[(f.base@ + j) % 4]. The requires gives f.cells@[f.base@ % 4], which is another term:
// asserting the cell at j = 0, written in the trigger's shape, makes the forall fire there.
proof fn r6_head(f: Flags)
    requires
        flags_ok(f),
        f.cells@[f.base@ as int % 4],
    ensures
        f.ready@.contains(f.base@ as int),
{
    // ? assert(f.cells@[f.base@ as int % 4]);
    assert(f.cells@[(f.base@ + 0int) % 4]);  // ◀ R6
}

// R7 · a forall GOAL about a shifted window: `assert forall|j| P(j) implies Q(j) by { … }` proves
// it for an arbitrary j. After base moves up by one, f1's position j is f0's position j + 1, so
// inside the block assert f0's cell at j + 1 in the trigger's shape (R6) and f0's forall fires.
proof fn r7_shift(f0: Flags, f1: Flags)
    requires
        flags_ok(f0),
        f1.cells@ == f0.cells@.update(f0.base@ as int % 4, false),
        f1.base@ == f0.base@ + 1,
        f1.lo == (f0.lo + 1) % 0x1_0000,
        f1.ready@ == f0.ready@,
    ensures
        flags_ok(f1),
{
    assert forall|j: int| 0 <= j < 4 && #[trigger] f1.cells@[(f1.base@ + j) % 4] implies f1.ready@.contains(f1.base@ + j) by {
        // ? assert(f0.cells@[(f0.base@ + (j + 1)) % 4] == f1.cells@[(f1.base@ + j) % 4]);
        assert(f0.cells@[(f0.base@ + (j + 1)) % 4]);  // ◀ R7
    }
}

// R8 · `loop { … break; … }` with `invariant J` and `ensures E` changes the GOAL LIST: J and E
// must hold at every break, J after every pass that goes round again, and after the loop both are
// known. E is the place for what holds only at the break (here: the entry that stopped the scan
// is None).
fn r8_run(v: &Vec<Option<u32>>) -> (k: usize)
    ensures
        k <= v.len(),
        forall|j: int| 0 <= j < k ==> v@[j] is Some,
        k < v.len() ==> v@[k as int] is None,
{
    let mut k: usize = 0;
    loop
        invariant
            k <= v.len(),
            forall|j: int| 0 <= j < k ==> v@[j] is Some,
        ensures
            k < v.len() ==> v@[k as int] is None,  // ◀ R8
        decreases v.len() - k,
    {
        if k == v.len() {
            break;
        }
        match v[k] {
            None => break,
            Some(_) => {
                k = k + 1;
            }
        }
    }
    k
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R7: take the head job of the ring. The code finds the head cell as lo % 4: 4
// divides 2^16, so lo % 4 == base % 4. Snapshot, clear the cell, advance lo and base, then the
// shift lemma on the snapshot and *f.
fn w1_take(f: &mut Flags)
    requires
        flags_ok(*old(f)),
        old(f).cells@[old(f).base@ as int % 4],
    ensures
        flags_ok(*final(f)),
        final(f).base@ == old(f).base@ + 1,
        final(f).ready@ == old(f).ready@,
        forall|p: int| old(f).base@ < p < old(f).base@ + 4 ==> #[trigger] final(f).cells@[p % 4] == old(f).cells@[p % 4],
        final(f).cells@[old(f).base@ as int % 4] == false,
{
    // ? assert(f.lo % 6 == f.base@ % 6);
    let s = (f.lo % 4) as usize;
    let ghost f0 = *f;
    f.cells.set(s, false);
    f.lo = f.lo.wrapping_add(1);
    f.base = Ghost(f.base@ + 1);
    proof { r7_shift(f0, *f); }  // ◀ W1
}

// W2 · R8 + W1: take jobs while the head flag is set. Invariants: base moved by at most 4; the
// positions from base to the entry window's end hold what they held at entry (old(f)); the
// positions past the entry window that the window now covers are clear (they are cells this call
// cleared). The last one is why the loop stops: at base == entry base + 4 the head cell is one of
// them, so the decreases measure stays >= 0. The loop's ensures is the break's fact.
fn w2_drain(f: &mut Flags)
    requires
        flags_ok(*old(f)),
    ensures
        flags_ok(*final(f)),
        old(f).base@ <= final(f).base@,
        forall|p: int| final(f).base@ <= p < old(f).base@ + 4 ==> #[trigger] final(f).cells@[p % 4] == old(f).cells@[p % 4],
        final(f).cells@[final(f).base@ as int % 4] == false,
{
    loop
        invariant
            flags_ok(*f),
            old(f).base@ <= f.base@ <= old(f).base@ + 4,
            forall|p: int| f.base@ <= p < old(f).base@ + 4 ==> #[trigger] f.cells@[p % 4] == old(f).cells@[p % 4],  // ◀ W2
            forall|p: int| old(f).base@ + 4 <= p < f.base@ + 4 ==> #[trigger] f.cells@[p % 4] == false,  // ◀ W2
        ensures
            f.cells@[f.base@ as int % 4] == false,  // ◀ W2
        decreases old(f).base@ + 4 - f.base@,
    {
        let s = (f.lo % 4) as usize;
        if !f.cells[s] {
            break;
        }
        w1_take(f);
    }
}

} // verus!
