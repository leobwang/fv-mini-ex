/* Guide for H082 (Buddy allocator).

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
  - From a terminal: `tools/check-file verus/hard/12_kernel_memory_management/H082_buddy_allocator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H082` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (tickets and a meter, no
blocks, no frames).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), Ghost struct fields and proof { } blocks (E115), Map, choose and
assert forall (topic 04).
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64, lemma_pow2_pos};
use vstd::bits::lemma_u64_shl_is_mul;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A ticket desk hands out tickets numbered 0 .. 7. The shelf s lists the tickets still at the
// desk; the ghost map out sends each ticket handed out to its holder. tidy(s, out): every
// shelf ticket is below 8, no ticket is on the shelf twice, none is both on the shelf and out,
// and every ticket below 8 is at one of the two places (nothing is lost).
pub open spec fn on_shelf(s: Seq<u64>, t: nat) -> bool {
    exists|i: int| #![trigger s[i]] 0 <= i < s.len() && s[i] == t
}

pub open spec fn tidy(s: Seq<u64>, out: Map<nat, nat>) -> bool {
    &&& forall|i: int| #![trigger s[i]] 0 <= i < s.len() ==> s[i] < 8
    &&& forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < s.len() && 0 <= j < s.len() && i != j ==> s[i] != s[j]
    &&& forall|i: int| #![trigger out.contains_key(s[i] as nat)] 0 <= i < s.len() ==> !out.contains_key(s[i] as nat)
    &&& forall|t: nat| t < 8 ==> #[trigger] on_shelf(s, t) || out.contains_key(t)
}

// far(a, b): a and b are at least 2 apart.
pub open spec fn far(a: int, b: int) -> bool {
    a + 2 <= b || b + 2 <= a
}

// A meter counts up to its limit; the ghost map marks keeps notes, key -> value.
pub struct Meter {
    pub count: u64,
    pub limit: u64,
    pub marks: Ghost<Map<nat, nat>>,
}

// ==== Part R ==================================================================================

// R1 · `x % pow2(k)` with a variable k changes nothing in the CONTEXT: the solver knows no value
// of pow2 and treats % by a non-literal as opaque. lemma2_to64() gives pow2(0) .. pow2(32) and
// pow2(64) as literals (33 .. 63 come from lemma2_to64_rest), and a table lemma that restates
// x % pow2(k) as % by a literal for each small k turns every such fact into linear arithmetic,
// which the solver does by itself.
pub proof fn r1_table(x: nat, k: nat)
    requires
        1 <= k <= 2,
    ensures
        k == 1 ==> pow2(k) == 2 && x % pow2(k) == x % 2,
        k == 2 ==> pow2(k) == 4 && x % pow2(k) == x % 4,
{
    lemma2_to64();  // ◀ R1
}

pub proof fn r1_even(x: nat, k: nat)
    requires
        1 <= k <= 2,
        x % pow2(k) == 0,
    ensures
        x % 2 == 0,
{
    // ? assert(x % 2 == 0);
    r1_table(x, k);  // ◀ R1
}

// R2 · `1u64 << k` has no arithmetic meaning (ANNOTATION_EFFECTS). lemma_u64_shl_is_mul(x, k)
// changes the CONTEXT: x << k == x * pow2(k). Its requires is that the product fits in u64.
fn r2_shift(k: u64) -> (m: u64)
    requires
        k < 8,
        pow2(k as nat) <= 128,
    ensures
        m == pow2(k as nat),
{
    proof {
        lemma_u64_shl_is_mul(1u64, k);  // ◀ R2
    }
    1u64 << k
}

// R3 · `let x = v.remove(i);` changes the CONTEXT: v@ is the old v@.remove(i) (the entries after
// i move down by one) and x is the old v@[i]. A fact about the Vec before the change needs a
// snapshot taken before it, `let ghost s = v@;`.
fn r3_remove(v: &mut Vec<u64>, i: usize) -> (x: u64)
    requires
        i < old(v).len(),
    ensures
        x == old(v)@[i as int],
        final(v)@ == old(v)@.remove(i as int),
{
    let ghost s = v@;
    let x = v.remove(i);
    // ? assert(i + 1 < s.len() ==> v@[i as int] == s[i + 1]);
    // ? assert(v@.len() == s.len() - 1);
    x
}

// R4 · a goal `exists|i| … s2[i] …` (here on_shelf(s2, t), with s2 = s.remove(i0)) is proved
// only from a term s2[w] already in the CONTEXT (the trigger). Name the old index with choose,
// then state the entry at its new place: below i0 it stayed, above it moved down by one.
proof fn r4_witness(s: Seq<u64>, i0: int, t: nat)
    requires
        0 <= i0 < s.len(),
        on_shelf(s, t),
        s[i0] != t,
    ensures
        on_shelf(s.remove(i0), t),
{
    let i = choose|i: int| 0 <= i < s.len() && s[i] == t;
    if i < i0 {
        assert(s.remove(i0)[i] == s[i]);  // ◀ R4
    } else {
        assert(s.remove(i0)[i - 1] == s[i]);  // ◀ R4
    }
}

// R5 · `assert forall|i, j| P(i, j) implies Q(i, j) by { … }` changes the CONTEXT: Q for every
// pair. After a push, the pairs that involve the new entry need a fact the old quantifier
// gives only at a term it never sees: name that instance in the block.
proof fn r5_pairs(s: Seq<int>, c: int)
    requires
        forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j ==> far(s[i], s[j]),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] far(s[i], c),
    ensures
        forall|i: int, j: int| 0 <= i <= s.len() && 0 <= j <= s.len() && i != j
            ==> far(#[trigger] s.push(c)[i], #[trigger] s.push(c)[j]),
{
    let s2 = s.push(c);
    let n = s.len() as int;
    assert forall|i: int, j: int| 0 <= i < s2.len() && 0 <= j < s2.len() && i != j
        implies far(s2[i], s2[j]) by {
        // ? assert(far(s2[i], s2[j]));
        if i == n {
            assert(far(s[j], c));  // ◀ R5
        }
    }
}

// R6 · `proof { m.marks@ = m.marks@.insert(k, v); }` changes the CONTEXT: afterwards m.marks@ is
// that map. Two inserts at one key equal one insert, but as a loop invariant `marks@ == …` the
// verifier compares the two maps key by key only after `assert(a =~= b);`.
fn r6_run(m: &mut Meter)
    requires
        old(m).count <= old(m).limit,
    ensures
        final(m).count == old(m).limit,
        final(m).marks@ == old(m).marks@.insert(0, old(m).limit as nat),
{
    proof {
        m.marks@ = m.marks@.insert(0, m.count as nat);
    }
    while m.count < m.limit
        invariant
            m.count <= m.limit,
            m.limit == old(m).limit,
            m.marks@ == old(m).marks@.insert(0, m.count as nat),
        decreases m.limit - m.count,
    {
        m.count = m.count + 1;
        proof {
            m.marks@ = m.marks@.insert(0, m.count as nat);
            assert(m.marks@ =~= old(m).marks@.insert(0, m.count as nat));  // ◀ R6
        }
    }
}

// R7 · `loop { … break; … }` with `invariant J` and `ensures E` changes the GOAL LIST: J and E at
// every break, J kept by each pass that goes round again. After the loop only J and E are
// known: whatever a break was taken for must be an `ensures` clause.
fn r7_find(v: &Vec<u64>, x: u64) -> (i: usize)
    ensures
        i <= v.len(),
        i < v.len() ==> v@[i as int] == x,
{
    let mut i: usize = 0;
    loop
        invariant
            i <= v.len(),
        ensures
            i <= v.len(),
            i < v.len() ==> v@[i as int] == x,  // ◀ R7
        decreases v.len() - i,
    {
        if i == v.len() {
            break;
        }
        if v[i] == x {
            break;
        }
        i = i + 1;
    }
    i
}

// R8 · a `forall|b| m.contains_key(b) ==> P(b, m[b])` fact fires only at a term
// m.contains_key(c) in the CONTEXT. When m is known only as equal to another map (a loop
// invariant `m == base.insert(c, j)`), that term is missing: `assert(m.contains_key(c));`
// supplies it.
proof fn r8_key(m: Map<nat, nat>, base: Map<nat, nat>, c: nat, j: nat)
    requires
        forall|b: nat| #![trigger m.contains_key(b)] m.contains_key(b) ==> m[b] < 5,
        m == base.insert(c, j),
    ensures
        j < 5,
{
    assert(m.contains_key(c));  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R4 at a push: giving ticket t back (it was out) keeps the desk tidy. The pairs need no
// line here; the coverage clause needs a witness for every ticket: t at the new index, the
// others at their old index (R4).
proof fn w1_back(s: Seq<u64>, out: Map<nat, nat>, t: u64)
    requires
        tidy(s, out),
        t < 8,
        out.contains_key(t as nat),
    ensures
        tidy(s.push(t), out.remove(t as nat)),
{
    let s2 = s.push(t);
    let out2 = out.remove(t as nat);
    let n = s.len() as int;
    assert forall|u: nat| u < 8 implies on_shelf(s2, u) || out2.contains_key(u) by {
        if u == t {
            assert(s2[n] == t);  // ◀ W1
        } else if on_shelf(s, u) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == u;
            assert(s2[i] == s[i]);  // ◀ W1
        }
    }
}

// W2 · R3 + R7: hand out the first ticket on the shelf whose number is at least lo, if any. The
// search is a loop left by break, whose ensures says what the break found (R7); the lemma about
// the shelf before the remove is called on a snapshot taken before it (R3).
proof fn w2_take(s: Seq<u64>, out: Map<nat, nat>, i: int, h: nat)
    requires
        tidy(s, out),
        0 <= i < s.len(),
    ensures
        tidy(s.remove(i), out.insert(s[i] as nat, h)),
{
    let s2 = s.remove(i);
    let out2 = out.insert(s[i] as nat, h);
    assert forall|u: nat| u < 8 implies on_shelf(s2, u) || out2.contains_key(u) by {
        if on_shelf(s, u) && u != s[i] {
            let w = choose|w: int| 0 <= w < s.len() && s[w] == u;
            if w < i {
                assert(s2[w] == s[w]);
            } else {
                assert(s2[w - 1] == s[w]);
            }
        }
    }
}

fn w2_hand_out(v: &mut Vec<u64>, Ghost(out): Ghost<Map<nat, nat>>, lo: u64, h: u64) -> (r: (Option<u64>, Ghost<Map<nat, nat>>))
    requires
        tidy(old(v)@, out),
    ensures
        tidy(final(v)@, r.1@),
        r.0 is Some ==> r.0->0 >= lo && r.1@ == out.insert(r.0->0 as nat, h as nat),
{
    let mut i: usize = 0;
    loop
        invariant
            i <= v.len(),
            v@ == old(v)@,
        ensures
            i <= v.len(),
            v@ == old(v)@,
            i < v.len() ==> v@[i as int] >= lo,  // ◀ W2
        decreases v.len() - i,
    {
        if i == v.len() || v[i] >= lo {
            break;
        }
        i = i + 1;
    }
    if i == v.len() {
        return (None, Ghost(out));
    }
    let ghost s = v@;
    let t = v.remove(i);
    proof {
        w2_take(s, out, i as int, h as nat);  // ◀ W2
    }
    // ? proof { w2_take(v@, out, i as int, h as nat); }
    (Some(t), Ghost(out.insert(t as nat, h as nat)))
}

} // verus!
