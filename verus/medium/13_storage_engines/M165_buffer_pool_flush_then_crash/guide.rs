/* Guide for M165 (Flush dirty frames, then a crash loses nothing).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M165_buffer_pool_flush_then_crash/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M165` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a spreadsheet with pending
edits, no buffer pool).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, structs, Vec and v@,
v.set, spec fn, proof fn, forall), and M037's drop_last unfolding.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A spreadsheet `sheet` of 16 u32 cells, and 3 pending edits typed into a client but not yet all
// saved. An Edit with live == true sets cell `cell` to `val`; saved == true means the sheet
// already holds that value.
#[derive(Clone, Copy)]
struct Edit {
    live: bool,
    cell: u8,
    val: u32,
    saved: bool,
}

// shown(es, sheet): what the user sees. The live edits are laid over the sheet in list order; it
// peels off the LAST edit, like M037's sum.
spec fn shown(es: Seq<Edit>, sheet: Seq<u32>) -> Seq<u32>
    decreases es.len(),
{
    if es.len() == 0 {
        sheet
    } else {
        let t = shown(es.drop_last(), sheet);
        if es.last().live { t.update(es.last().cell as int, es.last().val) } else { t }
    }
}

// ok(es, sheet): 3 edits, 16 cells, every live edit names a real cell, and a live saved edit
// matches the sheet. (It does NOT say that two live edits name different cells.)
spec fn ok(es: Seq<Edit>, sheet: Seq<u32>) -> bool {
    &&& es.len() == 3
    &&& sheet.len() == 16
    &&& forall|k: int| 0 <= k < 3 && (#[trigger] es[k]).live ==> es[k].cell < 16
    &&& forall|k: int| 0 <= k < 3 && (#[trigger] es[k]).live && es[k].saved ==> es[k].val == sheet[es[k].cell as int]
}

// distinct(es): two different live edits name different cells.
spec fn distinct(es: Seq<Edit>) -> bool {
    forall|a: int, b: int|
        0 <= a < 3 && 0 <= b < 3 && a != b && (#[trigger] es[a]).live && (#[trigger] es[b]).live
            ==> es[a].cell != es[b].cell
}

// ==== Part R ==================================================================================

// R1 · `let e = es[i];` then `es.set(i, Edit { saved: true, ..e })` changes the CONTEXT. Reading
// a Copy struct out of a Vec gives its value e == es@[i]. The literal `Edit { saved: true, ..e }`
// is e with one field replaced, every other field taken from e. After `set`, es@ is the old es@
// with entry i replaced: the same length, every other entry unchanged.
fn r1_mark(es: &mut Vec<Edit>, i: usize)
    requires
        i < old(es).len(),
    ensures
        final(es).len() == old(es).len(),
        final(es)[i as int].saved,
        final(es)[i as int].cell == old(es)[i as int].cell,
        forall|k: int| 0 <= k < old(es).len() && k != i ==> final(es)[k] == old(es)[k],
{
    let e = es[i];
    es.set(i, Edit { saved: true, ..e });  // ◀ R1
    // ? assert(es[i as int].val == e.val);
}

// R2 · a "different keys" forall in the `requires` changes the CONTEXT: it is what lets the
// verifier see that writing one key leaves the others alone. Saving edit i writes sheet[cell_i].
// Another live saved edit j still matches the sheet only if cell_j != cell_i, and that is
// distinct's instance at (i, j). The verifier fires it by itself (es[i] and es[j] both appear).
fn r2_save_one(es: &mut Vec<Edit>, sheet: &mut Vec<u32>, i: usize)
    requires
        ok(old(es)@, old(sheet)@),
        distinct(old(es)@),  // ◀ R2
        i < 3,
        old(es)[i as int].live,
    ensures
        ok(final(es)@, final(sheet)@),
        final(es)[i as int].saved,
{
    let e = es[i];
    sheet.set(e.cell as usize, e.val);
    es.set(i, Edit { saved: true, ..e });
}

// R3 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` changes the CONTEXT: it
// unfolds the overlay shown(s.subrange(0, i + 1), d) one edit, to the overlay of the first i edits
// plus edit i. (M037's R6, on an overlay.)
proof fn r3_unfold(s: Seq<Edit>, d: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
        s[i].live,
    ensures
        shown(s.subrange(0, i + 1), d) == shown(s.subrange(0, i), d).update(s[i].cell as int, s[i].val),
{
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));  // ◀ R3
}

// R4 · `let ghost e0 = es@;` changes the CONTEXT: e0 names es as it was at this point, so an
// invariant can compare the changing es with its start (`es[k].cell == e0[k].cell`). Loop
// isolation also covers e0: after the loop, e0 == old(es)@ is known again, but inside the loop
// only the invariants are.
fn r4_mark_all(es: &mut Vec<Edit>)
    requires
        old(es).len() == 3,
    ensures
        final(es).len() == 3,
        forall|k: int| 0 <= k < 3 ==> final(es)[k].saved && final(es)[k].cell == old(es)[k].cell,
{
    let ghost e0 = es@;
    for i in 0..3
        invariant
            es.len() == 3,
            forall|k: int| 0 <= k < 3 ==> es[k].cell == e0[k].cell,  // ◀ R4
            forall|k: int| 0 <= k < i ==> es[k].saved,
    {
        // ? assert(e0.len() == 3);
        let e = es[i];
        es.set(i, Edit { saved: true, ..e });
    }
}

// R5 · a recursive call inside a `proof fn` changes the CONTEXT: it is induction. To prove a
// property P(s) of a recursive spec fn for every s, call the lemma on s.drop_last(): its ensures
// P(s.drop_last()) becomes known, and the one-level unfolding of shown(s, d) finishes P(s).
// (`decreases s.len()` makes the call legal.) Here P is "laying edits over d keeps its length".
proof fn r5_len(s: Seq<Edit>, d: Seq<u32>)
    ensures
        shown(s, d).len() == d.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r5_len(s.drop_last(), d);  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: write every live edit into the sheet, in list order. Afterwards the sheet is
// what the user saw. The invariant: the sheet is the start sheet with the first i edits laid over
// it. In the body, unfold the overlay one edit (R3); after the loop, s.subrange(0, 3) is s.
fn w1_write_all(es: &Vec<Edit>, sheet: &mut Vec<u32>)
    requires
        ok(es@, old(sheet)@),
    ensures
        final(sheet)@ == shown(es@, old(sheet)@),
{
    let ghost s0 = sheet@;
    for i in 0..3
        invariant
            ok(es@, s0),
            sheet.len() == 16,  // ◀ W1
            sheet@ == shown(es@.subrange(0, i as int), s0),  // ◀ W1
    {
        let e = es[i];
        if e.live {
            sheet.set(e.cell as usize, e.val);
        }
        assert(es@.subrange(0, i + 1).drop_last() =~= es@.subrange(0, i as int));  // ◀ W1
    }
    assert(es@.subrange(0, 3) =~= es@);  // ◀ W1
}

// W2 · R5 in exec code: a proof fn is called inside `proof { }`, and its ensures is known for the
// rest of the function.
fn w2_len(es: &Vec<Edit>, sheet: &Vec<u32>) -> (n: usize)
    ensures
        n == shown(es@, sheet@).len(),
{
    // ? assert(shown(es@, sheet@).len() == sheet.len());
    proof { r5_len(es@, sheet@); }  // ◀ W2
    sheet.len()
}

} // verus!
