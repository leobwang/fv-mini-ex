/* Guide for E071 (Tracked map of tokens).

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
  - From a terminal: `tools/check-file verus/easy/E071_tracked_map_of_tokens/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E071` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Tok, no moving to a new key).
Assumed: Verus basics (proof fn, requires/ensures, assert, the spec type Map<K, V> with dom()
and m[k]), E040 (ghost values), and &mut parameters with old(x) / final(x) (E024, E057).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Ticket is a tracked value: it exists only in proofs, costs nothing at run time, and cannot be
// copied or made up out of a ghost value. A box office keeps its tickets in a tracked map from seat
// numbers to tickets.
pub tracked struct Ticket {
    pub ghost seat: nat,
}

// ==== Part R ==================================================================================

// R1 · `let tracked t = m.tracked_remove(k);` and `m.tracked_insert(k, t);` change the CONTEXT.
// After tracked_remove, m is the old m without key k, and t is the value that was stored at k
// (t == old(m)[k]); the call requires k in m.dom(). After tracked_insert, m is the old m with k
// mapped to t, and t is used up (moved into the map). The binding must be `let tracked`: a plain
// `let` in proof code is a ghost (spec) value, which cannot be put back into a tracked map. The
// spec operations m.remove(k) and m.insert(k, v) cannot change a tracked map either. A tracked
// value may be dropped (used at most once, not exactly once): with the step commented out, `fresh`
// is silently thrown away, and only the ensures notice.
proof fn r1_exchange(tracked m: &mut Map<nat, Ticket>, tracked fresh: Ticket, s: nat) -> (tracked out: Ticket)
    requires
        old(m).dom().contains(s),
    ensures
        out == old(m)[s],
        final(m).dom() == old(m).dom(),
        final(m)[s] == fresh,
{
    let tracked t = m.tracked_remove(s);
    // ? assert(!m.dom().contains(s));
    // ? assert(t == old(m)[s]);
    // ? let tracked again = m.tracked_remove(s);
    m.tracked_insert(s, fresh);  // ◀ R1
    // ? assert(m[s] == fresh);
    t
}

// ==== Part W ==================================================================================

// W1 · R1 twice: swap the tickets of two different seats a and b. Take both tickets out first (each
// with its own `let tracked`), then put each back at the other seat. Removing a does not touch b
// (a != b), so the second tracked_remove's precondition still holds. Every other seat keeps its
// ticket without any extra step: the Map facts about remove and insert say so.
proof fn w1_swap(tracked m: &mut Map<nat, Ticket>, a: nat, b: nat)
    requires
        a != b,
        old(m).dom().contains(a),
        old(m).dom().contains(b),
    ensures
        final(m).dom() == old(m).dom(),
        final(m)[a] == old(m)[b],
        final(m)[b] == old(m)[a],
{
    let tracked ta = m.tracked_remove(a);
    // ? assert(m.dom().contains(b));
    let tracked tb = m.tracked_remove(b);
    m.tracked_insert(a, tb);  // ◀ W1
    m.tracked_insert(b, ta);  // ◀ W1
    // ? assert(forall|k: nat| old(m).dom().contains(k) && k != a && k != b ==> m[k] == old(m)[k]);
}

} // verus!
