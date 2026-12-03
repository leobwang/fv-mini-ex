/* Guide for M086 (Tracked permission token).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M086_tracked_token/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M086` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Vault, no Key).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, for loops
with invariants, u32), and that spec code (ensures, assert) may use int while exec code may not.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A concert Hall runs one show at a time. `show` is a ghost number: specs can talk about it, the
// compiled program does not store it. A Ticket is a tracked (proof-only) object naming one show;
// enter lets one person in, and only for a Ticket of the hall's current show.
tracked struct Ticket {
    ghost show: int,
}

struct Hall {
    show: Ghost<int>,
    seated: u32,
}

fn enter(h: &mut Hall, Tracked(t): Tracked<&Ticket>)
    requires
        t.show == h.show@,
        h.seated < 1000,
    ensures
        final(h).show == old(h).show,
        final(h).seated == old(h).seated + 1,
{
    h.seated = h.seated + 1;
}

// ==== Part R ==================================================================================

// R1 · `Ghost(e)` and `g@` change the CONTEXT. A field `show: Ghost<int>` lives in an exec struct
// but holds a spec value (here an int, which exec code cannot hold). `Ghost(e)` wraps the spec
// expression e (it may use @ and int); `g@` reads the value back, in spec or proof code (such as
// the right side of `let tracked`) or inside another Ghost(..), but not in exec code. After
// `h.show = Ghost(e);` the verifier knows h.show@ == e. At run time it is gone.
fn r1_next_show(h: &mut Hall)
    ensures
        final(h).show@ == old(h).show@ + 1,
        final(h).seated == old(h).seated,
{
    // ? assert(h.show@ == old(h).show@);
    h.show = Ghost(h.show@ + 1);  // ◀ R1
}

// R2 · `let tracked t = Ticket { show: e };` changes the CONTEXT: a tracked value t exists, and
// t.show == e is known. `Tracked(&t)` lends it to a function that takes `Tracked<&Ticket>`; the
// callee's `requires` about t then become a goal at the call. A tracked value is never copied
// (only lent with & or moved), and it costs nothing at run time. Note: Ticket has no module
// around it, so ANY code in this file may build a ticket for any show, as this function does: a
// tracked struct alone is a reminder, not a security boundary. A private field inside a module is
// the lock: then only that module's own code can build one (the exercise's `bank`; M087 does the
// same for coins).
fn r2_walk_in(h: &mut Hall)
    requires
        h.seated < 1000,
    ensures
        final(h).seated == old(h).seated + 1,
{
    let tracked t = Ticket { show: h.show@ };
    // ? assert(t.show == h.show@);
    // ? let tracked t = Ticket { show: h.show@ + 1 };
    enter(h, Tracked(&t));  // ◀ R2
}

// R3 · returning a tracked value: the result type `(u32, Tracked<Ticket>)`, the value
// `(25, Tracked(t))`, and the caller's pattern `let (price, Tracked(t)) = r3_sell(..);`. The
// caller learns about the returned ticket ONLY what the `ensures` says (r.1@ is the Ticket inside
// the Tracked): the `ensures` line about r.1@ adds t.show == .. to the caller's CONTEXT.
fn r3_sell(show: Ghost<int>) -> (r: (u32, Tracked<Ticket>))
    ensures
        r.0 == 25,
        r.1@.show == show@,  // ◀ R3
{
    let tracked t = Ticket { show: show@ };
    // ? let tracked t = Ticket { show: 0 };
    (25, Tracked(t))
}

fn r3_buy_and_enter(h: &mut Hall) -> (price: u32)
    requires
        h.seated < 1000,
    ensures
        price == 25,
        final(h).seated == old(h).seated + 1,
{
    let (price, Tracked(t)) = r3_sell(h.show);
    enter(h, Tracked(&t));
    price
}

// R4 · a borrowed ticket `Tracked(t): Tracked<&Ticket>` can be passed on as `Tracked(t)` as often
// as needed: a shared borrow is copied, the ticket itself is not. Here a loop lets in a group of n
// with one ticket. The fact enter needs, t.show == h.show@, changes the GOAL LIST: inside the loop
// the requires are not known, and h changes, so the invariant must carry it.
fn r4_group(h: &mut Hall, n: u32, Tracked(t): Tracked<&Ticket>)
    requires
        t.show == h.show@,
        h.seated + n <= 1000,
    ensures
        final(h).show == old(h).show,
        final(h).seated == old(h).seated + n,
{
    for i in 0..n
        invariant
            t.show == h.show@,  // ◀ R4
            h.show == old(h).show,
            h.seated == old(h).seated + i,
            old(h).seated + n <= 1000,
    {
        enter(h, Tracked(t));
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: the hall moves on to the next show (R1), sells a ticket for it (R3), and
// lets in a group of n on that one ticket, lent to r4_group (R4).
fn w1_next_night(h: &mut Hall, n: u32) -> (price: u32)
    requires
        h.seated + n <= 1000,
    ensures
        final(h).show@ == old(h).show@ + 1,
        final(h).seated == old(h).seated + n,
        price == 25,
{
    h.show = Ghost(h.show@ + 1);  // ◀ W1
    let (price, Tracked(t)) = r3_sell(h.show);
    // ? let (price, Tracked(t)) = r3_sell(Ghost(h.show@ - 1));
    r4_group(h, n, Tracked(&t));  // ◀ W1
    price
}

} // verus!
