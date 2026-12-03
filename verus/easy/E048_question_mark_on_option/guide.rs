/* Guide for E048 (Question mark on Option).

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
  - From a terminal: `tools/check-file verus/easy/E048_question_mark_on_option/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E048` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no u64, no products of two pairs).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Option with `r is Some` and `r->0`, assert).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// half(x) = Some(x / 2) when x is even, None when x is odd: an exec fn that can fail.
pub fn half(x: u32) -> (r: Option<u32>)
    ensures
        r is Some <==> x % 2 == 0,
        r is Some ==> r->0 == x / 2,
{
    if x % 2 == 0 { Some(x / 2) } else { None }
}

// ==== Part R ==================================================================================

// R1 · `e?` on an Option, in a fn that returns an Option, changes the GOAL LIST and the CONTEXT.
// The line becomes a return point: when e is None the fn returns None right there, so the
// ensures must hold with r == None at that line ("at this exit"). On the path that goes on, e is
// Some is known, and `let v = e?;` binds v == e->0. It is short for
// `match e { Some(v) => v, None => return None }`. The bare statement `e?;` keeps only the check.
fn r1_question(x: u32, y: u32) -> (r: Option<u32>)
    ensures
        r is Some <==> (x % 2 == 0 && y % 2 == 0),
        r is Some ==> r->0 == x / 2 + y / 2,
{
    // ? assert(x % 2 == 0);
    let h = half(x)?;
    // ? assert(x % 2 == 0 && h == x / 2);
    // ? let k = half(y).unwrap();
    half(y)?;  // ◀ R1
    // ? half(1)?;
    Some(h + y / 2)
}

// R2 · `a.checked_mul(b)` and `a.checked_add(b)` (std methods with vstd specs, as in E047) change
// the CONTEXT: the result is Some exactly when the int result a * b (or a + b) is at most the
// type's MAX, and then its payload is that int result. An exec `a * b` instead adds an overflow
// goal that nothing proves for arbitrary a, b.
fn r2_checked(a: u32, b: u32) -> (r: (Option<u32>, Option<u32>))
{
    // ? let bad: u32 = a * b;
    let p = a.checked_mul(b);
    let q = a.checked_add(b);
    // ? assert(p is Some <==> a * b <= u32::MAX);
    // ? assert(p is Some ==> p->0 == a * b);
    // ? assert(q is None <==> a + b > u32::MAX);
    (p, q)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: halve x, then add y without overflow. `?` takes the payload of half(x) (R1); the
// last step is already an Option, so it is returned as it is, with no `?` and no Some (R2).
fn w1_half_plus(x: u32, y: u32) -> (r: Option<u32>)
    ensures
        r is Some <==> (x % 2 == 0 && x / 2 + y <= u32::MAX),
        r is Some ==> r->0 == x / 2 + y,
{
    let h = half(x)?;
    // ? return Some(h + y);
    h.checked_add(y)
}

} // verus!
