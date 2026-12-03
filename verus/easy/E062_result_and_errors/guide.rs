/* Guide for E062 (Result and errors).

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
  - From a terminal: `tools/check-file verus/easy/E062_result_and_errors/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E062` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bytes, no digits).
Assumed: Verus basics (fn, requires/ensures, u32, enum, assert), E020 (Option, `r is Some`,
`r->0`) and E048 (`?` on an Option).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Fault: the error type of the guide's fns. It has two variants, so WHICH error comes back
// can be part of a spec.
pub enum Fault {
    Zero,
    Odd,
}

// halve(x) = Ok(x / 2) when x is even, Err(Fault::Odd) when x is odd.
pub fn halve(x: u32) -> (r: Result<u32, Fault>)
    ensures
        r is Ok <==> x % 2 == 0,
        r is Ok ==> r->Ok_0 == x / 2,
        r is Err ==> r->Err_0 == Fault::Odd,
{
    if x % 2 == 0 { Ok(x / 2) } else { Err(Fault::Odd) }
}

// ==== Part R ==================================================================================

// R1 · A `Result<T, E>` return changes the GOAL: every `Ok(v)` the fn returns must satisfy the
// ensures with `r is Ok` and `r->Ok_0 == v`; every `Err(e)` with `r is Err` and `r->Err_0 == e`.
// In specs, `r is Ok` / `r is Err` test the variant, `r->Ok_0` / `r->Err_0` read the payload
// (meaningful only for that variant), and `r matches Ok(v) && P(v)` does both at once.
fn r1_result(x: u32) -> (r: Result<u32, Fault>)
    ensures
        r is Ok <==> x > 0,
        r is Ok ==> r->Ok_0 == x - 1,
        r is Err ==> r->Err_0 == Fault::Zero,
{
    if x == 0 {
        // ? return Err(Fault::Odd);
        return Err(Fault::Zero);  // ◀ R1
    }
    let res: Result<u32, Fault> = Ok(x - 1);
    // ? assert(res is Ok && res->Ok_0 == x - 1);
    // ? assert(res matches Ok(v) && v + 1 == x);
    // ? assert(res->Err_0 == Fault::Zero);
    // ? return Ok(x);
    res
}

// R2 · `e?` on a Result, in a fn that returns a Result, changes the GOAL LIST and the CONTEXT.
// The line becomes a return point: when e is Err(err), the fn returns Err(err) right there (Rust
// passes err through `From::from`, the identity when the error types are the same, and Verus
// knows it), so the ensures must hold for that Err at that line. On the path that goes on,
// `e is Ok` is known, and `let v = e?;` binds v == e->Ok_0. It is short for
// `match e { Ok(v) => v, Err(err) => return Err(err) }`.
fn r2_question(x: u32, y: u32) -> (r: Result<u32, Fault>)
    ensures
        r is Ok <==> (x % 2 == 0 && y % 2 == 0),
        r is Ok ==> r->Ok_0 == x / 2 + y / 2,
        r is Err ==> r->Err_0 == Fault::Odd,
{
    // ? assert(x % 2 == 0);
    let h = halve(x)?;
    // ? assert(x % 2 == 0 && h == x / 2);
    halve(y)?;  // ◀ R2
    Ok(h + y / 2)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a quarter of x, by halving twice. The first halve is unwrapped by `?` (R2); the
// second is already a Result<u32, Fault>, so it is returned as it is (R1), with no `?` and no Ok.
fn w1_quarter(x: u32) -> (r: Result<u32, Fault>)
    ensures
        r is Ok <==> x % 4 == 0,
        r matches Ok(q) ==> q == x / 4,
{
    let h = halve(x)?;
    // ? return Ok(h / 2);
    halve(h)
}

} // verus!
