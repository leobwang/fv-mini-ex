/* Guide for E023 (Accumulator commands).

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
  - From a terminal: `tools/check-file verus/easy/E023_accumulator_commands/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E023` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no commands, no
accumulator).
Part W: entries combined, on objects that are not the exercise's (coins and a till again).
Assumed: Verus basics (fn, requires/ensures, if/else, return, u16/u32/u64, spec fn, spec arithmetic
on int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Coin: a coin put into a vending machine: a Nickel, a Dime, or a Token that carries its own value
// in cents (a data-carrying variant). cents(c) is its value, defined by a match.
// Till: the money in the machine, a struct with one field.

pub enum Coin {
    Nickel,
    Dime,
    Token(u16),
}

pub open spec fn cents(c: Coin) -> int {
    match c {
        Coin::Nickel => 5,
        Coin::Dime => 10,
        Coin::Token(t) => t as int,
    }
}

pub struct Till {
    pub cents: u32,
}

// ==== Part R ==================================================================================

// R1 · an exec `match` changes the CONTEXT of each arm: in the arm `Coin::Token(t) => …` the
// verifier knows c == Coin::Token(t), with the payload bound to t. So a spec fn defined by a match
// on c (here cents) reduces to that arm: cents(c) == t. Before the match it knows neither the
// variant nor the value. A `_` arm takes every variant not matched above it.
fn r1_value(c: Coin) -> (r: u16)
    ensures
        r == cents(c),
{
    // ? assert(cents(c) == 5);
    match c {
        Coin::Token(t) => t,  // ◀ R1
        Coin::Dime => {
            // ? assert(cents(c) == 10);
            10
        },
        _ => 5,
    }
}

// R2 · a struct literal `Till { cents: e }` and a field read `t.cents` work in exec and spec code
// alike: the new value's field is known to be e. Exec `+` needs both sides of one type, so a u16
// is widened first (`v as u32`), and the sum must stay below 2^32 (an OVERFLOW goal in the GOAL
// LIST). A `requires` on the field puts the bound into the CONTEXT.
fn r2_insert(t: Till, v: u16) -> (r: Till)
    requires
        t.cents <= 0xFFFF,  // ◀ R2
    ensures
        r.cents == t.cents + v,
{
    // ? let bad: u16 = v + v;
    let r = Till { cents: t.cents + v as u32 };
    // ? assert(r.cents == t.cents + v);
    r
}

// R3 · an exec subtraction on an unsigned type adds an UNDERFLOW goal to the GOAL LIST: the result
// must not go below 0. A test before it changes the CONTEXT of the code after it: past
// `if v as u32 > t.cents { return …; }` the verifier knows v <= t.cents, so `t.cents - v as u32`
// is safe. Here the machine pays v cents out of the till, or refuses when it holds too little.
fn r3_pay(t: Till, v: u16) -> (r: Till)
    ensures
        v <= t.cents ==> r.cents == t.cents - v,
        v > t.cents ==> r.cents == t.cents,
{
    // ? let bad: u32 = t.cents - v as u32;
    if v as u32 > t.cents { return t; }  // ◀ R3
    // ? assert(v <= t.cents);
    Till { cents: t.cents - v as u32 }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: one coin goes through the machine. A Nickel or a Dime is put in (its value
// is added); a Token is a refund voucher: the machine pays its value out of the till, or keeps
// the till as it is when it holds too little. One arm per variant (R1), each a Till literal (R2),
// the Token arm a guarded subtraction (R3); a `_` arm takes the Nickel. In the ensures,
// `c is Token` says which variant c is (true for every payload).
fn w1_serve(t: Till, c: Coin) -> (r: Till)
    requires
        t.cents <= 0xFFFF,  // ◀ W1
    ensures
        !(c is Token) ==> r.cents == t.cents + cents(c),
        c is Token && cents(c) <= t.cents ==> r.cents == t.cents - cents(c),
        c is Token && cents(c) > t.cents ==> r.cents == t.cents,
{
    match c {
        Coin::Token(v) => {
            if v as u32 > t.cents { return t; }  // ◀ W1
            // ? assert(cents(c) == v && v <= t.cents);
            Till { cents: t.cents - v as u32 }
        },
        Coin::Dime => Till { cents: t.cents + 10 },  // ◀ W1
        _ => Till { cents: t.cents + 5 },
    }
}

} // verus!
