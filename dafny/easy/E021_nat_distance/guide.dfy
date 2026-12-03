/* Guide for E021 (Distance on nat).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E021_nat_distance/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E021` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no distance between two inputs).
Assumed: E001 (methods with an out-parameter, `ensures`, assignment, `if … else`).
*/
module E021Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a method on plain `nat`s (stock levels and orders in R2, the times of a
  // train trip in W1).

  // ==== Part R ===============================================================================

  // R1 · `x - y` on two nats is INT subtraction: the result is an int and may be negative. Storing
  // it where a nat is expected (`var n: nat := x - y;`, a nat out-parameter, a nat argument) adds
  // a GOAL: x - y >= 0 (the subset check of nat). Here the result r is an int, and the
  // `ensures r >= 0` spells that goal out; `requires y <= x` puts the fact that proves it in the
  // CONTEXT.
  method R1_minus(x: nat, y: nat) returns (r: int)
    requires y <= x              // ◀ R1
    ensures r >= 0
    ensures r + y == x
  {
    r := x - y;
    // ? var n: nat := x - y;
    // ? var m: nat := y - x;
  }

  // R2 · `if y <= x { … }` changes the CONTEXT: inside the branch the guard y <= x is known, so
  // x - y fits in a nat there. Before the `if`, and after it, the guard is not known.
  method R2_guard(stock: nat, order: nat) returns (left: nat)
    ensures order <= stock ==> left + order == stock
    ensures stock < order ==> left == 0
  {
    left := 0;
    // ? var early: nat := stock - order;
    if order <= stock {
      // ? assert stock - order >= 0;
      left := stock - order;     // ◀ R2
    }
    // ? assert left + order == stock;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a train trip. The ride `arrive - depart` fits because `requires depart <= arrive`
  // is in the context for the whole method (R1). The wait for the connection `connect - arrive`
  // fits only inside `if arrive <= connect` (R2). Inside the branch both facts are known, so a
  // difference that needs the two together, connect - depart, fits too.
  method W1_trip(depart: nat, arrive: nat, connect: nat) returns (ride: int, wait: nat)
    requires depart <= arrive                    // ◀ W1
    ensures ride >= 0
    ensures ride + depart == arrive
    ensures arrive <= connect ==> wait + arrive == connect
  {
    ride := arrive - depart;
    wait := 0;
    // ? var early: nat := connect - arrive;
    if arrive <= connect {
      wait := connect - arrive;                  // ◀ W1
      // ? var total: nat := connect - depart;
    }
  }
}
