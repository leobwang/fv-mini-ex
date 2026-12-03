/* Guide for E019 (Shape area).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E019_shape_area/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E019` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no shapes, no areas).
Assumed: functions and methods with `ensures`, `if … else`, the conditional expression
`if c then e1 else e2` (E001–E003); `requires` (E004); a `lemma` (E005); `assert F;` (a goal at
that point that, once proved, is a known fact for the lines after it).
*/
module E019Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Ticket = a ticket for a museum: a child ticket (no data), an adult ticket with the visitor's
  // age, or a group ticket with the number of members and the number of guides it books.
  datatype Ticket = Child | Adult(age: nat) | Group(size: nat, guides: nat)

  // ==== Part R ===============================================================================

  // R1 · `datatype D = A | B(x: nat) | C(y: nat, z: nat)` with discriminators `d.A?` changes the
  // CONTEXT. The constructors are the alternatives `A`, `B(x)`, `C(y, z)` after `=`; `x`, `y`, `z`
  // are their fields. Every value of D is built by exactly ONE constructor, so exactly one of `d.A?`,
  // `d.B?`, `d.C?` is true; ruling out all but one decides it. Values built by different
  // constructors differ, and so do values of one constructor with different arguments.
  // `Group(2, 5)` builds a value; a constructor without fields is written without parentheses.
  lemma R1_one_constructor(t: Ticket)
    requires !t.Child?
    requires !t.Adult?           // ◀ R1
    ensures t.Group?
  {
    // ? assert t != Child;
    // ? assert Group(2, 5) != Group(5, 2);
    // ? assert Adult(30) != Group(1, 30);
    // ? assert t.size > 0;
  }

  // R2 · the destructor `d.x` changes the GOAL LIST: `t.size` is allowed only where the verifier
  // knows `t.Group?`, so each use adds that goal. Then `Group(s, e).size == s`. A spec guards it
  // with an implication (`t.Group? ==> … t.size …`); code guards it with a test (`if t.Group?`).
  // A function guards it with `requires t.Group?` (the probe below drops that guard). In R2_fee
  // the first two probes sit before the test, where `t` may be a Child or an Adult.
  function R2_Size(t: Ticket): nat
    requires t.Group?
  {
    t.size
  }
  // ? function R2_SizeAny(t: Ticket): nat { t.size }

  method R2_fee(t: Ticket) returns (f: nat)
    ensures t.Group? ==> f == 5 * t.size + 20 * t.guides
    ensures t.Adult? ==> f == 10
  {
    // ? assert t.guides >= 0;
    // ? assert t.Group? ==> t.guides >= 0;
    f := 0;
    if t.Group? {
      // ? assert t == Group(t.size, t.guides);
      f := 5 * t.size + 20 * t.guides;   // ◀ R2
    }
    if t.Adult? { f := 10; }
  }

  // R3 · `match d case A => e1 case B(x) => e2 case C(y, z) => e3` changes the CONTEXT of each
  // case. One case per constructor; the case's pattern names the fields, and inside the case the
  // verifier knows `d` is that constructor applied to those names: in `case Adult(a)`, t == Adult(a),
  // so t.Adult? and t.age == a. The names are new local names (any name works); they exist only in
  // their case. That is how a body written with patterns meets an `ensures` written with `?` and
  // destructors.
  function R3_Price(t: Ticket): nat
    ensures t.Child? ==> R3_Price(t) == 0
    ensures t.Adult? && t.age >= 65 ==> R3_Price(t) == 5
    ensures t.Group? ==> R3_Price(t) == 8 * t.size
  {
    match t
    case Child => 0
    case Adult(a) =>
      // ? assert t.Adult? && t.age == a;
      if a >= 65 then 5 else     // ◀ R3
      12
    case Group(n, g) =>
      // ? assert t == Group(n, g);
      // ? assert g == 0;
      8 * n
  }
}
