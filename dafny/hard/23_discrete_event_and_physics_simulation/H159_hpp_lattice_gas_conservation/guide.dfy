/* Guide for H159 (The HPP lattice gas conserves mass and momentum exactly).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/23_discrete_event_and_physics_simulation/H159_hpp_lattice_gas_conservation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H159` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (dishes, tables and bills; no
grid, no particles, no circle).
Assumed: induction by a recursive lemma call, slices s[..k] and s[k..], sequence comprehensions
`seq(n, i requires 0 <= i < n => e)`, and `assert s == t;` to compare two sequences.
*/
module H159Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A restaurant. A table is a list of dishes; a house is a list of tables.
  datatype Dish = Dish(price: int, kcal: int, hot: bool)

  type Table = seq<Dish>

  // What can be added up: a function from a dish to an int.
  function Price(d: Dish): int { d.price }
  function Kcal(d: Dish): int { d.kcal }
  function Both(d: Dish): int { d.price + d.kcal }
  function Hot(d: Dish): int { if d.hot then 1 else 0 }

  // The bill of a table, for any such function q. It takes the last dish off.
  ghost function Bill(t: Table, q: Dish -> int): int
  {
    if t == [] then 0 else Bill(t[..|t| - 1], q) + q(t[|t| - 1])
  }

  // The bills of all tables together. It takes the last table off.
  ghost function House(ts: seq<Table>, q: Dish -> int): int
  {
    if ts == [] then 0 else House(ts[..|ts| - 1], q) + Bill(ts[|ts| - 1], q)
  }

  // Add up a list of numbers.
  ghost function Add(s: seq<int>): int
  {
    if s == [] then 0 else Add(s[..|s| - 1]) + s[|s| - 1]
  }

  // Every dish of the table gets cold. opaque hides the body: outside a reveal, only the ensures
  // is known.
  function Cool(d: Dish): Dish { d.(hot := false) }

  opaque ghost function CoolAll(t: Table): Table
    ensures |CoolAll(t)| == |t|
  {
    seq(|t|, i requires 0 <= i < |t| => Cool(t[i]))
  }

  // A number put in front of a list, written as a comprehension.
  opaque ghost function Front(x: int, s: seq<int>): seq<int>
    ensures |Front(x, s)| == |s| + 1
  {
    seq(|s| + 1, i requires 0 <= i < |s| + 1 => if i == 0 then x else s[i - 1])
  }

  // The numbers that q reads off a table, as a list.
  ghost function Slip(t: Table, q: Dish -> int): seq<int>
  {
    seq(|t|, i requires 0 <= i < |t| => q(t[i]))
  }

  // ==== Part R ===============================================================================

  // R1 · a function as an argument changes the GOAL LIST. Price is written without arguments: it
  // is a value of type Dish -> int, and it takes the place of q in the lemma. The lemma's requires,
  // a forall over all dishes, becomes a goal about Price. The verifier proves it from the bodies
  // of Price and Cool: nothing to write.
  lemma R1_price(t: Table)
    ensures Bill(CoolAll(t), Price) == Bill(t, Price)
  {
    // ? assert forall d: Dish :: Price(Cool(d)) == Price(d);
    // ? R3_cool(t, Hot);
    R3_cool(t, Price);                                        // ◀ R1
  }

  // R2 · `reveal CoolAll();` changes the CONTEXT. CoolAll is opaque: before the reveal the verifier
  // knows its length (an ensures) but not its elements.
  lemma R2_reveal(t: Table, i: nat)
    requires i < |t|
    ensures CoolAll(t)[i].price == t[i].price
  {
    // ? assert |CoolAll(t)| == |t|;
    // ? assert CoolAll(t)[i] == Cool(t[i]);
    reveal CoolAll();                                         // ◀ R2
  }

  // R3 · a congruence lemma changes the CONTEXT. Two tables whose dishes have the same q-value at
  // every index have the same bill. The verifier does not see that inside another proof, although
  // it knows every single dish: it takes an induction. As a lemma of its own SameBill has an empty
  // body (Dafny does the induction); the step is the call.
  lemma SameBill(t: Table, u: Table, q: Dish -> int)
    requires |t| == |u| && forall i :: 0 <= i < |t| ==> q(t[i]) == q(u[i])
    ensures Bill(t, q) == Bill(u, q)
  {
  }

  lemma R3_cool(t: Table, q: Dish -> int)
    requires forall d: Dish :: q(Cool(d)) == q(d)
    ensures Bill(CoolAll(t), q) == Bill(t, q)
  {
    reveal CoolAll();
    // ? assert forall i :: 0 <= i < |t| ==> q(CoolAll(t)[i]) == q(t[i]);
    SameBill(CoolAll(t), t, q);                               // ◀ R3
  }

  // R4 · the sum of s + t, by induction on t, because Add takes the LAST element off. To unfold
  // Add(s + t) once, the verifier must know what s + t is without its last element: s plus a
  // shorter t. The asserts change the CONTEXT, each one by comparing two sequences.
  // ({:induction false} turns off Dafny's own induction, so the recursive call is a step, too.)
  lemma {:induction false} R4_concat(s: seq<int>, t: seq<int>)
    ensures Add(s + t) == Add(s) + Add(t)
  {
    if t == [] {
      assert s + t == s;                                      // ◀ R4
    } else {
      // ? assert (s + t)[|s + t| - 1] == t[|t| - 1];
      assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];      // ◀ R4
      R4_concat(s, t[..|t| - 1]);                             // ◀ R4
    }
  }

  // R5 · the same parts in another order. Cut s at k and swap the two parts: R4 gives the sum of
  // the swapped list and of the list in its old order. But s itself is not written as a + yet: the
  // assert changes the CONTEXT, so that R4's fact about s[..k] + s[k..] is a fact about s.
  lemma R5_swap(s: seq<int>, k: nat)
    requires k <= |s|
    ensures Add(s[k..] + s[..k]) == Add(s)
  {
    R4_concat(s[k..], s[..k]);                                // ◀ R5
    R4_concat(s[..k], s[k..]);                                // ◀ R5
    assert s == s[..k] + s[k..];                              // ◀ R5
  }

  // R6 · a comprehension written as a + changes the CONTEXT. R4 speaks about sums of the form
  // Add(a + b), and Front is a comprehension. The assert compares the two element by element; it
  // needs Front's body, and `by { reveal … }` shows the body to this one assert only.
  lemma R6_front(x: int, s: seq<int>)
    ensures Add(Front(x, s)) == x + Add(s)
  {
    // ? assert Front(x, s) == [x] + s;
    assert Front(x, s) == [x] + s by { reveal Front(); }      // ◀ R6
    R4_concat([x], s);                                        // ◀ R6
  }

  // R7 · from one recursive sum to another. A bill is the sum of the numbers on the slip. By
  // induction (Dafny's own): the step is that the slip without its last number is the slip of the
  // table without its last dish.
  lemma R7_slip(t: Table, q: Dish -> int)
    ensures Bill(t, q) == Add(Slip(t, q))
  {
    if t != [] {
      // ? assert Slip(t, q)[|t| - 1] == q(t[|t| - 1]);
      assert Slip(t, q)[..|t| - 1] == Slip(t[..|t| - 1], q);  // ◀ R7
    }
  }

  // R8 · one lemma per level. That a bill for Both splits into two bills is an induction over the
  // dishes, and Dafny does it alone. For the house the induction is over the tables. Dafny does
  // that one, too, but not a second induction inside it: the last table needs a call.
  lemma BillSplits(t: Table)
    ensures Bill(t, Both) == Bill(t, Price) + Bill(t, Kcal)
  {
  }

  lemma R8_house(ts: seq<Table>)
    ensures House(ts, Both) == House(ts, Price) + House(ts, Kcal)
  {
    if ts != [] {
      BillSplits(ts[|ts| - 1]);                               // ◀ R8
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R7 + R5: a relation between two tables, given only through q and index by index. The first
  // and the last place have changed their q-values, all other places have kept theirs. The dishes
  // themselves may differ. Go from the tables to their slips (R7), say what the two slips are as
  // sums of the same pieces, and use the lemma about lists of numbers (R4) for each.
  lemma W1_ends(t: Table, u: Table, q: Dish -> int)
    requires |u| == |t| && |t| >= 2
    requires q(u[0]) == q(t[|t| - 1]) && q(u[|t| - 1]) == q(t[0])
    requires forall i :: 0 < i < |t| - 1 ==> q(u[i]) == q(t[i])
    ensures Bill(u, q) == Bill(t, q)
  {
    var v, n := Slip(t, q), |t| - 1;
    var mid := v[1..n];
    // ? assert Slip(u, q)[0] == v[n];
    assert v == [v[0]] + (mid + [v[n]]);                      // ◀ W1
    assert Slip(u, q) == [v[n]] + (mid + [v[0]]);             // ◀ W1
    R4_concat([v[0]], mid + [v[n]]);                          // ◀ W1
    R4_concat([v[n]], mid + [v[0]]);                          // ◀ W1
    R7_slip(t, q);                                            // ◀ W1
    R7_slip(u, q);                                            // ◀ W1
  }

  // W2 · R2 + R3 on two levels. Every table of the house gets cold. A forall statement compares the
  // two houses table by table, and SameHouse (R3 one level up, again with an empty body) adds up.
  opaque ghost function CoolHouse(ts: seq<Table>): seq<Table>
    ensures |CoolHouse(ts)| == |ts|
  {
    seq(|ts|, i requires 0 <= i < |ts| => CoolAll(ts[i]))
  }

  lemma SameHouse(ts: seq<Table>, us: seq<Table>, q: Dish -> int)
    requires |ts| == |us| && forall i :: 0 <= i < |ts| ==> Bill(ts[i], q) == Bill(us[i], q)
    ensures House(ts, q) == House(us, q)
  {
  }

  lemma W2_house(ts: seq<Table>, q: Dish -> int)
    requires forall d: Dish :: q(Cool(d)) == q(d)
    ensures House(CoolHouse(ts), q) == House(ts, q)
  {
    var us := CoolHouse(ts);
    forall i | 0 <= i < |ts| ensures Bill(us[i], q) == Bill(ts[i], q) {
      reveal CoolHouse();                                     // ◀ W2
      R3_cool(ts[i], q);                                      // ◀ W2
    }
    SameHouse(us, ts, q);                                     // ◀ W2
  }
}
