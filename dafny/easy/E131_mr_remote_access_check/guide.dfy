/* Guide for E131 (Memory region remote access check).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E131_mr_remote_access_check/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E131` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a club pass, not a memory
region).
Assumed: E004 (`%`, rules joined by `&&`), E016 (asserting a witness) and Dafny basics (methods
with `returns`, `requires`/`ensures`, `if`, datatypes, ghost predicates).
*/
module E131Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A sports-club pass. Pass(from, days, pin, perks) is valid on the days from .. from + days - 1,
  // opens the facilities in the set perks, and is used with the member's pin. Guest is a perk
  // that can never be booked online. ValidOn(p, d): the pass is valid on day d. ValidAll(p, s, n):
  // it is valid on every day of a stay of n days starting on day s. Both are ghost: ValidAll
  // quantifies over all days, which code cannot run.
  datatype Perk = Pool | Gym | Sauna | Guest
  datatype Pass = Pass(from: nat, days: nat, pin: nat, perks: set<Perk>)

  ghost predicate ValidOn(p: Pass, d: nat) {
    p.from <= d < p.from + p.days
  }

  ghost predicate ValidAll(p: Pass, s: nat, n: nat) {
    forall d: nat :: s <= d < s + n ==> ValidOn(p, d)
  }

  // ==== Part R ===============================================================================

  // R1 · `x in s` and `x !in s` on a set change the CONTEXT. Membership in a set literal is
  // decided element by element: Gym in {Pool, Gym} and Sauna !in {Pool, Gym} are known, and
  // from k in {Pool, Gym} the verifier knows k == Pool || k == Gym, but not which one. A set
  // field such as p.perks is a set like any other, and `in` / `!in` also work in compiled code.
  lemma R1_member(k: Perk, s: set<Perk>)
    requires s == {Pool, Gym}
    requires k in s                   // ◀ R1
    ensures k != Sauna
  {
    // ? assert Gym in s && Sauna !in s;
    // ? assert k == Pool;
  }

  // R2 · `if c { return false; }` (an early return) changes the GOAL LIST: that return is a path
  // of its own, and every `ensures` must hold there, with c known. The code after the if knows
  // !c, so a later rule may rely on the earlier ones having passed. With `ensures ok <==> P`,
  // a `return false` path must show P is false.
  method R2_early(x: int, y: int) returns (ok: bool)
    ensures ok <==> 0 <= x && x <= y
  {
    if x < 0 { return false; }        // ◀ R2
    // ? assert 0 <= x;
    ok := x <= y;
  }

  // R3 · refuting a forall changes the CONTEXT. To show !ValidAll(p, s, n), the verifier needs one
  // day d of the stay with !ValidOn(p, d). It never searches for that day: it uses a forall only
  // at terms already in the proof. `assert !ValidOn(p, t);` at the right day t puts the term in,
  // and the forall fails there. The day must be inside the stay: the last day is s + n - 1.
  lemma R3_witness(p: Pass, s: nat, n: nat)
    requires 0 < n && p.from + p.days < s + n
    ensures !ValidAll(p, s, n)
  {
    // ? assert !ValidAll(p, s, n);
    // ? assert !ValidOn(p, s + n);
    assert !ValidOn(p, s + n - 1);    // ◀ R3
  }

  // R4 · an implication `(c ==> P)` inside a conjunction changes the GOAL only where c holds:
  // where c is false the rule is true by itself. It is the same as `!c || P`, and code may
  // compute it like any other boolean operator. Here the rule is "a Sauna booking is for an
  // even number of days".
  lemma R4_implies(k: Perk, n: nat)
    requires k == Sauna ==> n % 2 == 0   // ◀ R4
    requires k == Sauna
    ensures n != 3
  {
    // ? assert (Gym == Sauna ==> n % 2 == 0);
    // ? assert (k == Sauna ==> n % 2 == 0) == (k != Sauna || n % 2 == 0);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: the stay fits in the pass. One early return per end of the stay, each with
  // the day that is outside named in an assert before it: the first day s, or the last day
  // s + n - 1. When neither return is taken, every day lies between the two ends, and the
  // forall holds with no step.
  method W1_fits(p: Pass, s: nat, n: nat) returns (ok: bool)
    requires 0 < n
    ensures ok <==> ValidAll(p, s, n)
  {
    if s < p.from {
      assert !ValidOn(p, s);          // ◀ W1
      return false;
    }
    if p.from + p.days < s + n {
      assert !ValidOn(p, s + n - 1);  // ◀ W1
      return false;
    }
    ok := true;
  }

  // W2 · R1 + R2 + R4: a booking of perk k for n days with a typed pin. The simple rules first,
  // in one early return (R1 for the set, R2 for the return); then the conditional rule as one
  // assignment (R4).
  method W2_book(p: Pass, pin: nat, k: Perk, n: nat) returns (ok: bool)
    ensures ok <==> k != Guest && pin == p.pin && k in p.perks && (k == Sauna ==> n % 2 == 0)
  {
    if k == Guest || pin != p.pin || k !in p.perks { return false; }   // ◀ W2
    ok := k == Sauna ==> n % 2 == 0;
  }
}
