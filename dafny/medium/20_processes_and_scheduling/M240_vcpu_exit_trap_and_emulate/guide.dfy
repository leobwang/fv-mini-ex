/* Guide for M240 (vCPU exits: trap-and-emulate equals native).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not an
    `assert` is a broken alternative, there to show its error.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M240_vcpu_exit_trap_and_emulate/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M240` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a loyalty card, not a vCPU).
Assumed: Dafny basics (datatypes, functions, lemmas, sets); `match` with a wildcard case (E055);
tuples and `var (a, b) := …` (E054); a lemma with {:induction false} and a recursive call (E017).
*/
module M240Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A café's loyalty card. Card(stamps, free, spent): stamps collected toward the next free
  // coffee, free coffees earned and not yet used, and money spent, in cents. At the till each
  // event is a code: BUY (a coffee: 300 cents and one stamp), TEA (250 cents, no stamp) or
  // TREAT (use up a free coffee); any other code is ignored. R5 adds Spend and Total, sums of
  // prices; W1 adds Till and Visits, the card together with the set of cafés it was used in.
  datatype Card = Card(stamps: int, free: int, spent: int)

  const BUY: int := 1
  const TEA: int := 2
  const TREAT: int := 3

  // ==== Part R ===============================================================================

  // R1 · `match n { case K => … case _ => … }` on an int, where K is a `const` (or a literal),
  // changes the GOAL LIST: the value at n is the first case that fits, so each named constant
  // gets its own value and `case _` gives every other n. The wildcard goes LAST: placed first it
  // fits every n, and the cases below it are never reached. A misspelled constant is worse
  // than it looks: a name that is not a constant is a new variable, which also fits every n
  // (Dafny warns "this branch is redundant" on the cases below it; warnings fail the checker).
  // The probe is that misspelling, placed first. R1_Test checks three prices.
  function R1_Price(code: int): int
  {
    match code
    // ? case TAE => 0
    case BUY => 300
    case TEA => 250                         // ◀ R1
    case _ => 0
  }

  lemma R1_Test()
    ensures R1_Price(BUY) == 300
    ensures R1_Price(TEA) == 250
    ensures R1_Price(TREAT) == 0
  {
  }

  // R2 · an update of several fields `c.(f1 := e1, f2 := e2)` changes the CONTEXT: the result
  // has f1 == e1 and f2 == e2, every field not named keeps c's value, and every right-hand side
  // is computed from the OLD c. So `c.(stamps := 0, free := c.free + c.stamps)` turns the old
  // stamps into free coffees: the reset of stamps does not happen first.
  lemma R2_Update(c: Card)
  {
    // ? assert c.(stamps := c.stamps + 1, spent := c.spent + 300).spent == c.spent + 300;
    // ? assert c.(stamps := c.stamps + 1, spent := c.spent + 300).free == c.free;
    // ? assert c.(stamps := 0, free := c.free + c.stamps).free == c.free + c.stamps;
    // ? assert c.(stamps := 0, free := c.free + c.stamps).free == c.free;
  }

  // R3 · a function that returns a tuple, and the pattern `var (a, b) := F(x);`, change the
  // CONTEXT: a is F(x).0 and b is F(x).1, and two tuples are equal exactly when every part is.
  // In a function body, `var (a, b) := F(x); e` does the same inside e. The pattern needs one
  // name per part; for a 4-tuple, four names.
  function R3_Split(cents: int): (int, int)
  {
    (cents / 100, cents % 100)
  }

  lemma R3_Pattern(cents: int)
  {
    var (euros, rest) := R3_Split(cents);
    // ? assert euros == R3_Split(cents).0;
    // ? assert R3_Split(cents) == (euros, rest);
    // ? assert 100 * euros + rest == cents;
    // ? assert rest == cents;
  }

  // R4 · a set union `S + {x}` changes the CONTEXT: x is a member, every member of S still is,
  // and nothing else is new. Membership and `<=` (subset) follow with no step. The union equals
  // S only when x was already in S, which the verifier does not know in general.
  lemma R4_Union(cafes: set<int>, at: int)
  {
    // ? assert at in cafes + {at};
    // ? assert cafes <= cafes + {at};
    // ? assert at in cafes ==> cafes + {at} == cafes;
    // ? assert cafes + {at} == cafes;
  }

  // R5 · the recursive call of an induction, when the function carries a second argument that
  // changes, changes the CONTEXT: it gives the lemma's ensures at exactly the arguments of the
  // call. Spend(t, s) recurses on (t + price, s[1..]), so the hypothesis needed is at that new
  // t; at the old t it is a fact about a run that does not occur (the second probe asserts the
  // goal after such a call, before the step). The lemma is stated for every t, so the call at
  // the new t is allowed. {:induction false} keeps Dafny from doing the induction by itself.
  function Spend(t: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then t else Spend(t + R1_Price(s[0]), s[1..])
  }

  function Total(s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then 0 else R1_Price(s[0]) + Total(s[1..])
  }

  lemma {:induction false} R5_SpendFrom(t: int, s: seq<int>)
    decreases |s|
    ensures Spend(t, s) == t + Total(s)
  {
    if |s| > 0 {
      // ? assert Spend(t, s) == Spend(t + R1_Price(s[0]), s[1..]);
      // ? R5_SpendFrom(t, s[1..]); assert Spend(t, s) == t + Total(s);
      R5_SpendFrom(t + R1_Price(s[0]), s[1..]);   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4 + R5: the café set only grows. Till(c, cafes, code, at) is the card
  // after `code` at café number `at`, paired with the cafés the card has been used in (an
  // ignored code changes neither). Visits runs a list of (code, café) pairs front first,
  // carrying both parts along. The lemma is about the SET part of the result, and the
  // recursive call is at the pair Till returns (R3, R5). That Till's set contains the old one
  // is R4, through the match (R1).
  function Till(c: Card, cafes: set<int>, code: int, at: int): (Card, set<int>)
  {
    match code
    case BUY => (c.(stamps := c.stamps + 1, spent := c.spent + 300), cafes + {at})
    case TEA => (c.(spent := c.spent + 250), cafes + {at})
    case TREAT => (c.(free := c.free - 1), cafes + {at})
    case _ => (c, cafes)
  }

  function Visits(c: Card, cafes: set<int>, s: seq<(int, int)>): (Card, set<int>)
    decreases |s|
  {
    if |s| == 0 then (c, cafes)
    else
      var (c1, cafes1) := Till(c, cafes, s[0].0, s[0].1);
      Visits(c1, cafes1, s[1..])
  }

  lemma {:induction false} W1_Grows(c: Card, cafes: set<int>, s: seq<(int, int)>)
    decreases |s|
    ensures cafes <= Visits(c, cafes, s).1
  {
    if |s| > 0 {
      var (c1, cafes1) := Till(c, cafes, s[0].0, s[0].1);
      // ? assert cafes <= cafes1;
      W1_Grows(c1, cafes1, s[1..]);               // ◀ W1
      // ? assert cafes1 <= Visits(c, cafes, s).1;
    }
  }
}
