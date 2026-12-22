/* Guide for M289 (A write-back cache refines memory).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of an expression: commenting it out
    removes that part of the function's result.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M289_write_back_cache_refines_memory/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M289` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no lines, tags or memory).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, sequences).
*/
module M289Guide {

  // ==== Part R ===============================================================================

  // R1 · `n / 5` and `n % 5` split a number into two parts; `q * 5 + r` puts it together again.
  // This changes the CONTEXT: the verifier knows (n / 5) * 5 + n % 5 == n and 0 <= n % 5 < 5 with
  // no step. A house has 3 floors of 5 rooms; room n is on floor n / 5, behind door n % 5.
  // Rebuilding a room number from floor and door is in range only if both parts are.
  function RoomAt(names: seq<int>, floor: int, door: int): int
    requires |names| == 15 && 0 <= door < 5
    requires 0 <= floor < 3                          // ◀ R1
  {
    names[floor * 5 + door]
  }

  lemma R1_split(names: seq<int>, m: int, n: int)
    requires |names| == 15 && 0 <= m < 15 && 0 <= n < 15
    ensures RoomAt(names, n / 5, n % 5) == names[n]
  {
    // ? assert (n / 5) * 5 + n % 5 == n;
    // ? assert m % 5 == n % 5 ==> m == n;
    // ? assert m % 5 == n % 5 && m / 5 == n / 5 ==> m == n;
  }

  // R2 · `s[i := v]` changes the CONTEXT: a new sequence of the same length, with v at i and every
  // other element as in s. s itself does not change. The index and the value are any expressions,
  // and i must be in range.
  function Deposit(accounts: seq<int>, i: int, amount: int): seq<int>
    requires 0 <= i < |accounts|
  {
    accounts
      [i := accounts[i] + amount]                    // ◀ R2
  }

  lemma R2_deposit(accounts: seq<int>, i: int, j: int, amount: int)
    requires 0 <= i < |accounts| && 0 <= j < |accounts|
    ensures Deposit(accounts, i, amount)[i] == accounts[i] + amount
  {
    // ? assert |Deposit(accounts, i, amount)| == |accounts|;
    // ? assert j != i ==> Deposit(accounts, i, amount)[j] == accounts[j];
    // ? assert Deposit(accounts, i, amount)[j] == accounts[j];
  }

  // R3 · a function body is ONE expression. `var x := e;` names a value for the rest of it, and
  // `if c then e1 else e2` chooses (both arms, always). `if` changes the CONTEXT: c is known in e1
  // and !c in e2; in `A && B`, A is known while B is checked. Here: take one item from shelf i, if
  // there is such a shelf and it is not empty.
  function Take(shelf: seq<int>, i: int): seq<int>
  {
    if
      && 0 <= i < |shelf|                            // ◀ R3
      && shelf[i] > 0
    then
      var left := shelf[i] - 1;
      // ? assert left >= 0;
      shelf[i := left]
    else
      // ? assert shelf[i] <= 0;
      shelf
  }

  // R4 · `d.(f := e)` changes the CONTEXT: a new record whose field f is e and whose other fields
  // are d's. A field that is a sequence of records is updated from the inside out: build the new
  // element, put it in the sequence (R2), put the sequence in the record.
  datatype Seat = Seat(taken: bool, guest: int)
  datatype Room = Room(seats: seq<Seat>, count: int)

  function Sit(r: Room, i: int, g: int): Room
    requires 0 <= i < |r.seats|
  {
    r.(
      count := r.count + 1,                          // ◀ R4
      seats := r.seats[i := Seat(true, g)])
  }

  lemma R4_sit(r: Room, i: int, j: int, g: int)
    requires 0 <= i < |r.seats| && 0 <= j < |r.seats|
    ensures Sit(r, i, g).count == r.count + 1
  {
    // ? assert Sit(r, i, g).seats[i] == Seat(true, g);
    // ? assert j != i ==> Sit(r, i, g).seats[j] == r.seats[j];
  }

  // R5 · a function that returns a value AND a new state returns a pair `(v, d)`, of type (V, D);
  // `.0` and `.1` select the parts. A test about it is a lemma with an empty body: the verifier
  // unfolds the function's body in the GOAL, and what it may assume is the test's `requires`.
  // Here: Memo(x, ok, sq) remembers x * x in sq; ok says that sq has been computed.
  datatype Memo = Memo(x: int, ok: bool, sq: int)

  ghost predicate Honest(m: Memo)
  {
    m.ok ==> m.sq == m.x * m.x
  }

  function Get(m: Memo): (int, Memo)
  {
    var r := if m.ok then m.sq else m.x * m.x;
    (r, Memo(m.x, true, r))
  }

  lemma R5_get(m: Memo)
    requires Honest(m)                               // ◀ R5
    ensures Get(m).0 == m.x * m.x
  {
    // ? assert Get(m).1.ok;
    // ? assert Honest(Get(m).1);
    // ? assert Get(m).1 == m;
  }

  // R6 · `lemma L() returns (x: T) ensures P(x)` changes the GOAL: not "for all" but "here is one".
  // The body assigns concrete values, and the verifier evaluates P at them. It does not search for
  // the values. A sequence is written `[e0, e1, e2]` or `seq(n, i => e)`. Here: a sequence in which
  // erasing one element (setting it to 0) makes a difference. The first try, all zeros, is no such
  // example; the second is.
  lemma R6_erase() returns (s: seq<int>, k: int)
    ensures |s| == 3 && 0 <= k < 3 && s[k := 0][k] != s[k]
  {
    s, k := seq(3, _ => 0), 1;
    s := seq(3, _ => 2);                             // ◀ R6
    // ? assert s == [2, 2, 2];
    // ? assert seq(3, _ => 0)[k := 0][k] != seq(3, _ => 0)[k];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: a counter bank with ONE pending entry. base holds 6 counters; the additions
  // to counter `key` are collected in `pend` and reach base only when another counter is used.
  // Totals(b) is the abstraction function: the six values a user sees, pending additions included.
  datatype Bank = Bank(base: seq<int>, key: int, pend: int)

  ghost predicate Sized(b: Bank)
  {
    |b.base| == 6 && 0 <= b.key < 6
  }

  ghost function Totals(b: Bank): seq<int>
    requires Sized(b)
  {
    seq(6, k requires 0 <= k < 6 => if k == b.key then b.base[k] + b.pend else b.base[k])
  }

  // Same counter: collect. Another counter: settle the old entry in its own place, then start a
  // new one for k.
  function Add(b: Bank, k: int, d: int): Bank
    requires Sized(b) && 0 <= k < 6
  {
    if k == b.key then b.(pend := b.pend + d)
    else
      var settled := b.base
        [b.key := b.base[b.key] + b.pend]            // ◀ W1
        ;
      Bank(settled, k, d)
  }

  lemma W1_add(b: Bank, k: int, d: int)
    requires Sized(b) && 0 <= k < 6
    ensures Sized(Add(b, k, d))
    ensures Totals(Add(b, k, d)) == Totals(b)[k := Totals(b)[k] + d]
  {
    // ? assert Add(b, k, d).base == b.base;
    // ? assert k == b.key ==> Add(b, k, d).base == b.base;
  }

  // W2 · R4 + R5 + R6: why a test needs its invariant. Val is what the user of a Memo sees; Forget
  // drops the remembered square. For an honest memo that changes nothing (first lemma). Without
  // Honest it can (second lemma): one concrete memo shows it.
  // The first try there is still honest.
  function Val(m: Memo): int
  {
    if m.ok then m.sq else m.x * m.x
  }

  function Forget(m: Memo): Memo
  {
    m.(ok := false)
  }

  lemma W2_forget(m: Memo)
    requires Honest(m)                               // ◀ W2
    ensures Val(Forget(m)) == Val(m)
  {
  }

  lemma W2_dishonest() returns (m: Memo)
    ensures Val(Forget(m)) != Val(m)
  {
    m := Memo(2, true, 4);
    m := Memo(2, true, 5);                           // ◀ W2
    // ? assert !Honest(m);
    // ? assert Val(m) == 5 && Val(Forget(m)) == 4;
    // ? assert Val(Forget(Memo(2, false, 5))) != Val(Memo(2, false, 5));
  }
}
