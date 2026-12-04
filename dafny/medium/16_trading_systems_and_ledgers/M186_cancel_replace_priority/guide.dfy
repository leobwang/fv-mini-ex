/* Guide for M186 (Cancel/replace priority rules).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M186_cancel_replace_priority/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M186` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a restaurant waiting list).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
datatypes and field access `t.party`, sequences and slices `s[..k]`, `if` statements).
*/
module M186Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A restaurant's waiting list. A Ticket has a number num (unique on the list) and a party size.
  // Nums(q) is the set of ticket numbers on the list q. Big(q) keeps the parties of 4 or more, in
  // list order. Like the exercise's Without, it peels off the FIRST element: Big(q) is defined
  // from q[0] and Big(q[1..]). Desc(q): larger parties come first (every entry's party is at
  // least every later one's), the all-pairs form.
  datatype Ticket = Ticket(num: nat, party: nat)

  function Nums(q: seq<Ticket>): set<nat> {
    set k | 0 <= k < |q| :: q[k].num
  }

  function Big(q: seq<Ticket>): seq<Ticket> {
    if |q| == 0 then [] else (if q[0].party >= 4 then [q[0]] else []) + Big(q[1..])
  }

  predicate Desc(q: seq<Ticket>) {
    forall i, j :: 0 <= i < j < |q| ==> q[i].party >= q[j].party
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (a + b)[1..] == a[1..] + b;` changes the CONTEXT. Big unfolds on a + b to
  // (a + b)[0] and Big((a + b)[1..]). To go on with a's tail, the verifier needs "(a + b)
  // without its first element is a[1..] + b". It does not see that by itself: the assert makes
  // it compare the two sequences element by element (extensionality), and afterwards
  // Big((a + b)[1..]) is Big(a[1..] + b). The first element itself needs no step.
  lemma R1_unfold(a: seq<Ticket>, b: seq<Ticket>)
    requires |a| > 0
    ensures Big(a + b) == (if a[0].party >= 4 then [a[0]] else []) + Big(a[1..] + b)
  {
    // ? assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;   // ◀ R1
  }

  // R2 · a recursive lemma call `L(q[1..]);` under {:induction false} changes the CONTEXT: it
  // adds L's ensures at the shorter sequence, which is the induction hypothesis. The attribute
  // turns off the induction Dafny would otherwise do by itself, so the hypothesis is known only
  // after the call. The call is also a termination goal: q[1..] is a slice of q, so it is smaller.
  lemma {:induction false} R2_short(q: seq<Ticket>)
    ensures |Big(q)| <= |q|
  {
    if |q| > 0 {
      // ? assert |Big(q[1..])| <= |q[1..]|;
      R2_short(q[1..]);                  // ◀ R2
    }
  }

  // R3 · the base case of a lemma about a + b: when a is empty, a + b and b are different terms
  // to the verifier until `assert a + b == b;` (extensionality again). Afterwards Big(a + b) is
  // Big(b).
  lemma R3_base(a: seq<Ticket>, b: seq<Ticket>)
    requires |a| == 0
    ensures Big(a + b) == Big(b)
  {
    assert a + b == b;                   // ◀ R3
  }

  // R4 · a find loop `while q[i].num != n` changes the GOAL LIST. The guard reads q[i] with no
  // `i < |q|` in it, so the bound must be an invariant, and it stays true only because n is on
  // the list somewhere ahead: `n in Nums(q)` means some index k has q[k].num == n, and "every
  // ticket passed has another number" puts that k beyond i. Dafny guesses no measure for a
  // `!=` guard, so the loop needs `decreases |q| - i`. After the loop the negated guard says
  // q[i].num == n.
  method R4_find(q: seq<Ticket>, n: nat) returns (i: nat)
    requires n in Nums(q)
    ensures i < |q| && q[i].num == n
  {
    // ? assert exists k :: 0 <= k < |q| && q[k].num == n;
    i := 0;
    while q[i].num != n
      invariant i < |q|                                    // ◀ R4
      invariant forall k :: 0 <= k < i ==> q[k].num != n   // ◀ R4
      decreases |q| - i                                    // ◀ R4
    {
      i := i + 1;
    }
    // ? assert forall k :: 0 <= k < i ==> q[k].num != n;
  }

  // R5 · a helper method changes the CONTEXT of its caller only through its `ensures`: the
  // caller never sees the body. R5_seat puts ticket x into a Desc list by a scan (behind every
  // party at least as large), and its first ensures says WHERE x went, as a written
  // concatenation. Without that ensures the caller knows only Desc(r), not even |r|. The
  // caller R5_caller is the part you write; the seat method plays the role of a given helper.
  method R5_seat(q: seq<Ticket>, x: Ticket) returns (r: seq<Ticket>, j: nat)
    requires Desc(q)
    ensures j <= |q| && r == q[..j] + [x] + q[j..]                  // ◀ R5
    ensures Desc(r)
  {
    j := 0;
    while j < |q| && q[j].party >= x.party
      invariant j <= |q|
      invariant forall k :: 0 <= k < j ==> q[k].party >= x.party
    {
      j := j + 1;
    }
    r := q[..j] + [x] + q[j..];
  }

  method R5_caller(q: seq<Ticket>, x: Ticket) returns (r: seq<Ticket>)
    requires Desc(q)
    ensures Desc(r) && |r| == |q| + 1
  {
    var j;
    r, j := R5_seat(q, x);
    // ? assert r[j] == x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: small parties at the front do not change Big. An induction down a's front
  // under {:induction false}: the base case needs R3's step; the other case needs R1's step to
  // unfold Big(a + b) once, and R2's recursive call for the rest.
  lemma {:induction false} W1_skip(a: seq<Ticket>, b: seq<Ticket>)
    requires forall k :: 0 <= k < |a| ==> a[k].party < 4
    ensures Big(a + b) == Big(b)
  {
    if |a| == 0 {
      assert a + b == b;                       // ◀ W1
    } else {
      assert (a + b)[1..] == a[1..] + b;       // ◀ W1
      W1_skip(a[1..], b);                      // ◀ W1
    }
  }

  // W2 · R4 + W1 + a split: find the first big party (a find loop, R4), then Big(q) starts there.
  // W1 is a fact about a WRITTEN concatenation q[..i] + q[i..]; the verifier connects it to q
  // only after `assert q == q[..i] + q[i..];` (extensionality, as in R1 and R3). To take one
  // element out at i, split into three pieces: q == q[..i] + [q[i]] + q[i + 1..].
  method W2_first_big(q: seq<Ticket>) returns (i: nat)
    requires exists k :: 0 <= k < |q| && q[k].party >= 4
    ensures i < |q| && q[i].party >= 4
    ensures Big(q) == Big(q[i..])
  {
    i := 0;
    while q[i].party < 4
      invariant i < |q|
      invariant forall k :: 0 <= k < i ==> q[k].party < 4
      decreases |q| - i
    {
      i := i + 1;
    }
    W1_skip(q[..i], q[i..]);                   // ◀ W2
    // ? assert Big(q[..i] + q[i..]) == Big(q[i..]);
    // ? assert Big(q) == Big(q[i..]);
    assert q == q[..i] + q[i..];               // ◀ W2
  }
}
