/* Guide for M189 (Iceberg refill loses priority).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M189_iceberg_refill_priority/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M189` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a deli-counter queue).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `if`, datatypes and field access
`c.items`, sequences, slices `s[..k]` and concatenation `s + t`).
*/
module M189Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A queue at a deli counter, front first. A Cust (customer) has an id, the number of items
  // still to serve and the number on the ticket they took. Items(s) = the items the whole
  // queue still wants. Like the exercise's sums it peels off the LAST customer: Items(s) is
  // defined from Items(s[..|s| - 1]). InTicketOrder(s): ticket numbers increase front to back.
  datatype Cust = Cust(id: nat, items: nat, ticket: nat)

  function Items(s: seq<Cust>): nat {
    if |s| == 0 then 0 else Items(s[..|s| - 1]) + s[|s| - 1].items
  }

  predicate InTicketOrder(s: seq<Cust>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i].ticket < s[j].ticket
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus a recursive call changes the CONTEXT. With the attribute the
  // verifier does no induction of its own, so the lemma at a smaller argument is known only
  // after you call it: the call IS the induction hypothesis. Items(s) itself unfolds one level
  // on s with no step (s[..|s| - 1] is the very term in its definition).
  lemma {:induction false} R1_bound(s: seq<Cust>)
    requires forall k :: 0 <= k < |s| ==> s[k].items <= 5
    ensures Items(s) <= 5 * |s|
  {
    if |s| > 0 {
      // ? assert Items(s) == Items(s[..|s| - 1]) + s[|s| - 1].items;
      R1_bound(s[..|s| - 1]);   // ◀ R1
    }
  }

  // R2 · `assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];` changes the CONTEXT. Unfolding
  // Items(s + t) one customer gives Items((s + t)[..|s + t| - 1]), a term the induction
  // hypothesis (about s + t[..|t| - 1]) does not mention. The assert compares the two
  // sequences element by element (extensionality); afterwards they are one term and the
  // hypothesis applies. The base case needs the same kind of step: s + t with t empty is s,
  // but Items(s + t) and Items(s) are different terms until `assert s + t == s;`.
  lemma {:induction false} R2_append(s: seq<Cust>, t: seq<Cust>)
    ensures Items(s + t) == Items(s) + Items(t)
  {
    if |t| > 0 {
      R2_append(s, t[..|t| - 1]);
      // ? assert Items(s + t) == Items(s + t[..|t| - 1]) + t[|t| - 1].items;
      assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];   // ◀ R2
    } else {
      assert s + t == s;   // ◀ R2
    }
  }

  // R3 · `assert s == [s[0]] + s[1..];` changes the CONTEXT. A lemma about `[c] + t` says
  // nothing about Items(s) until s is known to BE that concatenation. The assert proves it by
  // extensionality; afterwards Items(s) and Items([s[0]] + s[1..]) are the same term. Here the
  // front customer is served in full and leaves the queue.
  method R3_serve(s: seq<Cust>) returns (r: seq<Cust>)
    requires |s| > 0
    ensures Items(r) == Items(s) - s[0].items
  {
    r := s[1..];
    R2_append([s[0]], s[1..]);
    // ? assert Items([s[0]]) == s[0].items;
    // ? assert Items(s) == Items([s[0]] + s[1..]);
    assert s == [s[0]] + s[1..];   // ◀ R3
  }

  // R4 · a lemma call `L(x);` changes the CONTEXT: L's `ensures` at x become known from that
  // line on, and only at x. Before the call the fact is unknown, although L is proved.
  method R4_double(s: seq<Cust>) returns (n: nat)
    ensures n == 2 * Items(s)
  {
    // ? assert Items(s + s) == Items(s) + Items(s);
    R2_append(s, s);   // ◀ R4
    n := Items(s + s);
  }

  // R5 · `c.(items := v)` (datatype update) changes the CONTEXT: the result's items is v and
  // every other field (id, ticket) equals c's. No step: these are known at once.
  method R5_update(c: Cust, d: nat) returns (c2: Cust)
    requires d <= c.items
    ensures c2.items + d == c.items
  {
    c2 := c.(items := c.items - d);
    // ? assert c2.ticket == c.ticket && c2.id == c.id;
    // ? assert c2 == Cust(c.id, c.items - d, c.ticket);
  }

  // R6 · `s + [c]` (snoc: append at the back) needs NO step. Its prefix s and its last element
  // c are known by themselves, so a last-element sum such as Items unfolds on it directly. Only
  // the FRONT needs R2/R3.
  lemma R6_snoc(s: seq<Cust>, c: Cust)
    ensures Items(s + [c]) == Items(s) + c.items
  {
    // ? assert (s + [c])[..|s|] == s;
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4 + R5: serve d items to the front customer, who keeps their place. The new
  // queue is [the updated front] + s[1..]. Split s at its front (R3), then one append call for
  // s and one for the new queue, both around the same rest s[1..] (R4).
  method W1_serve_some(s: seq<Cust>, d: nat) returns (r: seq<Cust>)
    requires |s| > 0 && d <= s[0].items
    ensures Items(r) == Items(s) - d
  {
    var c := s[0].(items := s[0].items - d);
    r := [c] + s[1..];
    assert s == [s[0]] + s[1..];   // ◀ W1
    R2_append([s[0]], s[1..]);     // ◀ W1
    R2_append([c], s[1..]);        // ◀ W1
  }

  // W2 · R3 + R4 + R6: the front customer is not done, takes a NEW ticket and joins the back.
  // The front needs the split and the call; the back needs no step (R6). The queue stays in
  // ticket order with no step either, because the new ticket is larger than every old one.
  // Rejoining with the OLD ticket breaks the order (the probe): a requeue takes a new number.
  method W2_requeue(s: seq<Cust>, now: nat) returns (r: seq<Cust>)
    requires |s| > 0 && InTicketOrder(s)
    requires forall k :: 0 <= k < |s| ==> s[k].ticket < now   // ◀ W2
    ensures Items(r) == Items(s)
    ensures InTicketOrder(r)
  {
    r := s[1..] + [s[0].(ticket := now)];
    // ? assert InTicketOrder(s[1..] + [s[0]]);
    assert s == [s[0]] + s[1..];   // ◀ W2
    R2_append([s[0]], s[1..]);     // ◀ W2
  }
}
