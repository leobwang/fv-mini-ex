/* Guide for M251 (mkdir and rmdir keep a connected tree).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
    `tools/check-file dafny/medium/21_file_systems/M251_mkdir_rmdir_tree_invariant/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M251` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no paths).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices, maps and
`m[k := v]`, datatypes, `exists`).
*/
module M251Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Res is a result that can fail: Bad, or Ok(val) carrying an int.
  datatype Res = Bad | Ok(val: int)

  // A vending machine. prices maps an item's name to its price. Pay(prices, credit, items) buys
  // the items FRONT to back: an item with no price gives Bad; otherwise its price comes off the
  // credit and the rest items[1..] is bought with what is left.
  ghost function Pay(prices: map<string, int>, credit: int, items: seq<string>): Res
    decreases |items|
  {
    if |items| == 0 then Ok(credit)
    else if items[0] !in prices then Bad
    else Pay(prices, credit - prices[items[0]], items[1..])
  }

  // Left(prices, credit, r): some shopping list, bought from credit, leaves exactly r.
  ghost predicate Left(prices: map<string, int>, credit: int, r: int)
  {
    exists items: seq<string> :: Pay(prices, credit, items) == Ok(r)
  }

  // An org chart. boss maps an employee's badge number to their manager's badge number (the
  // head of the company has no entry). Levels(boss, lvl): lvl gives every employee and every
  // manager a level, and each employee's level is strictly above (larger than) their manager's.
  // A map like lvl exists only when no chain of managers goes round in a circle.
  ghost predicate Levels(boss: map<int, int>, lvl: map<int, nat>)
  {
    && (forall e: int :: e in boss ==> e in lvl && boss[e] in lvl)
    && (forall e: int :: e in boss ==> lvl[boss[e]] < lvl[e])
  }

  // Ranks(boss): some level map works for boss.
  ghost predicate Ranks(boss: map<int, int>)
  {
    exists lvl: map<int, nat> :: Levels(boss, lvl)
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases |items|` on a lemma that calls itself changes the GOAL LIST: the recursive
  // call must make |items| smaller, instead of Dafny's guess. A lemma with no `decreases` gets
  // its parameters, in order, as the measure: here (prices, credit, items, r). The call changes
  // credit, which comes before items, and credit - price need not be smaller, so the guess
  // fails. `{:induction false}` keeps Dafny from proving the lemma by itself, so the recursive
  // call is what proves it.
  lemma {:induction false} R1_measure(prices: map<string, int>, credit: int, items: seq<string>, r: int)
    requires Pay(prices, credit, items) == Ok(r)
    ensures Pay(prices, credit + 1, items) == Ok(r + 1)
    decreases |items|        // ◀ R1
  {
    if |items| > 0 {
      R1_measure(prices, credit - prices[items[0]], items[1..], r);
    }
  }

  // R2 · a recursive call `L(…, items[1..], …)` in an `{:induction false}` lemma changes the
  // CONTEXT: L's `ensures` becomes known for the rest of the list, which is the induction
  // hypothesis. Pay unfolds one item by itself, so with the hypothesis for items[1..] the goal for
  // items follows. Here: a new item k on the price list leaves every old purchase as it was,
  // because no old list buys k (k had no price, so such a list gives Bad).
  lemma {:induction false} R2_newItem(prices: map<string, int>, k: string, v: int,
                                      credit: int, items: seq<string>, r: int)
    requires k !in prices
    requires Pay(prices, credit, items) == Ok(r)
    ensures Pay(prices[k := v], credit, items) == Ok(r)
    decreases |items|
  {
    if |items| > 0 {
      // ? assert items[0] != k;
      // ? assert Pay(prices[k := v], credit - prices[items[0]], items[1..]) == Ok(r);
      R2_newItem(prices, k, v, credit - prices[items[0]], items[1..], r);   // ◀ R2
    }
  }

  // R3 · `assert (items + [x])[1..] == items[1..] + [x];` changes the CONTEXT: the two sequences
  // are equal element by element, so Pay of the left side can be rewritten as Pay of the right
  // side, which is what the recursive call talks about. Dafny knows (items + [x])[0] == items[0]
  // by itself, but it does not see that dropping the first element of items + [x] gives
  // items[1..] + [x]. Here: buying one more item x after a list costs x's price.
  lemma {:induction false} R3_oneMore(prices: map<string, int>, credit: int, items: seq<string>,
                                      x: string, r: int)
    requires x in prices
    requires Pay(prices, credit, items) == Ok(r)
    ensures Pay(prices, credit, items + [x]) == Ok(r - prices[x])
    decreases |items|
  {
    if |items| > 0 {
      // ? assert (items + [x])[0] == items[0];
      R3_oneMore(prices, credit - prices[items[0]], items[1..], x, r);
      assert (items + [x])[1..] == items[1..] + [x];   // ◀ R3
    }
  }

  // R4 · `lvl :| Levels(boss, lvl);` changes the CONTEXT: from a known `exists` (here the
  // requires) it takes a name lvl with Levels(boss, lvl) known, and nothing else about lvl.
  // Usually you declare and choose at once, `var lvl :| Levels(boss, lvl);`; here lvl is declared
  // first (as the empty map) only so that the file still resolves when the step is commented
  // out. The name is what you build the witness from: the assert after the step is an R5
  // witness, and it is needed too. Here: an employee e who manages nobody leaves; the old
  // levels still work.
  lemma R4_name(boss: map<int, int>, e: int)
    requires Ranks(boss)
    requires forall x: int :: x in boss ==> boss[x] != e
    ensures Ranks(boss - {e})
  {
    var lvl: map<int, nat> := map[];
    // ? assert Levels(boss, lvl);
    lvl :| Levels(boss, lvl);   // ◀ R4
    assert Levels(boss - {e}, lvl);
  }

  // R5 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier never
  // invents a witness. It looks for a term P(t) already in the proof, and a name t on its own
  // is not enough. The assert proves P at the concrete t and puts the term in. Here t is an updated map, lvl[e := lvl[b] + 1]: a new hire e (no
  // level yet) gets the level just above their manager b, and every old level stays.
  lemma R5_witness(boss: map<int, int>, lvl: map<int, nat>, e: int, b: int)
    requires Levels(boss, lvl)
    requires e !in lvl && b in lvl
    ensures Ranks(boss[e := b])
  {
    // ? assert Levels(boss[e := b], lvl);
    assert Levels(boss[e := b], lvl[e := lvl[b] + 1]);   // ◀ R5
  }

  // R6 · `forall x | R(x) ensures Q(x) { … }` changes the CONTEXT: it proves Q(x) for an
  // arbitrary x with R(x) (inside, x is a fixed name, so `:|` and lemma calls at x work), then
  // `forall x :: R(x) ==> Q(x)` is known. Here Q is an `exists`: inside, name the old shopping
  // list (R4), and the call of R2's lemma on it gives the fact whose term is the new witness.
  lemma R6_forall(prices: map<string, int>, k: string, v: int, credit: int, rs: set<int>)
    requires k !in prices
    requires forall r: int :: r in rs ==> Left(prices, credit, r)
    ensures forall r: int :: r in rs ==> Left(prices[k := v], credit, r)
  {
    forall r: int | r in rs ensures Left(prices[k := v], credit, r) {
      var items :| Pay(prices, credit, items) == Ok(r);
      // ? assert Left(prices[k := v], credit, r);
      R2_newItem(prices, k, v, credit, items, r);   // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 on another shape: buying two lists one after the other. Pay of items + more
  // is Pay of more from what items leaves. The induction is on the first list (R1, R2), and the
  // appended part is a whole sequence, so the slice identity (R3) is
  // (items + more)[1..] == items[1..] + more.
  lemma {:induction false} W1_then(prices: map<string, int>, credit: int, items: seq<string>,
                                   more: seq<string>, r: int)
    requires Pay(prices, credit, items) == Ok(r)
    ensures Pay(prices, credit, items + more) == Pay(prices, r, more)
    decreases |items|                                              // ◀ W1
  {
    if |items| > 0 {
      W1_then(prices, credit - prices[items[0]], items[1..], more, r);   // ◀ W1
      assert (items + more)[1..] == items[1..] + more;                 // ◀ W1
    } else {
      assert items + more == more;                                     // ◀ W1
    }
  }

  // W2 · R4 + R5 on another shape: an employee e who manages nobody moves to a new manager b. The
  // old map is named (R4), and the witness OVERWRITES e's level instead of adding one (R5): e
  // gets the level just above b. That is safe because nobody's level depends on e's (e manages
  // nobody) and b's own level does not change (b is not e).
  lemma W2_move(boss: map<int, int>, e: int, b: int)
    requires Ranks(boss)
    requires e in boss && b in boss && b != e
    requires forall x: int :: x in boss ==> boss[x] != e
    ensures Ranks(boss[e := b])
  {
    var lvl :| Levels(boss, lvl);
    assert Levels(boss[e := b], lvl[e := lvl[b] + 1]);   // ◀ W2
  }
}
