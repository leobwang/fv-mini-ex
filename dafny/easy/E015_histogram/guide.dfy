/* Guide for E015 (Histogram increment).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E015_histogram/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E015` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no counts, no increment).
Assumed: functions with `ensures` and the conditional expression `if c then e1 else e2` (E003).
*/
module E015Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A price list `stock: map<string, int>`: each item name that is a key has a price. Strings are
  // written in double quotes ("pen"). The functions and methods below are each entry's own.

  // ==== Part R ===============================================================================

  // R1 · the map update `m[k := v]` is an expression: a NEW map (m itself is unchanged). It changes
  // the CONTEXT: about m[k := v] the verifier knows, by itself, that k is a key with value v, that
  // every other key j is a key exactly when it is a key of m, and that such a j keeps its value
  // m[j]. It does not know whether k was a key of m before, so it cannot tell the size |m[k := v]|.
  function R1_SetPen(stock: map<string, int>): map<string, int>
    ensures "pen" in R1_SetPen(stock)
    ensures R1_SetPen(stock)["pen"] == 3
    ensures forall j :: j != "pen" && j in stock ==> j in R1_SetPen(stock)
  {
    // ? assert "pen" in stock;
    stock
    ["pen" := 3]           // ◀ R1
  }

  method R1_probe(stock: map<string, int>)
  {
    var s := stock["pen" := 3];
    // ? assert "pen" in s && s["pen"] == 3;
    // ? assert "ink" in stock ==> "ink" in s && s["ink"] == stock["ink"];
    // ? assert "ink" in s ==> "ink" in stock;
    // ? assert |s| == |stock| + 1;
  }

  // R2 · `k in m` is a bool: is k a key of m? The lookup `m[k]` has a GOAL of its own: k in m must
  // be known where it is written (Dafny says "element might not be in domain" otherwise). The
  // conditional expression `if k in m then m[k] else d` supplies it: in the then-arm the verifier
  // knows k in m (E003). So does a left conjunct: in `k in m && m[k] > 0`, the right side is checked
  // knowing the left.
  method R2_lookup(stock: map<string, int>, item: string) returns (r: int)
    ensures item in stock ==> r == stock[item]
    ensures item !in stock ==> r == 0
  {
    r := 0;
    // ? r := stock[item];
    // ? assert item in stock && stock[item] > 0;
    // ? assert stock[item] > 0 && item in stock;
    r := if item in stock then stock[item] else 0;   // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a ballot box `votes: map<string, int>` from voter to choice. Only a voter's first
  // vote counts: if v already voted, the map stays as it is; otherwise v is added with choice c.
  // The conditional expression chooses between two MAPS here, and the update adds the new key.
  function W1_FirstVote(votes: map<string, int>, v: string, c: int): map<string, int>
    ensures v in W1_FirstVote(votes, v, c)
    ensures v in votes ==> W1_FirstVote(votes, v, c)[v] == votes[v]
    ensures v !in votes ==> W1_FirstVote(votes, v, c)[v] == c
  {
    // ? assert v in votes;
    if v in votes then votes else   // ◀ W1
    votes[v := c]
  }
}
