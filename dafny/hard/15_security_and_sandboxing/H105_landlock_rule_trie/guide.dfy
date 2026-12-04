/* Guide for H105 (Compile a Landlock ruleset to a trie).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/15_security_and_sandboxing/H105_landlock_rule_trie/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H105` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no paths, no rules, no rights).
Assumed: Dafny basics (functions, lemmas, `while` loops with invariants, sequences and slices,
sets, maps, ghost functions), the done + remaining invariant (M172) and lemmas that call
themselves (`{:induction false}`).
*/
module H105Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Menu is one node of a phone menu: the fee for reaching it, and one submenu per key.
  datatype Menu = Menu(fee: int, sub: map<int, Menu>)

  // Bill(m, keys): the fees of the nodes visited pressing keys from m, m's own fee included.
  // A key with no submenu ends the walk.
  ghost function Bill(m: Menu, keys: seq<int>): int
    decreases |keys|
  {
    if |keys| == 0 then m.fee
    else if keys[0] in m.sub then m.fee + Bill(m.sub[keys[0]], keys[1..])
    else m.fee
  }

  // Final(m, keys): the node where that walk stops.
  ghost function Final(m: Menu, keys: seq<int>): Menu
    decreases |keys|
  {
    if |keys| > 0 && keys[0] in m.sub then Final(m.sub[keys[0]], keys[1..]) else m
  }

  // Front fold and front sum of a list of numbers (for R4).
  function Total(start: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then start else Total(start + s[0], s[1..])
  }

  function Sum(s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then 0 else s[0] + Sum(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a datatype inside a map, `m.sub[k]` and `m.sub[k := c]`, changes the CONTEXT and the
  // GOAL. Reading `m.sub[k]` adds the goal `k in m.sub`. After the update the verifier knows that
  // key k holds c and that every other key keeps its membership and its child, so a walk that
  // takes another key sees the old menu: the ensures below needs no step. The datatype around
  // the map needs no extra step either. The entry has no step to toggle: its probes are the
  // experiment.
  lemma R1_update(m: Menu, k: int, c: Menu, j: int)
    requires j in m.sub
    ensures j != k ==> Bill(Menu(m.fee, m.sub[k := c]), [j]) == Bill(m, [j])
  {
    // ? assert Menu(m.fee, m.sub[k := c]).sub[k] == c;
    // ? assert Bill(Menu(m.fee, m.sub[k := c]), [k]) == m.fee + c.fee;
    // ? assert Bill(Menu(m.fee, m.sub[k := c]), [j]) == Bill(m, [j]);
    // ? assert Bill(Menu(5, map[]), [1, 2]) == 5;
    // ? assert m.sub[k].fee == c.fee;
  }

  // R2 · `decreases |ks|` on a recursion into a child that may be fresh changes the GOAL LIST.
  // Without it Dafny's measure is the parameters in order, m first. A child read out of m.sub is
  // smaller than m, but a new node Menu(0, map[]) is not, so termination fails. Measuring the
  // key sequence instead works on both branches. Tag(m, ks) makes sure the walk along ks
  // exists: every missing submenu on the way is added with fee 0, nothing else changes.
  function Tag(m: Menu, ks: seq<int>): Menu
    decreases |ks|   // ◀ R2
  {
    if |ks| == 0 then m
    else
      var c := if ks[0] in m.sub then m.sub[ks[0]] else Menu(0, map[]);
      Menu(m.fee, m.sub[ks[0] := Tag(c, ks[1..])])
  }

  // R3 · the prefix test at the first element changes the CONTEXT: for nonempty ks and q,
  // `ks <= q` is `ks[0] == q[0] && ks[1..] <= q[1..]`, and the verifier sees both directions by
  // itself (the ensures below needs no step). So when a lemma's case split on ks[0] == q[0]
  // recurses on ks[1..] and q[1..], the prefix test in the statement moves along with no step.
  // The entry has no step to toggle: its probes are the experiment.
  lemma R3_prefix(ks: seq<int>, q: seq<int>)
    requires |ks| > 0 && |q| > 0
    ensures (ks <= q) == (ks[0] == q[0] && ks[1..] <= q[1..])
  {
    // ? assert ks[0] != q[0] ==> !(ks <= q);
    // ? assert (ks <= q) == (ks[1..] <= q[1..]);
    // ? assert [] <= q;
  }

  // R4 · a lemma about a front fold stated for EVERY start value changes the CONTEXT that its
  // recursive call gives. Total calls itself on a new start (start + s[0]), so the induction
  // hypothesis is needed at that start: state the lemma for every start, and call it there.
  // The statement for start 0 alone gives a hypothesis about 0 only, which does not fit. The
  // special case is then one call of the general lemma.
  lemma {:induction false} R4_total(start: int, s: seq<int>)
    ensures Total(start, s) == start + Sum(s)
    decreases |s|
  {
    if |s| > 0 {
      R4_total(start + s[0], s[1..]);   // ◀ R4
    }
  }

  lemma R4_fromZero(s: seq<int>)
    ensures Total(0, s) == Sum(s)
  {
    R4_total(0, s);   // ◀ R4
  }

  // R5 · a loop that walks down a tree, with the invariant "finishing from here gives the
  // answer", changes the GOAL LIST. The guard stops at the end of the keys or at a missing
  // submenu, exactly where Final stops. One pass replaces node by its child and i by i + 1;
  // Final(node, keys[i..]) unfolds one level by itself (keys[i..][1..] is keys[i + 1..]). After
  // the loop, either case of the guard makes Final(node, keys[i..]) equal node.
  method R5_walk(m: Menu, keys: seq<int>) returns (f: int)
    ensures f == Final(m, keys).fee
  {
    var node := m;
    var i := 0;
    while i < |keys| && keys[i] in node.sub
      invariant 0 <= i <= |keys|
      invariant Final(node, keys[i..]) == Final(m, keys)   // ◀ R5
    {
      // ? assert keys[i..][1..] == keys[i + 1..];
      node := node.sub[keys[i]];
      i := i + 1;
    }
    f := node.fee;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: tagging never changes a bill, for every walk q. Induction on ks, so the
  // lemma needs R2's measure. Only when q goes down the same first key as ks does Tag's change
  // matter: then call the lemma at the child Tag recursed into, with ks[1..] and q[1..]. When q
  // is empty or takes another key, the map update leaves q's walk alone (R1), with no step.
  lemma {:induction false} W1_tagBill(m: Menu, ks: seq<int>, q: seq<int>)
    ensures Bill(Tag(m, ks), q) == Bill(m, q)
    decreases |ks|
  {
    // ? assert Bill(Menu(0, map[]), q) == 0;
    if |ks| > 0 && |q| > 0 && ks[0] == q[0] {
      var c := if ks[0] in m.sub then m.sub[ks[0]] else Menu(0, map[]);
      W1_tagBill(c, ks[1..], q[1..]);   // ◀ W1
    }
  }
}
