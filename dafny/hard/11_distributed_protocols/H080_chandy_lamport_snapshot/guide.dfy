/* Guide for H080 (Chandy-Lamport snapshot conserves money).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H080_chandy_lamport_snapshot/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H080` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no nodes, money, channels
or markers).
Assumed: H074's moves (per-step lemmas and the split of Next with `if exists … { var … :| …; }`,
`InvAt` by induction on a run index, a `forall` statement with `ensures`), M127's witnesses for
an `exists` invariant, and M020's sequence extensionality.
*/
module H080Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bakery. Three shelves hold loaves: shelf[o] is a nat. A belt carries items to the shop,
  // head first: a Tray(n, late) of n loaves, or the Bell, put on the belt once at closing time.
  // late is a ghost tag, true for a tray put on the belt after the bell. Stock(v) adds up the
  // shelves, peeling off the LAST entry; Loaves(q) counts the loaves on a belt, peeling off the
  // HEAD. Load(o, n) moves n loaves from shelf o onto the belt; Sell takes the tray at the head
  // of the belt into the shop (sold). Bell(s): the closing-time item is appended (once).
  datatype Item = Tray(n: nat, ghost late: bool) | Bell

  datatype Bakery = Bakery(shelf: seq<nat>, belt: seq<Item>, rung: bool, sold: nat)

  ghost function Stock(v: seq<nat>): int
  {
    if |v| == 0 then 0 else Stock(v[..|v| - 1]) + v[|v| - 1]
  }

  ghost function Loaves(q: seq<Item>): int
  {
    if |q| == 0 then 0 else (if q[0].Tray? then q[0].n else 0) + Loaves(q[1..])
  }

  // The bell is at position k of the belt: every other item is a tray, late exactly when it
  // is behind the bell.
  ghost predicate BellAt(q: seq<Item>, k: int)
  {
    && 0 <= k < |q| && q[k] == Bell
    && forall j :: 0 <= j < |q| && j != k ==> q[j].Tray? && q[j].late == (j > k)
  }

  ghost predicate Load(s: Bakery, s': Bakery, o: int, n: nat)
  {
    && |s.shelf| == 3 && 0 <= o < 3 && n <= s.shelf[o]
    && s' == s.(shelf := s.shelf[o := s.shelf[o] - n], belt := s.belt + [Tray(n, s.rung)])
  }

  ghost predicate Sell(s: Bakery, s': Bakery)
  {
    && |s.belt| > 0 && s.belt[0].Tray?
    && s' == s.(belt := s.belt[1..], sold := s.sold + s.belt[0].n)
  }

  // ==== Part R ===============================================================================

  // R1 · a stepping-stone assert changes the CONTEXT. On a symbolic argument the verifier
  // unfolds a recursive function about two levels by itself (the probe); Stock of 3 entries
  // needs three. Mentioning the innermost term, with its value, unfolds the last level.
  lemma R1_three(v: seq<nat>)
    requires |v| == 3
    ensures Stock(v) == v[0] + v[1] + v[2]
  {
    // ? assert Stock(v) == Stock(v[..2][..1]) + v[1] + v[2];
    assert Stock(v[..1]) == v[0];   // ◀ R1
  }

  // R2 · an append lemma for a head-first function changes the CONTEXT, by induction on q.
  // Loaves peels off the head, so Loaves(q + [x]) unfolds to the head of q plus
  // Loaves((q + [x])[1..]). The extensionality assert turns that tail into q[1..] + [x], and
  // the recursive call (the induction hypothesis) gives Loaves of it. {:induction false} turns
  // off Dafny's own induction, so the call is visible.
  lemma {:induction false} R2_append(q: seq<Item>, x: Item)
    ensures Loaves(q + [x]) == Loaves(q) + (if x.Tray? then x.n else 0)
  {
    if |q| > 0 {
      assert (q + [x])[1..] == q[1..] + [x];   // ◀ R2
      R2_append(q[1..], x);   // ◀ R2
    }
  }

  // R3 · `assert P(q', k);` for the new belt changes the CONTEXT: it gives the witness of the
  // goal `exists k: nat :: P(q', k)`, which the verifier never invents. Appending a late tray
  // behind the bell leaves the bell where it was: the same k.
  lemma R3_append_behind(q: seq<Item>, n: nat)
    requires exists k: nat :: BellAt(q, k)
    ensures exists k: nat :: BellAt(q + [Tray(n, true)], k)
  {
    var k: nat :| BellAt(q, k);
    // ? assert exists k: nat :: BellAt(q + [Tray(n, true)], k);
    assert BellAt(q + [Tray(n, true)], k);   // ◀ R3
  }

  // R4 · after the head leaves, every index moves down by one: (q[1..])[j] is q[j + 1]. The
  // witness of the shorter belt is k - 1. The head is a tray, so the bell was not at 0.
  lemma R4_drop_head(q: seq<Item>)
    requires exists k: nat :: BellAt(q, k)
    requires |q| > 0 && q[0].Tray?
    ensures exists k: nat :: BellAt(q[1..], k)
  {
    var k: nat :| BellAt(q, k);
    // ? assert k > 0;
    // ? assert BellAt(q[1..], k);
    assert BellAt(q[1..], k - 1);   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 in a per-step lemma: Load keeps the bakery's count (shelves + belt + sold).
  // Stock at the shelves before and after (R1), and the append lemma at the belt (R2).
  lemma W1_load(s: Bakery, s': Bakery, o: int, n: nat, total: int)
    requires Load(s, s', o, n)
    requires Stock(s.shelf) + Loaves(s.belt) + s.sold == total
    ensures Stock(s'.shelf) + Loaves(s'.belt) + s'.sold == total
  {
    R1_three(s.shelf);   // ◀ W1
    R1_three(s'.shelf);   // ◀ W1
    R2_append(s.belt, Tray(n, s.rung));   // ◀ W1
  }

  // W2 · R3 + R4 in per-step lemmas: Load after the bell, Sell, and putting the bell on the
  // belt keep "the bell is on the belt, early trays before it, late trays behind it". Name the
  // old position with :| and assert the new one; a bell just appended sits at the old length.
  // When the bell itself leaves, nothing is needed.
  lemma W2_load(s: Bakery, s': Bakery, o: int, n: nat)
    requires Load(s, s', o, n) && s.rung
    requires exists k: nat :: BellAt(s.belt, k)
    ensures exists k: nat :: BellAt(s'.belt, k)
  {
    var k: nat :| BellAt(s.belt, k);
    assert BellAt(s'.belt, k);   // ◀ W2
  }

  lemma W2_sell(s: Bakery, s': Bakery)
    requires Sell(s, s')
    requires exists k: nat :: BellAt(s.belt, k)
    ensures exists k: nat :: BellAt(s'.belt, k)
  {
    var k: nat :| BellAt(s.belt, k);
    assert BellAt(s'.belt, k - 1);   // ◀ W2
  }

  // Nothing says q holds the bell, so :| has no position to name here (the probe).
  lemma W2_close(q: seq<Item>)
    requires forall j :: 0 <= j < |q| ==> q[j].Tray? && !q[j].late
    ensures exists k: nat :: BellAt(q + [Bell], k)
  {
    // ? var k: nat :| BellAt(q, k);
    assert BellAt(q + [Bell], |q|);   // ◀ W2
  }

  // The bell itself leaves the head: what is left is all late trays, and nothing needs writing.
  // An `exists` among the facts is used by the verifier on its own (only an `exists` to prove
  // needs a witness), and q[0] == Bell forces the bell's position to 0. Naming it with :| is
  // allowed here, since the `exists` is known, but not needed (the probe).
  lemma W2_bell_out(q: seq<Item>)
    requires exists k: nat :: BellAt(q, k)
    requires |q| > 0 && q[0] == Bell
    ensures forall j :: 0 <= j < |q| - 1 ==> q[1..][j].Tray? && q[1..][j].late
  {
    // ? var k: nat :| BellAt(q, k); assert k == 0;
  }
}
