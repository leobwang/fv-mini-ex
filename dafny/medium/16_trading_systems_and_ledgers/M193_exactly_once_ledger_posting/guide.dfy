/* Guide for M193 (Exactly-once posting from an at-least-once feed).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M193_exactly_once_ledger_posting/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M193` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a boarding gate, a replay).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, datatypes,
sequences and slices `s[..k]`, sets and maps).
*/
module M193Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A boarding gate. Boarding passes are numbered 1, 2, 3, … in boarding order, and a Scan(pass,
  // row) says the pass numbered `pass` was scanned for seat row `row`. The scanner sometimes reads
  // a pass twice. Passes(ss) is the set of pass numbers among the scans ss. Manifest(ss) maps each
  // pass number to its row; like the exercise's PostAll it peels off the LAST scan, so it is a
  // map-valued fold from the front of ss to its end.
  datatype Scan = Scan(pass: nat, row: nat)

  function Passes(ss: seq<Scan>): set<nat> {
    set k | 0 <= k < |ss| :: ss[k].pass
  }

  function Manifest(ss: seq<Scan>): map<nat, nat> {
    if |ss| == 0 then map[] else Manifest(ss[..|ss| - 1])[ss[|ss| - 1].pass := ss[|ss| - 1].row]
  }

  // ==== Part R ===============================================================================

  // R1 · an invariant `t == Passes(ss[..i])`, a set comprehension over a growing slice, changes
  // the CONTEXT: at every turn of the loop the verifier knows t is the set of passes scanned so
  // far. The loop keeps it with no step: Passes(ss[..i + 1]) is Passes(ss[..i]) plus the one new
  // pass, and the verifier sees that by itself. The step is the invariant; without it the loop
  // forgets what t is. The size of the set is NOT known: a comprehension may map two indices to
  // one value.
  method R1_collect(ss: seq<Scan>) returns (t: set<nat>)
    ensures t == Passes(ss[..|ss|])
  {
    t := {};
    var i := 0;
    while i < |ss|
      invariant i <= |ss|
      invariant t == Passes(ss[..i])   // ◀ R1
    {
      // ? assert Passes(ss[..i + 1]) == Passes(ss[..i]) + {ss[i].pass};
      // ? assert |t| <= i;
      t := t + {ss[i].pass};
      i := i + 1;
    }
  }

  // R2 · a dense set of keys, `forall j :: j in T <==> 1 <= j <= |T|` ("T is exactly
  // 1 .. |T|"), changes the CONTEXT for a new key x. If x is new (x !in T) and its predecessor is
  // already in T (or x is 1), x can only be |T| + 1, and adding it keeps T dense: the verifier
  // knows |T + {x}| == |T| + 1 for x !in T. Without the predecessor fact, x could be any number
  // above |T| (T = {}, x = 5).
  lemma R2_next(T: set<nat>, x: nat)
    requires forall j :: j in T <==> 1 <= j <= |T|
    requires x >= 1 && x !in T
    requires x == 1 || x - 1 in T     // ◀ R2
    ensures x == |T| + 1
    ensures forall j :: j in T + {x} <==> 1 <= j <= |T + {x}|
  {
    // ? assert |T + {x}| == |T| + 1;
  }

  // R3 · `assert ss[..k + 1][..k] == ss[..k];` changes the CONTEXT. Manifest(ss[..k + 1])
  // unfolds to Manifest of "ss[..k + 1] without its last scan", which is the text
  // ss[..k + 1][..k]. The assert makes the verifier see that this is ss[..k], so the fold over
  // k + 1 scans becomes the fold over k scans plus one map update. The same holds for any fold
  // that peels off the last element, whatever its value: in the exercise PostAll folds into a
  // Ledger record, and the step is the same.
  lemma R3_unfold(ss: seq<Scan>, k: nat)
    requires k < |ss|
    ensures Manifest(ss[..k + 1]) == Manifest(ss[..k])[ss[k].pass := ss[k].row]
  {
    // ? assert Manifest(ss[..k + 1]) == Manifest(ss[..k + 1][..k])[ss[k].pass := ss[k].row];
    assert ss[..k + 1][..k] == ss[..k];   // ◀ R3
  }

  // R4 · `assert ss[..|ss|] == ss;` changes the CONTEXT. After a loop, an invariant at i = |ss|
  // talks about ss[..|ss|], which is different text from ss. Asked as a goal, the equation (or
  // t == Passes(ss)) is proved element by element; but until something asks, the verifier does
  // not know Passes(ss[..|ss|]) and Passes(ss) are the same set. So a `forall` fact about
  // Passes(ss) (here the second `requires`, trigger `j in Passes(ss)`) never fires on a term
  // about t. After the assert, t and Passes(ss) are one term, and the goal's `n in t` fires it.
  lemma R4_whole(ss: seq<Scan>, t: set<nat>, n: nat)
    requires t == Passes(ss[..|ss|])
    requires forall j :: 1 <= j <= n ==> j in Passes(ss)
    ensures n > 0 ==> n in t
  {
    // ? assert |ss[..|ss|]| == |ss|;
    // ? assert t == Passes(ss);
    assert ss[..|ss|] == ss;   // ◀ R4
  }

  // R5 · `assert n > 0 ==> n in T;` changes the CONTEXT by mentioning a term. A `forall` fact in
  // the context (here the first `requires`) is used only at terms already in the proof that match
  // its trigger, `j in T`. Nothing mentions `n in T`, so the fact is never used at j = n. The
  // assert mentions the term, and the second `requires` then bounds n (toggle the step: the
  // ensures fails). The guard n > 0 is there because the fact is false at n = 0: T may be empty.
  // The probe fails for THAT reason, not because of triggers.
  lemma R5_mention(T: set<nat>, n: nat, c: nat)
    requires forall j :: 1 <= j <= n ==> j in T
    requires forall j :: j in T ==> j <= c
    ensures n <= c
  {
    // ? assert n in T;
    assert n > 0 ==> n in T;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4: the gate records the set t of pass numbers it has let through. Passes
  // board in order (a pass is 1, or its predecessor was scanned earlier), so t stays dense; and
  // when every pass 1 .. n was scanned, pass n is in t.
  //   invariants: the bound, t is the passes scanned so far (R1), t is dense (R2);
  //   in the body: a pass already in t is a double read and changes nothing;
  //   after the loop: the R4 step makes Passes(ss[..|ss|]) and Passes(ss) one term, so the
  //   third `requires` fires at n.
  method W1_gate(ss: seq<Scan>, n: nat) returns (t: set<nat>)
    requires forall k :: 0 <= k < |ss| ==> ss[k].pass >= 1
    requires forall k :: 0 <= k < |ss| ==> (ss[k].pass == 1 || ss[k].pass - 1 in Passes(ss[..k]))
    requires forall j :: 1 <= j <= n ==> j in Passes(ss)
    ensures forall j :: j in t <==> 1 <= j <= |t|
    ensures n > 0 ==> n in t
  {
    t := {};
    var i := 0;
    while i < |ss|
      invariant i <= |ss|
      invariant t == Passes(ss[..i])
      invariant forall j :: j in t <==> 1 <= j <= |t|   // ◀ W1
    {
      if ss[i].pass !in t {
        // ? assert ss[i].pass == |t| + 1;
        t := t + {ss[i].pass};
      }
      i := i + 1;
    }
    assert ss[..|ss|] == ss;   // ◀ W1
  }

  // W2 · R3 + R4: replay a log of scans one at a time, advancing on each `true` in go. The
  // invariant ties the map to the log prefix replayed so far, indexed by the counter c; each
  // advance unfolds Manifest one scan (R3). At the end, c == |log| alone does not give
  // Manifest(log): that is R4 again, with log[..c] for ss[..|ss|].
  method W2_replay(log: seq<Scan>, go: seq<bool>) returns (m: map<nat, nat>, c: nat)
    ensures c <= |log|
    ensures m == Manifest(log[..c])
    ensures c == |log| ==> m == Manifest(log)
  {
    m := map[];
    c := 0;
    var i := 0;
    while i < |go|
      invariant c <= |log|
      invariant m == Manifest(log[..c])         // ◀ W2
    {
      if go[i] && c < |log| {
        assert log[..c + 1][..c] == log[..c];   // ◀ W2
        m := m[log[c].pass := log[c].row];
        c := c + 1;
      }
      i := i + 1;
    }
    // ? assert c == |log| ==> m == Manifest(log);
    assert c == |log| ==> log[..c] == log;   // ◀ W2
  }
}
