/* Guide for H091 (LSM write path and compaction refine a map).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/13_storage_engines_and_indexes/H091_lsm_write_path_compaction/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H091` runs every experiment and
    prints what it says. `tools/check-file` only takes files inside a problem folder; for a
    scratch copy elsewhere run `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1
    <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lockers and number lists, not
runs).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive ghost functions, sequences and
slices, maps, datatypes and `match`), and M155: a run laid over a map, a stack of runs folded
from the oldest.
*/
module H091Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A locker bank. A ledger maps a locker number to the id of the person who holds it. A change
  // sheet maps lockers to a Tag: Assign(id) (the locker now belongs to id) or Vacate (the locker
  // was emptied). Over(m, sheet) lays one sheet over a ledger m; Ledger(sheets) lays a pile of
  // sheets, newest first, over the empty ledger, from the oldest sheet up. Like the exercise's
  // Logical, Ledger peels off the FRONT of its sequence.
  datatype Tag = Assign(id: int) | Vacate

  ghost function Over(m: map<int, int>, sheet: map<int, Tag>): map<int, int>
  {
    map x | x in m.Keys + sheet.Keys && !(x in sheet && sheet[x].Vacate?) ::
      if x in sheet then sheet[x].id else m[x]
  }

  ghost function Ledger(sheets: seq<map<int, Tag>>): map<int, int>
  { if |sheets| == 0 then map[] else Over(Ledger(sheets[1..]), sheets[0]) }

  // Total(xs): the sum of a list of numbers, also peeling off the front.
  ghost function Total(xs: seq<int>): int
  { if |xs| == 0 then 0 else xs[0] + Total(xs[1..]) }

  // ==== Part R ===============================================================================

  // R1 · induction on the FRONT part of a concatenation, under {:induction false}, changes the
  // CONTEXT twice. The recursive call at a[1..] adds the induction hypothesis about a[1..] + b.
  // But Total(a + b) unfolds to (a + b)[0] + Total((a + b)[1..]), and the verifier does not see
  // that (a + b)[1..] is a[1..] + b: an extensionality assert says so, and only then does the
  // hypothesis match. When a is empty, a + b is b: one more extensionality assert.
  lemma {:induction false} R1_total_append(a: seq<int>, b: seq<int>)
    ensures Total(a + b) == Total(a) + Total(b)
    decreases |a|
  {
    if |a| > 0 {
      // ? assert (a + b)[0] == a[0];
      assert (a + b)[1..] == a[1..] + b;     // ◀ R1
      R1_total_append(a[1..], b);            // ◀ R1
    } else {
      assert a + b == b;                     // ◀ R1
    }
  }

  // R2 · `assert s == p + t;` (reshaping) changes the CONTEXT. A lemma about p + t says nothing
  // about s until the verifier knows s IS p + t: it never rewrites s into that shape by itself,
  // except for the plain split s[..i] + s[i..]. After the assert, every fact about Total(p + t)
  // is a fact about Total(s).
  lemma R2_split(s: seq<int>, i: nat)
    requires i + 1 < |s|
    ensures Total(s) == Total(s[..i]) + s[i] + s[i + 1] + Total(s[i + 2..])
  {
    R1_total_append(s[..i], [s[i], s[i + 1]] + s[i + 2..]);
    // ? assert s[..i] + s[i..] == s;
    // ? assert Total(s) == Total(s[..i]) + Total([s[i], s[i + 1]] + s[i + 2..]);
    assert s == s[..i] + ([s[i], s[i + 1]] + s[i + 2..]);   // ◀ R2
  }

  // R3 · map equality is checked key by key, with no step. A map comprehension such as Over
  // says, for every key, whether it is in the result and with which value, so two maps built
  // from comprehensions, updates m[k := v], removals m - {k} and overrides a + b (on a shared
  // key the right map wins) are compared by the verifier on its own. Laying two sheets one after
  // the other is laying their override; a sheet over map[] ignores its Vacate entries; changing
  // the newest sheet changes the ledger at that key only. No step: every probe is known.
  lemma R3_maps(m: map<int, int>, a: map<int, Tag>, b: map<int, Tag>, xs: seq<map<int, Tag>>,
                k: int, v: int)
  {
    // ? assert Over(Over(m, a), b) == Over(m, a + b);
    // ? assert Ledger([b + a] + xs) == Ledger([a, b] + xs);
    // ? assert Ledger([a[k := Assign(v)]] + xs) == Ledger([a] + xs)[k := v];
    // ? assert Ledger([a[k := Vacate]] + xs) == Ledger([a] + xs) - {k};
    // ? assert Ledger([map[]] + xs) == Ledger(xs);
    // ? assert Over(map[], map[k := Vacate]) == map[];
  }

  // R4 · a stepping stone `assert F([y]) == …;` changes the CONTEXT. A recursive function on a
  // literal sequence does not always unfold all the way: the verifier does not get from
  // Total([xs[0], xs[1]]) to xs[0] + xs[1] alone (the probe). Asserting the level below,
  // Total([xs[1]]) == xs[1], lets it finish. Build a fact about a longer literal from the
  // bottom up, one level per assert.
  lemma R4_short(xs: seq<int>)
    requires |xs| >= 2
    ensures Total([xs[0], xs[1]]) == xs[0] + xs[1]
  {
    // ? assert Total([xs[0], xs[1]]) == xs[0] + xs[1];
    assert Total([xs[1]]) == xs[1];          // ◀ R4
  }

  // R5 · `match c` in a lemma changes the GOAL LIST: one goal per constructor, each with
  // c == that constructor known. A case the verifier proves alone needs an empty body, and
  // `case _ =>` collects all of those. Only the case that needs a lemma gets one.
  datatype Cmd = Push(n: int) | Clear | Twice

  ghost function Do(xs: seq<int>, c: Cmd): seq<int>
  {
    match c
    case Push(n) => [n] + xs
    case Clear => []
    case Twice => xs + xs
  }

  ghost function Effect(t: int, c: Cmd): int
  {
    match c
    case Push(n) => t + n
    case Clear => 0
    case Twice => 2 * t
  }

  lemma R5_cases(xs: seq<int>, c: Cmd)
    ensures Total(Do(xs, c)) == Effect(Total(xs), c)
  {
    match c
    case Twice => R1_total_append(xs, xs);   // ◀ R5
    case _ =>
      // ? assert !c.Twice?;
  }

  // R6 · an `exists` in an ensures changes the GOAL: the verifier must find values for the
  // bound variables, and it tries only terms that already occur in the proof. It never invents
  // a witness. Name one (`var xs := [1];`) and assert the body at it: then the exists follows.
  lemma R6_witness()
    ensures exists xs: seq<int>, i: nat :: i < |xs| && Total(xs[..i] + xs[i + 1..]) != Total(xs)
  {
    var xs := [1];
    // ? assert Total(xs) == 1;
    assert Total(xs[..0] + xs[1..]) != Total(xs);   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: merging two neighbours of a list into their sum keeps the Total. Name the
  // part before the pair (p) and after it (rest). R1's lemma at p, once for each list, gives
  // both totals as Total(p) + Total(the rest of the list); two reshaping asserts (R2) say that
  // each list IS p + (its tail).
  lemma W1_merge(s: seq<int>, i: nat)
    requires i + 1 < |s|
    ensures Total(s[..i] + [s[i] + s[i + 1]] + s[i + 2..]) == Total(s)
  {
    var p, rest := s[..i], s[i + 2..];
    R1_total_append(p, [s[i] + s[i + 1]] + rest);                                   // ◀ W1
    R1_total_append(p, [s[i], s[i + 1]] + rest);                                    // ◀ W1
    assert s[..i] + [s[i] + s[i + 1]] + s[i + 2..] == p + ([s[i] + s[i + 1]] + rest);  // ◀ W1
    assert s == p + ([s[i], s[i + 1]] + rest);                                       // ◀ W1
  }

  // W2 · R6 + R4: a Vacate sheet that is not the oldest matters. Throwing it away lets the
  // older assignment under it show again. The witness: a Vacate for locker 1 over a sheet that
  // assigns locker 1. The asserts name the witness terms (R6) and build the facts from literal
  // piles in steps (R4): the pile without sheet 0, as a literal, and locker 1's absence from the
  // whole pile. A stone must name the term the verifier unfolds to: in the exercise, Abs puts
  // the memtable on top, and the absence stone is about Logical(s.runs), the runs below it.
  lemma W2_vacate_matters()
    ensures exists sheets: seq<map<int, Tag>>, i: nat ::
      i + 1 < |sheets| && Ledger(sheets[..i] + sheets[i + 1..]) != Ledger(sheets)
  {
    var later: map<int, Tag> := map[1 := Assign(7)];
    var sheets := [map[1 := Vacate], later];
    assert sheets[..0] + sheets[1..] == [later];   // ◀ W2
    // ? assert 1 in Ledger([later]);
    assert 1 !in Ledger(sheets);                   // ◀ W2
  }
}
