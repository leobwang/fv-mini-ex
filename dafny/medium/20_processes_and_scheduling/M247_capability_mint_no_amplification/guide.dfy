/* Guide for M247 (Capability derivation never amplifies authority).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M247_capability_mint_no_amplification/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M247` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a scavenger hunt, not caps).
Assumed: Dafny basics (datatypes, ghost predicates and functions, lemmas with requires/ensures,
recursive lemma calls, maps `m[k]`, `m[k := v]`, `m - {k}`, sets, sequences).
*/
module M247Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A scavenger hunt kept as a map from clue ids to clues. Each clue is worth some points and
  // names the next clue to look for, or END for the last clue. Linked(m): every next clue named
  // is in the map. Hop(m, k, n): where you are after following at most n "next" links from k
  // (n is fuel: each hop spends one); you stop early at a last clue or at an id not in the map.
  // Two edits: AddClue puts a new clue at a fresh id (one not in the map) whose next clue exists;
  // DropClue removes a clue that no clue names as its next. Edits(tr): a run of edits from the
  // empty hunt. Perks are a small enum for the set experiments.
  datatype Clue = Clue(points: int, next: int)
  const END := -1

  ghost predicate Linked(m: map<int, Clue>)
  {
    forall k :: k in m && m[k].next != END ==> m[k].next in m
  }

  ghost function Hop(m: map<int, Clue>, k: int, n: nat): int
    decreases n
  {
    if n == 0 || k !in m || m[k].next == END then k else Hop(m, m[k].next, n - 1)
  }

  ghost predicate AddClue(m: map<int, Clue>, m': map<int, Clue>, k: int, c: Clue)
  {
    k !in m && (c.next == END || c.next in m) && m' == m[k := c]
  }

  ghost predicate DropClue(m: map<int, Clue>, m': map<int, Clue>, k: int)
  {
    k in m && (forall j :: j in m ==> m[j].next != k) && m' == m - {k}
  }

  ghost predicate Edit(m: map<int, Clue>, m': map<int, Clue>)
  {
    (exists k, c :: AddClue(m, m', k, c)) || (exists k :: DropClue(m, m', k))
  }

  ghost predicate Edits(tr: seq<map<int, Clue>>)
  {
    |tr| > 0 && tr[0] == map[] && forall j :: 0 <= j < |tr| - 1 ==> Edit(tr[j], tr[j + 1])
  }

  datatype Perk = Snack | Torch | Compass

  // ==== Part R ===============================================================================

  // R1 · a fresh key `k !in m` changes the CONTEXT: no entry is stored at k, so writing
  // m[k := c] changes no old entry. It does NOT say that no entry still POINTS at k: a link to
  // a missing id is allowed unless an invariant forbids it (R1_dangling's probe). Linked(m)
  // forbids it, and then freshness gives "nobody names k" (R1_fresh). An invariant that only
  // says "IF the target is present, THEN ..." would leave such dangling links, and a fresh key
  // could later be filled in under them.
  lemma R1_fresh(m: map<int, Clue>, k: int)
    requires Linked(m)
    requires k !in m                                   // ◀ R1
    ensures forall j :: j in m && m[j].next != END ==> m[j].next != k
  {
  }

  lemma R1_dangling(m: map<int, Clue>, k: int, c: Clue)
    requires k !in m
  {
    // ? assert forall j :: j in m ==> m[k := c][j] == m[j];
    // ? assert forall j :: j in m && m[j].next != END ==> m[j].next != k;
  }

  // R2 · set operators `a * b` (intersection) and `a <= b` (subset) change the CONTEXT with no
  // step: membership in each is known element by element, so `a * mask <= a` and transitivity
  // of <= are automatic. What is NOT automatic is the other direction: a mask can only drop
  // elements.
  lemma R2_sets(a: set<Perk>, b: set<Perk>, mask: set<Perk>)
    requires a <= b
  {
    // ? assert a * mask <= a;
    // ? assert a * mask <= b;
    // ? assert a <= a * mask;
  }

  // R3 · induction on fuel changes the CONTEXT and the GOAL LIST. The recursive call at the next
  // clue with n - 1 is the induction hypothesis there; one unfolding of Hop (automatic) links
  // Hop(m, k, n) to Hop(m, m[k].next, n - 1). The call passes a DIFFERENT k, so Dafny's default
  // measure (the parameters in order: m, then k) does not shrink: `decreases n` names the fuel
  // as the measure. `{:induction false}` keeps Dafny from doing the induction by itself, so the
  // recursive call is what supplies the hypothesis. (Without the attribute, Dafny's automatic
  // induction on n would prove this lemma by itself; along a run, R4, it does not.)
  lemma {:induction false} R3_stays(m: map<int, Clue>, k: int, n: nat)
    requires Linked(m) && k in m
    ensures Hop(m, k, n) in m
    decreases n                                        // ◀ R3
  {
    if n > 0 && m[k].next != END {
      // ? assert Hop(m, k, n) == Hop(m, m[k].next, n - 1);
      R3_stays(m, m[k].next, n - 1);                   // ◀ R3
    }
  }

  // R4 · induction along a run changes the CONTEXT. To know Linked at every state of tr, prove
  // it at one index i by induction on i: the recursive call at i - 1 is the hypothesis, and
  // Edits links tr[i - 1] to tr[i] by Edit. Each edit keeps Linked with no step lemma: AddClue
  // writes at a fresh id and points at an existing clue, DropClue removes a clue nobody names.
  // At i == 0 the empty hunt is Linked with no step.
  lemma {:induction false} R4_run(tr: seq<map<int, Clue>>, i: int)
    requires Edits(tr) && 0 <= i < |tr|
    ensures Linked(tr[i])
  {
    if i > 0 {
      // ? assert Edit(tr[i - 1], tr[i]);
      R4_run(tr, i - 1);                               // ◀ R4
    }
  }

  // R5 · `forall k, n: nat | R(k) { L(k, n); }` (a forall statement, two bound variables)
  // changes the CONTEXT: L's ensures for every k with R(k) and every n becomes known. The body
  // is one lemma call, so the statement needs no `ensures` of its own.
  lemma R5_all(m: map<int, Clue>)
    requires Linked(m)
    ensures forall k, n: nat :: k in m ==> Hop(m, k, n) in m
  {
    forall k, n: nat | k in m { R3_stays(m, k, n); }    // ◀ R5
  }

  // R6 · `forall i | R(i) ensures Q(i) { … }` changes the CONTEXT: its body must prove Q(i) for
  // an arbitrary i with R(i) (a goal of its own, "postcondition of forall statement"), then
  // `forall i :: R(i) ==> Q(i)` is known. A body with more than one call needs the `ensures`:
  // without it Dafny warns that the body's conclusion will not be known outside the statement,
  // and warnings fail the checker.
  lemma R6_twice(m: map<int, Clue>, n: nat)
    requires Linked(m)
    ensures forall k :: k in m ==> Hop(m, k, n) in m && Hop(m, k, n + 1) in m
  {
    forall k | k in m
      ensures Hop(m, k, n) in m && Hop(m, k, n + 1) in m
    {
      R3_stays(m, k, n);
      R3_stays(m, k, n + 1);                           // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 with two conclusions: along the hunt, points never go up. The first conclusion
  // (Hop lands in the map) is what makes the second one, which reads m[Hop(m, k, n)],
  // well-formed; both come out of the same induction. The local fact in the requires compares
  // each clue with its NEXT clue only; the induction stretches it over any number of hops.
  lemma {:induction false} W1_countdown(m: map<int, Clue>, k: int, n: nat)
    requires Linked(m) && k in m
    requires forall j :: j in m && m[j].next != END ==> m[m[j].next].points <= m[j].points
    ensures Hop(m, k, n) in m && m[Hop(m, k, n)].points <= m[k].points
    decreases n
  {
    if n > 0 && m[k].next != END {
      W1_countdown(m, m[k].next, n - 1);               // ◀ W1
    }
  }
}
