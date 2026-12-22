/* Guide for M197 (Write-back simulates write-through).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M197_write_back_simulates_write_through/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M197` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a staged table, two counters).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, datatypes, maps, sets and
sequences, `if` in a lemma body).
*/
module M197Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Idx is a subset type: an int in 0..3. Total4(m) says the map m has all four indices as keys,
  // like the exercise's Full: under it, m[k] is safe for every k: Idx.
  type Idx = k: int | 0 <= k < 4

  ghost predicate Total4(m: map<Idx, int>)
  {
    forall k: Idx :: k in m
  }

  // ==== Part R ===============================================================================

  // R1 · a conjunct `p.Keys == q.Keys` changes the CONTEXT: k in p and k in q become the same
  // fact, so a fact about p's keys (k is a key, there is room for one more) moves over to q. It
  // also makes a lookup q[k] safe wherever k in p is known: in R1_twin below, and in the conjuncts
  // BELOW it in a predicate (each conjunct is checked assuming the ones above it), so it goes first.
  // The two probes in Twin are the same kind of line, above and below the key equality.
  ghost predicate Twin(p: map<int, int>, q: map<int, bool>)
  {
    // ? && (forall k :: k in p ==> q[k])
    && p.Keys == q.Keys                                     // ◀ R1
    && (forall k :: k in p ==> p[k] >= 0)
    // ? && (forall k :: k in p ==> q[k] == (p[k] >= 0))
  }

  lemma R1_twin(p: map<int, int>, q: map<int, bool>, k: int)
    requires Twin(p, q) && k in p
    ensures k in q
  {
    // ? assert |p| == |q|;
    // ? assert q[k] || !q[k];
  }

  // Without the key equality, k in p says nothing about q's keys.
  lemma R1_alone(p: map<int, int>, q: map<int, bool>, k: int)
    requires k in p
  {
    // ? assert !q[k] || q[k];
  }

  // R2 · a conjunct about ONE machine alone changes the CONTEXT of the step lemma. Two machines
  // count the same thing: Two keeps a current value and a backup that is bumped with it; One keeps
  // just n. The relation "cur == n" is all the outputs need, but it is not kept by Restore (cur
  // := back) unless the relation also says back == cur. That conjunct mentions only Two: it is
  // there so that the step lemma (frozen, empty body) can keep the other one.
  datatype Two = Two(cur: int, back: int)
  datatype One = One(n: int)
  datatype Act = Bump | Restore

  function StepTwo(p: Two, o: Act): Two
  {
    match o
    case Bump => Two(p.cur + 1, p.back + 1)
    case Restore => p.(cur := p.back)
  }

  function StepOne(q: One, o: Act): One
  {
    match o
    case Bump => One(q.n + 1)
    case Restore => q
  }

  ghost predicate R2_Rel(p: Two, q: One)
  {
    && p.cur == q.n
    && p.back == p.cur                                      // ◀ R2
  }

  lemma R2_step(p: Two, q: One, o: Act)
    requires R2_Rel(p, q)
    ensures R2_Rel(StepTwo(p, o), StepOne(q, o))
  {
  }

  // R3 · map operations change the CONTEXT with no step: m[k := v] has k with value v and every
  // other key unchanged; m - {k} drops k only. A forall over a subset type, `forall i: Idx :: …`,
  // ranges over its values only. Without `: Idx` Dafny infers the bound variable's type from its
  // uses: a guard `i !in s` does not make i an Idx, so i is an int, and m[i] is no longer known to
  // be safe under Total4.
  lemma R3_maps(m: map<Idx, int>, k: Idx, j: Idx, v: int)
    requires Total4(m) && j != k
  {
    // ? assert m[k := v][k] == v && m[k := v][j] == m[j];
    // ? assert k !in m - {k} && j in m - {k};
    // ? assert (m - {k}).Keys == m.Keys - {k};
    // ? assert forall i: Idx :: i != k ==> m[k := v][i] == m[i];
    // ? assert forall i: Idx :: i !in m - {k} ==> m[i] == m[k];
    // ? assert forall i :: i !in m - {k} ==> m[i] == m[k];
    // ? assert m[k := v] == m;
  }

  // R4 · a recursive lemma call changes the CONTEXT: it is the induction hypothesis, the lemma's
  // ensures at the arguments of the call. Over a run os (a sequence), call it on os[1..] from the
  // NEXT states, so the lemma must be stated for every pair that can be reached, not just the
  // start (here: every pair where both counters, and Two's backup, agree). `decreases |os|` is
  // the measure: Dafny's default compares the parameters in order, starting with p, which a step
  // does not make smaller. {:induction false} turns off Dafny's own induction, so the call below
  // is needed.
  function RunTwo(p: Two, os: seq<Act>): Two
    decreases |os|
  {
    if os == [] then p else RunTwo(StepTwo(p, os[0]), os[1..])
  }

  function RunOne(q: One, os: seq<Act>): One
    decreases |os|
  {
    if os == [] then q else RunOne(StepOne(q, os[0]), os[1..])
  }

  lemma {:induction false} R4_run(p: Two, q: One, os: seq<Act>)
    requires p.cur == q.n && p.back == q.n
    ensures RunTwo(p, os).cur == RunOne(q, os).n && RunTwo(p, os).back == RunOne(q, os).n
    decreases |os|                                                // ◀ R4
  {
    if os != [] {
      // ? assert StepTwo(p, os[0]).cur == StepOne(q, os[0]).n;
      R4_run(StepTwo(p, os[0]), StepOne(q, os[0]), os[1..]);     // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a staged table simulates a direct one. Direct writes its table at once. Staged
  // puts a write into stage first; Commit(k) moves a staged entry into the table; a Get returns
  // the staged value if there is one. The relation, written as lines of a ghost predicate, makes
  // the frozen-style lemma below verify with an empty body: a staged entry agrees with Direct, and
  // where nothing is staged the tables agree (a forall over Idx guarded by k !in stage).
  datatype Direct = Direct(tab: map<Idx, int>)
  datatype Staged = Staged(tab: map<Idx, int>, stage: map<Idx, int>)
  datatype TOp = Set(k: Idx, v: int) | Commit(k: Idx) | Get(k: Idx)

  ghost function StepD(d: Direct, o: TOp): Direct
  {
    if o.Set? then Direct(d.tab[o.k := o.v]) else d
  }

  ghost function OutD(d: Direct, o: TOp): int
    requires Total4(d.tab)
  {
    if o.Get? then d.tab[o.k] else 0
  }

  ghost function StepS(s: Staged, o: TOp): Staged
    requires o.Commit? ==> o.k in s.stage
  {
    match o
    case Set(k, v) => s.(stage := s.stage[k := v])
    case Commit(k) => Staged(s.tab[k := s.stage[k]], s.stage - {k})
    case Get(_) => s
  }

  ghost function OutS(s: Staged, o: TOp): int
    requires Total4(s.tab)
  {
    if o.Get? then (if o.k in s.stage then s.stage[o.k] else s.tab[o.k]) else 0
  }

  ghost predicate W1_Rel(s: Staged, d: Direct)
    requires Total4(s.tab) && Total4(d.tab)
  {
    && (forall k :: k in s.stage ==> s.stage[k] == d.tab[k])   // ◀ W1
    && (forall k: Idx :: k !in s.stage ==> s.tab[k] == d.tab[k]) // ◀ W1
  }

  lemma W1_sim(s: Staged, d: Direct, o: TOp)
    requires Total4(s.tab) && Total4(d.tab) && W1_Rel(s, d)
    requires o.Commit? ==> o.k in s.stage
    ensures W1_Rel(StepS(s, o), StepD(d, o))
    ensures OutS(s, o) == OutD(d, o)
  {
  }

  // W2 · R2 + R4: from the start, both counters agree after any run. R4_run is the general lemma
  // over related pairs (R2's backup line included, or Restore would break it); the start states
  // are one related pair, so R4_run, called once there, gives the claim. An induction on
  // os inside W2_start itself would have a hypothesis about the start states only, which says
  // nothing after the first step.
  lemma W2_start(os: seq<Act>)
    ensures RunTwo(Two(0, 0), os).cur == RunOne(One(0), os).n
  {
    R4_run(Two(0, 0), One(0), os);                                 // ◀ W2
  }
}
