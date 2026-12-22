// H151 | Prioritized MAPF with an exact reservation table | 90-120 min | reservation table, abstraction invariant, tuple sets, maps, set comprehension, such-that witness, forall statement, infinite horizon, fold induction, driver loop, milestones, robotics
// GOAL
//   Prioritized multi-agent path finding (MAPF): robots are planned one at a time, and each new
//   plan must avoid every plan already committed. A cell is Cell(r, c) (row r, column c, any
//   integers). A plan is p: seq<Cell> with |p| >= 1: p[t] is the robot's cell at tick t (one
//   time step). When the plan ends the robot waits at its goal p[|p| - 1] forever: Pos(p, t).
//   ConflictAt(a, b, t): at tick t the robots with plans a and b collide, a vertex conflict (the
//   same cell at tick t) or a swap conflict (they trade cells between t and t + 1).
//   NoConflict(a, b): no conflict at any tick t >= 0, including every tick after both plans end.
//   AllNonempty(plans): every plan has a cell. PairwiseFree(plans): no two plans conflict.
//   Checking a new plan against every committed plan tick by tick is slow, so planners keep a
//   reservation table. Here tb: Table has four fields: vres, a set of (cell, tick) pairs; eres,
//   a set of (from cell, to cell, tick) moves; last and park, two maps from a cell to a tick.
//   What the entries mean is yours to design. Write the compiled functions Add(tb, p), the
//   table after committing p, and Check(tb, p), whose answer comes from tb alone. Build(plans)
//   is the table after adding plans one by one to the Empty table. Prove CheckExact: on
//   Build(plans), Check(…, p) is true exactly when p conflicts with none of plans, at every
//   tick. Then write Commit: go through the candidate plans in order and keep each one that
//   conflicts with no plan kept so far (as Check says); return the kept plans, and, as a ghost
//   result, idx, the index in cands of each kept plan. You design the table invariant TableInv
//   (a hole below); the MILESTONEs are optional lemmas stated with it.
//
// GUIDE
//   Entries R1–R7, W1–W3: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
// A grid cell: row r, column c.
datatype Cell = Cell(r: int, c: int)

// Wait-at-goal: the cell of the agent with plan p at tick t; after its plan ends it stays at
// its goal p[|p| - 1] forever.
function Pos(p: seq<Cell>, t: nat): Cell
  requires |p| >= 1
{
  if t < |p| then p[t] else p[|p| - 1]
}

// The agents with plans a and b conflict at tick t: a vertex conflict (the same cell at t) or
// a swap conflict (they trade cells between t and t + 1).
predicate ConflictAt(a: seq<Cell>, b: seq<Cell>, t: nat)
  requires |a| >= 1 && |b| >= 1
{
  Pos(a, t) == Pos(b, t) || (Pos(a, t) == Pos(b, t + 1) && Pos(a, t + 1) == Pos(b, t))
}

// The two plans never conflict, at any tick (also after both have ended).
ghost predicate NoConflict(a: seq<Cell>, b: seq<Cell>)
  requires |a| >= 1 && |b| >= 1
{
  forall t: nat :: !ConflictAt(a, b, t)
}

// Every plan has at least one cell.
ghost predicate AllNonempty(plans: seq<seq<Cell>>)
{
  forall i :: 0 <= i < |plans| ==> |plans[i]| >= 1
}

// No two plans conflict (each is checked against the plans before it).
ghost predicate PairwiseFree(plans: seq<seq<Cell>>)
{
  AllNonempty(plans) && forall i, j :: 0 <= i < j < |plans| ==> NoConflict(plans[j], plans[i])
}

// A reservation table: (cell, tick) pairs, (from, to, tick) moves, and two maps cell -> tick.
datatype Table = Table(vres: set<(Cell, nat)>, eres: set<(Cell, Cell, nat)>,
                       last: map<Cell, nat>, park: map<Cell, nat>)

// The table with no plans in it.
const Empty: Table := Table({}, {}, map[], map[])
// END SPEC

/* SKELETON · Add
  Yours to write, with TableInv in mind: the entries plan p adds to each field. Add is
  compiled, so it calls no ghost function.
  1. vres and eres: the old set plus a set comprehension over p's ticks, one element per tick,
     `set t: nat | t < |p| :: …`. An element that reads both p[t] and p[t + 1] gets a
     matching-loop warning: name the element with a small function of (p, t). Membership in
     the comprehension then needs one assert where AddInv uses it.                      R4, W1
  2. last: for every cell p visits, a tick that TableInv can promise something about when a
     later plan parks on that cell. Two plans visit the same cell: which tick wins?
  3. park: p's goal, and the tick from which p parks there. Two plans park on one cell: keep
     the tick TableInv needs. AddInv holds for every table, so Add may not skip a cell.
  4. A map built by a recursive helper over p's ticks (i, then i + 1, …) needs a fact lemma
     about the helper, proved by a recursive call at i + 1: keys survive, p's visits are
     covered, and each value is an old value or a visit tick at or after i (a witness clause
     with the value as its witness, no exists: the call alone proves it).                    R5
  Checkpoints. eres's element written inline, `set t: nat | t + 1 < |p| :: (p[t], p[t + 1],
  t)`: "Triggers were added to this quantifier that may introduce matching loops" (a warning,
  which the checker treats as an error). park keeping the later tick instead of the earlier
  one: AddInv fails, "possible violation of postcondition of forall statement" on its park
  bound. last keeping the earlier tick: the helper's fact lemma fails, "a postcondition could
  not be proved on this return path".
*/

// BEGIN SPEC
function Add(tb: Table, p: seq<Cell>): Table
  requires |p| >= 1
// END SPEC
{
  var g := p[|p| - 1];
  Table(tb.vres + (set t: nat | t < |p| :: (p[t], t)),
        tb.eres + (set t: nat | t + 1 < |p| :: Move(p, t)),
        AddLast(tb.last, p, 0),
        if g in tb.park && tb.park[g] <= |p| - 1 then tb.park else tb.park[g := |p| - 1])
}

// The move of plan p at tick t. WHY: written inline in the comprehension, the element at p[t]
// mentions p[t + 1], which triggers the next one (a matching-loop warning).
function Move(p: seq<Cell>, t: nat): (Cell, Cell, nat)
  requires t + 1 < |p|
{
  (p[t], p[t + 1], t)
}

// m with cell c raised to at least tick t.
function Bump(m: map<Cell, nat>, c: Cell, t: nat): map<Cell, nat>
{
  if c in m && m[c] >= t then m else m[c := t]
}

// m with every cell p visits from tick i on raised to its latest visit.
function AddLast(m: map<Cell, nat>, p: seq<Cell>, i: nat): map<Cell, nat>
  decreases |p| - i
{
  if i >= |p| then m else AddLast(Bump(m, p[i], i), p, i + 1)
}

/* SKELETON · Check
  Yours to write: true exactly when p conflicts with no plan in tb. Split p's ticks where p
  stops moving, at T = |p| - 1. A bounded `forall t :: 0 <= t < |p| ==> …` is compiled, so
  Check can be one expression.
  1. Ticks t < |p|: p is at p[t]. A vertex conflict is another robot on p[t] at tick t: one
     still moving, or one already parked there. A swap conflict (t < T) is another robot
     moving from p[t + 1] to p[t] at tick t (a swap with a parked robot is a vertex conflict).
     Write that reverse move inline, (p[t + 1], p[t], t): in a bounded forall it gets no
     matching-loop warning. Named by a function, CheckSound must mention it (R4).          R4
  2. Ticks t >= T: p is parked at its goal forever. Which robots stand on the goal at some
     tick >= T, moving or parked?
  Checkpoint. In the solution, any one of these tests deleted (Check then accepts a plan
  that conflicts): one error, "possible violation of postcondition of forall statement" in
  CheckSound, at ensures !ConflictAt(p, q, t).
*/

// BEGIN SPEC
function Check(tb: Table, p: seq<Cell>): bool
  requires |p| >= 1
// END SPEC
{
  // WHY the tests overlap: a robot parked on p[t] from exactly tick t also visits it at t
  // (vres), and tick T = |p| - 1 is covered by the vres test at T and by the goal tests. So
  // `< t` in the park test, `t < |p| - 1` in the first forall, or `> |p| - 1` in the last
  // test also verifies: each collision needs one test that catches it, not exactly one.
  && (forall t :: 0 <= t < |p| ==> (p[t], t) !in tb.vres && !(p[t] in tb.park && tb.park[p[t]] <= t))
  && (forall t :: 0 <= t < |p| - 1 ==> (p[t + 1], p[t], t) !in tb.eres)
  && p[|p| - 1] !in tb.park
  && !(p[|p| - 1] in tb.last && tb.last[p[|p| - 1]] >= |p| - 1)
}

// BEGIN SPEC
// The table after adding plans[0], plans[1], … one by one to Empty.
ghost function Build(plans: seq<seq<Cell>>): Table
  requires AllNonempty(plans)
{
  if |plans| == 0 then Empty else Add(Build(plans[..|plans| - 1]), plans[|plans| - 1])
}
// END SPEC

// Plan i is at cell c at tick t (before it ends).
ghost predicate Visit(plans: seq<seq<Cell>>, i: int, t: nat, c: Cell)
{
  0 <= i < |plans| && t < |plans[i]| && plans[i][t] == c
}

// Plan i moves from a to b between ticks t and t + 1.
ghost predicate Step(plans: seq<seq<Cell>>, i: int, t: nat, a: Cell, b: Cell)
{
  0 <= i < |plans| && t + 1 < |plans[i]| && plans[i][t] == a && plans[i][t + 1] == b
}

// Plan i parks at cell c from tick T (its last tick) on.
ghost predicate Parks(plans: seq<seq<Cell>>, i: int, c: Cell, T: nat)
{
  0 <= i < |plans| && |plans[i]| == T + 1 && plans[i][T] == c
}

/* SKELETON · TableInv
  Yours to write: what each field of tb says about plans, exactly, so that Check can be
  proved right both ways (an accepted plan is free; a rejected one has a conflict). Name the
  body of every exists as a ghost predicate (plan i is at c at tick t, …): a witness is then
  one term, to assert (R2) or to pick with :| (R1). Each such predicate starts with its own
  range test, 0 <= i < |plans| and the tick inside plans[i], so that a clause can quantify
  over every i and t. The roles, one or two conjuncts each:
  1. Every plan is nonempty (Pos and ConflictAt need it).
  2. vres holds exactly the (cell, tick) pairs some plan occupies before it ends.
  3. eres holds exactly the moves (from, to, tick) some plan makes.
  4. last: every cell some plan visits is a key, its value bounds every visit tick, and the
     value is itself a visit tick (so a rejection has a witness plan).
  5. park: every cell some plan parks on is a key, its value is at most each such plan's
     parking tick, and it is one plan's parking tick.
  Bind every tick as t: nat: in `forall c, t` over a set<(Cell, nat)> an untyped t is an int.
  Checkpoints (the solution with one conjunct deleted). Without the vres "iff": 4 errors, in
  AddInv and CheckSound "possible violation of postcondition of forall statement", and in
  AddInv and CheckComplete "cannot establish the existence of LHS values that satisfy the
  such-that predicate" at the `var i :| …` that picks a witness plan. Without the bound half
  of 4 (or of 5): 3 errors, "possible violation of postcondition of forall statement", two in
  AddInv and one in CheckSound. Without the witness half of 4: 2 errors, the such-that error
  in AddInv and in CheckComplete (of 5: 3 errors, the same). A predicate without its range
  test (the body plans[i][t] == c alone): "index out of range" twice in that body, and more
  errors where it is used. With an untyped `forall c: Cell, t ::` in the vres clause: "value
  does not satisfy the subset constraints of 'nat'" there, and AddInv's postcondition fails.
*/
ghost predicate TableInv(tb: Table, plans: seq<seq<Cell>>)
{
  && AllNonempty(plans)
  && (forall c: Cell, t: nat :: (c, t) in tb.vres <==> exists i :: Visit(plans, i, t, c))
  && (forall a: Cell, b: Cell, t: nat :: (a, b, t) in tb.eres <==> exists i :: Step(plans, i, t, a, b))
  && (forall c: Cell, i, t: nat :: Visit(plans, i, t, c) ==> c in tb.last && t <= tb.last[c])
  && (forall c :: c in tb.last ==> exists i :: Visit(plans, i, tb.last[c], c))
  && (forall c: Cell, i, T: nat :: Parks(plans, i, c, T) ==> c in tb.park && tb.park[c] <= T)
  && (forall c :: c in tb.park ==> exists i :: Parks(plans, i, c, tb.park[c]))
}

// What AddLast does: every cell p visits from tick i on is a key with a value at least that
// visit; every old key stays, with at least its old value; and each value is either an old
// value or a visit tick of p.
lemma {:induction false} AddLastFacts(m: map<Cell, nat>, p: seq<Cell>, i: nat)
  requires i <= |p|
  ensures forall t :: i <= t < |p| ==> p[t] in AddLast(m, p, i) && t <= AddLast(m, p, i)[p[t]]
  ensures forall c :: c in m ==> c in AddLast(m, p, i) && m[c] <= AddLast(m, p, i)[c]
  ensures forall c :: c in AddLast(m, p, i) ==>
            (c in m && AddLast(m, p, i)[c] == m[c]) || (i <= AddLast(m, p, i)[c] < |p| && p[AddLast(m, p, i)[c]] == c)
  decreases |p| - i
{
  if i < |p| {
    AddLastFacts(Bump(m, p[i], i), p, i + 1);
  }
}

// MILESTONE (optional: change or delete)
// Adding a plan keeps the invariant.
/* SKELETON · AddInv (milestone)
  1. Name ps := plans + [p] and n := |plans|: the old plans keep their indices in ps, and p
     is plan n.
  2. One forall statement per clause of TableInv (R3). In each body, both directions: an old
     entry has a witness plan in plans (pick it, R1), which is the same plan of ps (assert
     it, R2); a new entry comes from p, plan n of ps (R2); a witness in ps before n is one in
     plans. For a new comprehension element given by a function, assert its membership at
     the tick that produced it (R4).                                         R1, R2, R3, R4, W1
  3. For a map built by a helper, call the helper's fact lemma first.                       R5
  Checkpoints. Without the R4 assert in the eres clause: "possible violation of postcondition
  of forall statement" at that clause. Without the helper's fact lemma: 4 errors, two
  "possible violation of postcondition of forall statement" on the last bound and two
  "assertion might not hold" at the witness assert for a new last value.
*/
lemma AddInv(tb: Table, plans: seq<seq<Cell>>, p: seq<Cell>)
  requires TableInv(tb, plans) && |p| >= 1
  ensures TableInv(Add(tb, p), plans + [p])
{
  var ps := plans + [p];
  var tb' := Add(tb, p);
  var n := |plans|;
  AddLastFacts(tb.last, p, 0);
  forall c: Cell, t: nat
    ensures (c, t) in tb'.vres <==> exists i :: Visit(ps, i, t, c)
  {
    if (c, t) in tb.vres {
      var i :| Visit(plans, i, t, c);
      assert Visit(ps, i, t, c);
    } else if (c, t) in tb'.vres {
      assert Visit(ps, n, t, c);
    }
    if exists i :: Visit(ps, i, t, c) {
      var i :| Visit(ps, i, t, c);
      if i < n { assert Visit(plans, i, t, c); }
    }
  }
  forall a: Cell, b: Cell, t: nat
    ensures (a, b, t) in tb'.eres <==> exists i :: Step(ps, i, t, a, b)
  {
    if (a, b, t) in tb.eres {
      var i :| Step(plans, i, t, a, b);
      assert Step(ps, i, t, a, b);
    } else if (a, b, t) in tb'.eres {
      assert Step(ps, n, t, a, b);
    }
    if exists i :: Step(ps, i, t, a, b) {
      var i :| Step(ps, i, t, a, b);
      if i < n { assert Step(plans, i, t, a, b); }
      else { assert Move(p, t) in tb'.eres; }
    }
  }
  forall c: Cell, i, t: nat | Visit(ps, i, t, c)
    ensures c in tb'.last && t <= tb'.last[c]
  {
    if i < n { assert Visit(plans, i, t, c); }
  }
  forall c | c in tb'.last
    ensures exists i :: Visit(ps, i, tb'.last[c], c)
  {
    if c in tb.last && tb'.last[c] == tb.last[c] {
      var i :| Visit(plans, i, tb.last[c], c);
      assert Visit(ps, i, tb'.last[c], c);
    } else {
      assert Visit(ps, n, tb'.last[c], c);
    }
  }
  forall c: Cell, i, T: nat | Parks(ps, i, c, T)
    ensures c in tb'.park && tb'.park[c] <= T
  {
    if i < n { assert Parks(plans, i, c, T); }
  }
  forall c | c in tb'.park
    ensures exists i :: Parks(ps, i, c, tb'.park[c])
  {
    if c in tb.park && tb'.park[c] == tb.park[c] {
      var i :| Parks(plans, i, c, tb.park[c]);
      assert Parks(ps, i, c, tb'.park[c]);
    } else {
      assert Parks(ps, n, c, tb'.park[c]);
    }
  }
}

// MILESTONE (optional: change or delete)
// The table built from plans satisfies the invariant for plans.
/* SKELETON · BuildInv (milestone)
  1. Induction on |plans| ({:induction false}: the recursive call is yours): the call on
     plans without its last plan, then AddInv for the last plan, then the step that turns
     "init + [last]" back into plans.                                                R5, R6, W2
  Checkpoints. Without the extensionality step: "Verification out of resource (BuildInv)".
  Without the recursive call: "a precondition for this call could not be proved" at the
  AddInv call, 5 errors, each with a different clause of TableInv as related location (all six
  clauses after AllNonempty are unknown; Dafny stops at five errors here).
*/
lemma {:induction false} BuildInv(plans: seq<seq<Cell>>)
  requires AllNonempty(plans)
  ensures TableInv(Build(plans), plans)
{
  if |plans| > 0 {
    var init := plans[..|plans| - 1];
    BuildInv(init);
    AddInv(Build(init), init, plans[|plans| - 1]);
    assert init + [plans[|plans| - 1]] == plans;
  }
}

// MILESTONE (optional: change or delete)
// An accepted plan conflicts with no plan of the table.
/* SKELETON · CheckSound (milestone)
  1. For q := plans[i], a forall statement over every tick t: nat (R3). In its body, put into
     the proof the entries q makes at t (R2): its visit at t (when t < |q|), its move at t
     (when t + 1 < |q|), and its parking. With Check's tests written inline, TableInv and
     Check's tests then rule out each kind of conflict at that tick with no further step.
     Check's foralls are quantifiers too: a test whose element is a function call, such as
     RevMove(p, t) !in tb.eres, needs that term in the body, `if t + 1 < |p| { var r :=
     RevMove(p, t); }`.                                                              R2, R3, R4
  Checkpoints. Without any one of the three asserts: "possible violation of postcondition of
  forall statement" at ensures !ConflictAt(p, q, t). With Check's swap test written as
  RevMove(p, t) !in tb.eres and no RevMove(p, t) in the body: the same error.
*/
lemma CheckSound(tb: Table, plans: seq<seq<Cell>>, p: seq<Cell>, i: int)
  requires TableInv(tb, plans) && |p| >= 1 && 0 <= i < |plans| && Check(tb, p)
  ensures NoConflict(p, plans[i])
{
  var q := plans[i];
  forall t: nat
    ensures !ConflictAt(p, q, t)
  {
    if t < |q| { assert Visit(plans, i, t, q[t]); }
    if t + 1 < |q| { assert Step(plans, i, t, q[t], q[t + 1]); }
    assert Parks(plans, i, q[|q| - 1], |q| - 1);
  }
}

// MILESTONE (optional: change or delete)
// A plan that conflicts with no plan of the table is accepted.
/* SKELETON · CheckComplete (milestone)
  1. Each test of Check, by contradiction: if the table holds the entry, TableInv gives a
     witness plan (pick it, R1), and naming the tick of the collision (R2) contradicts the
     requires. The tests over p's ticks: a forall statement (R3).                      R1, R2, R3
  2. The goal cell in park: the collision is at a tick past both plans' ends (R7). The goal
     cell in last with a late value: the collision is at that value.                         R7
  Checkpoints. Without the tick past both ends: "a postcondition could not be proved on this
  return path", related location the test p[|p| - 1] !in tb.park. Without the assert at the
  last value: the same error, related location the test on tb.last.
*/
lemma CheckComplete(tb: Table, plans: seq<seq<Cell>>, p: seq<Cell>)
  requires TableInv(tb, plans) && |p| >= 1
  requires forall i :: 0 <= i < |plans| ==> NoConflict(p, plans[i])
  ensures Check(tb, p)
{
  var g := p[|p| - 1];
  forall t | 0 <= t < |p|
    ensures (p[t], t) !in tb.vres && !(p[t] in tb.park && tb.park[p[t]] <= t)
  {
    if (p[t], t) in tb.vres {
      var i :| Visit(plans, i, t, p[t]);
      assert ConflictAt(p, plans[i], t);
    }
    if p[t] in tb.park && tb.park[p[t]] <= t {
      var i :| Parks(plans, i, p[t], tb.park[p[t]]);
      assert ConflictAt(p, plans[i], t);
    }
  }
  forall t | 0 <= t < |p| - 1
    ensures (p[t + 1], p[t], t) !in tb.eres
  {
    if (p[t + 1], p[t], t) in tb.eres {
      var i :| Step(plans, i, t, p[t + 1], p[t]);
      assert ConflictAt(p, plans[i], t);
    }
  }
  if g in tb.park {
    var i :| Parks(plans, i, g, tb.park[g]);
    assert ConflictAt(p, plans[i], |p| + |plans[i]|);
  }
  if g in tb.last && tb.last[g] >= |p| - 1 {
    var i :| Visit(plans, i, tb.last[g], g);
    assert ConflictAt(p, plans[i], tb.last[g]);
  }
}

/* SKELETON · CheckExact
  1. The table is Build(plans): BuildInv gives TableInv for it.                              W2
  2. "Check ==> free of every plan": CheckSound for each plan, in a forall statement.        R3
  3. "free of every plan ==> Check": CheckComplete.
  Checkpoints. An empty body: "a postcondition could not be proved on this return path".
  Without the CheckSound call in the forall statement: "possible violation of postcondition
  of forall statement".
*/

// BEGIN SPEC
lemma CheckExact(plans: seq<seq<Cell>>, p: seq<Cell>)
  requires AllNonempty(plans) && |p| >= 1
  ensures Check(Build(plans), p) <==> forall i :: 0 <= i < |plans| ==> NoConflict(p, plans[i])
// END SPEC
{
  BuildInv(plans);
  if Check(Build(plans), p) {
    forall i | 0 <= i < |plans| ensures NoConflict(p, plans[i]) {
      CheckSound(Build(plans), plans, p, i);
    }
  }
  if forall i :: 0 <= i < |plans| ==> NoConflict(p, plans[i]) {
    CheckComplete(Build(plans), plans, p);
  }
}

/* SKELETON · Commit
  1. A table tb, starting at Empty, and one loop over the candidates, k := 0 to |cands|.    W3
  2. Invariants: PairwiseFree(committed); tb is Build(committed) (the compiled table is the
     ghost fold of the plans kept so far); and the three idx postconditions with |cands|
     replaced by k, in index form (forall j :: 0 <= j < |idx| ==> …). PairwiseFree first:
     Build needs AllNonempty(committed), and invariants are read in order.                    W3
  3. In the body: CheckExact(committed, cands[k]) first, then keep cands[k] when Check says
     so: append it to committed, k to idx, and Add it to tb. Build(committed + [x]) unfolds
     to Add(Build(committed), x) by itself.                                                 W3
  Checkpoints. Without the CheckExact call: 2 errors, "this invariant could not be proved to
  be maintained by the loop" on PairwiseFree(committed) and on the rejected-candidates
  invariant. Without the invariant tb == Build(committed): the same 2 errors. With that
  invariant before PairwiseFree: "function precondition could not be proved" at it, related
  location Build's requires AllNonempty(plans).
*/

// BEGIN SPEC
method Commit(cands: seq<seq<Cell>>) returns (committed: seq<seq<Cell>>, ghost idx: seq<nat>)
  requires AllNonempty(cands)
  ensures PairwiseFree(committed)
  ensures |idx| == |committed|
  ensures forall j :: 0 <= j < |idx| ==> idx[j] < |cands| && committed[j] == cands[idx[j]]
  ensures forall j, j' :: 0 <= j < j' < |idx| ==> idx[j] < idx[j']
  ensures forall k :: 0 <= k < |cands| && k !in idx ==>
            exists j :: 0 <= j < |idx| && idx[j] < k && !NoConflict(cands[k], committed[j])
// END SPEC
{
  committed := [];
  idx := [];
  var tb := Empty;
  for k := 0 to |cands|
    invariant PairwiseFree(committed)
    invariant tb == Build(committed)
    invariant |idx| == |committed|
    invariant forall j :: 0 <= j < |idx| ==> idx[j] < k && committed[j] == cands[idx[j]]
    invariant forall j, j' :: 0 <= j < j' < |idx| ==> idx[j] < idx[j']
    invariant forall k' :: 0 <= k' < k && k' !in idx ==>
                exists j :: 0 <= j < |idx| && idx[j] < k' && !NoConflict(cands[k'], committed[j])
  {
    CheckExact(committed, cands[k]);
    if Check(tb, cands[k]) {
      committed := committed + [cands[k]];
      idx := idx + [k];
      tb := Add(tb, cands[k]);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Design the table first: what must Check know to rule out a robot standing on p's cell at
    tick t, one moving against p, and one standing on p's goal after p parks? The first two
    are vres and eres; the parked cases are where last and park come in (TableInv, R1, R2).
    Prove CheckSound and CheckComplete one plan and one tick at a time (R3, R7).
H2. TableInv: vres and eres are "iff some plan has it" clauses; last[c] is the latest tick any
    plan visits c (a bound on every visit, and attained); park[c] is the earliest tick any
    plan parks at c (a bound below every parking, and attained). So Add keeps the max for last
    and the min for park. Check: no (p[t], t) in vres, no parked robot on p[t] by tick t, no
    reverse move (p[t + 1], p[t], t) in eres, the goal not in park, and no visit of the goal at
    a tick >= |p| - 1. BuildInv is a fold induction (W2); Commit is W3 with CheckExact.
H3. The named predicates, each with its range test first:
      Visit(plans, i, t, c):    0 <= i < |plans| && t < |plans[i]| && plans[i][t] == c
      Step(plans, i, t, a, b):  0 <= i < |plans| && t + 1 < |plans[i]|
                                && plans[i][t] == a && plans[i][t + 1] == b
      Parks(plans, i, c, T):    0 <= i < |plans| && |plans[i]| == T + 1 && plans[i][T] == c
    TableInv's clauses (with AllNonempty(plans) first):
      forall c: Cell, t: nat :: (c, t) in tb.vres <==> exists i :: Visit(plans, i, t, c)
      forall c: Cell, i, t: nat :: Visit(plans, i, t, c) ==> c in tb.last && t <= tb.last[c]
      forall c :: c in tb.last ==> exists i :: Visit(plans, i, tb.last[c], c)
      forall c: Cell, i, T: nat :: Parks(plans, i, c, T) ==> c in tb.park && tb.park[c] <= T
      forall c :: c in tb.park ==> exists i :: Parks(plans, i, c, tb.park[c])
    (and the eres iff like vres's). CheckSound's forall body:
      assert Parks(plans, i, q[|q| - 1], |q| - 1);  (and Visit/Step at t when in range)
    CheckComplete, goal in park: assert ConflictAt(p, plans[i], |p| + |plans[i]|);
    Commit: invariant tb == Build(committed); body starts with CheckExact(committed, cands[k]);
*/
