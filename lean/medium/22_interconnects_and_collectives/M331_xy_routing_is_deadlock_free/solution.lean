/- M331 | XY routing on a mesh admits a channel numbering; adaptive minimal routing does not | 15-20 min | channel dependency graph, deadlock, dimension-order routing, turn restriction, inductive, structure, match, ranking function design, #eval, obtain, grind, Nat subtraction, Relation.TransGen, refine
GOAL
  A `Wd × Ht` mesh has nodes `(x, y) : Nat × Nat` with `x < Wd`, `y < Ht`. A channel `c : Chan` is a
  directed link: its source node `c.src` and a direction `c.dir : Dir` (`E` is x + 1, `W` x − 1, `N`
  y + 1, `S` y − 1); `head c` is the node it leads to, and `inMesh Wd Ht c` says both ends are in the
  mesh. XY routing `route u t` sends a packet at `u` bound for `t` east or west until `x` matches,
  then north or south. `dep Wd Ht c c'` holds when some packet routed over `c` requests `c'` next.
  (a) Design `rank Wd Ht : Chan → Nat`, a Dally–Seitz channel numbering: it strictly increases along
      every XY dependency of the mesh. A packet then only waits for higher channels, so no cycle of
      waiting packets (a deadlock) can form: the given `xy_acyclic` derives `Acyclic (dep Wd Ht)`
      from your proof.
  (b) Fully adaptive minimal routing may use any direction that moves toward `t` (`depA`). Prove its
      dependency graph on the 2 × 2 mesh is not `Acyclic`: some channel depends on itself.

BANNED: try?

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M331

/- MODEL: dimension-order (XY) routing on a 2D-mesh interconnect (a network-on-chip or a mesh
  supercomputer), reduced to this subset.
  · Nodes are points `(x, y) : Nat × Nat` of the `Wd × Ht` mesh. Channels are `Chan`: a source node
    and one of the four directions `Dir`. Each mesh link is two channels, one per direction.
  · Links join neighbours only, are reliable and carry packets in both directions; one channel per
    direction (no virtual channels). No crashes, no losses.
  · XY routing: a packet moves in X until its column matches the destination's, THEN in Y, and never
    turns from Y back to X. Adaptive minimal routing: a packet may take ANY direction that moves it
    closer to its destination.
  · A packet holding channel `c` that requests `c'` next makes `c'` a dependency of `c`; that is
    the channel dependency graph (CDG) of Dally and Seitz. Destinations lie in the mesh.
  · The model is static: no steps are run. The only freedom is the numbering `rank` in (a) and the
    cycle you exhibit in (b).
-/

-- BEGIN SPEC
-- The four directions of a 2D mesh: `E` is x + 1, `W` is x - 1, `N` is y + 1, `S` is y - 1.
inductive Dir where
  | E | W | N | S
  deriving Repr

-- A channel: the directed link that leaves node `src` in direction `dir`.
structure Chan where
  src : Nat × Nat
  dir : Dir
  deriving Repr

-- The node a channel leads to.
def head (c : Chan) : Nat × Nat :=
  match c.dir with
  | .E => (c.src.1 + 1, c.src.2)
  | .W => (c.src.1 - 1, c.src.2)
  | .N => (c.src.1, c.src.2 + 1)
  | .S => (c.src.1, c.src.2 - 1)

-- Both ends of the channel lie in the `Wd × Ht` mesh (so `W` and `S` never start at 0).
def inMesh (Wd Ht : Nat) (c : Chan) : Prop :=
  c.src.1 < Wd ∧ c.src.2 < Ht ∧
    match c.dir with
    | .E => c.src.1 + 1 < Wd
    | .W => 0 < c.src.1
    | .N => c.src.2 + 1 < Ht
    | .S => 0 < c.src.2

-- XY (dimension-order) routing: the direction a packet at `u` bound for `t` takes next.
def route (u t : Nat × Nat) : Option Dir :=
  if u.1 < t.1 then some .E
  else if t.1 < u.1 then some .W
  else if u.2 < t.2 then some .N
  else if t.2 < u.2 then some .S
  else none

-- The XY channel dependency graph of the mesh: a packet bound for `t` arrives on `c` and requests
-- `c'`, which leaves the node where `c` ends.
def dep (Wd Ht : Nat) (c c' : Chan) : Prop :=
  inMesh Wd Ht c ∧ inMesh Wd Ht c' ∧ c'.src = head c ∧
    ∃ t : Nat × Nat, t.1 < Wd ∧ t.2 < Ht ∧
      route c.src t = some c.dir ∧ route (head c) t = some c'.dir

-- Direction `d` moves a packet at `u` closer to `t`.
def productive (u t : Nat × Nat) (d : Dir) : Prop :=
  match d with
  | .E => u.1 < t.1
  | .W => t.1 < u.1
  | .N => u.2 < t.2
  | .S => t.2 < u.2

-- The CDG of fully adaptive minimal routing: both channels are productive toward the destination.
def depA (Wd Ht : Nat) (c c' : Chan) : Prop :=
  inMesh Wd Ht c ∧ inMesh Wd Ht c' ∧ c'.src = head c ∧
    ∃ t : Nat × Nat, t.1 < Wd ∧ t.2 < Ht ∧
      productive c.src t c.dir ∧ productive (head c) t c'.dir

-- A channel dependency graph is acyclic when no channel depends on itself through a chain of one or
-- more dependencies.
def Acyclic {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ Relation.TransGen r c c
-- END SPEC

/- DESIGN TEST (given; not part of the spec, change it freely). `xyTurns Wd Ht` lists every pair
  `(c, c')` with `dep Wd Ht c c'`: for each node `u` and destination `t` of the mesh, the channel `c`
  the packet takes at `u` and the channel `c'` it takes next. Used in the SKELETON of
  `xy_rank_increases`. -/
def xyTurns (Wd Ht : Nat) : List (Chan × Chan) :=
  (List.range Wd).flatMap fun x => (List.range Ht).flatMap fun y =>
    (List.range Wd).flatMap fun tx => (List.range Ht).flatMap fun ty =>
      match route (x, y) (tx, ty) with
      | none => []
      | some d =>
        match route (head ⟨(x, y), d⟩) (tx, ty) with
        | none => []
        | some d' => [(⟨(x, y), d⟩, ⟨head ⟨(x, y), d⟩, d'⟩)]

/- SKELETON · rank (definition body)
  1. Along one XY route the directions come in a fixed order: some E's or some W's, then
     some N's or some S's. The route never turns from Y back to X, and never reverses.
  2. Write what that asks of `rank` as inequalities between neighbours first: the E channel
     leaving (x + 1, y) against the one leaving (x, y); the W channel leaving (x - 1, y)
     against the one leaving (x, y); the same for N and S in y; and every N or S channel
     against every E or W channel of the mesh.
  3. Then a closed form: one formula per direction, in `c.src.1`, `c.src.2`, `Wd`, `Ht`:  R1
     W and S count DOWN, and `Nat` subtraction stops at 0: subtract from a bound
     that the mesh guarantees:                                                           R2
-/
-- BEGIN SPEC
def rank (Wd Ht : Nat) (c : Chan) : Nat :=
-- END SPEC
  -- WHY: W and S count down from the far edge; `Wd - x` really counts down only because the mesh gives x < Wd.
  -- Every X rank is at most `Wd - 1` (W needs 0 < x), so N and S starting at `Wd` lie above all of them.
  match c.dir with
  | .E => c.src.1
  | .W => Wd - c.src.1
  | .N => Wd + c.src.2
  | .S => Wd + Ht - c.src.2

/- SKELETON · xy_rank_increases
  The two spec theorems end in `:=`, and the hole is the `sorry` on the line after `-- END SPEC`:
  replace it with `by` and indented tactics. Without `by`, Lean reads the first tactic as a term:
  `obtain ⟨…⟩ := h` gives "Unknown identifier `obtain`".
  1. Test the design before proving it: `#eval` the dependencies of the 4 × 3 mesh at which
     your rank does not increase,
       (xyTurns 4 3).filter fun p => !(rank 4 3 p.1 < rank 4 3 p.2)
     A correct rank prints `[]`; anything else is a bad pair (c, c'):                    R3
  2. Take `h` apart into its eight pieces, the destination `t` among them. `grind` could
     unfold `dep` itself (with `dep` in its list), but this puts `t` and the two `route`
     facts in the infoview, which is what you read when `grind` fails:                   R4
     checkpoint   h1 : route c.src t = some c.dir
  3. One `grind` with every definition it has to look inside: `route`, `head`, `rank`,
     and `inMesh`, whose bounds the W and S cases need (R2):                              R5
-/
-- BEGIN SPEC
theorem xy_rank_increases (Wd Ht : Nat) (c c' : Chan) (h : dep Wd Ht c c') :
    rank Wd Ht c < rank Wd Ht c' :=
-- END SPEC
  by
    obtain ⟨hc, hc', hs, t, ht1, ht2, h1, h2⟩ := h
    -- WHY: without `inMesh` in the list, grind cannot bound `Wd - x` and `Wd + Ht - y`.
    grind [route, head, inMesh, rank]

/- GIVEN (not part of the spec; nothing to do here). A numbering that increases along every
  dependency rules out a cycle: along a chain from `c` back to `c` the rank would grow strictly,
  so `rank c < rank c`. This is the step from (a) to `Acyclic`, the property (b) refutes for
  adaptive routing. -/
theorem xy_acyclic (Wd Ht : Nat) : Acyclic (dep Wd Ht) := by
  have hlt : ∀ a b, Relation.TransGen (dep Wd Ht) a b → rank Wd Ht a < rank Wd Ht b := by
    intro a b hab
    induction hab with
    | single h => exact xy_rank_increases Wd Ht _ _ h
    | tail _ h ih => exact Nat.lt_trans ih (xy_rank_increases Wd Ht _ _ h)
  intro c hc
  exact Nat.lt_irrefl _ (hlt c c hc)

/- SKELETON · adaptive_cdg_cyclic
  1. On paper: XY forbids the turns from Y to X (N or S, then E or W). Adaptive routing
     allows them, so look for four channels around the 2 × 2 mesh, one per corner, each
     hop a turn. For every hop, find a destination `t` in the mesh that both of its
     channels move closer to.
  2. Assume `h : Acyclic (depA 2 2)` and use it at the first channel of your cycle,
     written as a structure value:                                                       R6
     checkpoint   ⊢ Relation.TransGen (depA 2 2) { src := (0, 0), dir := Dir.E } { src := (0, 0), dir := Dir.E }
     (if your cycle starts at E from (0, 0))
  3. Peel the hops off the end of the cycle, naming the channel before each one and
     leaving the hop itself as a goal; the first hop is a chain of one step:             R7, R8
     checkpoint   four goals `depA 2 2 c c'`, one per hop, in the order of the cycle
  4. Each hop: give the source equation and the destination `t`, leave the rest:        R9
     then evaluate the mesh bounds and the two `productive` facts:                       R10
-/
-- BEGIN SPEC
theorem adaptive_cdg_cyclic : ¬ Acyclic (depA 2 2) :=
-- END SPEC
  by
    intro h
    apply h ⟨(0, 0), .E⟩
    -- WHY: name the channel before each hop; `tail` cannot guess it from the goal.
    refine Relation.TransGen.tail (b := ⟨(0, 1), .S⟩) ?_ ?_
    refine Relation.TransGen.tail (b := ⟨(1, 1), .W⟩) ?_ ?_
    refine Relation.TransGen.tail (b := ⟨(1, 0), .N⟩) ?_ ?_
    refine Relation.TransGen.single ?_
    · refine ⟨?_, ?_, rfl, (1, 1), ?_⟩ <;> simp [inMesh, productive, head]
    · refine ⟨?_, ?_, rfl, (0, 1), ?_⟩ <;> simp [inMesh, productive, head]
    · refine ⟨?_, ?_, rfl, (0, 0), ?_⟩ <;> simp [inMesh, productive, head]
    · refine ⟨?_, ?_, rfl, (1, 0), ?_⟩ <;> simp [inMesh, productive, head]

end M331

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) Along an X run the E rank must grow with x and the W rank must shrink with x, and every
    Y channel must outrank every X channel. Run the `#eval` test (R3) on each try. (b) A cycle needs
    a turn from Y to X: E → N → W → S closes a square.
H2. (a) `rank Wd Ht c := match c.dir with …` (R1): E is `x`, W is `Wd - x`, and the N and S ranks
    start above every X rank; the largest X rank is `Wd - 1` (W from x = 1). The proof is `obtain`
    (R4) then `grind [route, head, inMesh, rank]` (R5).
    (b) The cycle E from (0, 0), N from (1, 0), W from (1, 1), S from (0, 1), back to E from (0, 0).
    Peel it with `refine Relation.TransGen.tail (b := ⟨(0, 1), .S⟩) ?_ ?_` (R7).
H3. (a) `| .E => c.src.1 | .W => Wd - c.src.1 | .N => Wd + c.src.2 | .S => Wd + Ht - c.src.2`.
    (b) The destinations of the four hops, in cycle order, are (1, 1), (0, 1), (0, 0), (1, 0). Each
    hop: `refine ⟨?_, ?_, rfl, t, ?_⟩ <;> simp [inMesh, productive, head]`, with that hop's `t`
    from the list above (R9, R10).
-/
