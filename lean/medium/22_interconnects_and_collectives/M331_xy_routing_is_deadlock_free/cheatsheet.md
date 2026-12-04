# M331 · XY routing on a mesh admits a channel numbering; adaptive minimal routing does not: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `inductive`, `structure`, `def`, `match`,
`if … then … else`, `intro`, `apply`, `exact`, `simp`, `omega`. The channel dependency graph and
`Relation.TransGen` from the topic warm-up E173. **New here:** channels as a structure over an
inductive type of directions, a numbering you design and test with `#eval`, `obtain`, `grind` with
definitions to unfold, and proving a nested `∧`/`∃` about concrete values.

**Deadlock and the Dally–Seitz numbering.** In a wormhole or virtual-cut-through network a packet
holds the channel it arrived on while it waits for the next one. If packets wait for each other in a
cycle, none of them ever moves: a deadlock. The channel dependency graph (CDG) has an edge `c → c'`
when some packet routed over `c` requests `c'` next. Dally and Seitz: if the CDG has no cycle, the
routing cannot deadlock. A cycle is ruled out by a numbering `rank` of the channels that strictly
increases along every edge, because a cycle would return to a channel with a higher rank than its own.

**XY routing** (dimension-order routing) on a 2D mesh moves a packet east or west until its column
matches the destination's, then north or south. A packet never turns from a Y channel back to an X
channel. That turn restriction is what makes a numbering possible. Fully adaptive minimal routing
allows every direction that brings the packet closer, Y-to-X turns included, and its CDG has cycles.

## How to read an entry

Each entry is one tactic, one command or one piece of syntax. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{C : Type}` is any type, `(A B : Prop)` are any statements.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's objects are a lift, not the mesh: `Ride` has a `floor : Nat` and a `move : Move` (`up` or
`down`), `next u m` is the floor a move leads to, `pick u t` is the move a passenger at floor `u`
bound for floor `t` makes, and `inBuilding n r` says the ride stays on floors `0, …, n - 1`.

## Reading the goals

| You see | It means |
|---|---|
| `Nat × Nat` | a mesh node `(x, y)`; `u.1` and `u.2` (printed `u.fst`, `u.snd`) are its column and row |
| `Dir.E`, `.E` | the direction east (x + 1); `.E` is short for `Dir.E` when Lean knows the type is `Dir` |
| `{ src := (0, 0), dir := Dir.E }` | the channel `⟨(0, 0), .E⟩`: the link leaving node (0, 0) eastward |
| `c.src`, `c.dir` | the source node and the direction of channel `c` |
| `head c` | the node channel `c` leads to |
| `Option Dir`, `some .N`, `none` | `route` returns a direction, or `none` once the packet has arrived |
| `inMesh Wd Ht c` | both ends of `c` lie in the mesh: `c.src.1 < Wd`, `c.src.2 < Ht`, and the step stays inside |
| `dep Wd Ht c c'` | the XY CDG: some packet bound for a node `t` of the mesh takes `c` and then `c'` |
| `productive u t d` | moving in direction `d` from `u` brings the packet closer to `t` |
| `depA Wd Ht c c'` | the adaptive CDG: `c` and then `c'` are both productive toward some `t` |
| `Relation.TransGen r a b` | a chain of one or more `r`-steps leads from `a` to `b` (E173) |
| `Acyclic r` | `∀ c, ¬ Relation.TransGen r c c`: no channel depends on itself |
| `case refine_1.refine_2` | the name of one goal made by `refine`; it plays no role |

---

## Part 1 · `rank` (definition body)

You write a function `Chan → Nat`, with the mesh size `Wd`, `Ht` as parameters. It must strictly increase
along every XY dependency, which part 2 proves. Along one XY route the directions come as E's or W's,
then N's or S's. So: the E rank grows with x, the W rank grows as x shrinks, the N rank grows with y,
the S rank grows as y shrinks, and every Y channel sits above every X channel.

**R1 · a definition by `match` on a field** gives one formula per constructor:
`match c.dir with | .E => … | .W => … | .N => … | .S => …`. To evaluate it on a value, `simp [name]`
changes the **goal**. `⟨6, .down⟩` is a structure value written by its fields in order. The guide's
`fare` has `up` ↦ `2 * floor` and `down` ↦ `floor + 7`. Placeholders: `(P : Nat → Prop)`.

| Before | After `simp [fare]` |
|---|---|
| `⊢ P (fare { floor := 6, move := Move.down })` | `⊢ P 13` |

**R2 · `Nat` subtraction stops at 0.** `3 - 5` is `0` in `Nat`, and `simp` evaluates it, which changes the
**goal**. So `n - x` counts down as `x` grows only while `x ≤ n`. A rank that counts down subtracts from
a bound the mesh guarantees, and the proof must then have that bound as a hypothesis: `omega` **closes**
`n - (x + 1) < n - x` with `hx : x < n`, and fails without it. Placeholders: `(P : Nat → Prop)`,
`(n x : Nat)`.

| Before | After `simp` |
|---|---|
| `⊢ P (3 - 5)` | `⊢ P 0` |
| `hx : x < n ⊢ n - (x + 1) < n - x` | closed by `omega` |

**R3 · `#eval l.filter fun p => !(f p.1 < f p.2)`** changes no goal: Lean prints the pairs of `l` at which
`f` does not increase. `List.filter` keeps the elements where the test is `true`, `!` negates it, and the
`<` between two numbers is evaluated as a `Bool`. The guide prints `[(3, 1)]`. The exercise's `xyTurns 4 3`
lists every XY dependency `(c, c')` of the 4 × 3 mesh, one copy per destination, so a pair may print more
than once. A correct rank prints `[]`. A printed pair such as
`({ src := (2, 0), dir := M331.Dir.W }, { src := (1, 0), dir := M331.Dir.W })` names the two channels whose
ranks are in the wrong order. Test on a mesh that is not square, so that `Wd` and `Ht` cannot be mixed up.

---

## Part 2 · `xy_rank_increases`

Statement: for every mesh size and every XY dependency `dep Wd Ht c c'`, `rank Wd Ht c < rank Wd Ht c'`.
Remember to start the proof with `by` after `-- END SPEC`. The given `xy_acyclic` after it turns your
proof into `Acyclic (dep Wd Ht)`: a cycle would give `rank c < rank c`.

**R4 · `obtain ⟨ha, hb, t, ht⟩ := h`** changes the **context**: a hypothesis made of `∧` and `∃` is replaced by
its pieces, one name per conjunct, and two for an `∃` (the witness, then its property). The pattern
follows the shape of `h`: `dep` has three conjuncts, then `∃ t` with four more, so eight names. In the exercise
`grind` could also unfold `h` itself (with `dep` in its list); `obtain` puts the destination `t` and the two
`route` facts in the infoview, which is what you read when `grind` fails. Placeholders:
`(A B G : Prop) (Q : Nat → Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ ∃ t, Q t ⊢ G` | `ha : A, hb : B, t : Nat, ht : Q t ⊢ G` |

**R5 · `grind [d₁, d₂, …]`** **closes** the goal, or fails. It unfolds the listed definitions, splits every
`if` and `match` inside them into cases, and does linear arithmetic over `Nat` in each case. A definition
missing from the list is an unknown function to `grind`. In the guide, `grind [pick, next]` closes
`next u m ≠ u`, while `grind [pick]` and `grind [next]` both fail. In the exercise, `grind` needs
`route` (the cases of the turn), `head` (where `c` ends), `rank` (your formulas) and `inMesh` (the bounds
for R2): with any one missing it fails. Placeholders: `(u t : Nat) (m : Move)`.

| Before | After |
|---|---|
| `h : pick u t = some m ⊢ next u m ≠ u` | closed by `grind [pick, next]` |

When `grind` fails it prints a long list of facts and the case it could not close, for example a case
with two W channels. With the four names in the list, that means the rank is wrong at that turn: go back
to the `#eval` test (R3). If R3 prints `[]` and `grind` still fails, look for a fixed number in the rank
where `Wd` or `Ht` belongs: R3 tests one mesh size, the theorem covers them all.

### Worked combination (W1, on objects that are not the exercise's)

**W1: a numbering for up-rides.** `upNext r r'`: a passenger bound for `t` rides `r` up, then takes `r'`
from the next floor. The R1 `fare` grows along it. The `#eval` test (R3) prints `[]`, then R4 and R5:

```lean-goal
⊢ fare r < fare r'
```

`obtain ⟨hm, hf, t, h1, h2⟩ := h` leaves the same goal with `h1 : pick r.floor t = some r.move` and
`h2 : pick r'.floor t = some r'.move` in the context, and `grind [pick, fare]` closes it.

---

## Part 3 · `adaptive_cdg_cyclic`

Statement: `¬ Acyclic (depA 2 2)`: in the adaptive CDG of the 2 × 2 mesh some channel depends on itself.
You exhibit the cycle. Each hop is a turn, so look at which turns XY forbids: N or S followed by E or W.

**R6 · `intro h`, then `apply h ⟨6, .down⟩`** changes the **context and the goal**. `¬ Q` means `Q → False`,
also when `Q` is a defined name such as `Acyclic r`, so `intro h` adds `h` and leaves `False`. `h` says no
value has the property, so `apply h v` leaves the property at the value `v` you choose. Placeholders:
`(P : Ride → Prop)`.

| Before | After `intro h` | After `apply h ⟨6, .down⟩` |
|---|---|---|
| `⊢ ¬∀ (r : Ride), ¬P r` | `h : ∀ (r : Ride), ¬P r ⊢ False` | `⊢ P { floor := 6, move := Move.down }` |

**R7 · `refine Relation.TransGen.tail (b := m) ?_ ?_`** changes the **goal list**: a chain to `c` becomes a
chain to `m` and the last hop `r m c`, as two goals in that order. Name the channel `m` before the hop:
nothing in the goal fixes it. Placeholders: `{C : Type} (r : C → C → Prop) (a m c : C)`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a c` | `⊢ Relation.TransGen r a m`, `⊢ r m c` |

**R8 · `refine Relation.TransGen.single ?_`** changes the **goal**: a chain of one step becomes that step.
Placeholders: `{C : Type} (r : C → C → Prop) (a b : C)`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a b` | `⊢ r a b` |

After R7 three times and R8 once, the goal list is the four hops of the cycle, first hop first.

**R9 · `refine ⟨?_, rfl, t, ?_⟩`** changes the **goal list**: one anonymous constructor fills a nested `∧`
and `∃` at once. `rfl` proves a part that holds by computation, such as `next 3 .up = 4` or
`c'.src = head c` for concrete channels. A value in the position of an `∃` is its witness. Each `?_`
becomes a goal. A hop of `depA` has the shape `_ ∧ _ ∧ _ = _ ∧ ∃ t, _`, so it takes five components.
Placeholders: `(A : Prop) (Q : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ next 3 Move.up = 4 ∧ ∃ t, Q t` | `⊢ A`, `⊢ Q 5` |

**R10 · `simp [inBuilding, pick]`** **closes** a fact about concrete values: it unfolds the names, evaluates
the `match`, the `if`, pair projections such as `(4, 1).fst`, and the numerals. `decide` fails on the
same goal ("failed to synthesize Decidable"): a defined `Prop` such as `inBuilding` or `inMesh` has no
`Decidable` instance. After R9 on a hop, the goals left are the two `inMesh` facts and the destination's
bounds with the two `productive` facts: give `simp` the three definitions they mention, `inMesh`,
`productive` and `head`, with `<;>` so it runs on all of them.

| Before | After |
|---|---|
| `⊢ inBuilding 5 { floor := (4, 1).fst, move := Move.down } ∧ pick 3 0 = some Move.down` | closed by `simp [inBuilding, pick]` |

### Worked combination (W2, on objects that are not the exercise's)

**W2: a two-hop cycle of rides.** `bounce r r'`: `r` stays in a 2-floor building, `r'` leaves where `r`
arrives, and some passenger bound for a floor `t < 2` is sent on `r'`. R6 at `⟨0, .up⟩`, then R7 with
`(b := ⟨1, .down⟩)` and R8 leave the two hops:

```lean-goal
⊢ bounce { floor := 0, move := Move.up } { floor := 1, move := Move.down }
⊢ bounce { floor := 1, move := Move.down } { floor := 0, move := Move.up }
```

Each is closed by R9 with its own `t` (0, then 1) and R10: `refine ⟨?_, rfl, 0, ?_⟩ <;> simp [inBuilding, pick]`.

---

## Traps

- The spec theorems end in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics. Without `by`, `obtain ⟨…⟩ := h` gives "Unknown identifier `obtain`".
- A rank can be right along every straight run and still wrong at the turns. With the N and S ranks
  `y` and `Ht - y`, the `#eval` test prints X → Y pairs such as
  `({ src := (0, 0), dir := M331.Dir.E }, { src := (1, 0), dir := M331.Dir.N })`: every Y channel must
  rank above every X channel. With the W rank `x`, it prints W → W pairs: W counts down (R2).
- Write the bounds as `Wd` and `Ht`, never as a literal. A rank with `100` in place of `Wd` (W is
  `100 - x`, N is `101 + y`) passes the `#eval` test on the 4 × 3 mesh, but the theorem covers every
  mesh size, and that rank is wrong on a mesh 102 wide.
- `try?` is banned: it finds the `grind` list for you, and choosing that list is what R5 teaches.
- `grind` without `inMesh` in its list fails even with a correct rank: it cannot bound `Wd - x` (R2, R5).
- `decide` cannot prove `inMesh 2 2 c` or a hop: `inMesh`, `productive` and `depA` have no `Decidable`
  instance. Use `simp` with their names (R10).
- `refine Relation.TransGen.tail ?_ ?_` without `(b := …)` fails: "don't know how to synthesize implicit
  argument `b`". Nothing in the goal says which channel comes before the hop. Name it (R7).
- A hop's destination must lie in the mesh (`t.1 < 2`, `t.2 < 2`) and both channels must move toward it.
  With a wrong `t`, `simp` stops at `⊢ False` ("unsolved goals"): pick another destination.
- `t1 ; t2` runs `t2` on the first goal only. After `refine ⟨?_, ?_, rfl, t, ?_⟩`, use `<;>` or `all_goals`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one formula per direction | `match c.dir with \| .E => … \| .W => … \| .N => … \| .S => …` | R1 |
| count down in `Nat` | subtract from a bound the mesh guarantees | R2 |
| test a numbering | `#eval (xyTurns 4 3).filter fun p => !(rank 4 3 p.1 < rank 4 3 p.2)` | R3 |
| take `∧` / `∃` apart | `obtain ⟨h₁, h₂, t, ht⟩ := h` | R4 |
| finish by cases and arithmetic | `grind [every definition involved]` | R5 |
| refute `Acyclic` | `intro h`, `apply h ⟨(x, y), .D⟩` | R6 |
| peel the last hop | `refine Relation.TransGen.tail (b := m) ?_ ?_` | R7 |
| the first hop | `refine Relation.TransGen.single ?_` | R8 |
| fill `∧`, `=`, `∃` with holes | `refine ⟨?_, ?_, rfl, t, ?_⟩` | R9 |
| concrete facts about defined `Prop`s | `simp [names]` (not `decide`) | R10 |
| see the state | infoview | |
