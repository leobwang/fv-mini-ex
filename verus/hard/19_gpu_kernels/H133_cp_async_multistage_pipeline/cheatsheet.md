# H133 · Three-stage cp.async pipeline is safe: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 is
`r1_inv` with its step lemma `r1_step`, R2 is `r2_inv` with `r2_step`, R3 is `r3_inv` with
`r3_step`), and entry **W1** is `w1_inv` with `w1_step`. Toggle its step, save, and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match`, `Seq` with `update`, structs and enums. From H078 (TLB shootdown): a state machine as a
step relation with a `Step` enum of labels, struct update syntax `S { f: e, ..s }`, writing an
inductive invariant yourself and strengthening it until the step lemma verifies, and a concrete
counterexample run.
**New here:** an invariant over a program counter, decoded by `/` and `%` by a literal; a
conjunct that holds only in some phases of the loop (a blocking guard's consequence); a ring
indexed by residue, described by a window forall whose trigger is the slot read; an environment
step that may fire between any two instructions.

**The model in one table** (all frozen in the spec; STAGES = `stages()` = 3):

| Name | Meaning |
|---|---|
| `Slot` | `Empty`, `InFlight(t)` (tile t's cp.async copy is issued, not landed), `Ready(t)` |
| `St.pc` | the program counter: how many instructions have run |
| `St.committed`, `St.completed` | cp.async groups committed (`cp.async.commit_group`) and landed so far; group g carries tile g, empty when g >= tiles |
| `St.consumed` | how many `Consume` instructions (MMAs) have run |
| `St.slots` | the 3 shared-memory stage buffers; tile t uses slot t % 3 |
| `instr(tiles, pc)` | the program: pc 0, 1: `Commit(0)`, `Commit(1)`; then pc = 2 + 3k + phase for k < tiles: phase 0 `Wait`, 1 `Consume(k)`, 2 `Commit(k + 2)`; after that `Done` |
| `Step::Run` | the instruction at pc: `Commit(t)` commits a group (and sets `slots[t % 3] = InFlight(t)` when t < tiles); `Wait` steps only when `committed - completed <= n`; `Consume(k)` counts one MMA |
| `Step::Complete` | the environment, at any time while a group is pending: group `completed` lands; for a real tile its slot becomes `Ready` |
| `safe(tiles, s)` | about the next instruction `instr(tiles, s.pc)`: if it is `Consume(k)`, `slots[k % 3] == Ready(k)` (read after write); if it is `Commit(t)` with 3 <= t < tiles, `t - 3 < consumed` (write after read) |

`n` is the `cp.async.wait_group` count: `pipeline_safe` is about `n = stages() - 2 = 1` (CUTLASS's
`cp_async_wait<Stages - 2>()`), `wait2_unsafe` about `n = 2`. Only the read-after-write half of
`safe` depends on `n`. The write-after-read half holds by program order in this one-block model,
whatever `n` is (`instr` runs `Consume(t - 3)` before `Commit(t)`), so it only makes you count
`consumed`. The real write-after-read hazard is between warps, guarded by the `__syncthreads`, and
one instruction stream cannot express it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H133` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `lemma_next_inv`'s `inv(tiles, t)` | some step, from some state your `inv` allows, reaches a state it does not | read the ✘ lines: they name the conjunct that broke. Ask which pre-state let it break, and add the conjunct that rules that state out |
| postcondition not satisfied on `lemma_inv_safe`'s `safe(tiles, s)`, ✘ on the `Consume` arm | `inv` does not say which tile a slot holds, or not strongly enough to pin it to `Ready(k)` | the slots conjunct (R3, W1), and the counters it relies on |
| the same, ✘ `k - stages() < old(s).consumed` | `inv` does not tie `consumed` to `pc` | a counter as a function of `pc` (R1) |
| precondition not satisfied at a lemma call, ✘ `inv(tiles, tmp%)` | the caller does not know the lemma's `requires`; in an induction, the call at `k - 1` is missing | the call that supplies it, before this one (R4) |
| assertion failed on an `assert forall … by` | the block does not prove the body for an arbitrary `i` | call the per-position lemma inside the block (R5) |
| postcondition not satisfied on the forall over positions of `wait2_unsafe` | some state is not what its step builds; the ✘ names the field | rebuild that state from the one before with the step's own expression (R6) |
| postcondition not satisfied on `!safe(3, r.0.last())` | the last state is still safe | follow `instr` one step further |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts |

In the trees Verus writes `s.slots[g % 3]` as `s.slots.index(g % 3)`, a parameter `t` as `old(t)`,
a value it already computed (the argument of a call) as `tmp%`, and an enum test as
`… is Ready`.

---

## Part 1 · `inv` (with the milestones `lemma_init_inv`, `lemma_next_inv`, `lemma_inv_safe`)

Statement: write `inv(tiles, s)` so that `init(s) ==> inv(tiles, s)`,
`inv(tiles, s) && next(tiles, stages() - 2, s, t, st) ==> inv(tiles, t)` and
`inv(tiles, s) ==> safe(tiles, s)` all verify. With the right `inv`, Verus proves all three with
empty bodies, so the whole work of this part is choosing the conjuncts.

### The program counter

**R1 · `/` and `%` by a literal** change the **context** for free: the verifier knows
`x == 2 * (x / 2) + x % 2` and `0 <= x % 2 < 2` by itself, so a program counter decodes into an
iteration (`pc / 2`) and a phase (`pc % 2`) with no lemma, also with an offset. A counter written
as a function of `pc` says how many of each instruction have run, which is what the step lemma
and the safety property need. Placeholders: `Metro`, a program alternating Tick (even pc) and
Tock (odd pc).

| Experiment | Verifier |
|---|---|
| off R1 `&&& s.ticks == (s.pc + 1) / 2` | ✗ postcondition `t.pc % 2 == 1 ==> t.ticks == t.tocks + 1,` · ✘ `old(t).ticks == old(t).tocks + 1` |
| off R1 `&&& s.tocks == s.pc / 2` | ✗ postcondition `t.pc % 2 == 1 ==> t.ticks == t.tocks + 1,` · ✘ `old(t).ticks == old(t).tocks + 1` |
| probe `assert(s.pc >= 1 ==> (s.pc - 1) / 2 + 1 == (s.pc + 1) / 2);` | ✓ known |
| probe `assert(s.pc == 2 * (s.pc / 2) + s.pc % 2);` | ✓ known |

With a divisor that is a variable none of this is automatic (ANNOTATION_EFFECTS, "`/` and `%` by
a literal vs by a variable"); here every divisor is the literal 3.

**R2 · a phase conjunct** `pc % 2 == 1 ==> inside <= 1` changes the **goal list**. A blocking
guard is a fact at one step only. The step that needs it comes later, and the environment may
step in between. Only the invariant carries the guard's consequence across, so the conjunct holds
exactly in the phases from the guard up to its use, and the environment's step must keep it
(here Leave only lowers `inside`). Placeholders: `Gate`, a door whose program alternates Check
(a guard: at most `cap` inside) and Admit, with Leave as the environment.

| Experiment | Verifier |
|---|---|
| off R2 `&&& s.pc % 2 == 1 ==> s.inside <= 1` | ✗ postcondition `r2_inv(t),` · ✘ `roomy(old(t))` |
| probe `assert(st is Run && s.pc % 2 == 0 ==> t.inside <= 1);` | ✓ known |

The ✘ names `roomy`, the conjunct that broke, not the missing one: an Admit from a state with 2
inside, which `roomy` alone allows and no run reaches.

### The ring

**R3 · a ring window forall** `forall|e: int| lo <= e < n && n <= e + 4 ==> #[trigger] ring[e % 4] == e`
changes the **context**: it says which entry each cell holds. The trigger may be the cell read
itself (`%` by a literal is allowed inside a trigger), so the forall fires wherever a proof reads
a cell. Only the last 4 entries are still in the ring, so the window bound `n <= e + 4` is the
step. Placeholders: `Log`, entry e in cell e % 4 of a ring of 4.

| Experiment | Verifier |
|---|---|
| off R3 `&& s.n <= e + 4` | ✗ postcondition `r3_inv(t),` · ✘ `old(t).ring.index(e % 4) == e` |
| probe `assert(t.ring[s.n % 4] == s.n);` | ✓ known |
| probe `assert(s.n >= 4 ==> t.ring[(s.n - 4) % 4] != s.n - 4);` | ✓ known |

The second probe is why the bound is needed: after appending entry `n`, entry `n - 4` is gone.

### Worked combination

**W1 · R3 + an environment step:** a write-ahead log `Wal` in the same ring, whose cells are
`Dirty` until a background flusher (the environment) writes them out, oldest first. The window
forall now says `Clean` or `Dirty` by whether the entry is flushed. Flush writes cell
`flushed % 4`, which is right only while entry `flushed` is still in the window, and the bound
`n - flushed <= 4` says so. Append's guard gives it at Append; only the invariant gives it at
Flush.

| Experiment | Verifier |
|---|---|
| off W1 `&&& s.cells.len() == 4` | ✗ postcondition `w1_inv(t),` · ✗ postcondition `st is Append ==> t.cells[s.n % 4] == Cell::Dirty(s.n),` |
| off W1 `&&& s.n - s.flushed <= 4` | ✗ postcondition `w1_inv(t),` · ✘ `if e < old(t).flushed { Clean(e) } else { Dirty(e) } is Clean` |

**In the exercise.** Start with the shape and the counters and run. Each failure under
`lemma_next_inv` names the conjunct a step broke; each failure under `lemma_inv_safe` names what
`safe` needs that `inv` does not say. You need R1's decoding (with an offset of 2 for the
prologue and 3 instructions per iteration), R2's phase conjunct for the Wait guard, and W1's
shape of slot conjunct, with a window and a payload of your own. The cheatsheet does not say the
formulas: that is the exercise.

## Part 2 · `pipeline_safe` (with the milestone `lemma_inv_upto`)

Statement: with `wait_group(stages() - 2)`, every state of every run is safe.

### Induction over a run

**R4 · a recursive proof fn with `decreases k`** is induction over the positions of a run. The
call at `k - 1` puts the invariant at `tr[k - 1]` into the **context**; the step lemma carries it
to `tr[k]`. The run's forall is triggered on `steps[i]`, and the step lemma's call mentions
`steps[k - 1]`, which fires it. `k == 0` needs nothing when Verus can unfold the invariant at the
initial state by itself. Placeholders: `Gate` runs `gate_run(1, tr, steps)`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_upto(tr, steps, k - 1);` | ✗ precondition `r2_step(tr[k - 1], tr[k], steps[k - 1]);` · ✘ `r2_inv(tmp%)` |
| off R4 `r2_step(tr[k - 1], tr[k], steps[k - 1]);` | ✗ postcondition `r2_inv(tr[k]),` · ✘ `roomy(old(tr).index(old(k)))` |

**R5 · `assert forall|i: int| R(i) implies Q(i) by { lemma(i); }`** changes the **context**: a
lemma about one position becomes a fact about every position. Inside the block `i` is arbitrary
and `R(i)` is known. Placeholders: the same runs.

| Experiment | Verifier |
|---|---|
| off R5 `r4_upto(tr, steps, i);` | ✗ assertion `assert forall\|i: int\| 0 <= i < tr.len() implies roomy(#[trigger] tr[i]) by {` |

The exercise has the same two pieces, with `inv`, `lemma_next_inv` and `safe` in place of `r2_inv`,
`r2_step` and `roomy`. Calling `lemma_inv_safe` in the block as well is optional once `inv` is
right, and keeps a too-weak `inv`'s error in `lemma_inv_safe`.

## Part 3 · `wait2_unsafe`

Statement: with `wait_group(2)`, return a run for `tiles = 3` whose last state is not safe.

### A concrete run

**R6 · a concrete run** names each state with `let`, built from the one before exactly as the
step builds it. Struct update syntax `Gate { pc: s1.pc + 1, ..s1 }` copies every field not listed.
Return `seq![…]` literals: the verifier reads a literal entry by entry, so the run's forall over
positions and the last state's property need no help (it changes nothing in the **goal list**).
A state that is not what its step builds is caught. Placeholders: a `Gate` run with cap 2 that
lets a third person in.

| Experiment | Verifier |
|---|---|
| probe `assert(gate_next(2, s4, s5, GateStep::Run));` | ✓ known |
| probe `assert(gate_next(1, s4, s5, GateStep::Run));` | ✗ assertion `assert(gate_next(1, s4, s5, GateStep::Run));` · ✘ `s4.inside <= 1` |

The exercise's run is shorter: plan it on paper by following `instr` from pc 0.

## Traps

- **`safe` is not inductive.** `lemma_next_inv` fails with `inv = safe`, even though every
  reachable state is safe. Do not try to prove the step lemma with asserts; strengthen `inv`.
- **The ✘ tree names the conjunct that broke, not the one that is missing** (R2). Ask which
  pre-state, allowed by your `inv`, let the step break it.
- **The prologue is not the loop.** pcs 0 and 1 are the two Commits before the first Wait; the
  `/ 3` and `% 3` decoding applies from pc 2 on.
- **The in-flight bound depends on the phase** (R2). A flat bound for every phase is either false
  or too weak: the Consume and the Commit that follow the Wait both need the lower one.
- **Empty groups.** From group `tiles` on, a Commit or a Complete leaves `slots` alone, so the
  slots conjunct is about real tiles only.
- **The window** (R3). A slot holds only the newest tile of its residue; without the window
  bound the slots conjunct claims an overwritten tile is still there.
- **`Seq` lengths are not free.** `init` fixes `slots` at length 3, but `inv` must say so, or
  `Seq::update` in Commit and Complete tells nothing.
- **Why the run has labels.** `next` takes the label as an argument, so a run that carries its
  labels names the step at every position. Without them the run's forall would have to say
  `exists|st| next(…, st)`, and every use would need a `choose` to get the label back. The
  forall is triggered on `steps[i]`, and the step lemma's call mentions `steps[k - 1]`, which
  fires it (R4).
- **Each state of the counterexample must be exactly what its step builds** (R6). Build it from
  the previous state with the same expression as `next`, not a literal you computed by hand.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a counter as a function of the program counter | `&&& s.ticks == (s.pc + 1) / 2` | R1 |
| decode iteration and phase after a prologue of length p, loop of length m | `(s.pc - p) / m`, `(s.pc - p) % m` (literals: no lemma) | R1 |
| carry a guard's consequence to the step that needs it | `&&& s.pc % 2 == 1 ==> s.inside <= 1` | R2 |
| which entry each ring cell holds | `forall\|e: int\| 0 <= e < s.n && s.n <= e + 4 ==> #[trigger] s.ring[e % 4] == e` | R3 |
| a cell state that depends on progress | `… == if e < s.flushed { Cell::Clean(e) } else { Cell::Dirty(e) }` | W1 |
| an environment step writes the oldest cell | `&&& s.n - s.flushed <= 4` keeps it in the window | W1 |
| `Seq::update` must say something | `&&& s.cells.len() == 4` | W1 |
| induction over a run | `if k > 0 { lemma(tr, steps, k - 1); step_lemma(tr[k - 1], tr[k], steps[k - 1]); }` with `decreases k` | R4 |
| a fact at every position | `assert forall\|i: int\| 0 <= i < tr.len() implies P(tr[i]) by { lemma(tr, steps, i); }` | R5 |
| one state of a run | `let s1 = Gate { pc: s0.pc + 1, ..s0 };` | R6 |
| a whole run | `(seq![s0, s1, …], seq![GateStep::Run, …])` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
