# H077 · Pipelined datapath with forwarding refines the ISA: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1's step
sits in the spec fn `r1_chain`, its lemma is `r1_tick_keeps`). Toggle its step, save, and watch the
same errors appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn`, `requires`/`ensures`, structs, enums and `Option`
(`o is Some`, `o matches Some(x) ==> P(x)`), `spec fn`, `decreases` on a recursive proof fn. This
topic's clocked model: a frozen one-step spec fn and a run that applies it `k` times, the LAST step
outermost (M134, M138), and the RV32I register conventions of M143 (`reg`, `set_reg`, x0 reads 0).
**New here:** refinement by flushing (Burch and Dill's commuting diagram), with stutter steps; an
inductive invariant you write yourself, over `Option` fields; a one-cycle lemma that the solver
proves with no proof text; moving a step from the end of a run to its front.

**The model.** An ISA spec runs one instruction at a time. A pipeline overlaps them: in one cycle
of this one, the instruction in `memwb` writes back (WB), the one in `exmem` does its memory
access (MEM; only LW loads), the one in `idex` executes (EX), and the next one is fetched. A
**latch** is the register between two stages; an empty latch (`None`) is a **bubble**. An
instruction in EX may need a register that an older instruction, still in `exmem` or `memwb`, has
not written yet (a read-after-write **hazard**). The **bypass network** `fwd` hands EX that value
straight from the latch, the newest one first: `exmem`, then `memwb`, then `rf`. An LW's value
exists only after MEM, one cycle too late for the instruction right behind it (a **load-use
hazard**). Then the pipeline **stalls**: EX gets a bubble, `idex` and `fpc` stay, and one cycle
later `fwd` finds the loaded value in `memwb`.

**Refinement by flushing** (Burch and Dill, 1994) compares the two machines through an
abstraction function `flush`: the ISA state you get by finishing the instructions in flight. Here
it is frozen as ISA re-execution: start from the committed register file `rf` at the pc of the
oldest instruction in flight, and run the ISA once per full latch. The proof obligation is a
commuting diagram, cycle by cycle: either `flush(pipe_step(ps)) == isa_step(flush(ps))` (the
cycle did one instruction's worth of work), or `flush(pipe_step(ps)) == flush(ps)` (a **stutter**:
a stall, or a cycle with nothing left to fetch). Neither holds for every `ps`, only for states the
pipeline can reach, which is what your invariant `inv` describes. By induction, `n` cycles then
match as many ISA steps as instructions were fetched (`refines`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H077` checks that.
To try a SKELETON checkpoint, copy `problem.rs` or your solution and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with one `&&&` part of an invariant marked ✘ | the one-step lemma cannot give that part back for the NEW state | a part that part depends on is missing from the invariant (R1), or the part is stated against the wrong state |
| postcondition not satisfied on an `==` between two structs | the two sides are not known equal; the tree splits the `==` into one line per field, each ✘ | the lemma call that equates them (R3, R4), or the induction call |
| precondition not satisfied (at a lemma call), with `inv(..) ✘` or `good(..) ✘` in the tree | the caller does not know the invariant at that state | call the lemma that gives the invariant at the reached state first (R2, W1) |
| `datatype is opaque here` under a ✘ field line | the tree cannot split that field any further | read it as "these two values are not known equal" |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as nat` as `clip(nat, x)` (so `k + 1` on a nat shows as
`clip(nat, k + 1)`), `s[i]` as `s.index(i)`, `o->0` as `o.0`, and `old(a)` for a parameter `a` (a
proof fn's parameters never change, so `old(a)` is just `a`). `o matches Some(k) ==> P(k)` prints as
`o is Some && true ==>` with a `let k = o.0;` line, followed by `!(o is Some && true) ==> true` for
the other case. A spec fn such as `inv(..)` is expanded into its `&&&` parts, each with its own mark,
and its `let` lines are printed first.

---

## Part 1 · `inv`

Statement: none. `inv(p, dmem, ps)` is yours: what holds in every pipeline state reached from
`init(rf)`. It appears in no frozen line. The theorems speak about `pipe_run(p, dmem, init(rf), n)`,
and the provided check `inv_step` with the milestone `run_inv` turn your `inv` into a fact about
those states.

### An invariant over Option fields

**R1 · an invariant written as `&&&` parts, one `o matches Some(x) ==> P(x)` per Option field**,
changes the **goal** of a one-step lemma (`requires inv(l) ensures inv(step(l))`) into one goal per
part, each about the NEW state. The step function is not recursive, so the solver opens it and
splits its cases (each slot full or empty, input left or not) by itself: the lemma needs no proof
text, only parts that together say enough. When they do not, the ✔/✘ tree marks the part of the new
state that fails. A part can look redundant and still be what another part needs: the first slot's
part holds by itself, and it is there because the second slot gets the first slot's index, so the
second slot's part needs it.
`matches` is the right shape for a field that may be `None`: `o->0` of a `None` is an unknown value,
so a fact about it holds for no particular reason. A `let` at the top names a value that depends on
which slots are full, such as the index that comes right after a slot. Placeholders:
`l: Line`, slots `first` and `second` (`Option<nat>`), `after_second`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& l.first matches Some(k) ==> k + 1 == l.next` | ✗ postcondition `r1_chain(tick(xs, l))` · ✘ `clip(nat, k + 1) == after_second` |
| probe `assert(l.first->0 + 1 == l.next);` | ✗ unknown |

The probe fails because `first` may be `None`, where `first->0` is any number.

### The invariant of every reached state

**R2 · a lemma about every state reached from the start**, `good(ticks(start(t), n))`, changes the
**context** by induction on `n`: the call at `n - 1` gives `good` one tick earlier, and the one-tick
step is again the solver's case split (R1). The base, the empty line, needs nothing. A separate
one-step lemma called after the induction call is not needed by the solver, but when the invariant
is too weak, that lemma is where the failure is short to read. Placeholders: `xs: Seq<int>`,
`t: int`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_run_good(xs, t, (n - 1) as nat);` | ✗ postcondition `good(xs, ticks(xs, start(t), n))` · ✘ `ticks(old(xs), start(old(t)), old(n)).next <= old(xs).len()` · ✘ `clip(nat, k + 1) == after_second` |

In the exercise, `inv` has the two jobs that `r1_chain` and `good` have here, for three latches:
chain the in-flight pcs to `fpc`, and say what value each data latch holds. A value is stated
against the register-file state its stage saw when it computed the value. For each data latch,
work out which state that is, counting the writes `fwd` already handed to EX.

---

## Part 2 · `stutter`

Statement: for every `n` and every program with `wf(p)` and `rf` of 32 registers, if the state after
`n` cycles from `init(rf)` is stalled or has nothing left to fetch, one more cycle leaves `flush`
unchanged.

### Moving a step to the front of a run

**R3 · `adds(add(a), n) == adds(a, n + 1)`**, one step moved from the end of a run to its front,
changes the **context**. The run peels its LAST step (`adds(a, n) = add(adds(a, n - 1))`), so this
needs induction on `n`. In the base, `adds(a, 1)` unfolds to `add(adds(a, 0))`, and that inner call
stays folded until a line mentions it (default fuel 1). Placeholders: `a: Acc`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_shift(xs, a, (n - 1) as nat);` | ✗ postcondition `adds(xs, add(xs, a), n) == adds(xs, a, n + 1)` · ✘ `adds(old(xs), add(old(xs), old(a)), old(n)).total == adds(old(xs), old(a), clip(nat, old(n) + 1)).total` |
| off R3 `assert(adds(xs, a, 0) == a);` | ✗ postcondition `adds(xs, add(xs, a), n) == adds(xs, a, n + 1)` · ✘ `adds(old(xs), add(old(xs), old(a)), old(n)).i == adds(old(xs), old(a), clip(nat, old(n) + 1)).i` |

### Restarting the abstraction after the oldest item leaves

**R4 · restarting the view after the oldest input is added** changes the **context**. `view(l)` runs
the spec machine from `(total, front(l))` over `held(l)` inputs. R3 at that start state rewrites it
as `held(l) - 1` inputs from the state one step later, and that state is the line's own after the
add: `total + xs[front(l)]`, `front(l) + 1`. The invariant puts `front(l)` below `xs.len()`, so the
spec step really adds. Placeholders: `l: Line` with `second` full.

| Experiment | Verifier |
|---|---|
| probe `assert(front(l) < xs.len());` | ✓ known |
| off R4 `r3_shift(xs, Acc { total: l.total, i: front(l) }, (held(l) - 1) as nat);` | ✗ postcondition `view(xs, l) == adds(xs, Acc { total: l.total + xs[front(l) as int], i: front(l) + 1 },` · ✘ `view(old(xs), old(l)).total ==` |

### Worked combinations

**W2 · R2 + R4:** after the last input a tick changes nothing that `view` can see (stutter). R2 gives
`good` at the reached state; when `second` is full, R4 restarts `view` one input later, which is
where `view` of the next line starts. The line only drains.

| Experiment | Verifier |
|---|---|
| off W2 `r2_run_good(xs, t, n);` | ✗ precondition `good(xs, l)` · ✗ postcondition `view(xs, ticks(xs, start(t), n + 1)) == view(xs, ticks(xs, start(t), n))` · ✘ `good(xs, l)` · ✘ `l.next <= xs.len()` |
| off W2 `r4_retire(xs, l);` | ✗ postcondition `view(xs, ticks(xs, start(t), n + 1)) == view(xs, ticks(xs, start(t), n))` · ✘ `view(old(xs), ticks(old(xs), start(old(t)), clip(nat, old(n) + 1))).total ==` |

The exercise's `stutter` has W2's shape: `flush` is `view`, `memwb` is `second`, `wb_rf` and
`oldest(ps) + 1` are the state one add later. A stall also only drains: EX gets a bubble and
nothing new enters.

---

## Part 3 · `commute`

Statement: for every reached state that is not stalled and still has an instruction to fetch, one
more cycle is one `isa_step` of `flush`.

**W1 · R2 + R4:** one tick of a reached line while inputs are left is one add of the spec machine
(commute). The same two calls as W2. With `second` full, R4 restarts `view` one input later and the
new input makes up the count; with `second` empty, the next `view` runs over one more input from the
same start. Either way that is one `add` after `view`, because the run peels its LAST step.

| Experiment | Verifier |
|---|---|
| off W1 `r2_run_good(xs, t, n);` | ✗ precondition `good(xs, l)` · ✗ postcondition `view(xs, ticks(xs, start(t), n + 1)) == add(xs, view(xs, ticks(xs, start(t), n)))` · ✘ `good(xs, l)` · ✘ `clip(nat, k + 1) == after_second` |
| off W1 `r4_retire(xs, l);` | ✗ postcondition `view(xs, ticks(xs, start(t), n + 1)) == add(xs, view(xs, ticks(xs, start(t), n)))` · ✘ `add(old(xs), view(old(xs), ticks(old(xs), start(old(t)), old(n)))).total` |

---

## Part 4 · `refines`

Statement: after `n` cycles from `init(rf)`, `flush` is the ISA run from `(rf, pc 0)` for `fpc`
steps, the number of instructions fetched so far.

**W3 · W1 + W2 + R2's induction:** after `n` ticks, `view` is the spec machine run from the start
for as many steps as inputs were read. The call at `n - 1`; then the tick at `n - 1` is a commute or
a stutter. Each lemma has its own `requires`, so the case split comes first, and each branch calls
the lemma that applies. In the stutter case `next` stays; in the commute case it goes up by one.

| Experiment | Verifier |
|---|---|
| off W3 `w3_refines(xs, t, m);` | ✗ postcondition `view(xs, ticks(xs, start(t), n)) == adds(xs, Acc { total: t, i: 0 }, ticks(xs, start(t), n).next)` · ✘ `view(old(xs), ticks(old(xs), start(old(t)), old(n))).total ==` |
| off W3 `w1_commute(xs, t, m);` | ✗ postcondition `view(xs, ticks(xs, start(t), n)) == adds(xs, Acc { total: t, i: 0 }, ticks(xs, start(t), n).next)` |
| off W3 `w2_stutter(xs, t, m);` | ✗ postcondition `view(xs, ticks(xs, start(t), n)) == adds(xs, Acc { total: t, i: 0 }, ticks(xs, start(t), n).next)` · ✘ `view(old(xs), ticks(old(xs), start(old(t)), old(n))).i ==` |

## Traps

- **A latch value is stated against the register file its stage saw.** EX read its operands
  through `fwd` one cycle earlier, and `fwd` takes a latch's result before `rf` (the newest result
  wins), so EX already saw the write of every older instruction still in flight. If `inv_step`
  fails with ✘ on both value parts of the new state, the EX/MEM part names a state that is
  missing such a write. That is forwarding priority seen from the proof side.
- **x0.** `set_reg` drops a write to x0, `fwd` returns 0 for register 0 before it looks at any
  latch, and an LW with `rd == 0` never stalls. Nothing in `inv` mentions x0, but `reg`/`set_reg`
  index the register file, so `inv` needs its length (part a). Without it the EX/MEM value part
  cannot be given back.
- **Bubbles sit in the middle.** After a stall, `exmem` is empty while `idex` and `memwb` are full.
  Chain each latch to the next FULL younger latch (or `fpc`), not to the next latch.
- **A part that looks redundant may be needed by another** (R1). The register-file length is
  needed by the EX/MEM value part, `fpc <= p.len()` by the same part and by `flush_retire`.
- **`isa_run` peels its LAST step.** `isa_step(isa_run(s, n))` is `isa_run(s, n + 1)` by unfolding,
  but `isa_run(isa_step(s), n)` needs the induction of R3, and its base a mention of
  `isa_run(s, 0)`.
- **The theorems do not mention `inv`.** Their `requires` speak of `pipe_run(p, dmem, init(rf), n)`;
  `run_inv` (R2) is how `inv` gets there. Forget the call and the first symptom is "precondition not
  satisfied" at the next lemma that needs `inv`.
- **While `inv` is `true // TODO`, `inv_step` and `run_inv` verify** with empty bodies. They are done
  only once `inv` is written, and they are what tells you whether it is strong enough. `inv_step`
  is a provided check, not a milestone: its body stays empty.
- **The load-use test looks only at real sources.** ADDI and LW have no rs2 source, so an LW in
  `exmem` whose `rd` equals their `rs2` field does not stall them. `fwd` then hands EX the LW's
  address for that field, which is harmless: `alu` ignores `b` for ADDI and LW.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a field that may be `None` | `&&& o matches Some(k) ==> P(k)` | R1 |
| a value that depends on which slots are full | `let after = match o { Some(k) => k, None => d };` at the top of the spec fn | R1 |
| a one-step lemma over a non-recursive step fn | an empty body; read the ✘ part when it fails | R1 |
| the invariant at every reached state | `if n > 0 { lemma(.., (n - 1) as nat); }` with `decreases n` | R2 |
| one step moved from the end of a run to its front | induction on `n`; base `assert(run(s, 0) == s);` | R3 |
| the abstraction after the oldest item leaves | the R3 lemma at the abstraction's start state, for `count - 1` steps | R4 |
| stutter or commute at a reached state | the reached-state invariant lemma, then the R4 lemma when the oldest slot is full | W1, W2 |
| `n` steps refine | induction on `n`; `if stutter_condition { w2_stutter(.., m) } else { w1_commute(.., m) }` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
