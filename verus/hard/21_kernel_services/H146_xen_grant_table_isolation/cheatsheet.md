# H146 · Hypervisor isolation with grant tables: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 is
`r1_inv` with its step lemma `r1_step`, R6 is `r6_inv` with `r6_step`), and entries **W1**, **W2**
are `w1_sell` and `w2_prefix`/`w2_steps`. Toggle its step, save, and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `Seq`, `Map` and
`Set` with `insert`, `remove`, `contains_key`, `contains`, recursive proof fns with `decreases`,
`assert forall … implies … by { … }`. From this topic: the single-CPU model and adversarial
inputs (every step parameter is an arbitrary guest request). From H078 (TLB shootdown), if you did
it: a state machine as a struct, a `Step` enum and a step relation, with a learner-written `inv`.
**New here:** writing an inductive invariant yourself and strengthening it until the step lemma
verifies; maps with tuple keys `Map<(Dom, nat), …>` and triggers written with a tuple; an
`exists` inside an invariant, carried across a step with `choose`; struct update syntax inside a
map value (`Grant { mapped_at: Some(gfn), ..s.grants[(d, gref)] }`); a safety property of one
step (two states) proved over every step of a run.

**The model** (all frozen in the spec):

| Name | Meaning |
|---|---|
| `Dom::A`, `Dom::B` | the two guest domains (virtual machines) |
| frame `f: nat` | a machine page number; `mem[f]` is its content (one byte per frame in this model) |
| `owner: Map<nat, Dom>` | the domain each allocated frame belongs to; a frame missing from `owner` is free (the hypervisor holds it) |
| `p2m: Map<(Dom, nat), (nat, bool)>` | Xen's physical-to-machine table: `p2m[(d, gfn)] == (f, w)` means domain d's guest frame number `gfn` is frame `f`, writable when `w` |
| `grants: Map<(Dom, nat), Grant>` | grant `(d, gref)` is entry `gref` of granter d's grant table |
| `Grant { frame, grantee, readonly, mapped_at }` | d lets `grantee` map `frame` (read-only when `readonly`); `mapped_at == Some(gfn)` while the grantee has it mapped at `gfn` |
| `GrantAccess { d, gref, frame, to, ro }` | d grants a frame it owns to the other domain `to` (`to != d`), in a free slot `gref` |
| `MapGrant { e, d, gref, gfn }` | grantee `e` maps the unmapped grant `(d, gref)` at a free `gfn`: `p2m[(e, gfn)] = (frame, !readonly)` |
| `UnmapGrant { e, d, gref }` | the grantee removes that mapping; the grant becomes unmapped |
| `EndAccess { d, gref }` | d deletes an unmapped grant; while it is mapped the state does not change (Xen's "grant still in use") |
| `GuestWrite { d, gfn, v }` | d writes `v` to the frame behind its writable entry `p2m[(d, gfn)]` |
| `DecreaseReservation { d, gfn }` | d gives its own frame behind `gfn` back to the hypervisor (balloon out), refused while d's grant table has a grant on it |
| `PopulatePhysmap { d, gfn, frame }` | d receives a free frame at a free `gfn` (balloon in), writable |
| `may_write(s, d, f)` | `f` has an owner, and it is d, or the owner granted `f` to d writable and d has that grant mapped |
| `changed(m, n, f)` | frame `f`'s byte differs between `m` and `n` (gained, lost, or replaced) |
| `write_isolated(s, t, st)` | if `st` is a `GuestWrite` by d, every changed frame is one d may write |

The theorem `guest_writes_isolated`: in every run, every step is `write_isolated`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H146` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on step_inv's `inv(t)` | some step, from some state satisfying `inv`, reaches a state that does not | find the step with `match st { … }` and an assert in one arm (R2), then add the conjunct that rules out the bad pre-state (R1), or name a witness (R4, R5) |
| assertion failed on an `assert forall … implies backed(t, k)` | for some entry the block does not prove the `exists` at `t` | `choose` the witness from `s` and mention it in `t` (R4); a new entry's witness (R5) |
| assertion failed on an `assert forall` whose ✘ is a fact the step's check would give | a `forall` with a tuple trigger `(d, r)` did not fire on your key | mention the key as a tuple, `(g.0, g.1)` (R3) |
| postcondition not satisfied on inv_safe's `write_isolated(s, t, st)` | `inv` does not explain the writable entry being written | strengthen `inv` (the backing and grants roles) |
| precondition not satisfied at a lemma call, ✘ on `inv(tmp%)` | the caller does not know the lemma's `requires` (in an induction: the recursive call that gives it is missing) | the call that supplies the fact, before this one |
| assertion failed on an `assert forall` over the steps of a run | the block does not give the invariant at `tr[i]` | call the induction lemma at `i` inside the block (R8) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts: they name the conjunct that broke |

In the trees Verus writes `m[k]` as `m.index(k)`, `m.contains_key(k)` as
`m.dom().to_iset().contains(k)`, `o->0` of an `Option` as `o.0`, a parameter `t` as `old(t)`,
`x as nat` as `clip(nat, x)`, and a value it already computed (the argument of a call) as `tmp%`.
An enum equality the tree cannot split further shows its cases, `g.0 is A ✘` and `g.0 is B ✘`.

---

## Part 1 · `inv` (with the milestones `init_inv` and `inv_safe`)

Statement: write `inv(s)` so that `init(s) ==> inv(s)`, `inv(s) && next(s, t, st) ==> inv(t)`
and `inv(s) && next(s, t, st) ==> write_isolated(s, t, st)` all verify. With the right `inv`,
`init_inv` and `inv_safe` verify with empty bodies; `step_inv` needs a short proof (Part 2).

### Strengthening until it is inductive

**R1 · an inductive invariant** changes the **goal list**: safety is proved through three lemmas,
init ⟹ inv, inv ∧ next ⟹ inv (the step lemma), inv ⟹ safe. A safety property is often not
inductive by itself: `gate_ok` (`left <= entered`) allows `left == entered` with somebody
inside, and `Out` then breaks it. No run reaches that state, so a conjunct rules it out. Each
missing conjunct shows up as a failure of the step lemma. Placeholders: `Gate` (a turnstile:
`entered`, `left`, `inside`), labels `Move::In`, `Move::Out`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& s.inside + s.left == s.entered` | ✗ postcondition `r1_inv(t),` · ✗ assertion `implies #[trigger] out_ok(tr[i], tr[i + 1], ms[i])` |

The second failure is R8's theorem: it uses `r1_inv`, and `gate_ok` alone does not give
`out_ok`.

**R2 · `match m { … }` in a proof** changes the **context** in each arm: the verifier knows which
step ran, so it knows `t` exactly. An assert in one arm asks whether *that* step keeps the
property. Placeholders: the same `Gate`, with only `gate_ok` assumed.

| Experiment | Verifier |
|---|---|
| probe `assert(gate_ok(t) && t.inside > 0);` | ✓ known |
| probe `assert(gate_ok(t));` | ✗ unknown |

The first probe sits in the `In` arm, the second in the `Out` arm: `Out` is the step that needs a
stronger invariant.

### An invariant about pairs

**R6 · a two-binder forall** `forall|p: nat, q: nat| #[trigger] m.contains_key(p) && #[trigger]
m.contains_key(q) && m[p] == m[q] ==> p == q` (no car in two spots) changes the **context**: the
two marked terms together form its trigger, so it fires on each pair of keys the proof mentions.
`Leave` sends `parked[p]` away; only this conjunct says no *other* spot still holds that car.
Placeholders: `Garage` (spot → car, and the cars away).

| Experiment | Verifier |
|---|---|
| off R6 `&&& forall\|p: nat, q: nat\| #[trigger] s.parked.contains_key(p) && #[trigger] s.parked.contains_key(q) && s.parked[p] == s.parked[q] ==> p == q` | ✗ postcondition `r6_inv(t),` |

**In the exercise.** `inv_safe` needs every writable `p2m` entry explained, so the first conjunct
is about every `p2m` entry (backing, with an `exists` over grant keys: R4's shape). Then run
`step_inv` with its proof (Part 2) and probe its arms (R2): each failing arm is a state that your
`inv` allows and no run reaches. Two more conjuncts are needed, one about every grant and one
about pairs of `p2m` entries (R6). Finding which arm needs which is the exercise; the Traps
below give it away, so read them after you have tried.

## Part 2 · `step_inv`

Statement: every step keeps `inv`. Verus unfolds `next` and splits on `st` by itself, so most
arms need nothing. What it cannot do alone is find witnesses and fire tuple triggers.

### Tuple keys

**R3 · a trigger written with a tuple**, `#[trigger] tt.contains_key((line, r))`, fires only on a
term of that shape: `tt.contains_key((line, x))` for some `x`. A key `k` held in a variable is
not such a term, even when `k.0 == line` is known, unless both `k.0` and `k.1` already appear in
other facts. Writing the key as the tuple `(k.0, k.1)` changes the **context**: the forall fires,
and Verus knows `(k.0, k.1) == k`, so the fact comes back about `tt[k]`. Placeholders: a timetable
`tt: Map<(nat, nat), nat>`, (line, stop) → minute.

| Experiment | Verifier |
|---|---|
| off R3 `assert(tt.contains_key((k.0, k.1)));` | ✗ postcondition `tt[k] < 60,` |

In the exercise, `DecreaseReservation`'s check is such a forall over `(d, r)`.

### Witnesses for an `exists`

**R4 · `let c = choose|c| P(c);` with a mention in the new state** changes the **context**. An
`exists` in an invariant must be proved again after every step, and the verifier does not search
for a witness. `choose` names the witness that the `exists` before the step gives (`P(c)` is
then known), and an assert that mentions `c` in the new state, here `t.bin.contains_key(c)`, hands
it to the `exists` after the step through its trigger term. Placeholders: `Bins` (bin → item,
and the listed items), `stocked(s, x)`: item `x` sits in some bin.

| Experiment | Verifier |
|---|---|
| probe `assert(stocked(t, y));` | ✗ unknown |
| off R4 `assert(t.bin.contains_key(c));` | ✗ assertion `implies stocked(t, y) by {` |

The probe sits before the `choose`: without a named witness the `exists` at `t` is unknown, even
though `t.bin` only gained an entry.

**R5 · a new entry's witness** changes the **goal**: after an insert at `b`, the `exists` that the
new entry satisfies is proved once a term mentions `b` in the new map. Placeholders: the same
`Bins`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(t.bin.contains_key(b));` | ✗ postcondition `stocked(t, x),` |

### Worked combination

**W1 · R4 + R5 on a tuple-keyed map:** selling seat `(row, col)` to ticket `x` keeps "every sold
ticket has a seat". Old tickets keep their seat (R4's `choose`), `x` gets the new one (R5).
Placeholders: `Hall` ((row, col) → ticket, and the sold tickets).

| Experiment | Verifier |
|---|---|
| off W1 `assert(t.seat.contains_key((row, col)));` | ✗ assertion `implies seated(t, y) by {` |
| off W1 `assert(t.seat.contains_key(k));` | ✗ assertion `implies seated(t, y) by {` |

The exercise's backing conjunct has the same two cases: an entry that `s` already backed by a
grant (choose that grant), and `MapGrant`'s new entry (the grant it maps). A grant that changes
in the step (its `mapped_at`) is still the same key in `t.grants`, so the mention works there too.

## Part 3 · `guest_writes_isolated` (with the milestone `lemma_inv_prefix`)

Statement: in every run (`tr[0]` initial, each `tr[i + 1]` one `next` step after `tr[i]`), every
step is `write_isolated`.

### Induction over a run

**R7 · a recursive proof fn with `decreases k`** is induction over the positions of a run. The
recursive call puts the invariant at `k - 1` into the **context**; the step lemma moves it to `k`.
The base case `k == 0` is the init predicate, which Verus unfolds by itself here. The run's
forall fires on the term `ms[k - 1]` that the step lemma call mentions. Placeholders: `Gate` runs
`gate_run(tr, ms)`.

| Experiment | Verifier |
|---|---|
| off R7 `r7_prefix(tr, ms, k - 1);` | ✗ precondition `r1_step(tr[k - 1], tr[k], ms[k - 1]);` · ✘ `r1_inv(tmp%)` |
| off R7 `r1_step(tr[k - 1], tr[k], ms[k - 1]);` | ✗ postcondition `r1_inv(tr[k]),` · ✘ `gate_ok(old(tr).index(old(k)))` |

### A property of every step

**R8 · `assert forall|i: int| 0 <= i < ms.len() implies out_ok(tr[i], tr[i + 1], ms[i]) by { … }`**
changes the **context**: inside the block `i` is arbitrary and in range, and the run's forall
already gives the step from `tr[i]` (the block mentions `ms[i]`). What the block must add is the
invariant at `tr[i]`. Placeholders: `out_ok`, "an `Out` step starts with somebody inside who
came in", a property of two states and a label.

| Experiment | Verifier |
|---|---|
| probe `assert(gate_next(tr[i], tr[i + 1], ms[i]));` | ✓ known |
| off R8 `r7_prefix(tr, ms, i);` | ✗ assertion `implies #[trigger] out_ok(tr[i], tr[i + 1], ms[i])` |

### Worked combination

**W2 · R6 + R7 + R8:** in a garage run every `Leave` step sends out a car that was not away.
Induction over the run with R6's invariant, then one `assert forall` over the steps.

| Experiment | Verifier |
|---|---|
| off W2 `w2_prefix(tr, ds, k - 1);` | ✗ precondition `r6_step(tr[k - 1], tr[k], ds[k - 1]);` · ✘ `r6_inv(tmp%)` |
| off W2 `r6_step(tr[k - 1], tr[k], ds[k - 1]);` | ✗ postcondition `r6_inv(tr[k]),` · ✘ `no_double(old(tr).index(old(k)))` |
| off W2 `w2_prefix(tr, ds, i);` | ✗ assertion `implies #[trigger] leave_ok(tr[i], tr[i + 1], ds[i])` |

The exercise has the same two pieces, with `inv`, `init_inv` and `step_inv` in place of `r6_inv`
and `r6_step`, and `inv_safe` inside the block. Verus proves `inv_safe`'s fact by itself once
`inv(tr[i])` is known, so that call only documents the plan.

## Traps

- **The safety property is about writes, but state backing for every `p2m` entry.** `inv_safe`
  needs only the writable entry being written explained. Stating backing for all entries,
  read-only ones too, keeps the formula free of a writability test, and the steps that create
  and remove entries treat both kinds alike.
- **`DecreaseReservation` checks only d's own grant table** (keys `(d, r)`). That says "no grant
  anywhere is on this frame" only if your `inv` says whose frame a grant can be on.
- **Only a domain's own frames stay at one gfn.** `init` says no frame appears twice in `p2m`,
  but grants make that false in reachable states: a grantee's mapping shares its frame with the
  granter's own entry, and two grants of one frame let the grantee map it at two gfns. What
  stays true is the narrower fact, a domain maps a frame it owns at one gfn only.
  `DecreaseReservation` needs it: it removes one `gfn` and frees the frame, so a second `gfn` of
  d on it would be left mapping a free frame (R6's pairs).
- **`EndAccess` on a mapped grant is a stutter, not an error:** `t == s`. Every invariant holds
  across it for free; the case that matters is the unmapped one, which deletes the grant.
- **The ✘ tree names the conjunct that broke, not the one that is missing** (R1). Ask which
  pre-state, allowed by your `inv`, let the step break it.
- **An `exists` is never carried by itself** (R4). After every step, name the old witness with
  `choose` and mention it in the new state. The stub's `true` makes the `choose` fail, because
  there is no `exists` to choose from.
- **A tuple trigger does not fire on a variable key** (R3), unless both `g.0` and `g.1` already
  appear. Write `(g.0, g.1)`, not `g`.
- **`init_inv` and `inv_safe` look like nothing to do.** With the right `inv` they verify with
  empty bodies; with too weak an `inv`, `inv_safe` fails. That is the sign `inv` is too weak, not
  that the lemma needs a proof.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find the step that breaks a candidate invariant | `match st { Step::MapGrant { e, d, gref, gfn } => { assert(inv(t)); }, _ => {} }` | R2 |
| rule out an unreachable bad state | add a conjunct to `inv` | R1 |
| a fact about every entry of a tuple-keyed map | `forall\|k: (Dom, nat)\| #[trigger] s.p2m.contains_key(k) ==> …` | R4 |
| fire a forall whose trigger is a tuple `(d, r)` | `assert(m.contains_key((g.0, g.1)));` | R3 |
| carry an `exists` across a step | `let g = choose\|g: (Dom, nat)\| P(s, g); assert(t.grants.contains_key(g));` | R4 |
| prove the `exists` for a new entry | `assert(t.grants.contains_key((d, gref)));` | R5 |
| one map entry never shared with another | `forall\|k, j\| #[trigger] m.contains_key(k) && #[trigger] m.contains_key(j) && … ==> k == j` | R6 |
| induction over a run | `if k > 0 { lemma(tr, steps, k - 1); step_lemma(tr[k - 1], tr[k], steps[k - 1]); }` with `decreases k` | R7 |
| a property of every step | `assert forall\|i: int\| 0 <= i < steps.len() implies P(tr[i], tr[i + 1], steps[i]) by { lemma(tr, steps, i); }` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
