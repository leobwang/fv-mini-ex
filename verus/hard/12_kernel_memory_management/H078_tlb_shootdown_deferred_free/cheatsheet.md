# H078 · TLB shootdown and deferred free: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 is
`r1_inv` with its step lemma `r1_step`), and entries **W1**, **W2** are `w1_prefix`/`w1_all` and
`w2_sloppy_run`. Toggle its step, save, and watch the same errors appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `Seq`, `Map` and
`Set` with `update`, `insert`, `remove`, `contains_key`, `contains`, recursive proof fns with
`decreases`, `assert forall … implies … by { … }`. From M147 and M151: the page table as a map
from vpn (virtual page number) to pfn (physical frame number). From H048 (epoch reclamation): the same idea of freeing only after every participant has
passed a generation, there with guards and epochs.
**New here:** a state machine as a frozen `enum` of step labels and a `match` in a step relation;
writing an inductive invariant yourself and strengthening it until the step lemma verifies;
struct update syntax `S { f: e, ..s }`; per-index foralls over a `Seq` of `Map`s and the shape
conjunct they need; an injectivity forall with two triggers; induction over the positions of a
run; a concrete counterexample run with an `exists` witness.

**The model in one table** (all frozen in the spec):

| Name | Meaning |
|---|---|
| `pt: Map<nat, nat>` | the page table, vpn → pfn |
| `tlb[c]: Map<nat, nat>` | CPU c's TLB, vpn → pfn, c = 0, 1, 2 |
| `gen: nat` | flush generation: the number of `Unmap` steps so far |
| `done[c]: nat` | `gen` at CPU c's last `Flush` |
| `pending: Map<nat, nat>` | unmapped frames not yet freed, pfn → the `gen` its `Unmap` gave it |
| `free: Set<nat>` | frames the allocator may hand out |
| `Fill { c, v }` | CPU c's MMU (memory-management unit, the hardware that walks `pt`) caches `pt[v]` (only for `v` in `pt`) |
| `Invlpg { c, v }` | CPU c drops `v` from its TLB; `done[c]` does not move |
| `Unmap { v }` | `pt` loses `v`; its frame becomes pending with tag `gen + 1`; `gen` grows |
| `Flush { c }` | the shootdown IPI (inter-processor interrupt) on CPU c: its TLB is emptied and `done[c] = gen` |
| `Release { p }` | a pending frame whose tag is `<= done[c]` for every c joins `free` |
| `MapPage { v, p }` | a free frame `p` is mapped at an unmapped `v` and leaves `free` |

`safe(s)`: no `pt` entry and no TLB entry maps a free frame, and every TLB entry is current
(equal to `pt`) or is stale from an unmap that CPU has not flushed since (its frame is pending
with tag `> done[c]`). `next_local` is the buggy kernel: `Release` checks `done[0]` only, as if
CPU 0 did every unmap, flushed its own TLB and sent no IPIs (`Unmap` itself names no CPU).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H078` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a step lemma's `inv(t)` | some step, from some state satisfying `inv`, reaches a state that does not | find the step with `match st { … }` and an assert in one arm (R2), then add the conjunct that rules out the bad pre-state (R1) |
| postcondition not satisfied on `inv_safe`'s `safe(s)` | `inv` does not imply safety: it is too weak (`true`) | put `safe(s)` in `inv` |
| precondition not satisfied at a lemma call | the caller does not know the lemma's `requires` (in an induction: the recursive call that gives it is missing) | the call that supplies the fact, before this one |
| assertion failed on an `assert forall … by` | the block does not prove the body for an arbitrary `i` | call the per-position lemma inside the block (R6) |
| postcondition not satisfied on an `exists` (`tlb_maps_free`, `over_cap`) | no witness was named | an assert that mentions the trigger term at the witness (R7) |
| postcondition not satisfied on `run_local(..)` with ✘ on `next_local(r.0.index(i), …)` | some state of your run is not what its step builds | rebuild that state from the previous one with the step's own expression (R8) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts: they name the conjunct of `inv` that broke |

In the trees Verus writes `s.tlb[c]` as `s.tlb.index(c)`, `m.contains_key(k)` as
`m.dom().to_iset().contains(k)`, a parameter `t` as `old(t)`, and a value it already computed (the
argument of a call) as `tmp%`.

---

## Part 1 · `inv` (with the milestones `init_inv`, `step_inv`, `inv_safe`)

Statement: write `inv(s)` so that `init(s) ==> inv(s)`, `inv(s) && next(s, t, st) ==> inv(t)` and
`inv(s) ==> safe(s)` all verify. With the right `inv`, Verus proves all three with empty bodies,
so the whole work of this part is choosing the conjuncts.

### Strengthening until it is inductive

**R1 · an inductive invariant** changes the **goal list**: safety is proved through three lemmas,
init ⟹ inv, inv ∧ next ⟹ inv (the step lemma), inv ⟹ safe. A safety property is often not
inductive by itself: `one_holder` allows "A holds the baton and it is in the air", from which
`BCatches` gives two holders. No run reaches that state, so a conjunct rules it out. Each
missing conjunct shows up as a failure of the step lemma. Placeholders: `Relay` (a baton between
runners A and B), labels `Pass`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& !(s.at_a && s.flying)` | ✗ postcondition `r1_inv(t)` · ✘ `one_holder(old(t))` |
| off R1 `&&& !(s.at_b && s.flying)` | ✗ postcondition `r1_inv(t)` · ✘ `one_holder(old(t))` |

The ✘ names the conjunct that broke (`one_holder` of the new state), not the one that is missing:
ask which pre-state let the step break it.

**R2 · `match p { … }` in a proof** changes the **context** in each arm: the verifier knows which
step ran, so it knows `t` exactly. An assert in one arm asks whether *that* step keeps the
property. This is how to find which step breaks a candidate invariant. Placeholders: the same
`Relay`, with only `one_holder` assumed.

| Experiment | Verifier |
|---|---|
| probe `assert(one_holder(t) && t.flying);` | ✓ known |
| probe `assert(t.at_b && !t.flying);` | ✓ known |
| probe `assert(one_holder(t));` | ✗ unknown |

The first probe sits in the `AThrows` arm, the other two in the `BCatches` arm: `BCatches` is the
step that needs a stronger invariant.

### Per-CPU facts

**R3 · a per-index forall over a `Seq` of `Map`s** (`forall|c: int, k: nat| 0 <= c < 3 &&
#[trigger] s.shelf[c].contains_key(k) ==> …`) changes the **context** of every step lemma, and it
needs a **shape** conjunct beside it: `s.shelf.len() == 3`. `Seq::update(c, x)` says something
about index `c` only when `c` is below the length, so without the length `t.shelf[c]` after an
update is unknown. Placeholders: `Store`, three shelves of item → count, `cap`.

| Experiment | Verifier |
|---|---|
| off R3 `&&& s.shelf.len() == 3` | ✗ postcondition `r3_inv(t)` |
| probe `assert(t.shelf.len() == 3);` | ✓ known |

**R4 · a two-binder forall** `forall|x: nat, y: nat| #[trigger] m.contains_key(x) && #[trigger]
m.contains_key(y) && m[x] == m[y] ==> x == y` (the map is injective) changes the **context**: the
two marked terms together form its trigger, so it fires on each pair of keys the proof mentions.
In `Desk`, `Return` puts `owner[who]` back into `spare`; only injectivity says no *other* person
still holds that badge. Placeholders: `Desk` (person → badge, and the spare badges).

| Experiment | Verifier |
|---|---|
| off R4 `&&& forall\|x: nat, y: nat\| #[trigger] s.owner.contains_key(x) && #[trigger] s.owner.contains_key(y) && s.owner[x] == s.owner[y] ==> x == y` | ✗ postcondition `r4_inv(t)` |

**In the exercise.** Start with `inv(s) = safe(s)` and run. The step lemma fails; probe the arms
(R2). Every failure is a state that `safe` allows and no run reaches, so each needs a conjunct:
the lengths of `tlb` and `done` (R3), a bound tying `done[c]` to `gen` (for `Unmap`), facts about
which sets a frame can be in at once (for `Release` and `MapPage`), and one injectivity forall
(R4). The cheatsheet does not say which step needs which: that is the exercise.

## Part 2 · `all_reachable_safe` (with the milestone `lemma_inv_prefix`)

Statement: in every run (`tr[0]` initial, each `tr[i + 1]` one `next` step after `tr[i]`) every
state is safe.

### Induction over a run

**R5 · a recursive proof fn with `decreases k`** is induction over the positions of a run. The
recursive call puts the invariant at `k - 1` into the **context**; the step lemma moves it to `k`.
The base case `k == 0` is the init predicate. Here Verus gets the invariant from init by
unfolding both. Call the init lemma when unfolding is not enough, for instance when a conjunct of
the invariant needs a proof of its own from init. `run`'s forall fires on the term `ps[k - 1]` that the step lemma call
mentions. Placeholders: `Relay` runs `relay_run(tr, ps)`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_prefix(tr, ps, k - 1);` | ✗ precondition `r1_step(tr[k - 1], tr[k], ps[k - 1]);` · ✘ `r1_inv(tmp%)` |
| off R5 `r1_step(tr[k - 1], tr[k], ps[k - 1]);` | ✗ postcondition `r1_inv(tr[k]),` · ✘ `one_holder(old(tr).index(old(k)))` |

**R6 · `assert forall|i: int| R(i) implies Q(i) by { lemma(i); }`** changes the **context**: a
lemma about one position becomes a fact about every position. Inside the block `i` is arbitrary
and `R(i)` is known. Placeholders: the same runs.

| Experiment | Verifier |
|---|---|
| off R6 `r5_prefix(tr, ps, i);` | ✗ assertion `assert forall\|i: int\| 0 <= i < tr.len() implies one_holder(#[trigger] tr[i]) by {` |

### Worked combination

**W1 · R3 + R5 + R6:** every state of a `Store` run is under cap: induction over the run with the
shaped invariant `r3_inv` and its step lemma, then one `assert forall`.

| Experiment | Verifier |
|---|---|
| off W1 `w1_prefix(tr, ops, k - 1);` | ✗ precondition `r3_step(tr[k - 1], tr[k], ops[k - 1]);` · ✘ `tmp%.shelf.len() == 3` |
| off W1 `r3_step(tr[k - 1], tr[k], ops[k - 1]);` | ✗ postcondition `r3_inv(tr[k]),` · ✘ `under_cap(old(tr).index(old(k)))` |
| off W1 `w1_prefix(tr, ops, i);` | ✗ assertion `assert forall\|i: int\| 0 <= i < tr.len() implies under_cap(#[trigger] tr[i]) by {` |

The exercise has the same two pieces, with `inv`, `init_inv` and `step_inv` in place of `r3_inv`
and `r3_step`, and `inv_safe` turning `inv` into `safe` inside the block.

## Part 3 · `local_release_breaks`

Statement: under `next_local` (`Release` waits for CPU 0's flush only), return a run whose last
state has a TLB entry mapping a free frame. `init` leaves `free` open, so you choose it.

### A concrete run

**R7 · an `exists` goal** is proved only at a term that matches its trigger: the verifier does
not search for a witness. An assert that mentions the trigger term at the witness,
`s.shelf[1].contains_key(5)`, names it and changes the **goal** into one it can check.
Placeholders: a `Store` with one count over `cap`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(s.shelf[1].contains_key(5));` | ✗ postcondition `over_cap(s),` |

**R8 · a concrete run** names each state with `let`, built exactly as the step relation builds it.
Struct update syntax `Relay { at_a: false, flying: true, ..s0 }` copies every field not listed
from `s0`. Return `seq![…]` literals: the verifier reads a literal entry by entry, so the run's
forall over positions needs no help (it changes nothing in the **goal list**). A state that is not
what its step builds is caught. Placeholders: a two-step `Relay` run.

| Experiment | Verifier |
|---|---|
| probe `assert(relay_next(s1, s2, Pass::BCatches));` | ✓ known |
| probe `assert(relay_next(s0, s0, Pass::AThrows));` | ✗ unknown |

### Worked combination

**W2 · R7 + R8:** with the sloppy `Put` (no cap check), a one-step `Store` run ends over cap.

| Experiment | Verifier |
|---|---|
| off W2 `assert(s1.shelf[2].contains_key(4));` | ✗ postcondition `over_cap(r.0.last()),` · ✘ `over_cap(r.0.last())` |

The exercise needs five steps and six states; plan them on paper first (which CPU caches the page
before the unmap, which one flushes).

## Traps

- **`safe` is not inductive.** The step lemma fails with `inv = safe`, even though every
  reachable state is safe. Do not try to prove the step lemma with asserts; strengthen `inv`.
- **The ✘ tree names the conjunct that broke, not the one that is missing** (R1). Ask which
  pre-state, allowed by your `inv`, let the step break it.
- **Seq lengths are not free.** `init` fixes `tlb` and `done` at length 3, but `inv` must say so,
  or `Seq::update` in `Fill`, `Invlpg` and `Flush` tells nothing (R3).
- **`Invlpg` does not advance `done[c]`.** Only a full `Flush` does, so dropping one entry never
  lets `Release` go ahead.
- **A two-variable forall needs both terms marked** (`#[trigger] … contains_key(v) && #[trigger]
  … contains_key(w)`): one marked term does not mention both variables (R4).
- **An `exists` needs its witness named** (R7): `tlb_maps_free` is an `exists`.
- **Each state of the counterexample must be exactly what its step builds** (R8). Build it from
  the previous state with the same expression as the step relation (`s.tlb.update(c, …)`), not a
  literal you computed by hand.
- **`init_inv` and `inv_safe` look like nothing to do.** With the right `inv` they verify with
  empty bodies; with the stub's `true`, only `inv_safe` fails. That is the sign `inv` is too weak,
  not that the lemma needs a proof.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find the step that breaks a candidate invariant | `match st { Step::Unmap { v } => { assert(inv(t)); }, _ => {} }` | R2 |
| rule out an unreachable bad state | add a conjunct to `inv` | R1 |
| a per-CPU fact | `forall\|c: int, v: nat\| 0 <= c < 3 && #[trigger] s.tlb[c].contains_key(v) ==> …` | R3 |
| `Seq::update` must say something | `&&& s.tlb.len() == 3` in `inv` | R3 |
| a map never sends two keys to one value | `forall\|x: nat, y: nat\| #[trigger] m.contains_key(x) && #[trigger] m.contains_key(y) && m[x] == m[y] ==> x == y` | R4 |
| induction over a run | `if k > 0 { lemma(tr, steps, k - 1); step_lemma(tr[k - 1], tr[k], steps[k - 1]); }` with `decreases k` | R5 |
| a fact at every position | `assert forall\|i: int\| 0 <= i < tr.len() implies P(tr[i]) by { lemma(tr, steps, i); }` | R6 |
| prove an `exists` | `assert(s.tlb[c].contains_key(v));` with your witness `c`, `v` (the trigger term) | R7 |
| one state of a run | `let s1 = Sys { field: <the step's expression over s0>, ..s0 };` | R8 |
| a whole run | `(seq![s0, s1, …], seq![Step::Fill { c: …, v: … }, …])` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
