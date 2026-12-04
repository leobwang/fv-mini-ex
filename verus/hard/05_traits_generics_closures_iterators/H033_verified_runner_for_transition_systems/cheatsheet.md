# H033 · A generic runner for transition systems: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R2 is the
impl `Hop2`). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `Vec` and `v@`,
`spec fn`, `proof fn`, `proof { }` blocks; traits whose spec fns have no body and whose methods
carry contracts (M061, M062); `r is Some` and `r->0` on an `Option`. **New here:** an associated
type (`type State;`), `proof fn` members as laws that every impl proves and generic code calls, an
inductive invariant, exists witnesses in an exec fn, a `Copy` struct with array fields, a `Vec` of
generic values, and a run-time check that the proof makes dead.

**Words used below.** A *transition system* is a set of states with initial states `init(s)` and a
transition relation `next(s, t)`: `t` may follow `s`. A *stutter* is a step with `t == s`. A
*reachable* state is one at the end of some run `init(s0)`, `next(s0, s1)`, …. An invariant
`inv` is *inductive* when `init(s) ==> inv(s)` and `inv(s) && next(s, t) ==> inv(t)`; then every
reachable state has `inv`. A safety property `safe` holds in every reachable state when some
inductive `inv` implies it; `safe` itself is usually not inductive.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H033` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at an `ensures` **in the trait** | an impl's method or law does not meet the trait's contract with that impl's spec fn bodies | for a law: a stronger `inv` (R2); for `step`: the missing witness (R3) or the move `act` names |
| postcondition not satisfied … `at this exit` under a `return None` | that return is reachable: the check before it may fail | the law call that makes the checked property known (R6) |
| precondition not satisfied at a law call `S::law(..)` | the law's `requires` is not known there | an invariant or an earlier law call that supplies it |
| invariant not satisfied before loop / at end of loop body | the invariant fails at entry / is not kept by one pass | the step before the loop / in the body that supplies it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| error[E0507]: cannot move out of `*s` which is behind a shared reference | `let t = *s;` on a type without `Copy` | `#[derive(Clone, Copy)]` on the struct (given here), or borrow instead of copying |
| note: recommendation not met (`std_specs/vec.rs`) | a `v[k]` in a clause outside the known length; only a note, shown next to a real error | fix the real error |

In the trees Verus writes `v[k]` as `v.view().index(k)`, `old(s)` for a parameter `s`, `%return`
for the result, `tmp%` for a call's argument, and `r.0` for `r->0`.

---

## Part 1 · `run`

Statement: for any `S: System`, start from `initial()`, take one step per byte of `choices`, check
every state, and return `Some(trace)`: `choices.len() + 1` states, the first initial, each followed
by the next, entry `k + 1` the one `choices[k]` names from entry `k` (`act`), all safe. `None`
would mean a failed check; the ensures say it never happens. The `act` invariant has the same
shape as the `next` one (R5).

### Laws in generic code

**R1 · a law call `M::keep_mv(p, q);`** changes the **context**. In a fn generic over `M: Machine`,
`M`'s spec fns have no body: nothing is known about `M::keep(q)` except what the contracts of the
calls made say. A `proof fn` member is called like a lemma, inside `proof { }`, with the trait's
path (`S::init_inv(s0)` in the exercise): its `requires` become a goal and its `ensures` known.
Placeholders: trait `Machine` with `keep`, `mv`, law `keep_mv`; `p: &M::Pos`.

| Experiment | Verifier |
|---|---|
| probe `assert(M::keep(q));` | ✗ unknown |
| off R1 `M::keep_mv(*p, q);` | ✗ postcondition `M::keep(q)` |

### The trace

**R5 · a `Vec` of generic values with a neighbour invariant** changes the **goal list**.
`m.go(&w[i])` borrows entry `i`, so the element type need not be `Copy`, and `w.push(q)` moves `q`
in. The invariant `forall|k: int| 0 <= k < i ==> M::mv(#[trigger] w[k], w[k + 1])` says each entry
moves to the next; with `w.len() == i + 1` it says where the next push lands. After the push the new
neighbour pair is covered by itself. Placeholders: `w: Vec<M::Pos>`, `n` moves.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < i ==> M::mv(#[trigger] w[k], w[k + 1]),` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> M::mv(#[trigger] w[k], w[k + 1])` · ✘ `mv(w.view().index(k), w.view().index(k + 1))` |

### A check the proof makes dead

**R6 · a run-time check whose result is already known** changes the **goal list**: the branch
after a failed check needs nothing once the checked property is known, because the verifier knows
the branch is never taken (even `assert(false)` holds there). `test` returns `good(*p)`, and the law
call `M::keep_good(*p)` makes `good(*p)` known. Without it the `return None` is reachable, and
`r is Some` fails "at this exit". Placeholders: `test`, `keep_good`, `r: Option<M::Pos>`.

| Experiment | Verifier |
|---|---|
| off R6 `M::keep_good(*p);` | ✗ postcondition `r is Some` |
| probe `assert(false);` | ✓ known |

### Worked combination

**W1 · R1 + R6 in a loop:** walk `n` moves from a start, testing each new position, and return the
last one. The position changes in the loop, so the invariant carries `keep(cur)`; each move
re-proves `keep` for the new position (R1) and then `good` (R6). After the loop one more law call
turns `keep(cur)` into `good(cur)`. The exercise adds the trace of R5 to this.

| Experiment | Verifier |
|---|---|
| off W1 `M::keep(cur),` | ✗ precondition `M::keep_mv(cur, q);` · ✗ precondition `M::keep_good(cur);` · ✘ `keep(cur)` |
| off W1 `M::keep_mv(cur, q);` | ✗ precondition `M::keep_good(q);` · ✗ invariant maintained `M::keep(cur)` |
| off W1 `M::keep_good(cur);` | ✗ postcondition `M::good(r->0)` · ✘ `good(r.0)` |

## Part 2 · `TokenRing3`

Statement: a token goes round 3 nodes; only its holder may enter its critical section, a critical
node may leave, and the holder passes the token on when it is not critical. `safe`: at most one
node is critical. Write `inv`, the three laws and `step`.

### The invariant and the laws

**R2 · `impl Machine for Hop2`** changes the **goal list**: each `proof fn` member is a goal, proved
with `Hop2`'s spec fn bodies, and a failure points at the law's `ensures` in the trait. `Hop2` hops
by 2 from 0, and `good` is "not 7". `keep == good` is not enough: 5 is good and hops to 7, so
`keep_mv` fails. 5 is never reached, but the law must hold for every position with `keep`. The
second conjunct (even) rules 5 out, and then all three law bodies stay empty. The impl's methods
restate no contract. Placeholders: `Pos = u8`, `keep`, `keep_mv`.

| Experiment | Verifier |
|---|---|
| off R2 `&&& p % 2 == 0` | ✗ postcondition `Self::keep(q)` |

In the exercise the same happens with `inv`: the stub `true` fails `inv_safe`, and `inv == safe`
fails `next_inv`.

### One step

**R3 · `assert(hop(p, q, 2));` before a goal `exists|k| hop(p, q, k)`** changes the **context**.
The verifier does not search for `k`: it proves the exists only when a term matching the trigger,
`hop(p, q, w)` for some `w`, is already known. The assert supplies it with `w = 2`. In the exercise
`next` has one exists per action (`enter`, `leave`, `vote`, `decide`, `apply`), so each real move
asserts its action. Placeholders: `hop`, `reach`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| hop(p, q, k));` | ✗ unknown |
| off R3 `assert(hop(p, q, 2));` | ✗ postcondition `reach(p, q)` · ✘ `reach(old(p), q)` |

**R4 · `let mut t = *s;` then `t.on[i] = true;`** changes the **context**: `*s` copies a `Copy`
struct, and after the write `t.on@ == s.on@.update(i, true)` with every other field unchanged:
what an action's spec (`enter`, `vote`, …) says about `t`. Placeholders: `Slots { n, on: [bool; 3] }`.

| Experiment | Verifier |
|---|---|
| off R4 `t.on[i] = true;` | ✗ postcondition `t.on@ == s.on@.update(i as int, true)` · ✘ `t.on.view() =~= old(s).on.view().update(old(i), true)` |
| probe `assert(t.on@[i as int] != s.on@[i as int]);` | ✓ known |

### Worked combination

**W2 · R3 + R4:** the step a byte `c` names: decode switch `i = c % 3`; if it is off, turn it on
and assert the action as the witness; else return the copy unchanged, a stutter. The guide's
`pick(s, c, t)` plays the role of `act(s, choice, t)`: with the guards tested as `pick` tests them,
it holds by itself, and only `flip`'s exists needs the assert.

| Experiment | Verifier |
|---|---|
| off W2 `assert(turn_on(*s, t, i as int));` | ✗ postcondition `flip(*s, t)` · ✘ `flip(old(s), t)` |

## Part 3 · `TwoPhaseCommit3`

Statement: three participants vote once each, the coordinator decides once (commit only if all
votes are yes, abort any time before deciding), and each participant applies the decision once.
`safe`: no two applied outcomes differ, and an applied commit means every vote is yes. The same
entries as Part 2: an `inv` with two conjuncts (R2), the empty laws, and a `step` with five actions,
each with its witness (R3, R4, W2). `vote` has two bound variables, so its witness names both:
the participant and the vote. The milestone `all_yes_exec` reads the votes in exec code for
commit's guard; exec `==` on `Option<bool>` returns the spec equality.

## Traps

- **`safe` is not inductive** (R2). A safe state that is never reached can still step into an
  unsafe one, and `next_inv` must hold for it too. `inv` must rule such states out: who may be
  critical (ring); how applied outcomes relate to the decision, and what a commit decision says
  about the votes (commit).
- **When a law fails, fix `inv`, not the proof.** With the right `inv` all six law bodies stay
  empty.
- **A real move needs its witness** (R3). Without the assert, `Self::next(*s, t)` fails with
  ✘ `next(old(s), %return)`, though the move is right.
- **Always stuttering fails.** The stub `*s` meets `next` (stutter) but not
  `act(*s, choice, t)`: ✘ `act(old(s), old(choice), %return)`. So does any step that ignores or
  misreads the byte (a vote with the wrong ballot, an abort that commits).
- **Guard every array read.** `s.crit[s.holder as usize]` needs `s.holder < 3`, which `act` also
  tests before a pass.
- **The trace must follow `choices`.** Stepping with a fixed byte meets `next` but fails the `act`
  invariant: "invariant not satisfied at end of loop body".
- **State is not `Copy` in `run`.** Borrow the last entry (`sys.step(&tr[i], ..)`); moving it
  out with `let c = tr[i];` is E0507, "cannot move out of index of `Vec<…>`". In the impls the
  frozen structs derive `Copy`, so `*s` copies.
- **In generic code, spec fns have no body.** `S::safe(t)` is known only from `inv_safe` or from
  the check's result; `S::inv(t)` only from `init_inv` or `next_inv`.
- **A `return None` error "at this exit"** means the check before it is live: a law call is missing
  (R6).
- **Impl methods restate no contract.** An impl fn with `requires` is rejected ("trait method
  implementation cannot declare requires clauses").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a law in generic code | `proof { S::next_inv(s, t); }` | R1 |
| an impl proves a law | the law's body in the impl, often empty; the contract is the trait's | R2 |
| an invariant every step keeps | `inv` = `safe` plus what rules out unreachable bad states | R2 |
| prove `exists\|k\| P(k)` | `assert(P(w));` for a witness `w` | R3 |
| copy a struct, change one entry | `let mut t = *s; t.a[i] = x;` gives `t.a@ == s.a@.update(i, x)` | R4 |
| step from a Vec entry without Copy | `let t = sys.step(&tr[i], c); tr.push(t);` | R5 |
| "each entry moves to the next" | `invariant tr.len() == i + 1, forall\|k: int\| 0 <= k < i ==> next(#[trigger] tr[k], tr[k + 1])` | R5 |
| "each step is the one its byte names" | `forall\|k: int\| 0 <= k < i ==> act(#[trigger] tr[k], choices[k], tr[k + 1])` | R5 |
| make a check dead | make its property known first (a law call), then `if !check(..) { return None; }` | R6 |
| carry a property along a loop | `invariant inv(cur)`, re-proved after each step | W1 |
| the step a byte names | decode, copy, change under `act`'s guards in its order, assert the action, else stutter | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
