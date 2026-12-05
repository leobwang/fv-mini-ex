# M213 · DRAM bank timing checker: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, enums and `match`,
`Option`, structs and `&mut self` with `old(self)`/`final(self)`, `spec fn`, `proof fn`, recursive
spec fns with `decreases`, `Seq` (`push`, `last`, `drop_last`). **New here:** a `Ghost<Seq<…>>`
history field, recursive "latest event" spec fns that return `Option`, cache fields tied to them
by `well_formed`, the push/`drop_last` extensionality step, a lemma call in a `proof { }` block,
and a `bool` result specified with `r == P`.

**Domain words.** A DRAM *bank* is an array of rows with one *row buffer*: at most one row is
*open* at a time. **ACT** (activate) opens a row, **RD**/**WR** read or write the open row, **PRE**
(precharge) closes it. JEDEC, the standards body that publishes the DRAM specifications, defines
timing parameters as minimum gaps in clock cycles: **tRCD** ACT to RD/WR, **tRAS** ACT to PRE,
**tRP** PRE to the next ACT, **tWR** (write recovery) the end of a write to PRE. The exercise
freezes tRCD = 14, tRAS = 33, tRP = 14, tWR = 16 and nothing else (no refresh, no bank groups).
It simplifies tWR: JEDEC counts it from the end of the write data burst, the exercise from the WR
command itself. PRE checks tWR against the latest WR in the whole log; a WR to an earlier row came
before the latest ACT, so when commands arrive in time order tRAS = 33 > 16 already covers it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M213` checks that.
To try a step of the exercise itself, copy `problem.rs`, edit the copy and run
`tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).well_formed()` | after the update some cache field is not the spec fn of the new log; the tree marks that field `✘` | the lemma call before the push (R4), or the missing field update (R5) |
| postcondition not satisfied, on a lemma's `ensures` about `log.push(x)` | the spec fn stepped back to `log.push(x).drop_last()` and the verifier did not know that is `log` | `assert(log.push(x).drop_last() =~= log);` (R2) |
| postcondition not satisfied, on `r == …` | a `return false` without a reason to refuse, or a `true` without the condition | the early refusal `if !ok { return false; }` with the right `ok` (R3) |
| postcondition not satisfied, on `r ==> final(self).log@ == …push(…)` | the ghost log was not appended | `self.log = Ghost(self.log@.push(x));` (R4) |
| possible arithmetic underflow/overflow, at `p + gap` | an exec `+` on a payload with no bound | the payload bound in `requires` or `well_formed` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `final(self)` appears as `(mut_ref_future(old(self)))` and `old(self)` inside the
body as `(mut_ref_current(old(self)))`; `o is Some`, `o.0` are the variant test and payload of an
`Option`; and `a == b` on an `Option` is split into the `is None`, `is Some` and payload parts.

---

## Part 1 · `ready`

Statement: `ready(prev, gap, now)` returns `gap_ok(prev, gap, now)`: `now >= p + gap` when `prev` is
`Some(p)`, `true` when it is `None`. `in_range(prev)` says `p < 2^62`; `ready` also requires
`gap <= 64`.

### An Option in exec code, and the overflow bound

**R1 · a payload bound `o matches Some(p) ==> p < K` in `requires`** changes the **context**.
It says nothing until the code has a `p`: in the `Some` arm of `match o { Some(p) => …, None => … }`
the verifier knows `o == Some(p)`, and the bound becomes a fact about `p`. That fact is what proves
the **overflow goal** of the exec `p + gap`. In spec code
(`ensures`) the same `p + gap` is an `int` and never overflows. Placeholders: `prev: Option<u32>`,
`gap: u32 <= 100`, `t: u32`, bound `K = 0x1000_0000`.

| Experiment | Verifier |
|---|---|
| off R1 `prev matches Some(p) ==> p < 0x1000_0000,` | ✗ overflow `t >= p + gap` · ✘ `p + gap < 4294967296` |
| probe `assert(p < 0x1000_0000);` | ✓ known |

In the exercise the bound is `in_range(prev)`, which is the same shape with `K = 2^62` on `u64`.

## Part 2 · `lemma_push`

Statement: for `L = log.push((c, t))`, `open_row(L)` is `Some(row)` after an ACT, `None` after a
PRE, and `open_row(log)` otherwise; for every kind `k`, `last_time(L, k)` is `Some(t)` when `c` has
kind `k` and `last_time(log, k)` otherwise.

### Stepping back from a push

**R2 · `assert(log.push(x).drop_last() =~= log);`** changes the **context**. A spec fn that looks
at `log.last()` (`holder` and `last_shut` in the guide, `open_row` and `last_time` in the exercise)
unfolds **one level** on `log.push(x)` by itself: the push is non-empty and its last entry is `x`.
So a case that stops at `x` needs nothing. A case that steps back recurses on
`log.push(x).drop_last()`, and the verifier does not know that this sequence is `log`. `=~=` asks it
to compare the two element by element (extensionality); afterwards it knows they are equal.
Placeholders: `log: Seq<(Ev, u64)>`, `e: Ev`, `t: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(log.push((e, t)).last() == (e, t));` | ✓ known |
| probe `assert(last_shut(log.push((Ev::Shut, t))) == Some(t));` | ✓ known |
| probe `assert(last_shut(log.push((Ev::Ping, t))) == last_shut(log));` | ✗ unknown |
| off R2 `assert(log.push((e, t)).drop_last() =~= log);` | ✗ postcondition `holder(log.push((e, t))) == match e {` · ✗ postcondition `last_shut(log.push((e, t))) == if e is Shut { Some(t) } else { last_shut(log) },` |

The first two probes are the cases that stop at the pushed event. The third is a step-back case:
unknown before the R2 line. In the exercise one assert serves both `ensures`, the `forall|k: Kind|`
clause included: the verifier proves that clause for an arbitrary `k`, with the fact in context.

## Part 3 · `try_issue`

Statement: `try_issue(cmd, now)` returns `legal_next(old log, cmd, now)`. When it returns `true`
the log is the old log with `(cmd, now)` pushed and the cache matches it (`well_formed`); when it
returns `false` the log is unchanged. The log is ghost, so the check can only read the cache.

### Refusing with `return false`

**R3 · `ensures r == P` on a `bool` result** puts both directions in the **goal list** at every
return: `return false` needs `!P` (a reason to refuse), and returning `true` needs `P`. An early
`if bad { return false; }` is the refusal; below it the code knows `!bad`. `well_formed` turns each
cache field into the spec fn that `P` reads (`self.holder == holder(self.log@)`), so the check is
written on the fields. Placeholders: `Door` with cache `holder`, `shut_at`; `P = may_badge(log, now)`.

| Experiment | Verifier |
|---|---|
| off R3 `if self.holder.is_some() { return false; }` | ✗ postcondition `r == may_badge(self.log@, now),` · ✘ `holder(old(self).log) is None` |
| probe `if self.holder.is_none() { return false; }` | ✗ unknown |

The probe is the guard turned around: it refuses exactly when the door is free, so `r == P` fails
at that `return false`.

### Recording the event in the ghost log

**R4 · a `Ghost<Seq<…>>` log field** changes the **goal list** of every method that records an
event. The exec line `self.log = Ghost(self.log@.push(x));` appends (exec code cannot assign to
`self.log@`). A lemma about `log.push(x)` (R2's `r2_push`), called in a `proof { }` block while
`self.log@` is still the old log, puts its `ensures` in the **context**; `well_formed` of the new
log needs them. Placeholders: `Door::r4_ping`, a heartbeat that changes no cache field.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r2_push(self.log@, Ev::Ping, now); }` | ✗ postcondition `final(self).well_formed(),` · ✘ `(mut_ref_future(old(self))).holder == holder((mut_ref_future(old(self))).log)` |
| off R4 `self.log = Ghost(self.log@.push((Ev::Ping, now)));` | ✗ postcondition `final(self).log@ == old(self).log@.push((Ev::Ping, now)),` |
| probe `assert(self.log@.drop_last() == old(self).log@);` | ✗ unknown |

Without the push, `well_formed` still holds (nothing changed), and only the log clause fails. The
probe shows again that `push` then `drop_last` is not known by itself: the lemma call is what
carries the fact over.

### Keeping the cache equal to the log

**R5 · a cache field tied to a spec fn of the log** (a `well_formed` conjunct
`self.f == spec_fn(self.log@)`) adds one **goal** per field whenever the log grows: each field
must become exactly that spec fn of the pushed log. A field the new event leaves unchanged needs no
line, because the lemma's `ensures` say the spec fn did not change either. Placeholders:
`Door::r5_shut`, which closes the door at second `now`.

| Experiment | Verifier |
|---|---|
| off R5 `self.holder = None;` | ✗ postcondition `final(self).well_formed(),` · ✘ `(mut_ref_future(old(self))).holder == holder((mut_ref_future(old(self))).log)` |
| off R5 `self.shut_at = Some(now);` | ✗ postcondition `final(self).well_formed(),` · ✘ `(mut_ref_future(old(self))).shut_at == last_shut((mut_ref_future(old(self))).log)` |
| probe `self.shut_at = Some(now + 1);` | ✗ unknown |

The probe stores a value off by one: `well_formed` asks for exactly `last_shut` of the new log.

### Worked combination

**W1 · R3 + R4 + R5 (+ R1 inside the check):** `w1_try_badge(id, now)` lets badge `id` in iff
`may_badge(old log, now)`. The check reads only the cache; a refusal returns `false` with nothing
changed; an accepted badge calls `r2_push` on the old log, sets the one field a Badge changes
(`holder`), and records the event.

| Experiment | Verifier |
|---|---|
| off W1 `if !ok { return false; }` | ✗ postcondition `r == may_badge(old(self).log@, now),` |
| off W1 `proof { r2_push(self.log@, Ev::Badge(id), now); }` | ✗ postcondition `final(self).well_formed(),` · ✘ `(mut_ref_future(old(self))).shut_at == last_shut((mut_ref_future(old(self))).log)` |
| off W1 `self.holder = Some(id);` | ✗ postcondition `final(self).well_formed(),` · ✘ `(mut_ref_future(old(self))).holder == holder((mut_ref_future(old(self))).log)` |
| off W1 `self.log = Ghost(self.log@.push((Ev::Badge(id), now)));` | ✗ postcondition `final(self).well_formed(),` · ✗ postcondition `r ==> final(self).log@ == old(self).log@.push((Ev::Badge(id), now)),` |

Without the lemma call it is the field Badge did *not* change (`shut_at`) that fails: the verifier
cannot step `last_shut` back past the new Badge entry. The exercise has the same shape with four
cache fields and four commands: ACT changes `open` and `act`, PRE changes `open` and `pre`, WR
changes `wr`, RD changes nothing.

## Traps

- **The log is ghost.** `try_issue` cannot read `self.log@` in exec code; every test goes through
  the cache fields, and `well_formed` says they equal the spec fns `legal_next` reads.
- **Call `lemma_push` with the old log**, before `self.log = Ghost(…)`. After the push,
  `self.log@` is the new log, and the call would be about a log one entry longer.
- **One level unfolds by itself, two do not.** The case that stops at the pushed command needs
  nothing; the case that steps back needs `log.push(x).drop_last() =~= log` (R2).
- **Update exactly the fields the command changes.** An RD changes no field; a WR only `wr`; an ACT
  `open` and `act`; a PRE `open` (to `None`) and `pre`. A missing update and a wrong value give the
  same error on `final(self).well_formed()`; the tree names the field.
- **Overflow on `p + gap`.** It is exec `u64` arithmetic. `in_range(prev)` (`p < 2^62`) and
  `gap <= 64` make it fit; that is why `well_formed` keeps every cached cycle below 2^62, and why
  `try_issue` requires `now < 2^62`.
- **`r == legal_next(…)` rules out "always refuse".** `return false` needs a reason to refuse.
- **The time-order `requires`** (`now` at least the last logged cycle) models the command bus. The
  proof does not use it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| test an `Option` in exec code | `match prev { Some(p) => …, None => … }`, or `o.is_some()` / `o.is_none()` | R1 |
| a bound on the payload for `p + gap` | `requires o matches Some(p) ==> p < K` | R1 |
| step a "latest" spec fn back past a push | `assert(log.push(x).drop_last() =~= log);` | R2 |
| `r == P` with an early refusal | `if !ok { return false; }`, with `ok` computed from the cache | R3 |
| use a lemma inside exec code | `proof { lemma_push(self.log@, cmd, now); }` before the log changes | R4 |
| append to a ghost log field | `self.log = Ghost(self.log@.push((cmd, now)));` | R4 |
| keep a cache field equal to its spec fn | set it to that spec fn of the pushed log: `self.act = Some(now);` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
