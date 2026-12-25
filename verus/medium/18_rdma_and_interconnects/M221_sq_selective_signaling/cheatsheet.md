# M221 · Selective signaling: a full send queue holds a signaled request: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and `impl` blocks, `u64`,
`&mut self` with `old(self)`/`final(self)`, `spec fn`, `Option`, `Set` with `contains` and
`insert`. **Seen before, repeated here** so the sheet stands alone: a result specified with `is`
and `<==>` (M217), an overflow that a test in front of it rules out, a `Ghost` field in an exec
struct and its assignment (M219's `posted`, here a `Ghost<Set<nat>>`), and an `exists` goal that
needs a witness (M011). **New here:** strengthening a predicate that does not survive a step on
its own, including a conjunct that holds only under a guard.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected: each queue pair, a send
queue plus a receive queue, talks to exactly one remote queue pair, and the hardware acknowledges
and retransmits) transport only. A host posts work requests to a **send queue (SQ)**: each becomes a
**WQE** (work queue element) in one of the SQ's slots, here a ring of 8, and the NIC executes them
in order. The host may reuse a slot only after it knows the NIC is done with it, and it learns that
from a **CQE** (completion queue entry) that the NIC writes after executing a WQE. Under **selective
signaling** (in ibverbs, the Linux userspace verbs library, a queue pair created with
`sq_sig_all = 0`) only the WQEs posted with `IBV_SEND_SIGNALED` produce a CQE. Because WQEs complete
in order, the CQE of WQE `j` tells the host that every WQE up to `j` is done, so slots up to `j` are
free again (`ci = j + 1`). The trap is a host that never signals: no CQE ever comes, the SQ fills,
and posting stalls for good. The fields: `pi` (producer index) counts WQEs posted, `ci` (consumer
index) counts slots freed, the ghost `done` counts WQEs the NIC has executed, the ghost set `sig`
holds the indices of signaled WQEs, and `run` counts the unsignaled WQEs posted since the last
signaled one. WQE `k` sits in slot `k % 8`. The frozen `safe()` says `ci <= done <= pi <= ci + 8`
and that a full SQ (`pi == ci + 8`) contains a signaled WQE `j` (`ci <= j < pi`): its CQE can free
the SQ. That it ever arrives is not proved (no liveness here): `safe()` is a state invariant. From an
empty SQ, 8 posts and no step of the NIC give a full SQ on which `post` keeps returning `None`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M221` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).wf()`, tree `safe() ✘` then `(exists \|j\| …) ✘` | the full-SQ clause of `safe()` is not known after the step: no known fact names a signaled WQE in `[ci, pi)` | a strong enough `inv` (R3), then a witness assert in `post` (R2) |
| postcondition not satisfied, on `r is None <==> …` | some return gives `None` when the SQ is not full, or `Some` when it is | return `None` exactly when full (R4) |
| possible arithmetic underflow/overflow on `self.run + 1` | nothing bounds `run` | a bound on `run` in `inv` (R3) |
| assertion failed on the witness assert | the asserted `sig@.contains(…)` is not known: `inv` does not give it, or it is asserted without its guard | the `inv` conjunct that gives it; assert the implication (R2) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | harmless: fix the listed ones and rerun |

In the trees Verus writes `old(self)`/`final(self)` as `mut_ref_current(old(self))`/
`mut_ref_future(old(self))`, a `Ghost` field `g@` as plain `g`, and `s.contains(x)` on a `Set` as
`s.to_iset().contains(x)`.

---

## Part 1 · `inv`

Statement: write `inv` so that `wf() == safe() && inv()` holds for `new()` (the empty SQ:
`pi = ci = run = 0`, `done = 0`, `sig` empty) and is kept by `post`, `nic_exec` and `on_cqe`.

**R3 · strengthening a predicate** changes the **goal list**. A property that every step keeps
appears in each step's `requires` and `ensures`. When it does not survive a step on its own, the
verifier is right to fail: some state satisfies it and the step breaks it. The cure is a stronger
predicate that rules those states out and still holds at the start. `safe()` is such a property:
it says nothing about the WQEs that are not yet in a full SQ, so from a state with 7 unsignaled
WQEs and no signaled one, an unsignaled post fills the SQ and breaks it. The counter `run` is what
rules that out. Write a predicate as one conjunct per line, each with `&&&`. Placeholders: the
guide's `struct Climb { at: u64 }`, a climber who takes two steps at a time and must never stand on
the broken step 7.

| Experiment | Verifier |
|---|---|
| off R3 `&&& c.at % 2 == 0` | ✗ postcondition `good(*final(c)),` |

**W1 · R1 + R2 + R3:** a walker at `pos` leaves pebbles (the ghost set `pebbles`) and must never
be 4 or more steps past the latest one, `marked(t)`. `marked` alone does not survive a step, so
`steady` adds where the latest pebble is: at `last`, with `last <= pos < last + 4`. Each walk
drops a pebble when asked, or when it would otherwise get 4 steps past `last` (forced). The assert
after the step names `last` as the witness for `marked`'s `exists`.

| Experiment | Verifier |
|---|---|
| off W1 `&&& t.last <= t.pos < t.last + 4` | ✗ overflow `if drop \|\| t.pos - t.last == 4 {` · ✗ postcondition `steady(*final(t)),` · ✘ `0 <= (mut_ref_current(t)).pos - (mut_ref_current(t)).last` |
| off W1 `&&& t.pebbles@.contains(t.last as nat)` | ✗ assertion `assert(t.pebbles@.contains(t.last as nat));` |
| off W1 `t.pebbles = Ghost(t.pebbles@.insert(t.pos as nat));` | ✗ assertion `assert(t.pebbles@.contains(t.last as nat));` |
| off W1 `assert(t.pebbles@.contains(t.last as nat));` | ✗ postcondition `steady(*final(t)),` · ✘ `marked((mut_ref_future(old(t))))` |

The exercise differs in two ways. `Sq` has no field for the latest signaled WQE: its index is
computed from `pi` and `run`. And at the start there is no signaled WQE at all (W1 starts with a
pebble at `last`), so that conjunct needs a guard saying one exists.

## Part 2 · `post`

Statement: when the SQ is full, return `None` and change nothing. Otherwise post WQE `pi`,
signaled exactly when `want || run == 7`: `sig` gains `pi` when signaled, `run` restarts at 0 or
grows by 1, `pi` grows by 1, and `Some(s)` reports the choice. The slot it overwrites,
`pi - 8`, has been executed (`pi - 8 < done`): that follows from `safe()`.

**R1 · a `Ghost` field assignment** `s.g = Ghost(e);` changes the **context**: afterwards
`s.g@ == e`. The field is spec-only state carried in an exec struct, so `e` may use spec
operations such as `Set::insert`. A `u64` becomes a `nat` with `as nat`, which is exact.
Placeholders: the guide's `struct Diary { day: u64, starred: Ghost<Set<nat>> }`.

| Experiment | Verifier |
|---|---|
| off R1 `d.starred = Ghost(d.starred@.insert(d.day as nat));` | ✗ postcondition `final(d).starred@ == old(d).starred@.insert(old(d).day as nat),` · ✘ `(mut_ref_future(old(d))).starred == (mut_ref_current(old(d))).starred.insert((mut_ref_current(old(d))).day)` |
| probe `assert(d.starred@.contains(d.day as nat));` | ✓ known |

**R2 · an `exists` goal needs a witness** (it changes the **goal**). The verifier does not search
for a `j`. It proves `exists|j| s.contains(j) && P(j)` only when a term `s.contains(w)` with
`P(w)` is already known, and an assert puts it there. In the exercise the fact that names the
latest signaled WQE holds only once one exists, so assert the implication
`guard ==> sig@.contains(w)`: a bare `assert(sig@.contains(w))` fails while there is none.
Placeholders: `Diary`, `recent(d)`: some starred day among the last three.

| Experiment | Verifier |
|---|---|
| off R2 `assert(d.starred@.contains(d.day as nat));` | ✗ postcondition `recent(*final(d)),` |

**R4 · an `Option` result** specified with `r is None <==> P` and `r matches Some(n) ==> Q(n)`
changes the **goal list**. A return of `None` needs `P` (and here an unchanged `*final(j)`); a
return of `Some(n)` needs `!P` and `Q(n)`. `r matches Some(n)` tests the variant and names its
payload for the rest of the clause. So `if P { return None; }` comes first. Placeholders: the
guide's `struct Jar { left: u64 }`.

| Experiment | Verifier |
|---|---|
| probe `return None;` | ✗ postcondition `r is None <==> old(j).left == 0,` · ✘ `(mut_ref_current(old(j))).left == 0` |
| probe `return Some(j.left);` | ✗ postcondition `r is None <==> old(j).left == 0,` · ✗ postcondition `r matches Some(n) ==> n == old(j).left && final(j).left == old(j).left - 1,` |
| off R4 `if j.left == 0 { return None; }` | ✗ overflow `j.left = j.left - 1;` · ✘ `0 <= (mut_ref_current(j)).left - 1` |

The missing guard shows up first as the underflow: after a failed check Verus assumes it and goes
on, so only one error is reported. In the exercise the guard is `self.pi - self.ci == 8`, and the
subtraction is safe because `wf` gives `ci <= pi`.

## Part 3 · `nic_exec`

Statement: the NIC executes WQE `done` (`done < pi`): `done` grows by 1 and nothing else
changes. One Ghost assignment (R1). It needs no assert with the `inv` of Part 1, because `inv`
names the signaled WQE of a full SQ. With `inv` too weak, `nic_exec` fails as well:
"postcondition not satisfied" on `final(self).wf()`.

## Part 4 · `on_cqe`

Statement: the host takes the CQE of the signaled WQE `j` (`ci <= j < done`), which frees every
slot up to `j`: `ci` becomes `j + 1`. `j < done <= pi` keeps `j + 1` in `u64`. Afterwards
`pi < ci + 8` (because `j >= ci`), so the full-SQ clause holds with nothing to show.

## Traps

- **`safe()` is not inductive.** Keeping only `safe()` (inv `true`) fails in `post` and also in
  `nic_exec`, which changes only `done`: the `exists` in a `requires` is not turned into a usable
  fact on its own, so no known term names the signaled WQE.
- **Bound `run`.** `self.run + 1` overflows unless `inv` bounds `run`; the forced signal at
  `run == 7` is what keeps it at most 7.
- **No signaled WQE at the start.** `new()` has `pi == run == 0` and `sig` empty. A conjunct that
  names "the latest signaled WQE" needs a guard, or `new()` fails it; and the witness assert in
  `post` must carry the same guard.
- **An index computed from `pi` and `run` in spec code is an `int`.** `sig` holds `nat`s, so
  write `(…) as nat`. The cast is exact only where the `int` is known to be `>= 0`: under your
  guard.
- **`None` changes nothing:** `*final(self) == *old(self)`. Return before any assignment.
- **`self.pi == self.ci + 8` vs `self.pi - self.ci == 8`:** both verify (`ci <= pi < 2^63`), but
  the second does not depend on the bound on `pi`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| update a ghost field | `self.g = Ghost(self.g@.insert(x as nat));` | R1 |
| prove `exists\|j\| s.contains(j) && P(j)` | `assert(s.contains(w));` with `P(w)` known | R2 |
| a witness that exists only under `c` | `assert(c ==> s.contains(w));` | R2 |
| a property that a step breaks on its own | add `&&&` conjuncts that rule out the bad states and hold at the start | R3, W1 |
| `None` exactly when `P`, state unchanged | `if P { return None; }` first; `ensures r is None <==> P, r is None ==> *final(self) == *old(self)` | R4 |
| a clause about the payload | `r matches Some(s) ==> Q(s)` | R4 |
| "latest marked position" without a field | compute it from the counters, guarded by "one exists" (W1 keeps it in a field and needs no guard) | Part 1 note after W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
