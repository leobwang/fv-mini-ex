# M226 · Data before flag on one RC queue pair: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, `spec fn`, `Seq`,
`int`/`nat`, `forall`. **Seen before, repeated here** so the sheet stands alone: unfolding a
recursive spec fn on a prefix with `drop_last` and `=~=` (M037 R6). **New here:** `Map` with
`insert`, `m[x]` and `m.dom().contains(x)`; `take` on a sequence; a proof by induction (a
`proof fn` that calls itself with `decreases`); strengthening a statement that is not inductive;
and stating two facts about the same index as two `forall`s.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. A
queue pair (QP) is the pair of send and receive queues of one connection; RC means the
connection is reliable and in order. An RDMA WRITE is *one-sided*: the requester's NIC (network
adapter) puts bytes straight into the responder's memory, and no responder software runs or is
told. So a responder that wants to know when a message has arrived polls memory. The common
idiom: the requester writes the message into the message's own slot in the responder's memory
(here message `i` goes to address `i`), then writes a *flag* word (here the count of finished
messages, `i + 1`, at address `-1`: negative, so it can never collide with a data slot), and
the responder's CPU spins on the flag. The idiom is correct only if the flag can never be seen
before the data it covers. The model's ordering rule, frozen in the spec, is that the writes of
one RC QP are placed in *post order*, the order in which the requester queued (posted) its work
requests: at every moment memory is the first `k` writes of the program applied in order, for
some `k`. Nothing is assumed across QPs. This rule models common NIC and host behaviour, which
flag-polling designs such as FaRM and HERD rely on; it is stronger than what IBA itself
guarantees. IBA lets a responder rely on the data of an RDMA WRITE only after a later operation
it can observe completing (a SEND, an RDMA WRITE with immediate data, an atomic) has completed;
it does not promise that a later plain RDMA WRITE of a flag lands after the earlier data. So
this proof shows the idiom correct under the ordering rule, not under the bare IBA spec. Memory is a `Map<int, int>`
from address to value, and an address in the map's domain is one that has been written.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M226` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on a clause of a lemma proved by induction | the hypothesis from the recursive call, plus one unfolding, does not give that clause at `k` | the unfolding step (R2), the recursive call (R3), or a stronger statement (R4) |
| postcondition not satisfied, on a `forall` whose body is `A && B` | often a trigger problem: the hypothesis `forall` fires only on a term from `B`, and the goal `A` does not contain it | split it into two `forall`s (Traps) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| note: function body check: not all errors may have been reported | Verus stopped listing failures for that function; more clauses may be unproved | nothing: fix the listed ones and rerun |
| note: recommendation not met (`m[x]` with `x` maybe not in `m.dom()`, `s[i]` maybe out of range) | information printed next to a real error, not an error itself | nothing |
| type annotations needed (on `map![b => 0]`) | a bare literal in a map literal has no type yet | write `0int` |
| note: automatically chose triggers for this expression … | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees `s.take(k)` appears as `s.subrange(0, k)`, `m.dom().contains(x)` as
`m.dom().to_iset().contains(x)`, `m[x]` as `m.index(x)`, a parameter `k` as `old(k)` and `e as
nat` as `clip(nat, e)`.

---

## Part 1 · `lemma_flag_covers_data`

Statement: `prog(data)` writes `data[i]` to address `i`, then `i + 1` to `flag() = -1`, for
`i = 0, 1, …`. `placed(data, k)` is memory after the first `k` writes, applied to `init()` =
`{flag() => 0}`. If `0 <= k <= prog(data).len()` and the flag reads `j + 1`, then every slot
`0 <= i <= j` is in the domain and holds `data[i]`. The proof is an induction on `k`, but not of
this statement (R4): of a stronger helper that you write.

### Memory as a map

**R1 · `m.insert(a, v)`, `m[x]`, `m.dom().contains(x)`** change the **context**: after the insert,
`a` is in the domain and `m[a] == v`, and every other key keeps its membership and its value. "Other"
means the verifier knows the keys differ. For a key it cannot tell apart from `a` it knows
nothing, so an insert at `b` can hide an earlier insert at `a`. `map![a => v]` is a one-key map.
Placeholders: `m: Map<int, int>`, keys `a b: int`.

| Experiment | Verifier |
|---|---|
| off R1 `a != b,` | ✗ postcondition `m.insert(a, 1).insert(b, 2)[a] == 1,` · ✘ `old(m).insert(old(a), 1).insert(old(b), 2).index(old(a)) == 1` |
| probe `assert(m.insert(a, 1)[a] == 1);` | ✓ known |
| probe `assert(m.dom().contains(b));` | ✗ unknown |
| probe `assert(map![b => 0int].dom().contains(b) && map![b => 0int][b] == 0);` | ✓ known |

Without `a != b` the domain clause still verifies (the insert at `b` keeps `a` either way); only
the value is lost. In the exercise the slots are `>= 0` and the flag is `-1`, so a flag write never
touches a slot, and a data write never touches the flag or another slot: the solver sees both by
itself.

### Unfolding on a prefix

**R2 · `assert(s.take(k + 1).drop_last() =~= s.take(k));`** changes the **context**. `s.take(k)` is
the first `k` elements of `s`. A recursive spec fn that peels off the last element (`last_stop` in
the guide, `apply` in the exercise) unfolds `f(s.take(k + 1))` into `f(s.take(k + 1).drop_last())`
plus the last element, and to reach `f(s.take(k))` the verifier needs the two sequences to be
equal. `=~=` makes it compare them element by element. The last element, `s.take(k + 1).last() ==
s[k]`, it knows by itself (the probe). Placeholders: the guide's lift log `s: Seq<int>`,
`last_stop(s)` = floor ↦ last step at which the lift stopped there, `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.take(k + 1).last() == s[k]);` | ✓ known |
| off R2 `assert(s.take(k + 1).drop_last() =~= s.take(k));` | ✗ postcondition `last_stop(s.take(k + 1)) == last_stop(s.take(k)).insert(s[k], k),` |

### Induction

**R3 · a `proof fn` that calls itself on `k - 1`** is a proof by induction. The call changes the
**context**: the `ensures` at `k - 1` (the induction hypothesis) becomes known, and the body
proves the `ensures` at `k` from it plus one unfolding of the spec fn. `if k > 0 { … }` keeps the
call off the base case `k == 0`, which the verifier proves alone. `decreases k` is required: the
call adds the goal that `k - 1 < k` and `k - 1 >= 0`, and without the clause Verus rejects the fn
before verifying ("recursive function must have a decreases clause"). Placeholders: the guide's
walker, `steps(k) = (l, r)`, the left and right steps after `k` steps, starting on the left foot.

| Experiment | Verifier |
|---|---|
| probe `assert(steps((k - 1) as nat).0 == k / 2);` | ✗ unknown |
| off R3 `r3_steps((k - 1) as nat);` | ✗ postcondition `steps(k).0 == (k + 1) / 2,` · ✗ postcondition `steps(k).1 == k / 2,` · ✘ `steps(old(k)).0 == clip(nat, old(k) + 1) / 2` · ✘ `steps(old(k)).1 == old(k) / 2` |

The probe sits before the call: the hypothesis is not known yet there.

### A statement too weak to induct on

**R4 · strengthening** changes the **goal** of the induction. "The right foot is never ahead",
`steps(k).1 <= steps(k).0`, is true but not inductive. After a right step the hypothesis `r <= l` at
`k - 1` gives only `r + 1 <= l + 1`; it cannot tell that the right foot was one behind just
before. Prove an *exact* statement by induction instead, every quantity as a formula in `k` (R3's
`l == (k + 1) / 2`, `r == k / 2`), and get the weak statement from it. In `r4_weak` the
recursive call stays (so `off R4` shows the hypothesis alone failing), and the step is the call
of the exact lemma; once R4 is on, the recursive call is not needed. Placeholders: as in R3.

| Experiment | Verifier |
|---|---|
| off R4 `r3_steps(k);` | ✗ postcondition `steps(k).1 <= steps(k).0,` |

The exercise's statement is of this kind. Its hypothesis at `k - 1` says "if the flag read
`j' + 1` then, …" about whatever the flag held then, and after a flag write the new flag value is
`k / 2`, which nothing connects to the old one. The helper says what the flag holds after `k`
writes, and which slots are written, as formulas in `k`.

### Worked combination

**W1 · R3 + R2 + R1:** the guide's shuttle lift, `shuttle(n)` = lobby, 1, lobby, 2, …, stops at
floor `f >= 1` exactly once, at step `2f - 1`. After the first `k` steps every floor with `2f <= k`
is in `last_stop`, at step `2f - 1`. Induction on `k` (R3); in the step, R2's lemma at `k - 1`
unfolds `last_stop` one step; the insert at the new step's floor leaves the other floors alone
(R1). Here the bare `=~=` assert is not enough and the lemma's map equation is; in the exercise the
bare assert is enough. Two `forall`s, one for the domain and one for the value (Traps).

| Experiment | Verifier |
|---|---|
| off W1 `w1_shuttle(n, k - 1);` | ✗ postcondition `forall\|f: int\| 1 <= f && 2 * f <= k ==> last_stop(shuttle(n).take(k)).dom().contains(f),` · ✗ postcondition `forall\|f: int\| 1 <= f && 2 * f <= k ==> last_stop(shuttle(n).take(k))[f] == 2 * f - 1,` · ✘ `last_stop(shuttle(old(n)).subrange(0, old(k))).dom().to_iset().contains(f)` · ✘ `last_stop(shuttle(old(n)).subrange(0, old(k))).index(f) == 2 * f - 1` |
| off W1 `r2_unfold(shuttle(n), k - 1);` | ✗ postcondition `forall\|f: int\| 1 <= f && 2 * f <= k ==> last_stop(shuttle(n).take(k)).dom().contains(f),` · ✗ postcondition `forall\|f: int\| 1 <= f && 2 * f <= k ==> last_stop(shuttle(n).take(k))[f] == 2 * f - 1,` · ✘ `last_stop(shuttle(old(n)).subrange(0, old(k))).dom().to_iset().contains(f)` · ✘ `last_stop(shuttle(old(n)).subrange(0, old(k))).index(f) == 2 * f - 1` |

W1 needs no strengthening: a floor's one stop is never overwritten, so its hypothesis carries
over. The exercise is W1 with R4 added: its helper also carries the flag's value, and that clause
is what lets the induction go through a flag write.

## Traps

- **The frozen statement is not inductive** (R4). Inducting on it directly, or a helper without
  the flag clause, fails. Measured on a copy of the solution with the flag clause deleted:
  "postcondition not satisfied" on the helper's `dom().contains(i)` forall and on the lemma's
  ensures.
- **Two `forall`s, not one over `&&`.** With `forall|i| … ==> m.dom().contains(i) && m[i] ==
  data[i]` Verus picks `data[i]` as the trigger. In the induction step the goal
  `m.dom().contains(i)` mentions no `data[i]`, so the hypothesis from the recursive call never
  fires for it: "postcondition not satisfied" on that forall (measured). Split it, and each
  `forall` gets its own trigger.
- **Slot `i` is written by write `2 * i`**, counting from 0, so after `k` writes the written slots
  are those with `2 * i < k`. `2 * i <= k` is one too many, and the helper fails on both foralls.
  `i < k / 2` (the slots of finished messages) also works, because the step unfolds `apply` far
  enough to see the last data write.
- **`take` and `drop_last` need the `=~=` step** (R2). Without it, or without the recursive call,
  the helper fails on its flag clause and its domain forall, and Verus adds "not all errors may
  have been reported".
- **`m[x]` outside the domain is some value, not an error.** That is why the spec asks for
  `dom().contains(i)` as well as the value. `init()` puts the flag in the domain from the start.
- **`decreases k` is required** on the helper, or Verus stops before verifying.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a one-key map; add a key | `map![a => 0int]`; `m.insert(a, v)` | R1 |
| a value, a membership | `m[x]`, `m.dom().contains(x)` | R1 |
| an insert that leaves key `x` alone | needs `x != a` known (different signs, different ranges) | R1 |
| the first `k` elements | `s.take(k)` (tree: `s.subrange(0, k)`) | R2 |
| unfold a last-element spec fn on `s.take(k)` | `assert(s.take(k).drop_last() =~= s.take(k - 1));` | R2 |
| … when that is not enough | a lemma whose ensures is the one-step equation, called at `k - 1` | R2, W1 |
| proof by induction on `k` | `decreases k`, then `if k > 0 { lemma(…, k - 1); … }` | R3 |
| a statement that is not inductive | prove an exact one (each quantity a formula in `k`) and derive it | R4 |
| two facts about index `i` | two `forall`s, one per fact | W1, Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
