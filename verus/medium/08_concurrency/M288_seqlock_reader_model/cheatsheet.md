# M288 · Seqlock: accepted reads are published, and why the even check matters: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, structs and enums, `match`, `int` and `nat`,
`spec fn`, `proof fn`, lists of `&&&` lines, `Seq` (`s[i]`, `len`, `push`, `last`), reading a
`forall` and an `exists`, and recursive proof fns with `decreases`. No knowledge of threads in Verus
is needed. **New here:** carrying `Seq::contains` across a `push` with `choose`,
`assert forall … implies … by { … }`, a proof by cases on the action of a transition system, induction
along a run, and a concrete run as the proof of an `exists`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M288` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `inv(t)`, with ✘ on `safe(..)` | in some action, a logged pair is not known to be in `hist` | find the action with a `match` (R4), then prove it for each pair (R3) |
| assertion failed, on an `assert forall … by` line | the block does not prove the statement for an arbitrary `k` | name the index in the longer sequence (R1, R2) |
| precondition not satisfied, on `inv(s)` or `next(..)`, at a lemma call | the lemma was called before its facts are known, or with the wrong state or action | the recursive call first; check the indices (R5) |
| could not prove termination | the recursive call is not known to be at a smaller `k >= 0` | put it under `if k > 0` (R5) |
| assertion failed, on `valid_trace` | some state is not what the action makes of the one before it, or the action is not possible there | read the `✘` lines; assert that one action on its own (R7) |
| postcondition not satisfied, on the `exists` | no run was named, or the named run does not end in a torn state | assert `valid_trace` (R7); if that verifies, look for another run (W2) |
| note: recommendation not met | an index or a `choose` is not known to make sense there; it is printed only next to a real error | fix the error first |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed fact split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(t)` for the parameter `t`, `s.index(k)` for `s[k]`, `[a, b].view()` for
`seq![a, b]`, `clip(nat, p)` for `p as nat` (for example where `seq + 1` is stored in a `nat` field),
and `tmp%` for an argument of the call that failed. So `safe(old(t)) ✘` means that `safe(t)` is not
proved.

---

## Part 1 · `inv_step`

Statement: if `inv(s)` holds and the action `st` takes the system with the correct reader from `s` to
`t`, then `inv(t)` holds. `inv` says how far the writer is (`wpc`) and what `x` and `y` hold then. It
says that the reader's copies are still current as long as `seq == s1` and `s1` is even, and that every
pair in `got` is in `hist` (`safe`). The verifier proves all of it by itself except `safe(t)` after one
action.

### "The sequence contains it"

**R1 · `s.contains(y)` as a goal** means `exists|i| 0 <= i < s.len() && s[i] == y`. The step changes the
**context**: an `assert` about `s[i]` at the right `i` names the witness (the value that makes the
`exists` true). The verifier knows that `push` keeps the old entries, but it does not go and look at
index `i` of the longer sequence. For the entry just pushed it needs no help (second probe).
Placeholders: `s: Seq<int>`, a new entry `x`, an index `i` of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(s[i]));` | ✓ known |
| probe `assert(s.push(x).last() == x && s.push(x).contains(x));` | ✓ known |
| off R1 `assert(s.push(x)[i] == s[i]);` | ✗ postcondition `s.push(x).contains(s[i])` |

**R2 · `let i = choose|i: int| P(i);`** changes the **context**. When `exists|i| P(i)` is known, `i`
is a value with `P(i)`. So a known `s.contains(y)` gives an index, and R1 uses it for the longer
sequence. If the `exists` is not known, `choose` still gives an `i`, but nothing is known about it
(second probe). Placeholders: `y`, a value that `s` contains.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).contains(y));` | ✗ unknown |
| probe `let j = choose\|j: int\| 0 <= j < s.len() && s[j] == x; assert(s[j] == x);` | ✗ unknown |
| probe `assert(0 <= i < s.len() && s[i] == y);` | ✓ known |
| off R2 `assert(s.push(x)[i] == y);` | ✗ postcondition `s.push(x).contains(y)` |

**R3 · `assert forall|j| A(j) implies B(j) by { … }`** changes the **goal**: prove `B(j)` for one
arbitrary `j`, with `A(j)` known in the block. Afterwards the `forall` is known. It is needed when each
`j` has a witness of its own. Placeholders: `u: Seq<int>`, whose entries are all in `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(u[j]));` | ✓ known |
| off R3 `r2_take_the_index(s, x, u[j]);` | ✗ assertion `assert forall\|j: int\| 0 <= j < u.len() implies s.push(x).contains(#[trigger] u[j]) by {` |

### One case per action

**R4 · `match a { … }`** changes the **context**: each arm knows which action it was, so the step
relation says what the next state is. Fields that the action does not mention are unchanged. To find
the arms that need text, ask for the goal in every arm (first probe): only `Sell`, which makes the
sequence longer, fails. Placeholders: `p q: Hall`, a concert hall before and after the action `a`;
`sold`, the ticket numbers sold; `y`, one of them.

| Experiment | Verifier |
|---|---|
| probe `match a { Act::Sell { n } => assert(q.sold.contains(y)), Act::Arrive { n } => assert(q.sold.contains(y)), Act::Enter => assert(q.sold.contains(y)) }` | ✗ unknown |
| probe `assert(q.sold == p.sold.push(n));` | ✓ known |
| off R4 `r2_take_the_index(p.sold, n, y);` | ✗ postcondition `q.sold.contains(y)` |
| probe `assert(q.sold == p.sold);` | ✓ known |

### Worked combination

**W1 · R2 + R3 + R4:** every action of a hall with a check at the door keeps `honest`: each ticket that
was let in (`used`) had been sold. `Sell` makes `sold` longer, so the claim is proved again for each
entry of `used`. `Enter` makes `used` longer, but its new entry is in `sold` because of the check, and
that needs no text (last probe).

| Experiment | Verifier |
|---|---|
| probe `assert(q.used[j] == p.used[j] && p.sold.contains(p.used[j]));` | ✓ known |
| off W1 `assert(q.sold[i] == q.used[j]);` | ✗ assertion `assert forall\|j: int\| 0 <= j < q.used.len() implies q.sold.contains(#[trigger] q.used[j]) by {` |
| probe `assert(honest(q));` | ✓ known |
| probe `assert(forall\|i: int\| 0 <= i < p.sold.len() ==> q.sold[i] == p.sold[i]); assert(honest(q));` | ✓ known |

**A shorter way.** The last row of W1's table proves the same with no `choose` and no block: say once,
for all `i`, that the old entries are kept. The verifier then carries each old index over by itself.
In `inv_step` the same idea, one `assert(forall|v: int| ..);` about `s.hist` and `t.hist`, is a
complete proof, even without the `match`. The long way is worth knowing: it shows where the witness
comes from, and it still works when the index changes from one state to the next.

---

## Part 2 · `inv_at`

Statement: in a run of the system with the correct reader, `inv` holds in every state `tr[k]`. A run is
`tr`, its states, together with `steps`, the actions between them: `steps[k]` leads from `tr[k]` to
`tr[k + 1]`.

**R5 · induction along a run** changes the **context** twice. The recursive call gives the claim for
state `k - 1`. The lemma about one action carries it to state `k`. The recursive call has goals of its
own: `k - 1` must be smaller and still be a state of the run. State 0 has no state before it, so both
lines sit under `if k > 0`; the first probe shows the errors without the `if`. Placeholders:
`day(check, h, acts)`, a run `h` of the hall with the actions `acts`; `y`, a number sold at the start.

| Experiment | Verifier |
|---|---|
| probe `r5_along_the_run(check, h, acts, y, k - 1);` | ✗ termination `r5_along_the_run(check, h, acts, y, k - 1);` · ✗ precondition `0 <= k < h.len()` |
| off R5 `r5_along_the_run(check, h, acts, y, k - 1);` | ✗ precondition `p.sold.contains(y)` |
| probe `assert(act(check, h[k - 1], h[k], acts[k - 1]));` | ✓ known |
| off R5 `r4_by_action(check, h[k - 1], h[k], acts[k - 1], y);` | ✗ postcondition `h[k].sold.contains(y)` |

---

## Part 3 · `no_torn_read`

Statement: every run with the correct reader ends in a `safe` state: each accepted pair is a published
version.

**R6 · a lemma about every state, used at the last one** changes the **context**: a call puts the
lemma's `ensures` there, at the index you give. `h.last()` is `h[h.len() - 1]`, so that is the index.
`h.len()` itself is one too far (second probe). `len()` is a `nat` and the lemma's `k` is an `int`, so
that probe needs `as int`; `h.len() - 1` needs no cast, because a subtraction gives an `int`.
Placeholders: as in R5.

| Experiment | Verifier |
|---|---|
| probe `assert(h.last() == h[h.len() - 1]);` | ✓ known |
| probe `r5_along_the_run(check, h, acts, y, h.len() as int);` | ✗ precondition `0 <= k < h.len()` |
| off R6 `r5_along_the_run(check, h, acts, y, h.len() - 1);` | ✗ postcondition `h.last().sold.contains(y)` |

---

## Part 4 · `torn_read`

Statement: with the careless reader (`even == false`) there is a run whose last state is `torn`: the
pair accepted last is neither a published version nor the one being written.

**R7 · a whole run as the witness** meets a **goal** of the form "there is a run that ends like this",
an `exists` over two sequences. `assert(day(true, seq![..], seq![..]));` names both. Each state is
built from the one before it, `Hall { changed fields, ..s0 }`, in the form the action uses. The
verifier then checks the `forall` in `day` action by action, and reads the end off the last state.
Placeholders: `s0`, `s1`, `s2`, the states of a day on which ticket 7 is sold and then shown.

| Experiment | Verifier |
|---|---|
| probe `assert(day(true, seq![s0, s1], seq![Act::Sell { n: 7 }]));` | ✓ known |
| probe `assert(day(true, seq![s0, s1, s2], seq![Act::Sell { n: 7 }, Act::Arrive { n: 8 }]));` | ✗ assertion `assert(day(true, seq![s0, s1, s2], seq![Act::Sell { n: 7 }, Act::Arrive { n: 8 }]));` · ✘ `[s0, s1, s2].view().index(n + 1).hand == n` |
| off R7 `assert(day(true, seq![s0, s1, s2], seq![Act::Sell { n: 7 }, Act::Arrive { n: 7 }]));` | ✗ postcondition `day(true, h, acts) && h.last().waiting && h.last().hand == 7` |

In the second probe the action says 8 and the state `s2` says 7. The `✘` line names the field, `hand`.

**W2 · R7 for a design with a missing test:** a hall without the check at the door lets in a forged
ticket. To find the run, ask which action the missing test would have stopped (the two probes: the same
`Enter` is possible without the check and not with it). Then write the actions that lead there.

| Experiment | Verifier |
|---|---|
| probe `assert(act(false, s2, s3, Act::Enter));` | ✓ known |
| probe `assert(act(true, s2, s3, Act::Enter));` | ✗ assertion `assert(act(true, s2, s3, Act::Enter));` · ✘ `s2.sold.contains(s2.hand)` |
| off W2 `assert(day(false, seq![s0, s1, s2, s3], seq![Act::Sell { n: 7 }, Act::Arrive { n: 8 }, Act::Enter]));` | ✗ postcondition `day(false, h, acts)` |

## Traps

- **`hist` grows, and the old facts must be carried over.** The pairs in `got` have not changed at
  WEnd, but "`t.hist` contains it" is a new statement with its own witness (R1, R2).
- **The step belongs in the WEnd arm only.** In the Accept arm the last pair of `got` is new, and
  `safe(s)` says nothing about it. The even check does, and the verifier uses it without help.
- **`steps[k - 1]` leads to `tr[k]`,** not `steps[k]` (R5).
- **A valid run is not yet a torn one.** If the reader starts after WriteY, the careless reader accepts
  the pair that is being written: too early, but not a mix of two versions. `torn` asks for more.
- **Choose versions that differ in both words.** If the old and the new version share a word, the mixed
  pair is equal to one of the two.
- **The careless reader is not stopped by `seq == s1`** if its whole read fits between WBegin and WEnd:
  `seq` is odd and does not change. If a write begins or ends during the read, `seq == s1`
  alone rejects it. So each half of the check stops a different bad run.

### What the model leaves out

- **Fences.** The model is sequentially consistent. In real code the reads of `x` and `y` need fences or
  atomics, or the hardware and the compiler may move them out of the two reads of `seq`.
- **More threads.** There is one writer and one reader.
- **Grain.** Each action touches at most one shared word. Accept reads `seq` and logs the pair in one
  action.
- **Wrap-around.** `seq` is a `nat`, so it never overflows.
- **Progress.** Safety only: nothing here says that a read ever succeeds. A busy writer can make the
  reader retry forever.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `s` contains it, at a known index | `assert(s[i] == y);` | R1 |
| an index from `s.contains(y)` | `let i = choose\|i: int\| 0 <= i < s.len() && s[i] == y;` | R2 |
| a step for every `k` | `assert forall\|k: int\| A(k) implies B(k) by { … }` | R3 |
| a case per action | `match st { Step::WEnd => { … }, _ => {} }` | R4 |
| which action breaks the invariant | `assert(inv(t));` in every arm | R4 |
| a claim for every state of a run | `if k > 0 { recursive call at k - 1; lemma for one action }` | R5 |
| a claim for the last state | the lemma at index `tr.len() - 1` | R6 |
| the next state of a concrete run | `State { changed fields, ..s0 }` | R7 |
| "there is a run that .." | assert the run predicate on two `seq![..]` literals | R7, W2 |
