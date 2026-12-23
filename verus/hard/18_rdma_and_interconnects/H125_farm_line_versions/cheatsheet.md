# H125 · FaRM per-line versions make one READ consistent: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**–**W2** are `w1_inv` (with `w1_keeps` and `w1_ok`) and `w2_run_ok`. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match` on an enum, structs and enums, `Seq` and its indexing, `Option` fields read with
`is Some` and `->0`. From M227: a spec-level state machine read as a list of allowed steps,
struct update syntax `S { f: e, ..s }`. From M192: `assert forall|x| P(x) implies Q(x) by { … }`.
**Seen before, repeated here** so the sheet stands alone: an inductive invariant found by
counterexamples to induction, and induction over a behavior (H108, H121); a witness for an
`exists` goal (M224 R4); a bound that makes a wrapped number name one value (H121).
**New here:** an `exists` inside an invariant, about a copy taken in the past; a window of 256
that two 8-bit truncations must share; `Seq::update` facts and the length they need; milestones
that need no body once the invariant is right.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. A
program drives its **NIC** (network interface card) through **verbs**, the operations it posts
to it: RDMA WRITE, RDMA READ, SEND and 8-byte atomics. An **RDMA READ** lets one machine copy
bytes out of another machine's memory without that machine's CPU taking part: the remote NIC
reads the memory by DMA (direct memory access) and sends the bytes back. Memory moves in
**cache lines** of 64 bytes. FaRM assumes, and this model takes as given, that the NIC reads
each line atomically: cache-coherent DMA on the host provides that, and the IB spec says
nothing about it. A READ that spans several lines reads them one at a time, in an order IB
does not fix, and a local **writer** on the remote machine may change memory in between. M227 showed that a version number kept only in the header line cannot vouch for the
other lines of the same READ. **FaRM** (Microsoft's distributed memory system, NSDI 2014) puts
the low bits of the object's version into *every* cache line. Here the object has four lines:
line 0, the **header** `hdr` (a **lock** bit, the full version `ver`, one data word), and three
**data lines** `lines[k]`, each holding `ver8`, the low 8 bits of the version that wrote it, and
one data word. Version `v` writes `hist_hdr(v)` into the header and `hist(v, k)` into data line
`k`; `line_of(v, k)` is that data line, bits and word. The writer **Lock**s the header, writes
each data line for version `ver + 1` (**WriteLine**), and **Commit**s once every line has it:
one header write that unlocks and installs `ver + 1` with its word. The reader accepts when the
header it got is unlocked and every data line's 8 bits equal the header's `ver % 256`. Eight
bits repeat every 256 versions: a line written exactly 256 versions later carries the same bits
and different data, the **ABA problem**. The frozen **window bound** (Commit needs
`ver < read_start + 254` while the READ is active) rules that out. `tv[k]`, the full version
that wrote `lines[k]`, is a ghost mirror of `ver8`: the READ never sees it.

**The state machine.** A state `st: FarmState` is the object (`hdr`, `lines`, `tv`) plus the
READ (`active`, `read_start`, `got_hdr`, `got`). `init` says what the first state is. Each step
is a spec fn `lock(st, st2)`, `write_line(st, st2, k)`, … that is true when `st2` may follow
`st` by that step: a guard on `st`, and `st2` given as `st` with some fields replaced.
`next_step(st, st2, step)` picks the step's spec fn. A **behavior** is a sequence of states `bh`
with `bh[0]` an initial state and `steps[k]` a step from `bh[k]` to `bh[k + 1]` (`is_behavior`).
`behavior_safe` says every state of every behavior is safe: that is a statement about whole
behaviors, which an invariant turns into three statements about one state or one step.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H125` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on step_preserves's `inv(st2)` | some conjunct of `inv` at the new state is not proved; the ✔/✘ tree marks which | read the `✘` line and ask which step could break it from a state your `inv` allows: strengthen `inv` to rule that state out (R1) |
| postcondition not satisfied, on inv_safe's `safety(st)` | `inv` does not pin down the version of what the READ got | a conjunct about the READ's copies, or a narrower window (R2, R3) |
| precondition not satisfied, at a milestone call | the caller does not know the callee's `requires` (here `inv` at the old state) | the induction hypothesis (R5), or the call that gives it |
| assertion failed, on an `assert forall … by { }` | one instance of the forall is not proved from the `by` block | add the missing call inside the block |
| a ✘ line on an `exists` in your `inv` | an `exists` goal with no known value for `t` (R2): either no fact names one, or the facts that would bound it are missing | the conjuncts that say what each data line holds (3) and how far its version can be from the header's (4, 5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(st2)` is the parameter `st2`; `x.0` is `x->0`; `tmp%` is an argument at a call; `tmp%%` is one side of a comparison that Verus named (inside an `exists`, the bounds of `t`); `clip(nat, e)` is `e` as a `nat` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | fix the listed ones and save again |

The trees can be long: `./check verus H125` prints the last 25 lines of Verus's output and only the
message and location of each earlier error. `./check -v verus H125` prints all of it.

---

## Part 1 · `inv`

Statement: `inv(st)` is the invariant. It must hold at `init`, be kept by every step, and imply
`safety(st)`. Its body is yours. In this exercise the three obligations then verify with empty
bodies: all the work is in `inv`, and the milestones' errors are how you find it.

### Counterexamples to induction

**R1 · an invariant conjunct** changes the **goal list**. "Every state of every run is ok" is a
statement about whole runs. An invariant `inv` turns it into three small goals: `inv` holds at the
start, every step keeps `inv`, and `inv ==> ok`. The ok property alone is rarely kept: some state
is ok but one step takes it to a bad state. If no run reaches that state, it is a
**counterexample to induction**: the step lemma does not know that the state is unreachable, so
`inv` must say something that rules it out. Each conjunct you add must itself hold at the start
and be kept. Placeholders: a `Teapot` with `water` and `cups`; `Pour` pours one cup while there is
water; ok means `cups <= 10`. The state `water == 5, cups == 10` is ok, and a Pour makes it not
ok; `water + cups == 10` rules it out.

| Experiment | Verifier |
|---|---|
| off R1 `&&& p.water + p.cups == 10` | ✗ postcondition `r1_inv(p2),` |

In the exercise, `inv = safety(st)` fails on step_preserves with `✘` under both parts of
`consistent`. A counterexample: the READ already holds a wrong word but still lacks one line, so
the state is not accepted and counts as safe; the ReadLine that fetches the last line makes it
accepted and inconsistent. No behavior holds a wrong word, and `inv` must say so: what the READ's
copies can be at all.

### What a copy can be: an exists

**R2 · an `exists` goal** is proved only from a term that matches the exists' trigger, here
`stamp(t)`: the verifier does not search for a value. `assert(c == stamp(w));` puts the term
`stamp(w)` in the context, and the goal follows at `t = w`. An `exists` **fact** in the context
works the other way round: the verifier names its value by itself, and every fact about it is
known (`r2_use` needs no step). Placeholders: a crate tag `c: Tag` (`digit`, `weight`), the week
`w`; `stamp(t)` is the tag of a crate packed in week `t`: digit `t % 10`, weight `3 * t`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(c == stamp(w));` | ✗ postcondition `exists\|t: nat\| t <= w && c == #[trigger] stamp(t),` |
| probe `assert(c.weight <= 3 * w);` | ✓ known |
| probe `assert(c.weight == 3 * w);` | ✗ unknown |

The second probe fails because the `exists` says only that *some* week `t <= w` produced the tag.
In the exercise the READ keeps a line's 8 bits and word, not its version, so what you can say
about a copied line is an `exists` over versions. Choose its trigger so that, at the ReadLine
that copies `lines[k]`, a term your object conjuncts already mention is the witness: then no
assert is needed.

### Two truncations in one window

**R3 · a bound** makes a wrapped number name one value. `a % 10 == b % 10` says only that `a` and
`b` differ by a multiple of 10. Once both lie in one window of 10 consecutive values
(`lo <= a, b <= lo + 9`) they differ by less than 10, so they are equal. With a literal modulus
the verifier does this arithmetic by itself: the bounds are the whole proof. Placeholders: two
weeks `a b: nat`, the window's start `lo`.

| Experiment | Verifier |
|---|---|
| off R3 `b <= lo + 9,` | ✗ postcondition `a == b,` |

In the exercise the modulus is 256. Your `inv` must put the version of the header the READ got
and the version of each line it got inside one window of at most 256 values; then equal low 8
bits mean the same version, and the same version means the same word. That is all of inv_safe.
The window's ends come from the frozen bound and from how far a data line can run ahead of the
header. Make the window one wider and inv_safe fails: that is the ABA problem the frozen bound
prevents.

### Updated sequences

**R4 · `s.update(i, x)`** changes the **context** only when `0 <= i < s.len()` is known: then the
result has `s`'s length, `x` at index `i`, and `s[j]` at every other index. Without the length,
`0 <= i < 3` says nothing about `s.len()`, and nothing about the updated sequence is known.
Placeholders: a rack of pegs `pegs: Seq<int>`, an index `i`, a value `x`.

| Experiment | Verifier |
|---|---|
| off R4 `pegs.len() == 3,` | ✗ postcondition `pegs.update(i, x).len() == 3,` · ✗ postcondition `pegs.update(i, x)[i] == x,` · ✘ `old(pegs).update(old(i), old(x)).len() == 3` |

WriteLine updates `lines` and `tv` at `k`, and ReadLine updates `got` at `k`: `inv` needs all
three lengths.

### Worked combination

**W1 · R1 + R2 + R3:** a depot. `week` counts weeks in full, and the crate on the loading bay is
always this week's (Tick moves to the next week and repacks). An auditor opens an audit in week
`since` and later takes one photo `snap` of the bay; while the audit is open, Tick may not go
more than 9 weeks past `since`. The auditor accepts a photo whose digit is `since`'s last digit,
and claims the crate was packed in week `since` (`audit_ok`). `w1_inv` has three conjuncts: what
the bay holds now (Photo copies it); the window; and what the photo shows: a crate packed in
*some* week between `since` and the current week (R2). The photo is a copy from the past: it is
not today's crate (the probe), but the week it shows stays in the window, because the week only
grows.

| Experiment | Verifier |
|---|---|
| off W1 `&&& d.bay == stamp(d.week)` | ✗ postcondition `w1_inv(d2),` · ✘ `old(d2).snap.0 == stamp(t)` |
| off W1 `&&& d.audit ==> d.since <= d.week <= d.since + 9` | ✗ postcondition `w1_inv(d2),` · ✗ postcondition `audit_ok(d),` |
| off W1 `&&& d.audit && d.snap is Some ==> exists\|t: nat\| d.since <= t <= d.week && d.snap->0 == #[trigger] stamp(t)` | ✗ postcondition `audit_ok(d),` |
| probe `&&& d.audit && d.snap is Some ==> d.snap->0 == stamp(d.week)` | ✗ postcondition `w1_inv(d2),` · ✘ `old(d2).snap.0 == stamp(old(d2).week)` |

The exercise has the same three layers, twice over: the object (lengths, the header's word, each
data line against its `tv[k]`, how far `tv[k]` can be from `ver`), the window (conjunct 5), and
the READ's copies (the header it got, and each line it got).

## Part 2 · `behavior_safe` and the milestones

Statement: every state of every behavior is safe. The milestones are the three obligations
(init_inv, step_preserves, inv_safe) and the induction inv_at.

### Induction over a behavior

**R5 · a recursive `proof fn` with `decreases k`** is an induction on `k`. The call at `k - 1` is
the induction hypothesis: it changes the **context**, so the invariant at `ps[k - 1]` is known.
`pot_run` gives the act `acts[k - 1]` from `ps[k - 1]` to `ps[k]` (its forall fires on the term
`acts[k - 1]`), and the step lemma for that act gives the invariant at `ps[k]`. For `k == 0` the
start state satisfies the invariant by itself. Placeholders: a run `ps: Seq<Teapot>` with its
`acts: Seq<Act>`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_inv_at(ps, acts, k - 1);` | ✗ precondition `r1_inv(p),` · ✗ postcondition `r1_inv(ps[k]),` · ✘ `r1_inv(tmp%)` |

Without the hypothesis the verifier knows nothing about `ps[k - 1]`: the step lemma's `requires`
(`r1_inv` at `ps[k - 1]`) fails, and so does the postcondition. In the exercise one step lemma
covers every kind of step, so inv_at needs no `match`: call step_preserves with `steps[k - 1]`.

**W2 · R5 + M192's `assert forall`:** every teapot of a run is ok. The `by` block calls the
induction lemma at `k`; `pot_ok` is a conjunct of the invariant, so nothing more is needed. In
the exercise, also call inv_safe at `bh[k]` in the block.

| Experiment | Verifier |
|---|---|
| off W2 `assert forall\|k: int\| 0 <= k < ps.len() implies pot_ok(#[trigger] ps[k]) by { r5_inv_at(ps, acts, k); }` | ✗ postcondition `forall\|k: int\| 0 <= k < ps.len() ==> pot_ok(#[trigger] ps[k]),` |

## Traps

- **Safety is not an invariant.** `inv = safety(st)` fails on step_preserves: a READ that holds
  a wrong word but lacks one line is not accepted, so it counts as safe, and the last ReadLine
  makes it accepted. Say what the copies can be (R1, R2).
- **A copy is not the current value.** The READ's `got[k]` was copied in the past; the writer may
  have rewritten `lines[k]` since. A conjunct `got[k]->0 == st.lines[k]` is not kept by
  WriteLine, just as W1's probe (the photo is today's crate) is not kept by Tick. Say which
  versions could have written the copy, with bounds that stay true as `ver` grows.
- **The window is exact.** Work out how late the header the READ got and each line it got can
  have been written, from the frozen bound and from WriteLine. Together with `read_start` the
  two ends must span at most 256 values, so equal 8 bits mean equal versions (R3). Make either
  upper end one larger and inv_safe fails: two versions 256 apart fit.
- **The lock test is not what saves you.** inv_safe never uses `!got_hdr->0.lock`: a header read
  while locked still has the full version `ver`, and a line written for `ver + 1` fails the 8-bit
  test. FaRM tests the lock for its transactions; here it is part of the frozen check, nothing
  more.
- **Commit's guard reads `tv`.** It says the writer wrote every data line in this round. Without
  it a line could fall 256 versions behind before the READ starts and pass the 8-bit test with
  old data, so the theorem would be false. Conjunct 4 is where your `inv` uses the guard.
- **`update` needs the length** (R4). Without `st.lines.len() == 3` (and `tv`, `got`) the
  updated sequences are unknown, and the ✘ line points at conjunct 3 or 7, not at a length.
- **Empty bodies are the goal, not a mistake.** With the full `inv`, init_inv, step_preserves and
  inv_safe verify with `{ }`. If one fails, the fix is almost always in `inv`.
- **The trees are long.** `./check verus H125` can cut off the top of one, and lists an earlier
  error without its tree; run `./check -v verus H125` to see every `✘`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing `inv` conjunct | read the `✘` of a failing `ensures inv(st2)`; add the fact that rules out the bad old state | R1 |
| prove `exists\|t\| P(t)` | `assert(P(w));` at a value `w`, mentioning the trigger term | R2 |
| use a known `exists` | nothing: its value and facts are known | R2 |
| what a copy taken in the past can be | `exists\|t: nat\| lo <= t <= hi && copy == #[trigger] f(t)`, with `lo`, `hi` that stay true | R2, W1 |
| equal truncations are equal | both values in one window of `M` consecutive values: `lo <= a, b <= lo + M - 1` | R3 |
| facts about `s.update(i, x)` | know `s.len()`, and `0 <= i < s.len()` | R4 |
| the invariant at every state of a behavior | `proof fn inv_at(…, k) decreases k { if k > 0 { inv_at(…, k - 1); step_preserves(bh[k - 1], bh[k], steps[k - 1]); } }` | R5 |
| a property at every state | `assert forall\|k\| 0 <= k < bh.len() implies P(#[trigger] bh[k]) by { inv_at(…, k); … }` | W2 |
