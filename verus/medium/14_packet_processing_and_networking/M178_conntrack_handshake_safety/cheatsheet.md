# M178 · Conntrack admits replies only after a handshake: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, recursive spec fns
with `decreases`, `Seq` with `s[k]`, `s.len()`, `s.last()`, `s.drop_last()`, `exists` and `forall`
in spec code, enums and structs, `match` in a spec fn. **New here:** an induction over a trace with
a recursive call on `s.drop_last()`, strengthening a statement until it is inductive, a bridging
`forall` that makes a fact about a shorter sequence fire on the longer one, and `s.take(k)`.

**Terms.** A *stateful firewall* (Linux *nf_conntrack*) keeps one state per connection and decides
each packet from that state. Here that state is the TCP tracker's own (its `ESTABLISHED` comes
after the final ACK), not iptables' `-m conntrack --ctstate ESTABLISHED`, which already matches the
first reply (the SYN-ACK). The model also lets every RST close the connection; real nf_conntrack
treats an RST on a new connection as invalid instead. *Orig* packets come from the side that opened the connection, *Reply*
packets go back to it. The TCP *three-way handshake* is SYN (Orig), SYN-ACK (Reply), ACK (Orig); an
*RST* (reset) tears the connection down in either direction. A *trace* `t: Seq<Ev>` is the events
the firewall has seen, oldest first; `run(t)` folds `step` over it from `New`, peeling off the last
event like most folds. `t.take(k)` is the first `k` events: positions `0 .. k-1`. An *inductive*
statement is one whose instance for `t.drop_last()` is enough to prove its instance for `t`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M178` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end of the lemma does not imply that clause | the recursive call (R1), a stronger statement (R2), or the bridging `forall` (R3) |
| postcondition not satisfied on a clause whose body is a `match` (your `inv`) | the tree lists one line per variant, `x is V ==> …`; `✘` marks the variants not proved | find the state whose fact is missing one step back (R2), or the fact that does not carry over (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| recursive function must have a decreases clause | a proof fn that calls itself has no `decreases`. Verus stops before verifying | add `decreases t.len(),` before the body |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression | information about a `forall`/`exists`, not an error (shown with `./check -v`); only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `t[a]` as `t.index(a)`, a parameter `t` as `old(t)` (for every
parameter, not only `&mut` ones), and the parts of a chained comparison `0 <= a < b < t.len()` as
`let tmp%% = … in tmp%% <= tmp%% && tmp%% < tmp%%`. A `match` on the state shows as
`run(old(t)) is SynSent ==> …`, then `!(run(old(t)) is SynSent) ==> run(old(t)) is SynRecv ==> …`,
one level per arm, each with its own ✔ or ✘.

---

## Part 1 · `lemma_reply_data_safe`

Statement: for a trace `t` and a position `0 <= k < t.len()` where `t[k]` is Reply Data and
`allow(run(t.take(k)), t[k])` holds, there are positions `a < b < c < k` with an Orig Syn at `a`, a
Reply SynAck at `b`, an Orig Ack at `c`, and no Rst at any position from `a` to `k - 1`.

### Induction over a trace

**R1 · a recursive call on `s.drop_last()`, under `decreases s.len()`**, changes the **context**:
it is the induction hypothesis for the trace without its last event. A fold such as `lvl` (or
`run`) unfolds one level by itself, from `lvl(s)` to `lvl(s.drop_last())`, but nothing is known
about `lvl(s.drop_last())` until the call adds the lemma's `ensures` for it. The call sits under
`if s.len() > 0`; `decreases s.len()` makes it prove the trace got shorter. Placeholders:
`lvl(s)`, a counter over `s: Seq<bool>` that each `true` raises by one, up to 2; the lemma
`0 <= lvl(s) <= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(lvl(s) == lvl(s.drop_last()) \|\| lvl(s) == lvl(s.drop_last()) + 1);` | ✓ known |
| off R1 `r1_lvl_range(s.drop_last());` | ✗ postcondition `0 <= lvl(s) <= 2` |

The probe shows the one-level unfolding is there without the call; the missing part is the range
of `lvl(s.drop_last())`.

### A statement strong enough to be inductive

**R2 · a stronger statement** changes the **goal list**: one more clause to prove, and in exchange
the recursive call hands that clause back for the shorter trace. "If `lvl(s) >= 2`, `s` has two
`true`s" alone is not inductive: `lvl` reaches 2 from 1 on a `true`, and the induction hypothesis
then says nothing, because it only speaks about level 2. The extra clause, "if `lvl(s) >= 1`, `s`
has a `true`", is exactly the fact one step back. Each `exists` over positions needs no witness
step here: the hypothesis gives its positions in `s.drop_last()`, whose entries unfold to `s`'s, and
the new last event is `s.last()`. Placeholders: `lvl` as in R1; the step is the extra `ensures`
clause.

| Experiment | Verifier |
|---|---|
| off R2 `lvl(s) >= 1 ==> exists\|i: int\| 0 <= i < s.len() && s[i],` | ✗ postcondition `lvl(s) >= 2 ==> exists\|i: int, j: int\| 0 <= i < j < s.len() && s[i] && s[j]` |

In the exercise the stronger statement is your `inv(run(t), t)`: one fact per state, and the
lemma's Established case is only one of them. Weakening `inv`'s SynSent case to `true` (on a copy)
gives "postcondition not satisfied" on `inv(run(t), t)`, with `✘` on the `run(old(t)) is SynRecv`
line of the tree: SynRecv is reached from SynSent, and then nothing is known about the Syn.

### Carrying a `forall` from the shorter sequence

**R3 · `assert(forall|j: int| 0 <= j < s.len() - 1 ==> #[trigger] s[j] == s.drop_last()[j]);`**
changes the **context**. A `forall` fact about `s.drop_last()` (here `all_pos(s.drop_last(), …)`,
in the exercise `no_rst(t.drop_last(), …)`) fires only on terms `s.drop_last()[j]`. A goal about
`s` produces terms `s[j]`. The verifier knows `s.drop_last()[j] == s[j]` as soon as it sees the
`s.drop_last()[j]` term, but it never builds that term from `s[j]`. This `forall`, triggered on
`s[j]`, does: at every `s[j]` the goal produces it adds `s.drop_last()[j]`, and the old fact fires.
Placeholders: `all_pos(s, lo, hi)`, "every entry of `s: Seq<int>` at positions `lo .. hi-1` is
positive"; the lemma carries it from `s.drop_last()` to `s` when `s.last() > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(lo < s.len() - 1 ==> s.drop_last()[lo] == s[lo]);` | ✓ known |
| probe `assert(all_pos(s, lo, s.len() - 1));` | ✗ unknown |
| off R3 `assert(forall\|j: int\| 0 <= j < s.len() - 1 ==> #[trigger] s[j] == s.drop_last()[j]);` | ✗ postcondition `all_pos(s, lo, s.len() as int)` |

The first probe: one entry is known once you write its term. The second: the old fact for the
same range is not, because nothing writes the terms for every `j`.

### Worked combination

**W1 · R1 + R3, then the result at `s.take(k)`:** `armed(s)` is a switch over a trace of integers
(1 arms it, an event `<= 0` disarms it, other events leave it). When it is armed, some event 1 armed
it and every event since was positive. The induction carries the position `a` by itself (R1); the
`all_pos` part needs R3's `forall`. At a prefix, the lemma for `s.take(k)` (length `k`, known by
itself) gives a fact about `s.take(k)`, and the same kind of `forall`, over positions below `k`,
carries `all_pos` from `s.take(k)` to `s`.

| Experiment | Verifier |
|---|---|
| off W1 `w1_armed_inv(s.drop_last());` | ✗ postcondition `armed(s) ==> exists\|a: int\| 0 <= a < s.len() && s[a] == 1 && all_pos(s, a, s.len() as int)` |
| off W1 `assert(forall\|j: int\| 0 <= j < s.len() - 1 ==> #[trigger] s[j] == s.drop_last()[j]);` | ✗ postcondition `armed(s) ==> exists\|a: int\| 0 <= a < s.len() && s[a] == 1 && all_pos(s, a, s.len() as int)` |
| probe `assert(s.take(k).len() == k);` | ✓ known |
| off W1 `w1_armed_inv(s.take(k));` | ✗ postcondition `exists\|a: int\| 0 <= a < k && s[a] == 1 && all_pos(s, a, k)` |
| off W1 `assert(forall\|j: int\| 0 <= j < k ==> #[trigger] s[j] == s.take(k)[j]);` | ✗ postcondition `exists\|a: int\| 0 <= a < k && s[a] == 1 && all_pos(s, a, k)` |

The exercise is W1 with R2 added: `armed` has one interesting state, the tracker has three
(SynSent, SynRecv, Established), and each needs its own fact in `inv` because each is reached from
the one before.

## Traps

- **Do not induct on the lemma itself.** Its `requires` asks for Reply Data at `k` allowed, which
  says nothing about the trace one event shorter. Prove `inv(run(t), t)` for every `t` first (R2).
- **`no_rst` belongs in every handshake case of `inv`**, not just in Established. Without it in the
  Established case (tried on a copy) the helper verifies, and the lemma fails with "postcondition
  not satisfied" on its `exists`: the helper then says nothing about resets.
- **The positions carry over, the `no_rst` fact does not** (R3). `t.drop_last()[a]` unfolds to
  `t[a]`, so the three positions need no step; the `forall` inside `no_rst` needs the bridge, in the
  helper (over `t.drop_last()`) and again in the lemma (over `t.take(k)`).
- **Stay with `drop_last`.** `run` peels off the last event. Stating the induction step with
  `t.push(e)` instead (a lemma `inv(s, t) ==> inv(step(s, e), t.push(e))`, tried on a copy) fails
  even with an assert about the new event: the entries of `t.push(e)` do not unfold from `t[a]`.
- **The trigger is on the longer sequence's term.** The bridge works because its trigger `t[j]` is
  the term the goal produces. With `#[trigger]` on `t.drop_last()[j]` instead (tried on a copy),
  the helper fails with "postcondition not satisfied" on `inv(run(t), t)`.
- **A `decreases` clause is required** on the helper, or Verus stops before verifying.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over a trace | `decreases t.len(),` and, under `if t.len() > 0`, `lemma(t.drop_last());` | R1 |
| a statement that is not inductive | prove a stronger helper: one fact per state, `match s { … }` | R2 |
| "some event x before the end" | `exists\|a: int\| 0 <= a < t.len() && t[a] == x` | R2 |
| several events in order | `exists\|a: int, b: int\| 0 <= a < b < t.len() && t[a] == x && t[b] == y` | R2 |
| carry a `forall` from `t.drop_last()` to `t` | `assert(forall\|j: int\| 0 <= j < t.len() - 1 ==> #[trigger] t[j] == t.drop_last()[j]);` | R3 |
| use the helper at a prefix | `lemma(t.take(k));` (`t.take(k).len() == k` is known) | W1 |
| carry a `forall` from `t.take(k)` to `t` | `assert(forall\|j: int\| 0 <= j < k ==> #[trigger] t[j] == t.take(k)[j]);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
