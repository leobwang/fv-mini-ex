# H119 · Directory MSI with in-flight invalidations: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 is
`r1_inv` with `r1_catch_keeps`; R5 is `r5_inv` with `r5_start`, `r5_catch_keeps` and `r5_ok`),
and entries **W1**–**W2** are `relay_inv` with `w1_step_keeps`, and `w2_run_ok`. Toggle its step, save, and watch the same errors appear. Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match` on an enum, structs and struct update syntax (`S { f: v, ..s }`), `#[verifier::opaque]`
and `reveal` (M001), `Seq` (`update`,
indexing), `Set` (`insert`, `remove`, `union`, `contains`, `subset_of`), `Option` (`is Some`,
`->0`). From H108: a state machine as spec fns with an invariant you write, induction over a
behavior, and `assert forall|x| P(x) implies Q(x) by { … }`. **Seen before, repeated here** so
the sheet stands alone: MSI states, SWMR and the ghost `last` (M211), counterexamples to
induction and induction over a behavior (H108). **New here:** a network as a `Set` of messages
(lost and reordered, never duplicated), invariant clauses about the messages in flight, a
broadcast as `Set::map`, facts about an `Option` field's payload, an invariant whose step lemma
then needs no proof beyond a `reveal`, and an opaque invariant that only its three obligations
reveal.

**The model.** A *directory* protocol keeps one cache line coherent without a shared bus (M211
snoops a bus; real many-core chips use a directory). Each core's copy is in one of three MSI
states: **I** (invalid, no copy), **S** (shared: a read-only copy; several cores may be S) and
**M** (modified: the one writable copy). The *directory* records who may hold the line: the
*owner* (the core it granted M) and the *sharers* (the cores it granted S). A core that wants to
read sends **GetS**; one that wants to write sends **GetM**. For a GetM the directory must first
take the line away from everyone else: it sends an **Inv** (invalidate) message to each holder,
and each holder drops its copy and answers with an **Ack**. Those messages travel over a network
and are *in flight* for a while: that window is the subject of this problem. Only when every Ack
is in does the directory **grant** M to the requester. Safety is **SWMR** (single writer,
multiple readers: when one core is M, every other core is I) plus the *data-value invariant*:
every readable copy (S or M) holds `last`, the value of the most recent write (`last` is ghost:
the hardware has no such register, it is there to state the property). Model choices, all in the
frozen spec: three cores; the network is a `Set<Msg>`, so a message can be lost (Lose) and
messages are received in any order, but never duplicated; each step is atomic. Data never
travels in a message: an M copy writes back to `mem` in the same step that downgrades or
invalidates it (GetS with an owner, RecvInv, Evict), and GetS and Grant read `mem`. The
directory serves one GetM at a time: GetS, GetM and an M eviction wait while one is pending. An
S copy is evicted silently, so `sharers` can still list a core that has dropped its copy, which
then just Acks its Inv. A lost Inv or Ack only means the Grant never comes: that is a liveness
problem, and this problem is about safety only.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H119` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `inv(old(s2))` and `function is opaque` under it | `inv`'s body is not known here: it is opaque | `reveal(inv);` in the three obligations; anywhere else, call the milestone that gives the fact (R5) |
| postcondition not satisfied, on `ensures inv(s2)` in `step_preserves` | some conjunct of `inv` at the new state is not proved, for some step; the ✔/✘ tree marks which conjuncts | if the old state could really break it, strengthen `inv` (R1); to see which step, put one step's spec fn (`grant(s, s2)`) in a scratch lemma's requires |
| `✘` under `safety(old(s2))` | the new state may break SWMR or the data clause: `inv` does not yet rule out the bad old state | a conjunct that relates the directory or the messages to the copies (R1, W1) |
| `✘` on a conjunct you just added | the new conjunct is itself not kept by some step | it needs its own supporting fact: repeat R1 on it |
| `✘ is_core(k)`, shown as `tmp%% <= tmp%%` / `tmp%% < tmp%%` | a range fact about a core id (`0 <= k < 3`) is not known; Verus prints `is_core`'s two comparisons with temporaries | a conjunct saying which ids can occur (a sharer, the owner, a message's core) (R2, R4) |
| precondition not satisfied, at a milestone call, `inv(tmp%)` | the caller does not know `inv` at that state | the induction hypothesis, the call at `k - 1` (R6), or `inv_at` before `inv_safe` (W2) |
| assertion failed, on an `assert forall … implies …` | the by block does not prove the body for an arbitrary `k` | call the lemmas that do (W2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(s2)` is the parameter `s2`; `tmp%` is an argument at a call; `s.to_iset().contains(x)` is `s.contains(x)` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | harmless: fix the listed ones and save again |

In this exercise the trees are long: `./check verus H119` prints the last 25 lines of Verus's
output and only the message and location of each earlier error. `./check -v verus H119` prints
all of it.

---

## Part 1 · `inv`

Statement: write the invariant `inv(s)`: facts about a state that hold at `init`, are kept by
every step, and give `safety`. `safety` alone is not kept (R1).

### Counterexamples to induction

**R1 · an invariant conjunct about two messages** changes the **goal list**. "Every state of
every behavior is safe" becomes three obligations about one state or one step: `inv` at the
start, `inv` kept by every step, `inv ==> safety`. If `inv` is too weak, the step lemma fails on a
**counterexample to induction**: a state that `inv` allows, that no run reaches, and that one
step takes to a bad state. The fix is a conjunct that rules it out. With a network, the bad state
is often about two messages at once. In the guide, `one_baton` (if someone holds the baton, none
is in flight) is not kept by Catch: with nobody holding it and both `Pass(1)` and `Pass(2)` in
flight, runner 1 catches and `Pass(2)` is still flying. The conjunct "two Pass notes in flight
are the same note" rules that out. In the exercise `inv = safety(s)` fails the same way, and one of
the conjuncts you add is of this kind: an `Ack(k)` in flight means `Inv(k)` is no longer in
flight. A close relative ties a message to the directory instead of to a second message: an
`Inv(k)` in flight means `k` is not in `acks` yet. Placeholders: `r: Relay`, `Note::Pass(k)`.

| Experiment | Verifier |
|---|---|
| off R1 `&&& forall\|j: int, k: int\| #[trigger] r.notes.contains(Note::Pass(j)) && #[trigger] r.notes.contains(Note::Pass(k)) ==> j == k` | ✗ postcondition `r1_inv(r2),` |

### Facts about the messages in flight

**R2 · `forall|k| net.contains(Msg::Inv(k)) ==> P(k)`**, a fact about every message of one kind,
in the **context** survives what the network does, with no help: `insert` of a message of the
other kind, `insert` of a message of this kind when `P` holds for it, and `remove` (a message
lost or received). The verifier knows that `Pass(k)` and `Thanks(j)` are different messages, and
what a set contains after one `insert` or `remove`. What it cannot do is invent the fact: it must
already be known, in the exercise as a conjunct of `inv`. Put `#[trigger]` on
`net.contains(Msg::Inv(k))`, the term every step's set operation produces. Placeholders:
`notes: Set<Note>`, `n: Note`, `is_runner(k)`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|k: int\| #[trigger] notes.contains(Note::Pass(k)) ==> is_runner(k),` | ✗ postcondition `forall\|k: int\| #[trigger] notes.remove(n).contains(Note::Pass(k)) ==> is_runner(k),` · ✗ postcondition `notes.insert(Note::Thanks(j + 7))` · ✘ `is_runner(k)` |
| probe `assert(notes.insert(Note::Thanks(9)).contains(Note::Pass(9)) ==> notes.contains(Note::Pass(9)));` | ✓ known |

**R3 · `h.map(|x: int| Msg::Inv(x))`** is a broadcast: the set of one message to each member
of `h` (GetM sends `holders(s).remove(c).map(…)`). In the **context**,
`h.map(f).contains(m)` means "some `x` in `h` has `f(x) == m`" (an exists, from vstd's
`lemma_map_contains`, which is on by default), and the verifier unpacks it by itself:
`Pass(k) == Pass(x)` gives `k == x`, and a `Thanks` is never a `Pass`. So a fact about every
member of `h` carries to every message of `net.union(h.map(f))`. The other direction needs no
help either (the probe). A lambda cannot appear inside a trigger, so the guide names the set
`passes(h)`. Placeholders: `h: Set<int>`, `passes(h) = h.map(|x: int| Note::Pass(x))`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|k: int\| #[trigger] h.contains(k) ==> is_runner(k),` | ✗ postcondition `forall\|k: int\| #[trigger] notes.union(passes(h)).contains(Note::Pass(k)) ==> is_runner(k),` · ✘ `is_runner(k)` |
| probe `assert(h.contains(2) ==> passes(h).contains(Note::Pass(2)));` | ✓ known |

### Facts about an Option field

**R4 · `o is Some ==> P(o->0)`** in the **context**. `o->0` of a `None` is an unknown value, so
a fact about the payload is stated under `o is Some`; it then becomes usable in every step that
requires `o is Some`. `o == Some(k)` says both at once (`o is Some` and `o->0 == k`), which is
how to say "the directory names `k` as owner". In the exercise the payload facts are about
`owner` (a core, and M, when no GetM is pending) and `pending` (the requester is a core and not
M; write `let r = s.pending->0;` inside a block under `s.pending is Some ==>`). In the guide,
HandOn sends a Pass to `holder->0 + 1`, which is a runner only if the holder is. Placeholders:
`r: Relay`, `r.holder: Option<int>`.

| Experiment | Verifier |
|---|---|
| off R4 `r.holder is Some ==> is_runner(r.holder->0),` | ✗ postcondition `forall\|k: int\| #[trigger] r2.notes.contains(Note::Pass(k)) ==> is_runner(k),` |
| probe `assert(is_runner(r.holder->0 + 1));` | ✓ known |

**W1 · R1 + R2 + R4:** one invariant for every move of the relay (Throw, Catch, HandOn, Lose).
With the right conjuncts, `w1_step_keeps` has an empty body: the verifier unfolds `relay_inv`,
splits `relay_next`'s match, and the set facts need no help. Each conjunct is a step: drop one and
some move breaks another conjunct, which is how you find them (R1). This is the exercise's
`step_preserves`: once `inv` is right it needs nothing but `reveal(inv);`, since the exercise's
`inv` is opaque (R5).

| Experiment | Verifier |
|---|---|
| off W1 `&&& forall\|j: int, k: int\| #[trigger] r.notes.contains(Note::Pass(j)) && #[trigger] r.notes.contains(Note::Pass(k)) ==> j == k` | ✗ postcondition `relay_inv(r2),` · ✘ `one_baton(old(r2))` |
| off W1 `&&& r.holder is Some ==> is_runner(r.holder->0)` | ✗ postcondition `relay_inv(r2),` · ✘ `is_runner(k)` |
| off W1 `&&& forall\|k: int\| #[trigger] r.notes.contains(Note::Pass(k)) ==> is_runner(k)` | ✗ postcondition `relay_inv(r2),` · ✘ `is_runner(old(r2).holder.0)` |

The second and third rows are R1 in action: each conjunct is what keeps the other one true
(HandOn needs the holder's fact to send a good Pass, and Catch needs the Pass fact to make a good
holder).

## Part 2 · `behavior_safe` and the milestones

Statement: every state of every behavior is safe. The milestones are `inv`'s three obligations
(`init_inv`, `step_preserves`, `inv_safe`) and the induction `inv_at`.

### An opaque invariant

**R5 · `#[verifier::opaque]` on the invariant, and `reveal(inv);`** `inv` is opaque: its body is
unknown everywhere, also in its own file, so `inv(s)` is only a name. A known `inv(s)` proves the
goal `inv(s)` and nothing else. `reveal(inv);` changes the **context**: from that line to the end
of its block the body is known, in the `requires` and in the `ensures` (whose tree then splits
`inv(s2)` into its conjuncts, which is what you read in R1). So exactly the three lemmas that
need the body reveal it: `init_inv`, `step_preserves`, `inv_safe`. Every other proof treats
`inv` as a name and gets facts about it only by calling them, which keeps their contexts small
and means a change to `inv`'s conjuncts touches only those three lemmas. Without the reveal, the
error is the bare `inv(old(s2))` with `function is opaque` under it, and no conjuncts. In the
guide the invariant is `r5_inv` (`one_baton` plus R1's two-note conjunct); `r5_start` and
`r5_ok` reveal it too. Placeholders: `r: Relay`, `r5_inv`.

| Experiment | Verifier |
|---|---|
| off R5 `reveal(r5_inv);` | ✗ postcondition `r5_inv(r2),` |

### Induction over a behavior

**R6 · a recursive `proof fn` with `decreases k`** is an induction on `k`. The call at `k - 1`
is the induction hypothesis: it changes the **context**, and afterwards the invariant at
`rs[k - 1]` is known. The step lemma for the step from `rs[k - 1]` to `rs[k]` then gives it at
`rs[k]`. `k == 0` is the start. The invariant is opaque (R5), so `init(bh[0])` (here: holder 0,
no notes) does not give it by unfolding: call the start lemma (`r5_start`, in the exercise
`init_inv`). Placeholders: `rs: Seq<Relay>`, `who: Seq<int>`.

| Experiment | Verifier |
|---|---|
| off R6 `r5_start(rs[0]);` | ✗ postcondition `r5_inv(rs[k]),` |
| off R6 `r6_inv_at(rs, who, k - 1);` | ✗ precondition `r5_catch_keeps(rs[k - 1], rs[k], who[k - 1]);` · ✘ `r5_inv(tmp%)` |

**W2 · R5 + R6 + H108's `assert forall`:** every relay of a run satisfies `one_baton`. The by
block calls the induction at each `k`, then `r5_ok` at `rs[k]`: `r5_inv` is opaque, so
`one_baton` does not follow from it by unfolding (the probe has only the induction). That is
`behavior_safe`: `inv_at` at `k`, then `inv_safe` on `bh[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|k: int\| 0 <= k < rs.len() implies one_baton(#[trigger] rs[k]) by { r6_inv_at(rs, who, k); }` | ✗ assertion `assert forall\|k: int\| 0 <= k < rs.len() implies one_baton(#[trigger] rs[k]) by { r6_inv_at(rs, who, k); }` |
| off W2 `assert forall\|k: int\| 0 <= k < rs.len() implies one_baton(#[trigger] rs[k]) by { r6_inv_at(rs, who, k); r5_ok(rs[k]); }` | ✗ postcondition `forall\|k: int\| 0 <= k < rs.len() ==> one_baton(#[trigger] rs[k]),` |

## Traps

- **Safety is not an invariant.** With `inv = safety(s)`, `step_preserves` fails. Each failure
  points at a state no behavior reaches; add the fact that rules it out (R1) instead of writing
  proof lines. The steps themselves need no proof beyond `reveal(inv);` once `inv` is right.
- **`inv` is opaque.** Every obligation starts with `reveal(inv);`, and so does a scratch lemma
  for one step. Without it the tree shows only `inv(old(s2))`, `function is opaque`, and no
  conjuncts to read. Outside the obligations, do not reveal: call `init_inv`, `step_preserves`
  or `inv_safe` (R5).
- **`step_preserves` does not say which step failed.** Its tree merges all eight steps. Copy it
  into a scratch lemma whose requires is one step (`recv_ack(s, s2, k)`, `grant(s, s2)`); that
  lemma's tree is then about that step alone. Delete it when `inv` is done.
- **Removing a conjunct removes it from the goal too.** When you drop a conjunct to test it, the
  `✘` lands on the conjuncts it supported (often `safety` or `mem == last`), not on itself.
- **The lengths.** `state` and `copy` each have three entries at `init`, and `update` keeps the
  length, but only `inv` carries that from one state to the next. Without it every
  `s.state.update(c, …)[k]` is unknown.
- **`mem` is current only when nobody is M.** GetS without an owner and Grant both read `mem`,
  and nothing else says `mem` holds `last`. The conjunct has a `forall` on the left of `==>`
  ("if no core is M, then …"); `mem == last` alone is false while some core is M.
- **The directory may list a core that has no copy.** An S copy is evicted silently, so
  "sharer implies S" is false. The true direction is "S implies sharer".
- **Messages are never duplicated, but `inv` has to say so.** RecvInv(k) puts `Ack(k)` in flight;
  if `inv` allowed `Inv(k)` to still be in flight next to it, RecvAck would put `k` into `acks`
  while `k` could still receive `Inv(k)` later. Say that an `Ack(k)` in flight means `Inv(k)` is
  not.
- **`o->0` of a `None` is an unknown value.** State payload facts under `o is Some ==>` (R4).
- **A lambda cannot be a trigger.** Write the trigger on `s.net.contains(Msg::Inv(k))`, never on
  a term containing `map(|k| …)`.
- **The trees are long.** `./check verus H119` can cut off the top of one, and lists an earlier
  error without its tree; run `./check -v verus H119` to see every `✘`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing `inv` conjunct | read the `✘` of a failing `ensures inv(s2)`; add the fact that rules out the bad old state | R1 |
| see which step breaks `inv` | a scratch lemma `requires inv(s), grant(s, s2), ensures inv(s2)` with body `reveal(inv);` | R1, R5 |
| two messages that cannot be in flight together | `forall\|j: int, k: int\| #[trigger] net.contains(A(j)) && #[trigger] net.contains(B(k)) ==> …` | R1 |
| a fact about every message of one kind | `forall\|k: int\| #[trigger] s.net.contains(Msg::Inv(k)) ==> P(k)` in `inv`; insert, remove keep it alone | R2 |
| one message to each member of a set | `h.map(\|k: int\| Msg::Inv(k))`; its members need no help either way | R3 |
| a fact about an Option field's payload | `s.pending is Some ==> { let r = s.pending->0; &&& P(r) … }` | R4 |
| "the directory names k" | `s.owner == Some(k)` | R4 |
| one invariant for every step | the conjuncts above; `step_preserves` then has the body `reveal(inv);` | W1, R5 |
| an invariant only its obligations see into | `#[verifier::opaque]` on `inv`; `reveal(inv);` as each obligation's body | R5 |
| the invariant at every state of a behavior | `proof fn inv_at(…, k) decreases k { if k == 0 { init_inv(bh[0]); } else { inv_at(…, k - 1); step_preserves(…); } }` | R6 |
| a property at every state | `assert forall\|k\| 0 <= k < bh.len() implies P(#[trigger] bh[k]) by { inv_at(…, k); inv_safe(bh[k]); }` | W2 |
| SWMR | `forall\|j, k\| … j != k && s.state[j] == Msi::M ==> s.state[k] == Msi::I` | model |
