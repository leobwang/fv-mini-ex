# H108 · Fork and copy-on-write blocks: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**–**W3** are `w1_front_contains`, `w2_join` and `w3_run_ok`. Toggle its step, save,
and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, `if`/`else`,
`match` on an enum, `Seq`/`Set`/`Map` and their operations (`push`, `update`, `insert`, `remove`,
`dom()`, `contains`), structs. From M192: `assert(s[k] == x);` proves a goal `s.contains(x)`,
`let j = choose|j: int| … ;` names the index of a known one, and
`assert forall|x| P(x) implies Q(x) by { … }` proves a forall one instance at a time.
**New here:** a state machine written as spec fns, an inductive invariant found by
counterexamples to induction, a helper lemma whose `ensures` is a forall, proving a set
nonempty, set extensionality, `Map::new` over a domain, mentioning a trigger term, and
induction over a behavior.

**Domain words.** A *KV cache* holds the attention keys and values of every token a sequence has
seen. vLLM cuts it into physical *blocks* of 16 tokens, and a sequence's *block table* lists its
blocks in order. Several sequences may *share* a block: *fork* (parallel sampling, where one
prompt gets several completions, and beam search) gives the child the parent's table without
copying any block, and each block's *reference count* says how many tables name it. A sequence
appends tokens to its last block. If that block is shared, the append would change what the
other holders read, so vLLM first copies it into a fresh block: *copy-on-write*. A block whose
reference count drops to 0 returns to the *free* pool. Here `holders[b]` is the set of sequences
whose table names `b`, so its size is the reference count; *safety* says these sets are exactly
right, no free block is in use, and no block is lost.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H108` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `ensures inv(st2)` | some conjunct of `inv` at the new state is not proved; the ✔/✘ tree marks which | read the `✘` line: supply the missing fact with an `assert` (R2, R3, R6), or, if the old state could really break it, strengthen `inv` (R1) |
| assertion failed, on an `assert forall … by { }` | one instance of the forall is not proved from the `by` block | add the missing fact inside the block |
| precondition not satisfied, at a milestone call | the caller does not know the callee's `requires` (often `inv` at the old state) | the induction hypothesis (R5), or a conjunct `inv` lacks |
| precondition not satisfied, at a helper call, with `✘ t.no_duplicates()` | the helper needs a fact `inv` does not provide | add that fact to `inv` (it must also be kept by every step) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(st2)` is the parameter `st2`; `x.to_iset().contains(q)` is `x.contains(q)`; `empty()` is `Set::empty()`; `tmp%` is an argument at a call |
| note: recommendation not met (pointing into `map.rs`) | a map is read at a key not known to be in its domain; information only, printed beside a real error | nothing, or the domain fact (R4) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | fix the listed ones and save again |

In this exercise the trees are long: `./check verus H108` prints the last 25 lines of Verus's
output and only the message and location of each earlier error. `./check -v verus H108` prints
all of it.

---

## Part 1 · `inv`

Statement: `inv(st)` is the invariant. It must contain `safety(st)` (behavior_safe needs it), hold
at `init`, and be kept by every step. Its body is yours.

### Counterexamples to induction

**R1 · an invariant conjunct** changes the **goal list**. "Every state of every run is ok" is a
statement about whole runs. An invariant `inv` turns it into three small goals: `inv` holds at the
start, every step keeps `inv`, and `inv ==> ok`. The ok property alone is rarely kept: some state
is ok but one step takes it to a bad state. If no run reaches that state, it is a
**counterexample to induction**: the step lemma does not know that the state is unreachable, so
`inv` must say something that rules it out. Each conjunct you add must itself hold at the start
and be kept. Placeholders: a `Meter` with `ticks` and `total`; a `Bump` adds `ticks` to `total`
and one to `ticks`; ok means `total >= 0`. The state `ticks == -5, total == 0` is ok, and a Bump
makes it not ok; `ticks >= 0` rules it out.

| Experiment | Verifier |
|---|---|
| off R1 `&&& m.ticks >= 0` | ✗ postcondition `r1_inv(m2),` |

In the exercise the tree shows which conjunct broke. For example, `✘
old(st2).tables.index(q).index(i) < 16` in `grow_preserves` comes from an old state whose free set
holds a block 99, which Grow then puts into a table: "only the real blocks are ever free" is
missing.

### Maps rebuilt over a domain

**R4 · `Map::new(d, f)`** is the map with domain `d` whose value at each key `k` in `d` is `f(k)`.
It changes the **context** only for keys known to be in `d`: `Map::new(d, f)[k] == f(k)` needs
`d.contains(k)`, and at a key outside `d` the value is unknown. Fork in the exercise rebuilds
`holders` with `Map::new(st.holders.dom(), …)`, so a fact about every block `b < 16` needs
`st.holders.dom().contains(b)` for each such `b`: an `inv` conjunct. Placeholders: a fleet
`fleet: Map<nat, Set<nat>>` from car to riders, a car `c`, a new rider `p`.

| Experiment | Verifier |
|---|---|
| off R4 `fleet.dom().contains(c),` | ✗ postcondition `Map::new(fleet.dom(), \|k: nat\| fleet[k].insert(p))[c] == fleet[c].insert(p),` |

## Part 2 · `behavior_safe` and the milestones

Statement: for a behavior `bh` with its steps `steps` (`is_behavior`), every state `bh[k]` is
safe. The milestones `grow_preserves`, `fork_preserves`, `write_preserves`, `free_preserves`
(each step keeps `inv`) and `inv_at` (the induction) are optional.

### Nonempty sets

**R2 · a goal `s != Set::empty()`** is proved only from a member the verifier knows:
`assert(s.contains(x));` changes the **context** by naming one, and the goal follows. The member
must be a term it can evaluate, such as the value a set was built with (`riders.insert(p)`
contains `p`, `set![s]` contains `s`). In the exercise every no-leak goal (`free.contains(b) ||
holders[b] != Set::empty()`) for a block whose holder set was just built needs this.
Placeholders: a car's riders `riders: Set<nat>`, a new rider `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(riders.insert(p) != Set::<nat>::empty());` | ✗ unknown |
| off R2 `assert(riders.insert(p).contains(p));` | ✗ postcondition `riders.insert(p) != Set::<nat>::empty(),` |

### Set extensionality

**R3 · `assert(s =~= t);`** on two sets changes the **context**: the verifier compares them member
by member, and afterwards knows `s == t`, so every fact about `t` holds for `s`. Here `p` is not a
rider, so `riders.remove(p)` equals `riders`, which is nonempty. The verifier does not compare
sets on its own unless the equality is written in the `assert`/`ensures` itself. Placeholders:
`riders: Set<nat>`, a non-rider `p`.

| Experiment | Verifier |
|---|---|
| probe `assert(riders.remove(p) == riders);` | ✓ known |
| off R3 `assert(riders.remove(p) =~= riders);` | ✗ postcondition `riders.remove(p) != Set::<nat>::empty(),` |

The probe passes: an `==` between sets written in the `assert` itself is also compared member by
member (ANNOTATION_EFFECTS). Both forms work as the step; `=~=` says what it does.

### Firing a forall fact

**R6 · mentioning a trigger term** changes the **context**. A forall fact (from `requires` or an
unfolded spec fn) is used only at terms that match its trigger. When the goal mentions other
terms only, the fact never fires, and the verifier reports the goal unproved although it follows.
`assert(<the trigger term at the right arguments>);` (or any assert that mentions it) fires the
fact there. In the exercise, safety's reference-count conjunct has the trigger
`st.holders[b].contains(q)`: free_preserves's no-use-after-free goal and the privacy goal of
`cow_write_is_private` mention only `tables[q].contains(…)`.
Placeholders: `fleet: Map<nat, Set<nat>>` (car to riders), `seat: Map<nat, nat>` (rider to car),
a car `c` whose riders are exactly `{d}`, a rider `p != d`.

| Experiment | Verifier |
|---|---|
| probe `assert(seat[p] != c);` | ✗ unknown |
| off R6 `assert(!fleet[c].contains(p));` | ✗ postcondition `seat[p] != c,` |

### A sequence fact for every value at once

**W1 · M192's witness and choose, inside an `assert forall`, as a helper lemma** whose `ensures`
is a forall over the value `y`. One call then gives the fact at every `y` that a later goal
mentions: the `ensures`' trigger is the `contains` term, so the goals about `t.push(b)` or
`t.update(i, b_new)` in a milestone fire it with no further work. The body proves both
directions: when `y` was in the old list, `choose` its index and name the entry where it went
(M192); the new value is named at its own index. Placeholders: a queue of ticket numbers
`line: Seq<nat>`, a ticket `x` put at the front.

| Experiment | Verifier |
|---|---|
| off W1 `assert((seq![x] + line)[j + 1] == y);` | ✗ assertion `assert forall\|y: nat\| #[trigger] (seq![x] + line).contains(y)` · ✘ `empty().push(x).add(line).contains(y)` |
| off W1 `assert((seq![x] + line)[0] == x);` | ✗ assertion `assert forall\|y: nat\| #[trigger] (seq![x] + line).contains(y)` · ✘ `y == x` |

The exercise needs two such lemmas: what `t.push(x)` contains (for Grow), and what
`t.update(i, x)` contains (for copy-on-write). The second also needs `t.no_duplicates()` in its
`requires`: without it, `t[i]` might sit at a second index and survive the update.

**W2 · R2 + R4, inside an `assert forall`:** a rider `p` joins every car that serves a stop
(`joined`, a map rebuilt with `Map::new` over the old domain). Afterwards every car `0..7` is
parked or has a rider. Only the cars that gained `p` need help: a member (R2). The domain fact
in the `requires` (R4) is what lets the verifier read the rebuilt map at every `c < 8`. This is
Fork's no-leak goal.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|c: nat\| c < 8 ==> #[trigger] fleet.dom().contains(c),` | ✗ assertion `assert(joined(fleet, serves, p)[c].contains(p));` · ✗ assertion `c < 8 implies parked.contains(c)` |
| off W2 `assert(joined(fleet, serves, p)[c].contains(p));` | ✗ assertion `c < 8 implies parked.contains(c)` |

### Induction over a behavior

**R5 · a recursive `proof fn` with `decreases k`** is an induction on `k`. The call at `k - 1` is
the induction hypothesis: it changes the **context**, so the invariant at `ms[k - 1]` is known.
`meter_run` gives the step `moves[k - 1]` from `ms[k - 1]` to `ms[k]` (its forall fires on the
term `moves[k - 1]`), and a `match` on that step calls the step lemma for its kind. For `k == 0`
the start state satisfies the invariant by itself. Placeholders: a run `ms: Seq<Meter>` with its
`moves: Seq<Move>`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_inv_at(ms, moves, k - 1);` | ✗ postcondition `r1_inv(ms[k]),` · ✗ precondition `r1_inv(m),` · ✘ `old(ms).index(old(k)).ticks >= 0` |

Without the hypothesis the verifier knows nothing about `ms[k - 1]`: the step lemma's `requires`
(`r1_inv` at `ms[k - 1]`) fails, and so does the postcondition.

**W3 · R5 + M192's `assert forall`:** every meter of a run is ok. The `by` block calls the
induction lemma at `k`; `meter_ok` is a conjunct of the invariant, so nothing more is needed.
This is `behavior_safe`.

| Experiment | Verifier |
|---|---|
| off W3 `assert forall\|k: int\| 0 <= k < ms.len() implies meter_ok(#[trigger] ms[k]) by { r5_inv_at(ms, moves, k); }` | ✗ postcondition `forall\|k: int\| 0 <= k < ms.len() ==> meter_ok(#[trigger] ms[k]),` |

## Part 3 · `cow_write_is_private`

Statement: from a safe state `st`, after `Write(s, b_new)`, `s` is the only holder of its last
block, and no other sequence's table names that block, so the token `s` writes is seen by no one
else. Only `safety(st)` is known, not `inv`.

No new entry: the in-place case is R6 again (Part 2). The reference-count conjunct fires only at
a holder-set membership, and the privacy goal mentions only q's table; the SKELETON says where
to mention it.

## Traps

- **Safety is not an invariant.** Starting with `inv = safety(st)` gives seven error messages in
  four milestones (the summary line says `4 errors`: it counts failing functions). Do not prove them away one by one: each `✘` line points at a state no
  behavior reaches, and one conjunct rules out many of them (R1).
- **`holders[b]` at a block outside `holders.dom()` is an unknown set.** Fork's `Map::new` copies
  the old domain, so an `inv` without "every block 0..15 is in the domain" leaves Fork's new
  holder sets unknown (R4).
- **Write replaces the last entry only.** If the old last block also sat at an earlier index,
  copy-on-write would leave `s` in the table of a block whose holder set no longer has `s`. The
  update helper needs `no_duplicates`, and so does `inv`.
- **A set is known nonempty only through a member** (R2). `set![s] != Set::empty()` and
  `x.insert(dst) != Set::empty()` both need `assert(….contains(…))`.
- **`Seq::contains` is an exists.** Goals about `t.push(b).contains(y)` need an index; a known
  `contains` needs `choose`. Put both in a helper lemma with a forall `ensures` (W1) instead of
  repeating them per milestone.
- **A forall fires only at its trigger** (R6). An assert that mentions the trigger term at the
  right arguments is often the whole proof.
- **`assert forall … ==> …` does not assume the left side** inside its `by` block: write `implies`.
- **The trees are long.** `./check verus H108` can cut off the top of one, and lists an earlier
  error without its tree; run `./check -v verus H108` to see every `✘`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| find a missing `inv` conjunct | read the `✘` of a failing `ensures inv(st2)`; add the fact that rules out the bad old state | R1 |
| read a `Map::new` map at `k` | know `d.contains(k)` for its domain `d` | R4 |
| prove `s != Set::empty()` | `assert(s.contains(x));` for a member `x` | R2 |
| two sets are equal | `assert(s =~= t);` | R3 |
| fire a forall fact the goal does not trigger | `assert(<its trigger term>);` | R6 |
| a `contains` fact for every value | helper `proof fn` with `ensures forall\|y\| #[trigger] t.op(…).contains(y) <==> …`, body `assert forall … by { choose …; assert(t2[j] == y); }` | W1 |
| a forall goal over blocks, each needing a member | `assert forall\|b\| b < 16 implies … by { if … { assert(….contains(…)); } }` | W2 |
| the invariant at every state of a behavior | `proof fn inv_at(…, k) decreases k { if k > 0 { inv_at(…, k - 1); match steps[k - 1] { … } } }` | R5 |
| a property at every state | `assert forall\|k\| 0 <= k < bh.len() implies P(#[trigger] bh[k]) by { inv_at(…, k); }` | W3 |
| a goal `s.contains(x)` / a known one | `assert(s[k] == x);` / `let j = choose\|j: int\| …;` | M192 |
