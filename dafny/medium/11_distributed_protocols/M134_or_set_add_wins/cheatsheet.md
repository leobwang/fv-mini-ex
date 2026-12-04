# M134 · OR-set: unique tags and add-wins: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequence update `s[i := v]`, sets, maps, `exists` and `forall`; and M127's protocol
moves: an inductive invariant's three obligations, a witness for an `exists` goal, naming a known
`exists` with `:|`, splitting `Next` into its steps. **New here:** a CRDT (a replicated data type
whose replicas merge by union) with a ghost operation history, an `exists` invariant whose witness
is a map, extending that map at a fresh key, and the witness of a set comprehension.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M134` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at an `exists` line) | the `ensures` is an `exists` and no witness term is in the proof | `assert P(t);` at a concrete witness `t` (R1) |
| a postcondition could not be proved, reported at an `if` or `} else {` line | that branch's path ends without the `ensures` | the missing witness assert in that branch (W1) |
| assertion might not hold (+ related location at one conjunct of a predicate) | the asserted predicate fails at that conjunct for the arguments you gave | change the witness so that conjunct holds (the map without the new tag) |
| a postcondition could not be proved on this return path, related location only the `ensures x in S` with `S` a set comprehension | no element of the comprehension's range is in the proof to show `x` comes from | mention the element: `assert e in …;` (R5) |
| value does not satisfy the subset constraints of 'Node' (at a `:\|` line and where the name is used) | an untyped `var i, x :\| …` makes `i` an `int`, not a `Node` | give the bound variables their types: `var i: Node, x: Elem :\| …` (R3) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists, such as a step's parameter before the split on `Next` | split first: `if exists a :: StepA(…) { var a :\| StepA(…); … }` (R3) |

---

## Part 1 · `InitInv`

Statement: the OR-set is a ghost state machine. A state has `rep` (each replica's adds and
tombstones), `ctr` (each replica's add counter), `ops` (the ghost history: the operations
delivered to each replica) and `net` (every message ever sent: a replica's state with the ops
behind it). `WF` says the three sequences have length 3. `Init` is the start state; `Add`,
`Remove`, `Send` and `Merge` are the four kinds of step; `Next` is one step of any kind. The
inductive invariant is frozen: `Inv(s)` says some map `iss` from tags to elements satisfies
`Issued(s, iss)`, five facts plus `WF` (each replica and each message holds what its ops produce,
every add anywhere used a tag in `iss` for its own element, and every tag in `iss` is below its
node's counter). `InvSafe` (`Inv ==> Safety`) is given and verifies with an empty body: from a
known `exists`, the verifier uses the facts inside it by itself. So is `ConcurrentRemove` (Part
3). Neither is a hole: the learner's work is `InitInv`, `InvStep` and `AddWins`. `InitInv` has an `exists` as its
goal, and that the verifier will not do alone.

**R1 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it only tries terms already in the proof. Asserting `P` at a concrete `t`
puts the term `P(t)` in, and the `exists` follows. The witness can be any value: here it is a map,
written as a literal (`map[]`, `map[0 := 5]`). A wrong witness fails, and the related location is
the conjunct of `P` that fails at `t`. Placeholders: the guide's coat check `Room(next, hooks,
log)`, `Owns(r, m)` (hooks are what the log produces; `m` agrees with every hook; every key of `m`
is below `next`), `TicketInv(r)` (some `m` has `Owns(r, m)`).

| Experiment | Verifier |
|---|---|
| probe `assert TicketInv(r);` | ✗ unknown |
| probe `assert Owns(r, map[0 := 5]);` | ✗ assertion `&& (forall k: nat :: k in m ==> k < r.next)` |
| off R1 `assert Owns(r, map[]);` | ✗ postcondition `exists m: map<nat, int> :: Owns(r, m)` |

The first probe is the stub's situation: the `exists` is true, but nothing names an `m`. The
second has a key, 0, that is not below `next == 0`: a ticket from the future.

## Part 2 · `InvStep`

Statement: from `Inv(s)` and one `Next` step from `s` to `s'`, prove `Inv(s')`. Name the map
`Inv(s)` already has (R2), split off the `Add` steps (R3), and give each branch its map (R1): an
`Add` issues one tag, so its map gains that key (R4); no other step issues a tag. W1 does all of
it on the guide's machine.

**R2 · `var m: map<nat, int> :| Owns(r, m);`** changes the **context**. From a known `exists` (a
`requires`, or an earlier fact) it takes a name `m` with `Owns(r, m)` known, and nothing else
about `m`. The name is what you build the next witness from. Usually you declare and choose at
once. In the guide, `m` is declared first (as `map[]`) only so that the file still resolves with
the step commented out; the line after the step, `assert Owns(r.(next := r.next + 1), m);`, is an
R1 step built from the name. Placeholders: `r: Room` with `TicketInv(r)`,
`ensures TicketInv(r.(next := r.next + 1))`.

| Experiment | Verifier |
|---|---|
| probe `assert Owns(r, m);` | ✗ assertion `&& (forall k: nat, c: int :: (k, c) in r.hooks ==> k in m && m[k] == c)` |
| off R2 `m :\| Owns(r, m);` | ✗ assertion `&& (forall k: nat, c: int :: (k, c) in r.hooks ==> k in m && m[k] == c)` |

Before the step `m` is still the empty map, which agrees with no hook.

**R3 · `if exists c: int :: Hang(r, r', c) { var c: int :| Hang(r, r', c); … } else { … }`**
changes the **goal list**: one goal for the steps of that kind, one for all the others. A `:|`
needs a known `exists`: in the first branch the condition is one, so the `:|` names the step's
parameter. In the `else` branch that disjunct of `Step` is false, so the rest is known. In the
guide the rest is `Clear` alone; in the exercise it is `Remove`, `Send` or `Merge`, and the
verifier case-splits that disjunction by itself, so one `else` covers all three steps when they
need the same witness. Placeholders: `Step(r, r')`, which is
`(exists c: int :: Hang(r, r', c)) || Clear(r, r')`; the lemma returns the parameter of a `Hang`
step, `ensures Clear(r, r') || Hang(r, r', c)`, and `c` starts at `0` only so that the file
resolves with the step commented out.

| Experiment | Verifier |
|---|---|
| probe `assert Hang(r, r', c);` | ✗ unknown |
| off R3 `c :\| Hang(r, r', c);` | ✗ postcondition `ensures Clear(r, r') \|\| Hang(r, r', c)` |
| probe `assert Clear(r, r');` | ✓ known |

**R4 · `m[k := v]` with a fresh key `k`** changes the **context**: `k` maps to `v`, and every other
key keeps its value. An old key keeps its value only if it is not `k`, so "the update overwrites
nothing" needs `k` to be **fresh**, not already a key. A bound does that: every key of `m` is
below `k`. In the exercise the last conjunct of `Issued` is that bound, per node: every issued tag
`Tag(j, n)` has `n < ctr[j]`, so `Tag(i, ctr[i])`, the tag `Add(i, x)` issues, is not in `iss`.
Placeholders: `m: map<nat, int>`, `k: nat`, `v: int`.

| Experiment | Verifier |
|---|---|
| off R4 `requires forall j: nat :: j in m ==> j < k` | ✗ postcondition `ensures forall j: nat :: j in m ==> j in m[k := v] && m[k := v][j] == m[j]` |
| probe `assert k in m[k := v] && m[k := v][k] == v;` | ✓ known |
| probe `assert k !in m;` | ✓ known |

### Worked combination

**W1 · R2 + R3 + R4 + R1:** `Step` keeps `TicketInv`. Name the old map `m` (R2), split on `Hang`
(R3), and give each branch its map (R1). `Hang(c)` hands out ticket `r.next` for coat `c`, so its
map is `m[r.next := c]`, which overwrites nothing because every key of `m` is below `r.next` (R4).
`Clear` keeps `m`. The new map is named first (`var m' := m[r.next := c];`), then asserted: in the
exercise that keeps the solver's cost steady (see Traps). Keeping the old map in the `Hang` branch
fails at the conjunct the new hook breaks.

| Experiment | Verifier |
|---|---|
| probe `assert Owns(r', m);` | ✗ assertion `&& (forall k: nat, c: int :: (k, c) in r.hooks ==> k in m && m[k] == c)` |
| probe `assert r.next !in m;` | ✓ known |
| off W1 `assert Owns(r', m');` | ✗ postcondition `if exists c: int :: Hang(r, r', c) {` |
| off W1 `assert Owns(r', m);` | ✗ postcondition `} else {` |

A missing witness is reported at the branch whose path ends without it: the `if` line for the
first branch, the `} else {` line for the second. In the exercise, the old `iss` in the `Add`
branch fails once, at the conjunct "an add delivered to a replica used an issued tag": the new
`AddOp` in `ops[i]` has a tag that `iss` does not have yet. The exercise's `Add` branch is
`var iss' := iss[Tag(i, s.ctr[i]) := x];` then `assert Issued(s', iss');`.

## Part 3 · `AddWins`

Statement: if `AddOp(x, t)` was delivered to replica `i` and no remove delivered there observed
the entry `(x, t)` (`Unobserved`), then `x` is in `Lookup(rep[i])`. `AddWins` takes
`Unobserved` as a hypothesis; it does not define concurrency. The given lemma `ConcurrentRemove`
supplies that half: a remove at a replica `j` that has not received `AddOp(x, t)` (a remove
concurrent with the add) observes no entry `(x, t)`, because `Observed` draws only on `rep[j].adds`,
which `Inv` equates with `Adds(ops[j])`. So such a remove's `RemOp` never tombstones `(x, t)`, and
together the two lemmas give the OR-set's add-wins rule: only a remove that had seen the add can
hide it. `Lookup` is a set comprehension, and that is the part the verifier will not do alone.

**R5 · `assert (k, c) in Hooks(ts);` (the witness of a set comprehension)** changes the
**context**. `y in (set e | e in h :: f(e))` holds when some `e` in `h` has `f(e) == y`. As with
an `exists`, the verifier never invents that `e`: it tries only terms already in the proof. A
`requires` that mentions a different term (here the `Ticket(k, c)` the pair comes from) does not
count. Asserting the witness is in `h` puts the term in, and membership follows. Placeholders:
`Ticket(num, coat)`, `Hooks(ts)` (the pairs `(num, coat)` of the tickets `ts`), `Coats(h)` (the
second components of `h`).

| Experiment | Verifier |
|---|---|
| probe `assert c in Coats(Hooks(ts));` | ✗ unknown |
| off R5 `assert (k, c) in Hooks(ts);` | ✗ postcondition `ensures c in Coats(Hooks(ts))` |

### Worked combination

**W2 · R5 behind an `exists`:** a coat whose ticket is in the log is on the hooks. `TicketInv(r)`
is a known `exists`, and the verifier uses the facts inside it (`hooks == Hooks(log)`) by itself,
with no `:|`. What it still needs is the comprehension's witness, the pair `(k, c)`. In the
exercise the chain is the same: `Inv` gives `rep[i] == Eval(ops[i])`, so `AddOp(x, t)` in
`ops[i]` puts `(x, t)` in `rep[i].adds`, and `Unobserved` keeps it out of `rep[i].rems`.

| Experiment | Verifier |
|---|---|
| probe `assert r.hooks == Hooks(r.log);` | ✓ known |
| off W2 `assert (k, c) in r.hooks;` | ✗ postcondition `ensures c in Coats(r.hooks)` |

## Traps

- **Empty bodies fail even though every fact is easy.** Each lemma lacks one term the verifier
  will not invent: the map for `Inv`'s `exists`, or the entry for `Lookup`'s comprehension.
  Without it the error points at the `exists` line of `Inv`, or at the `ensures` of `AddWins`.
- **The tag `Add(i, x)` issues is `Tag(i, s.ctr[i])`, from the state before the step.**
  `Tag(i, s'.ctr[i])` is one past it: the new map then misses the new add's tag and holds a tag
  that is not below the counter, so the assert fails twice ("assertion might not hold", related
  locations the conjunct "an add delivered to a replica used an issued tag" and the last
  conjunct, "every issued tag is below its node's counter").
- **Freshness is what makes the map update safe.** `iss[k := x]` overwrites `iss[k]` if `k` is
  already a key. The counter conjunct of `Issued` rules that out; it is also why tags carry the
  node id and a counter: two nodes, or two adds at one node, never pick the same tag.
- **Name the new map before asserting it.** `var iss' := iss[Tag(i, s.ctr[i]) := x];` then
  `assert Issued(s', iss');`. Written inline, `assert Issued(s', iss[Tag(i, s.ctr[i]) := x]);`
  also verifies under `./check`, but its cost depends on the solver's random seed: from 3.2M to
  10.1M resource units over seeds 0–28, against a limit of 10M. Named first, it stays between
  2.3M and 4.1M on the same seeds (and below 5.6M with the branches swapped or split in four).
- **Type the step parameters.** `var i, x :| Add(s, s', i, x);` makes `i` an `int`: "value does
  not satisfy the subset constraints of 'Node'" twice, at the `:|` line and at the line that
  names the new map. Write `var i: Node, x: Elem :| …`.
- **One `else` for the three steps that issue no tag.** Four branches, one per kind of step, also
  verify, at about 1.2 times the cost.
- **`InvSafe`, `Unobserved` and `ConcurrentRemove` are frozen.** The work is the three lemmas
  after them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the usual missing fact is a witness.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists m :: P(m)` with a map witness | `assert P(map[]);`, or `var m' := m[k := v]; assert P(m');` | R1 |
| use a known `exists x :: P(x)` by name | `var x: T :\| P(x);` (with the type) | R2 |
| one goal for one kind of step, one for the rest | `if exists a: A :: StepA(s, s', a) { var a: A :\| StepA(s, s', a); … } else { … }` | R3 |
| add a key to a map without overwriting | a fresh key: every old key is below it, so `k !in m` | R4 |
| prove `y in set e \| e in h :: f(e)` | `assert w in h;` for the `w` with `f(w) == y` | R5 |
| prove `Inv && Next ==> Inv'` for a map-witness invariant | name the old map, split, the step that issues a key extends the map | W1 |
| use facts inside a known `exists` | nothing: the verifier uses them by itself | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
