# M198 · Non-blocking cache MSHRs: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate, method or lemma
whose name starts with **Rn** there (R1 is `R1_Inv` with `R1_serve`; R2 is `R2_add`; R3 is
`R3_keys`; R4 is `Queued` with `R4_fresh`; R5 is `R5_comp`; W1 is `W1_order`; W2 is
`W2_serve_all`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, functions, lemmas, `requires`/`ensures`, datatypes with update
syntax `d.(f := v)` (E031), maps, sets and sequences, multisets (E053), ghost predicates (E046),
map comprehensions (E041), ghost constructor fields (E062). **New here:** an invariant line that
ties a ghost record to the compiled data; a ghost field updated by compiled code; map keys and
size after update and key removal, and a multiset kept equal to `multiset(m.Keys)`; a negated
`exists` predicate as a freshness requires; a map comprehension over a sequence joined with `+`.

**Symbols.** A **non-blocking cache** keeps accepting requests while earlier misses are still
waiting for memory. Each outstanding miss sits in an **MSHR** (miss status holding register): one
per missing line, at most `MSHRS = 4`. A second request for a line that already has an MSHR is a
**secondary miss**: it is merged into that MSHR and causes no second memory request. Addresses are
`Addr`, the ints `0..15`; lines are word-sized, so a line is one address. The backing memory `mem`
is read-only and holds every address (`Full(mem)`). Request ids are ints. The state
`NB(mshr, memQ, resp, lineOf)`:

| Field | Type | Meaning |
|---|---|---|
| `mshr` | `map<Addr, seq<int>>` | each missing line ↦ the ids waiting for it, in arrival order |
| `memQ` | `multiset<Addr>` | one copy of a line per memory request (memory answers in any order; a second request for a line is a second copy) |
| `resp` | `map<int, int>` | each answered id ↦ the value returned |
| `lineOf` (ghost) | `map<int, Addr>` | the line each id asked for; specs read it, compiled code may not |

`Waiting(s, id)`: `id` is in some MSHR's sequence. `Waiters(s, a)`: the ids waiting on line `a`
(empty if `a` has no MSHR). `Safe(mem, s)` is the safety property, five lines:
`memQ == multiset(mshr.Keys)` (exactly one memory request per MSHR and none for other lines, so
no line has two outstanding fetches); `|mshr| <= MSHRS`; no id waits in two MSHRs; no id is both waiting and
answered; every answer `resp[id]` is `mem[lineOf[id]]`.

| Method | requires | does |
|---|---|---|
| `Miss(mem, s, id, a)` | `id` fresh: `id !in s.resp && !Waiting(s, id)` | `a` has an MSHR: append `id`, `memQ` unchanged. Else a free MSHR: new entry `a ↦ [id]`, one copy of `a` joins `memQ`. Else stall (`accepted == false`, state unchanged). Accepting records `lineOf[id := a]` |
| `FillReturn(mem, s, a)` | `a in s.memQ` | every id waiting on `a` gets `mem[a]` in `resp`; `a` leaves `mshr`, one copy of `a` leaves `memQ` |

Both also require and ensure `Inv(mem, s)`, the invariant you write. No timing, no crashes. Two
more simplifications: an MSHR holds any number of waiting ids (real MSHRs have a few target slots
and stall when those are full), and the cache array itself is not modelled, so `FillReturn`
installs nothing and a later request for that line misses again.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

A step can be one line of a predicate: commenting it out removes that clause, from every
`requires` and `ensures` that mentions the predicate. Error kinds are the messages under *Reading
the verifier output*. The clause can be the line of a related location, such as the part of a
predicate that failed. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny M198` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a stronger invariant, or the field update the `ensures` asks for |
| Related location: this proposition could not be proved | points into a predicate's body (a line of `Safe` or of your `Inv`): the part that does not hold after the step | ask what the step does to that line's data |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | a guard, or an invariant line that gives it (`memQ == multiset(mshr.Keys)` with `a in memQ`) |
| out-parameter 'accepted', which is subject to definite-assignment rules, might be uninitialized at this return point | a path through the method assigns no value to `accepted` (the empty stub) | assign every out-parameter on every branch |
| a ghost field is allowed only in specification contexts | compiled code reads a ghost field (`lineOf`) | only update it (`s.(lineOf := …)`); read it in specs |
| assertion might not hold | the asserted fact is not known there | the line that would supply it |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` whose condition reads a ghost field makes its branches ghost | test only compiled fields (`a in s.mshr`) |

---

## Part 1 · `Inv`

Statement: write the body of `ghost predicate Inv(mem: map<Addr, int>, s: NB)` so that `InitInv`
(the empty state `NB(map[], multiset{}, map[], map[])` satisfies `Inv`) and `InvSafe` (`Inv` implies
`Safe`) verify **with their empty bodies**, and so that `Miss` and `FillReturn` can keep it. Its
frozen `requires Full(mem)` makes `mem[a]` safe in the body for every `a: Addr`. `Inv = true`
fails `InvSafe`; `Inv = false` fails `InitInv`.

### A line about the ghost record

**R1 · a line that ties a ghost record to the compiled data** changes the **context** of every
step. A safety line can talk about the ghost record only (in the guide, `DeskOk` compares each item
given out with `st` at the shelf the ticket **asked** for), while a step uses the compiled data
(serving hands out `st` at the shelf the ticket **waits** on). The step lemma can keep the safety
line only if the invariant says the two agree for every ticket still waiting. No safety line
mentions that; the error points at the safety line that breaks, not at the missing one.
Placeholders: `st: map<Shelf, int>` with `Stocked(st)`, `d: Desk`, a waiting ticket `t`.

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall t :: t in d.wait ==> t in d.asked && d.asked[t] == d.wait[t])` | two errors. First, in `R1_serve`: ✗ postcondition `ensures R1_Inv(st, Desk(d.wait - {t}, d.given[t := st[d.wait[t]]], d.asked))`, related location `&& DeskOk(st, d)`. Second, in `W2_serve_all`, which serves too: ✗ postcondition `ensures R1_Inv(st, d')`, related locations `&& DeskOk(st, d)` and then the answers line of `DeskOk`, `forall t :: t in d.given ==> t in d.asked && d.given[t] == st[d.asked[t]]` |

`Inv` is `Safe` plus one R1-style line: the SKELETON gives its shape and leaves the formula to the
failing step (`FillReturn` writes `mem[a]` for every id waiting on `a`; what does `Safe`'s last
line compare it with?).

## Part 2 · `Miss`

Statement: `Miss(mem, s, id, a)` returns `s'` and `accepted`. Its frozen `ensures` pin all four
fields of `s'` in each of the three cases (merge, allocate, stall), say a stall happens exactly
when `a` has no MSHR and all `MSHRS` are busy, and ask for `Inv(mem, s')`.

### The ghost field

**R2 · a ghost constructor field** (E062) changes the **goal list** of compiled code: the field
exists only for the verifier. A compiled method may build it and update it (`t.(log := …)`), and
specs may read it; compiled code may not read it, a resolution error reported before any
verification. An update that leaves the ghost field out keeps its old value, so an `ensures` about
it fails. One datatype update can set a compiled and a ghost field together:
`s.(mshr := …, lineOf := …)`. Placeholders: `t: Tally`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R2 `t' := t'.(log := t.log + [x]);` | ✗ postcondition `ensures t'.log == t.log + [x]` |
| probe `t' := t'.(n := \|t.log\|);` | ✗ unknown ("a ghost field is allowed only in specification contexts") |

### Keys and size after an update

**R3 · `m[k := v]` and `m - {k}`** change the **context** with no step, key sets and sizes
included. A multiset `q` kept equal to `multiset(m.Keys)` (one copy per key) stays equal when it
gets the same change, one copy: `q - multiset{k}` for a removal, `q + multiset{k}` for a new key.
A new key adds one to `|m|`, and updating an existing key keeps `|m|`. Removing a key that may be
absent gives only `<=`. A multiset counts copies: adding `k` when `k` is already a key gives it two
copies, while a set does not change (`m.Keys + {k} == m.Keys`), so only a multiset can show a
second request. Placeholders: `m: map<Shelf, seq<int>>`, `q == multiset(m.Keys)`, `k: Shelf`,
`v: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset((m - {k}).Keys) == q - multiset{k};` | ✓ known |
| probe `assert k !in m ==> multiset(m[k := v].Keys) == q + multiset{k};` | ✓ known |
| probe `assert k in m ==> (q + multiset{k})[k] == 2;` | ✓ known |
| probe `assert k in m ==> m.Keys + {k} == m.Keys;` | ✓ known |
| probe `assert k !in m ==> \|m[k := v]\| == \|m\| + 1;` | ✓ known |
| probe `assert k in m ==> \|m[k := v]\| == \|m\|;` | ✓ known |
| probe `assert \|m - {k}\| <= \|m\|;` | ✓ known |
| probe `assert \|m - {k}\| < \|m\|;` | ✗ unknown (`k` may not be a key) |

### A fresh id

**R4 · a negated `exists` predicate in a `requires`** changes the **context**: `!Queued(m, x)` is
known as "for every key `j` of `m`, `x` is not in `m[j]`", so it gives `x !in m[k]` for any key
`k` you name, with no witness to find. `Miss`'s `!Waiting(s, id)` works the same way: the new id is
in no MSHR, so after it joins `a`'s MSHR it waits in one entry only, and `lineOf[id := a]`
overwrites no recorded line of a waiting id. Placeholders:
`m: map<Shelf, seq<int>>`, `k: Shelf` with `k in m`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R4 `requires !Queued(m, x)` | ✗ postcondition `ensures x !in m[k]` |
| probe `assert forall j :: j in m ==> x !in m[j];` | ✓ known |

### Worked combination

**W1 · R1 + R2, with a freshness `requires`:** a compiled method takes a new ticket `t` for shelf
`k`: the compiled map `wait` and the ghost record `asked` both get `t ↦ k`. Without the ghost
update the R1 line fails for `t`. Without `requires t !in d.given`, `t` may already be served, and
giving it a new asked shelf breaks `DeskOk` for it.

| Experiment | Verifier |
|---|---|
| off W1 `requires t !in d.given` | ✗ postcondition `forall t :: t in d.given ==> t in d.asked && d.given[t] == st[d.asked[t]]` · ✗ postcondition `ensures R1_Inv(st, d')` |
| off W1 `d' := d'.(asked := d.asked[t := k]);` | ✗ postcondition `&& (forall t :: t in d.wait ==> t in d.asked && d.asked[t] == d.wait[t])` · ✗ postcondition `ensures R1_Inv(st, d')` |

`Miss` is W1 three times over: in each accepting branch the compiled `mshr` and the ghost
`lineOf` change together, and the freshness `requires` keeps `Safe`'s lines for the new id itself:
it is not answered and waits nowhere else. Every other id's `lineOf` entry is untouched anyway.

## Part 3 · `FillReturn`

Statement: memory returns line `a` (`requires a in s.memQ`). Every id waiting on `a` gets `mem[a]`
in `resp`, every other answer stays, `a` leaves `mshr`, one copy of `a` leaves `memQ`, `lineOf`
stays, and `Inv` holds
afterwards.

### Answering a batch

**R5 · `map k | k in xs :: e` over a sequence, and `m + m2`** change the **context** with no
step: every element of `xs` is a key with value `e` (the comprehension's keys are the elements of
`xs`, so it is finite); `m + m2` has the keys of both, and on a key in both the **right** map's
value wins. So `m + (map …)` is "`m`, with the batch written over it". Placeholders:
`m: map<int, int>`, `xs: seq<int>`, `v: int`, `j` a key of `m` not in `xs`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: k in xs ==> k in r && r[k] == v;` | ✓ known |
| probe `assert j in r && r[j] == m[j];` | ✓ known |
| probe `assert forall k :: k in r ==> k in m \|\| k in xs;` | ✓ known |
| probe `assert forall k :: k in m ==> r[k] == m[k];` | ✗ unknown (a key in both `m` and `xs` gets `v`) |

### Worked combination

**W2 · R3 + R5:** serve every ticket waiting on shelf `k` at once: `served` is a map comprehension
giving each such ticket `st[k]`, joined to `given` with `+`; the tickets left waiting are a
filtered comprehension over `wait`'s keys. The R1 line gives each served ticket's asked shelf.

| Experiment | Verifier |
|---|---|
| probe `assert forall t :: t in served ==> d.asked[t] == k;` | ✓ known |
| probe `d' := d'.(given := served + d.given);` | ✓ known |

The second probe joins the maps in the other order, so a ticket already in `given` keeps its old
item. It still verifies, because `DeskOk` and the R1 line force that old item to be `st[k]`. In the
exercise the order does not matter either, for a different reason: `Safe` says no waiting id is
answered, so `s.resp` and the batch share no key.

## Traps

- **`Inv = Safe(mem, s)` alone is not enough.** `Miss` and `InvSafe` verify, but `FillReturn`
  fails on `Safe`'s last line: the error points at the line about `resp`, not at the line your
  `Inv` is missing (R1).
- **Update the ghost field in `Miss`.** Forgetting it gives two errors: `ensures Inv(mem, s')`,
  whose related location is your `Inv`'s `lineOf` line, and the frozen `ensures` about
  `s'.lineOf`.
- **`memQ` is a multiset.** A secondary miss must leave it alone: `s.memQ + multiset{a}` there
  gives `a` a second copy, a second fetch, and the error points at `Safe`'s line
  `s.memQ == multiset(s.mshr.Keys)`. Freeing an MSHR removes one copy, `s.memQ - multiset{a}`.
- **Compiled code may not read `lineOf`.** Reading it in a compiled expression is a resolution
  error ("a ghost field is allowed only in specification contexts", R2). Testing it in an `if`
  (`if a in s.lineOf { … }`) makes the whole branch ghost, and every assignment to `s'` or
  `accepted` in it is rejected: "assignment to non-ghost variable is not allowed in this context,
  because the statement is in a ghost context". Only update it: `s.(lineOf := …)`.
- **`{:isolate_assertions}` is part of the frozen signatures.** It checks each assertion, each
  line of `Inv(mem, s')` included, in a separate verifier run. Without it, a correct `FillReturn`
  (an `Inv` with `Safe`'s five lines copied in, and the update form `s.(…)`) runs out of
  resources. Building the new state with `NB(…)` in `FillReturn` is the cheapest form; `s.(…)`
  also verifies, at several times the cost.
- **`s.mshr[a]` in `FillReturn` needs your `Inv`.** The `requires` says `a in s.memQ`, not
  `a in s.mshr`; `Safe`'s `memQ == multiset(mshr.Keys)`, inside your `Inv`, turns one into the
  other.
  With `Inv = true` the lookup is "element might not be in domain".
- **The stall test is `|s.mshr| < MSHRS` for allocating.** With `<=`, a full table gets a fifth
  MSHR. The error is at `ensures Inv(mem, s')`, with two related locations: your `Inv`'s
  `Safe(mem, s)` line, then `Safe`'s size line.
- **Binders.** `forall l, id :: l in s.mshr && id in s.mshr[l] ==> …` needs no type annotation:
  `l` is used as a key of `s.mshr` and `id` as an element of the sequence `s.mshr[l]`, so Dafny
  infers both types from those uses.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant that implies a safety predicate | `&& Safe(mem, s)` as the first line | |
| tie a ghost record to the compiled data | `&& (forall k :: k in data ==> k in ghost && ghost[k] == …)` | R1 |
| update a compiled and a ghost field together | `s.(f := …, g := …)` | R2 |
| keep `q == multiset(m.Keys)` through an update | change both: `m[k := v]` (new `k`) with `q + multiset{k}`, `m - {k}` with `q - multiset{k}` | R3 |
| count copies in a multiset | `q[k]`; `(q + multiset{k})[k] == q[k] + 1` | R3 |
| size after adding a new key | `\|m[k := v]\| == \|m\| + 1` for `k !in m` (known) | R3 |
| use a negated `exists` requires | nothing: it is known as a `forall` | R4 |
| a map from a sequence's elements | `map k \| k in xs :: e` | R5 |
| write a batch over a map | `m + (map …)` (the right side wins) | R5 |
| keep only some keys | `map k \| k in m && P(k) :: m[k]` | W2 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
