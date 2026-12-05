# M233 · Double-buffered cp.async pipeline never reads a buffer being overwritten: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma (or predicate) **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, sequences, `forall` and
`exists` in specs. **New here:** a pipeline as a state machine (`Init`, `Next` as a disjunction of
actions, `Safe`), an inductive invariant checked by three empty-bodied lemmas, a window invariant
over a ring of buffers, steps written as datatype updates, and witnesses for an `exists` over
states and for a failing `forall`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M233` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `InitInv`, `NextInv` or `InvSafe`, with "Related location: this proposition could not be proved" at a conjunct | that lemma could not prove that conjunct (of your `Inv`, or of `Safe`) from what it assumes | add or fix the conjunct of `Inv` that supplies it (R1) |
| index out of range, at `s.content[Buf(k)]` in your `Inv` | the predicate's body is checked on its own, and the index is not known to be below `\|s.content\|` there | put `\|s.content\| == STAGES` before it, as an earlier conjunct (W1) |
| a postcondition could not be proved on this return path, at the `exists` of `BuggyUnsafe` | the verifier found no witness: the terms `Init(s0)`, `BuggyNext(s0, s1)`, … are not in the proof | assert the whole body at your named states (R4) |
| assertion might not hold, at that assert | one conjunct is false at your states, or `!Safe(s4)` lacks the witness tile | check each state against its action; name the tile in `Buf` form (R5) |

---

## Part 1 · `Inv`

Statement: a block streams tiles through `STAGES = 2` shared buffers, tile `k` into buffer
`Buf(k) = k % 2`. The state counts tiles `issued` (copies started), `landed` (copies complete, in
issue order) and `consumed` (tiles finished), and `content[b]` is the tile buffer `b` holds.
*cp.async* is CUDA's asynchronous global-to-shared copy: a thread starts it and goes on, and
`cp.async.wait_group` later waits for it to complete. `Issue` starts a copy (only while fewer than
`STAGES` tiles are issued and unconsumed), `Land` completes the oldest one and writes its buffer,
`Consume` finishes the oldest landed tile. `Safe`: while the block may read tile `consumed`
(`consumed < landed`), its buffer holds it and no copy in flight targets that buffer. Write the body
of `Inv`; the frozen lemmas `InitInv`, `NextInv` and `InvSafe` test it with empty bodies.

### An invariant and its three lemmas

**R1 · an inductive invariant checked by three empty-bodied lemmas** changes the **goal list**. A
safety property must hold in every state the steps reach from the start. Prove it with an invariant
`Ok` and three lemmas: the start gives `Ok`, `Ok` and one step give `Ok` afterwards, and `Ok` gives
the property. With empty bodies the verifier unfolds the predicates by itself, and a failing
lemma's error has a related location, "this proposition could not be proved", at the conjunct it
could not prove. A property that holds in every reachable state is often not inductive alone: here
`coins >= 0` holds in a state with `day = -5` and `coins = 0` that one step breaks, and the supporting
conjunct `day >= 0` rules it out. Write `Ok` one conjunct per line with a leading `&&`, so a line can
be commented out. Placeholders: a jar `Jar(day, coins)` that gets `day` coins on day `day`.

| Experiment | Verifier |
|---|---|
| off R1 `&& j.day >= 0` | ✗ postcondition `&& j.coins >= 0` |

### A window over a ring of buffers

**R2 · `forall k :: lo <= k < hi ==> s[Slot(k)] == k`** changes the **context**: every number in the
window sits in its slot of the ring. Writing the next number `hi` into `Slot(hi)` keeps the window
(now up to `hi + 1`) only when no number of the window shares that slot, which holds when the window
plus the new number fits in the ring: `hi < lo + SHELVES`. With a constant ring size the verifier
does the `%` arithmetic by itself (both probes are known). `Slot` is a named function, so every later
witness can be written in one form (R5). Placeholders: `s: seq<int>` of length `SHELVES = 3`,
`Slot(k) = k % 3`, `lo hi: int`.

| Experiment | Verifier |
|---|---|
| off R2 `requires hi < lo + SHELVES` | ✗ postcondition `ensures forall k :: lo <= k < hi + 1 ==> s[Slot(hi) := hi][Slot(k)] == k` |
| probe `assert lo < hi ==> Slot(hi) != Slot(lo);` | ✓ known |
| probe `assert s[Slot(hi) := hi][Slot(hi)] == hi;` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** a bakery puts loaf `k` on shelf `Slot(k)` and sells loaves in order. It is
always `Fresh` (the next customer finds their loaf). `Ok` has two conjuncts: three shelves first,
because the window indexes `shelf` and needs the bound while it is checked, and then the window of
baked-but-unsold loaves (R2 with `lo = sold`, `hi = baked`). The bakery needs no bound conjunct: the
action that writes a shelf (`Bake`) is the one whose guard bounds it, so R2's bound is known at the
write. In the exercise the guarded action (`Issue`) and the writing action (`Land`) are different,
so the bound must be a conjunct of `Inv`.

| Experiment | Verifier |
|---|---|
| off W1 `&& \|b.shelf\| == SHELVES` | ✗ index `b.shelf[Slot(k)] == k` · ✗ postcondition `b.shelf[Slot(b.sold)] == b.sold` |
| off W1 `&& (forall k :: b.sold <= k < b.baked ==> b.shelf[Slot(k)] == k)` | ✗ postcondition `b.shelf[Slot(b.sold)] == b.sold` |

The exercise has one counter more than the bakery. Its window is the tiles a `Land` has written and
no `Consume` has released, and its bound is on the counter whose action is guarded.

## Part 2 · `BuggyUnsafe`

Statement: `BuggyIssue` lets the producer run up to 3 tiles ahead with the same 2 buffers (a
prefetch distance of 2 in the CUDA loop). Prove that some run of 4 `BuggyNext` steps from an `Init`
state reaches a state that is not `Safe`: an `exists` over five states.

### Steps as datatype updates

**R3 · a step written as a datatype update, `b' == b.(f := v)`,** changes the **context**: `b'.f` is
`v` and every other field of `b'` equals `b`'s. A sequence update `s[i := v]` inside it keeps the
length and every other element. A step relation that is a disjunction of actions is split into its
actions by the verifier itself. No step: every probe is known. Placeholders: `b b': Shop` with
`Bake(b, b')`.

| Experiment | Verifier |
|---|---|
| probe `assert b'.sold == b.sold;` | ✓ known |
| probe `assert \|b'.shelf\| == SHELVES;` | ✓ known |
| probe `assert b'.shelf[Slot(b.baked)] == b.baked;` | ✓ known |

### A witness for an exists

**R4 · `assert P(a, c);` at named values, before a goal `exists a, c :: P(a, c)`,** changes the
**context**. The verifier never invents a witness: it tries only terms already in the proof, and
`var a := …;` does not put `Opening(a)` or `Bake(a, c)` into it. Asserting the body at the named
values does, and the `exists` follows. A state that is not what its action computes makes that
assert fail. Placeholders: `a c: Shop`, `Opening` (the empty shop), `Bake`.

| Experiment | Verifier |
|---|---|
| off R4 `assert Opening(a) && Bake(a, c) && c.shelf[0] == 0;` | ✗ postcondition `ensures exists a: Shop, c: Shop :: Opening(a) && Bake(a, c) && c.shelf[0] == 0` |

### A witness for a failing forall

**R5 · `assert Slot(4) == Slot(1);` before a goal `!(forall k :: …)`** changes the **context**. The
negation of a `forall` is an `exists` in disguise: it needs one `k` for which the body fails, and the
verifier never invents that `k` either. Asserting the fact at `k = 4`, written with the function the
`forall` mentions, puts the term `Slot(4)` in. The same fact as bare numbers is true, but it does not
mention `Slot` and does not help. Placeholders: `Spread(lo, hi)` = no `k` with `lo < k < hi` shares
`lo`'s slot.

| Experiment | Verifier |
|---|---|
| off R5 `assert Slot(4) == Slot(1);` | ✗ postcondition `ensures !Spread(1, 5)` |
| probe `lemma R5_numbers() ensures !Spread(1, 5) { assert 4 % 3 == 1 % 3; }` | ✗ postcondition `lemma R5_numbers() ensures !Spread(1, 5) { assert 4 % 3 == 1 % 3; }` |

### Worked combination

**W2 · R3 + R4:** with the bakery's guard loosened by one, four `Bake`s from an empty shop put loaf
3 on shelf 0 while loaf 0 is unsold. Name the five states, each the update of the one before (R3),
and assert the whole body once (R4). The failing part of `Fresh` has no `forall`, so no R5 witness
is needed; in the exercise it does.

| Experiment | Verifier |
|---|---|
| probe `assert !Fresh(b4);` | ✓ known |
| off W2 `assert Opening(b0) && W2_Bake(b0, b1) && W2_Bake(b1, b2) && W2_Bake(b2, b3) && W2_Bake(b3, b4) && !Fresh(b4);` | ✗ postcondition `ensures exists b0: Shop, b1: Shop, b2: Shop, b3: Shop, b4: Shop ::` |

In the exercise, four steps cannot land a wrong tile in the buffer being read: that takes three
`Land`s. So the unsafe state is one where a tile has landed and a copy into its buffer is still in
flight, and `!Safe(s4)` needs the R5 witness for that tile.

## Traps

- **The bound is the supporting conjunct.** With the length and the window only, `NextInv` fails
  at the window conjunct (a `Land` may overwrite a tile that is waiting) and `InvSafe` at the
  in-flight `forall` of `Safe`, until `Inv` bounds how far ahead `issued` is.
- **The window is `consumed .. landed - 1`, not `.. issued - 1`.** A tile that is issued but has
  not landed is not in its buffer yet: `NextInv` fails on an `Issue`.
- **The bound is on `issued`, not on `landed`.** With only `landed <= consumed + STAGES`,
  `NextInv` and `InvSafe` both fail: a copy in flight can target the buffer being read.
- **Order matters inside `Inv`.** The length conjunct must come before the conjunct that indexes
  `content`, or the predicate itself reports "index out of range".
- **The lemma bodies are frozen and empty.** There is no proof code for Part 1; the errors of the
  three lemmas tell you which conjunct is missing.
- **The witness tile must be written with `Buf`.** `assert 2 % 2 == 0 % 2;` is true but leaves the
  step-3 assert failing; `assert Buf(2) == Buf(0);` works.
- **`var` does not prove an `exists`.** Naming the states is not enough: assert the body at them.
- **Start content does not matter.** `Init` allows any two values in `content`; `[0, 0]` is one.
  With it, landing tile 0 rewrites buffer 0 with the same value, which is fine.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing conjunct or witness.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant the frozen lemmas can check | `&& conjunct` lines in the body of `Inv`; read which lemma fails and at which conjunct | R1 |
| a supporting conjunct | the fact about another field that the failing step needs | R1 |
| "every tile of the window is in its buffer" | `&& (forall k :: lo <= k < hi ==> s.content[Buf(k)] == k)` | R2 |
| a write into a ring never clobbers the window | a bound: window plus the new tile fit in `STAGES` consecutive tiles | R2, W1 |
| an index inside `Inv` | a length conjunct before it | W1 |
| the next state of an action | `var s1 := s0.(f := v);`, `s.content[i := v]` for a buffer | R3 |
| prove `exists s0, …, s4 :: P(s0, …, s4)` | name the states, then `assert P(s0, …, s4);` | R4, W2 |
| prove `!(forall k :: …)` | `assert Buf(k0) == Buf(c);` at the witness, in the `forall`'s own terms | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
