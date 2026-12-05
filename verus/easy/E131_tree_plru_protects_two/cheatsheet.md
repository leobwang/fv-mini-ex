# E131 · Tree-PLRU protects the two most recent ways: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `u8`, `forall`/`exists`,
and E107's `assert(F) by (bit_vector) requires A;` (the bit-vector solver proves facts about `&`,
`|`, `!`, `<<`, `>>` from the assert's own hypotheses only). **New here:** a bit-vector assert
over nested calls of spec fns with `if` branches (a replacement-policy state after several
accesses), a goal `exists` proved by a concrete witness, and the topic's tree-PLRU bit layout.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E131` checks that.
To try a SKELETON checkpoint, edit a copy of `problem.rs` and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `by (bit_vector)` assert that states it (R1); for an `exists`, a witness written with the exists body's own terms (R2) |
| assertion failed | a plain `assert` about `&`, `\|`, `!` went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: the fact is false at that width, or a hypothesis is missing | check the fact on a concrete state by hand; pass missing hypotheses in `requires` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ tree `old(c)` is the parameter `c` as it was passed in, and an `exists` goal is printed
as `(exists d …)`.

---

## Part 1 · `plru_protects_two`

Statement: a 4-way cache set keeps its tree pseudo-LRU (PLRU) state in bits 0-2 of a `u8` `s`.
Bit 0, the root, points at a pair of ways: 0 at ways 0-1, 1 at ways 2-3. Bit 1 points inside the
left pair (0: way 0, 1: way 1), bit 2 inside the right pair (0: way 2, 1: way 3). `victim(s)`, the
way to evict on a miss, follows the pointers from the root. `touch(s, w)` records an access to way
`w < 4`: it points the root and `w`'s pair bit away from `w`, so `touch(s, 0) = s | 3` (root to the
right pair, bit 1 to way 1). Bits 3-7 are unused and kept. The lemma says that after accesses to
two different ways `w1` then `w2`, the victim is neither: the policy protects the two most recent
ways. True LRU protects the three most recent ways of four; Part 2 shows PLRU does not.

### Facts about every state after several accesses

**R1 · `assert(F) by (bit_vector);` with nested spec fn calls in `F`** changes the **goal**: the
bit-vector solver unfolds every non-recursive spec fn in `F` by itself, `if`/`else` branches
included, however deeply the calls are nested, and proves `F` for every value of the `u8`
variables at once. No hypothesis is needed when `F` holds for all values. The ordinary solver does
not know what `&` computes, so a plain `assert(F);` fails. Placeholders: `c: u8` a 2-bit
saturating counter in bits 0-1; `up(c)` counts towards 3, `taken(c)` is "bit 1 set".

| Experiment | Verifier |
|---|---|
| probe `assert(taken(up(up(c))));` | ✗ unknown |
| off R1 `assert(taken(up(up(c)))) by (bit_vector);` | ✗ postcondition `taken(up(up(c))),` |

The exercise is R1 with `victim(touch(touch(s, w1), w2))` in place of `taken(up(up(c)))`, and two
clauses joined with `&&` (W1 shows two asserts; one assert of `A && B` works the same).

## Part 2 · `plru_is_not_lru`

Statement: there are a state `s` and three different ways `w1`, `w2`, `w3 < 4` such that, after
accesses to `w1`, `w2`, `w3` in that order, the victim is `w1`. True LRU would evict the fourth
way, which was not touched at all, so PLRU is only an approximation of LRU.

### Proving an exists

**R2 · a witness for a goal `exists|x: T| P(x)`** changes the **context**: the verifier does not
search for a value. It proves the `exists` once it knows `P(w)` for a concrete `w`, and only when
`P(w)` is written with the term marked `#[trigger]` in the exists body at `w` (here `down(2u8)`),
which it matches against the `exists`. When `P` is a bit fact, the witness assert itself needs
`by (bit_vector)`. Placeholders: the counter of R1; `down(c)` counts towards 0.

| Experiment | Verifier |
|---|---|
| probe `assert(taken(2u8) && !taken(down(2u8)));` | ✗ unknown |
| off R2 `assert(taken(2u8) && !taken(down(2u8))) by (bit_vector);` | ✗ postcondition `exists\|c: u8\| taken(c) && !taken(#[trigger] down(c)),` |

The probe fails for the reason of R1: without `by (bit_vector)` the ordinary solver cannot evaluate
`2u8 & 2` even on literals.

### Worked combinations

**W1 · R1 + R2:** two `down`s from any counter value stop predicting "taken" (one bit-vector assert
for every `c`), while one `down` is not always enough (the witness `d = 3`, written as `down(3u8)`,
the exists body's own term).

| Experiment | Verifier |
|---|---|
| off W1 `assert(!taken(down(down(c)))) by (bit_vector);` | ✗ postcondition `!taken(down(down(c))),` · ✘ `!(taken(down(down(old(c)))))` |
| off W1 `assert(taken(down(3u8))) by (bit_vector);` | ✗ postcondition `exists\|d: u8\| taken(#[trigger] down(d)),` · ✘ `(exists d taken(down(d)))` |

The exercise has the same two parts as W1, one per lemma. Its `exists` binds four variables, and
the other conjuncts (`w1 < 4`, `w1 != w2`, …) are comparisons between literals, which the verifier
proves by itself once the witness is in the context.

## Traps

- **Write the witness with the exists body's nested term.** Working out the final state by hand
  and asserting `victim(4u8) == 0u8` verifies, but the `exists` stays "postcondition not
  satisfied": the trigger is `victim(touch(touch(touch(s, w1), w2), w3))`, and no such term
  appears. Assert `victim(touch(touch(touch(0u8, 0u8), 1u8), 2u8)) == 0u8` instead.
- **Every bit fact needs `by (bit_vector)`,** even on literals (R2's probe): the ordinary solver
  does not know what `&`, `|`, `!` compute.
- **The `requires` of `plru_protects_two` are not visible to the bit-vector solver,** and here
  they are not needed: the fact holds for every `w1`, `w2`. A fact that does depend on them needs
  them restated in the assert's `requires` (E107).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a bit fact about a state after several updates, for every state | `assert(F(g(g(s)))) by (bit_vector);` | R1 |
| two clauses in one go | `assert(A && B) by (bit_vector);` | R1, W1 |
| prove `exists\|x: T\| P(x)` | `assert(P(w));` at a concrete `w`, using the exists body's own terms | R2 |
| a witness whose `P` is a bit fact | `assert(P(w)) by (bit_vector);` | R2, W1 |
| PLRU state after accesses `a`, `b`, `c` from `s` | `touch(touch(touch(s, a), b), c)` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
