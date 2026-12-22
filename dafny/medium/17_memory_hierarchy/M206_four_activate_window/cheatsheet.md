# M206 · tRRD and tFAW: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there (R1 is `R1_suffix`, R2 `R2_witness`, R3 `R3_all`, W1 `W1_earliest`).
Toggle its step and watch the same errors appear (R1 has no step: uncomment its probes). Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E046 (ghost predicates), E128 (raising `t` to a bound with an `if`; an optimality
postcondition "no earlier cycle works"), M205 (a `ghost` datatype field that compiled code may
not read, kept next to compiled registers) and Dafny basics: lemmas, methods with several
out-parameters, `requires`/`ensures`, datatypes, sequences, slices `s[lo..]` and `s + [x]`.
**New here:** a short register kept equal to the end of a long ghost history (a suffix slice);
proving `!P(s)` for a `forall` predicate `P` by naming the broken instance; a `forall` statement
that calls a lemma for every value.

**Symbols.** A DRAM chip stores bits in **banks**; a bank is an array of **rows**, and **ACT**
(activate) copies one row of a bank into that bank's row buffer, where it can be read or written.
A **rank** is a set of DRAM chips that receive each command together (one chip-select signal)
and act on it in lockstep. Time is a `nat` cycle counter. **JEDEC**, the body that publishes the
DRAM standards, sets many timing rules; the problem keeps two of them, both rank-wide rules
between ACTs, in scaled-down cycle counts (not real DDR4/HBM values; DDR4 is PC main memory, HBM
the stacked memory on GPUs):

| Rule | Value | Says | Line of `ActsOK(acts)` |
|---|---|---|---|
| `tRRD` (row-to-row activation delay) | 2 | two consecutive ACTs (any banks) are at least `tRRD` cycles apart | `acts[i + 1] >= acts[i] + tRRD` |
| `tFAW` (four-activate window) | 10 | an ACT and the fourth ACT after it are at least `tFAW` apart, so no `tFAW` cycles hold five ACTs | `acts[i + 4] >= acts[i] + tFAW` |

Per-bank rules (such as E128's `tRC`, ACT to the next ACT in the same bank, and `tRP`,
precharge to ACT) and all other commands are out of scope. The state
`Rank(acts, last4)` has a **ghost** field `acts`, every ACT cycle so far, oldest first, and a
compiled field `last4`, the controller's register with up to four recent ACT cycles. You write
`Valid(r)` (what the register holds, and what `Activate` needs about `acts`) and
`Activate(r, now)`, which picks the earliest cycle `t >= now` at which `r.acts + [t]` still obeys
both rules and returns the new state. The frozen lemma `Start` (empty body) checks that
`Rank([], [])` is `Valid`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M206` checks that. Try a SKELETON
checkpoint on a copy of your file: `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a line of `Valid`, an `if` that raises `t`, or a lemma call that supplies the fact |
| Related location: this proposition could not be proved | points into a predicate's body: a line of your `Valid`, then a rule line of `ActsOK`. That rule is the one that fails | the bound for that rule (in `Activate`) or the line of `Valid` that the rule needs |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | your helper lemma is called where its `requires` is not known | `Valid` must say what `last4` holds, so that the register's bound is the history's bound; or `t` was raised past the bound (one cycle too far, or from the wrong register entry), so some legal `u < t` is passed to the lemma |
| lower bound out of range | the slice `r.acts[\|r.acts\| - \|r.last4\|..]` with `\|r.last4\| <= \|r.acts\|` not known | put the length line of `Valid` above the slice line |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | code reads the ghost `r.acts` (perhaps through a local defined from it), so the `if` around the assignment is ghost | read only `r.last4` in code |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized at this return point | a path leaves an out-parameter unassigned (the empty stub) | assign `t` and `r'` on every path |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Valid`

Statement: `Valid(r)` is all that `Activate` knows about its input, and `Activate` must prove it
again for its output. It ties the compiled register `last4` to the ghost history `acts`, so that
code reading `last4` reads the history's last ACT and fourth-back ACT, and it carries the one fact
about `acts` alone that `ActsOK(r'.acts)` needs. `Start` (frozen, empty body) rules out a `Valid`
that nothing satisfies.

### A register that is the end of the history

**R1 · a suffix slice `w == h[|h| - 2..]`** changes the **context** with no step. The verifier
knows `|w| == 2` and `w[k] == h[|h| - 2 + k]`, so `w[0]` and `w[1]` are `h`'s last two entries.
It also knows the entries and suffixes of `h + [x]` by itself: the new last entry is `x`, the old
entries keep their indices, and the last two entries of `h + [x]` are `w[1..] + [x]`. So a short
register can stand for the end of a long ghost history, and appending to the history means "drop
the register's oldest entry, append `x`". With a length that varies (fewer entries at the start),
write the length as its own line, `|w| == (if |h| < 2 then |h| else 2)`, above the slice
`w == h[|h| - |w|..]`: the slice is well-formed only when `|w| <= |h|` is already known.
Placeholders: `h w: seq<int>`, `x: int`, `|h| >= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert \|w\| == 2 && w[0] == h[\|h\| - 2] && w[1] == h[\|h\| - 1];` | ✓ known |
| probe `assert (h + [x])[\|h\|] == x && (h + [x])[\|h\| - 2] == w[0];` | ✓ known |
| probe `assert (h + [x])[\|h\| + 1 - 2..] == w[1..] + [x];` | ✓ known |
| probe `assert w + [x] == (h + [x])[\|h\| + 1 - 2..];` | ✗ unknown |

The last probe is false: `w + [x]` has three entries, and the register must drop its oldest one
first. The exercise's register works the same way once it holds four.

## Part 2 · `Activate`

Statement: from a `Valid` state, issue the next ACT at the earliest cycle `t >= now` that keeps
both rules, and return `Rank(r.acts + [t], new register)`, again `Valid`, with at most four
register entries. The new ACT adds only the pairs that end at it, (last ACT, `t`) for `tRRD` and
(fourth-back ACT, `t`) for `tFAW`, so `t` is the largest of `now` and the bounds that exist, as in
E128. Proving `ActsOK(r'.acts)` and `Valid(r')` needs no step. The last `ensures`, "no earlier
cycle works", is the part that does.

### "Not legal" needs the broken pair

**R2 · `assert g[j] < g[j - 2] + SPAN;` before the goal `!Spaced(g)`** changes the **context**:
it names the broken pair. `Spaced(g)` is a `forall` over index pairs, so `!Spaced(g)` says some
pair breaks the rule: it is an `exists`, and the verifier never invents the index. An assert that
mentions **both** entries of the pair, as entries of `g` itself (`g := h + [x]`), makes it try the
rule at that index, find it false, and conclude `!Spaced(g)`. One entry alone is not enough, and
neither are entries of `h`. With two rules, split the cases with an `if`, one assert per branch. Placeholders: the guide's
`Spaced(h)` (an entry and the second one after it at least `SPAN = 7` apart), `h: seq<int>` with
`|h| >= 2`, `x` below the bound `h[|h| - 2] + SPAN`.

| Experiment | Verifier |
|---|---|
| off R2 `assert g[\|h\|] < g[\|h\| - 2] + SPAN;` | ✗ postcondition `ensures !Spaced(h + [x])` |
| probe `assert !Spaced(g);` | ✗ unknown |
| probe `assert g[\|h\|] == x; assert !Spaced(g);` | ✗ assertion `assert g[\|h\|] == x; assert !Spaced(g);` |
| probe `assert g[\|h\|] == x && g[\|h\| - 2] == h[\|h\| - 2]; assert !Spaced(g);` | ✓ known |

The three probes are in `R2_try`, which has no step. Asked directly, the verifier cannot show
`!Spaced(g)`. Mentioning the new entry `g[|h|]` alone does not help. Mentioning both entries of
the pair does, even in a plain equation: what matters is that both terms appear, and the step's
comparison is the natural way to write them.

### From one value to all of them

**R3 · `forall u | R(u) ensures Q(u) { L(u); }`** changes the **context**: it proves `Q(u)` for
an arbitrary `u` with `R(u)` by calling the lemma `L` at that `u`, and afterwards
`forall u :: R(u) ==> Q(u)` is known. An optimality postcondition over a range of cycles is such a
`forall`. Placeholders: `lo hi: int` with `hi <= h[|h| - 2] + SPAN`, R2's lemma as `L`.

| Experiment | Verifier |
|---|---|
| probe `assert lo < hi ==> !Spaced(h + [lo]);` | ✗ unknown |
| off R3 `forall u \| lo <= u < hi ensures !Spaced(h + [u]) { R2_witness(h, u); }` | ✗ postcondition `ensures forall u :: lo <= u < hi ==> !Spaced(h + [u])` |

The probe fails even for the single value `lo`: without a lemma call (or a witness assert) at that
value, the verifier has no broken pair.

### Worked combination

**W1 · R1 + R2 + R3, with E128's raise:** the first cycle `t >= lo` at which the door may open
again. The log `h` is a ghost parameter; the code reads only `w`, the last two openings (R1). Raise
`t` to the one bound `w[0] + SPAN`. Then `Spaced(h + [t])` needs no step, and a `forall` statement
over R2's lemma (R3) gives "no earlier cycle works".

| Experiment | Verifier |
|---|---|
| off W1 `if t < w[0] + SPAN { t := w[0] + SPAN; }` | ✗ postcondition `ensures t >= lo && Spaced(h + [t])` |
| off W1 `forall u \| lo <= u < t ensures !Spaced(h + [u]) { R2_witness(h, u); }` | ✗ postcondition `ensures forall u :: lo <= u < t ==> !Spaced(h + [u])` |

The exercise has two rules, so two raises (each only when the register holds enough entries), a
lemma with one branch per rule, and a register of up to four entries.

## Traps

- **`acts` is ghost.** Compiled code may not read `r.acts` (as M205's trace). A local defined from it is ghost too,
  and then every assignment to `t` or `r'` under an `if` on it is rejected before verification:
  "assignment to non-ghost variable is not allowed in this context, because the statement is in a
  ghost context". Read the bounds from `r.last4`. Building `Rank(r.acts + [t], …)` is fine: the
  ghost field takes a ghost argument.
- **`Valid` needs a line about `acts` alone.** No output mentions it, but without it the error is
  at `ensures ActsOK(r'.acts)`, on both rule lines: the new ACT is checked only against the pairs
  that end at it, and the old pairs must already be fine.
- **Length line above the slice line.** Each conjunct is checked assuming the ones above it. The
  slice line first gives "lower bound out of range".
- **A register that is too short skips a bound.** `Valid`'s length must be exactly the smaller of
  `|r.acts|` and 4; with `|r.last4| <= 4` (and `<= |r.acts|`), a valid state could hold fewer
  entries, `Activate` would skip the `tRRD` or `tFAW` bound, and `Valid(r')` fails.
- **Drop the oldest when four are held.** `r.last4 + [t]` on a full register breaks `Valid`'s
  length line (and the frozen `|r'.last4| <= 4`).
- **Bounds that do not exist yet.** With fewer than four ACTs in the history there is no tFAW
  bound, and with none there is no tRRD bound: guard each raise by the register's length.
- **The witness is a pair of entries of `acts + [u]`.** Name both: `a[|acts|]` (the new ACT) and
  the entry it is too close to, with `a := acts + [u]`. An assert about `acts[|acts| - 1]` alone,
  or about only one entry of `a`, leaves the lemma's `ensures` unproved (R2).
- **After a failed `ensures`, the verifier assumes it.** A missing raise shows up at
  `Valid(r')` and hides the same failure at the later `ensures ActsOK(r'.acts)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a register equal to the last `k` entries of a ghost history | `&& \|w\| == (if \|h\| < k then \|h\| else k)` then `&& w == h[\|h\| - \|w\|..]` | R1 |
| append to the history, keep the register | `w + [x]` while short, `w[1..] + [x]` once full | R1 |
| the last entry, the `k`-th back | `w[\|w\| - 1]`, `w[0]` (when `\|w\| == k`) | R1 |
| the earliest legal cycle | `t := now;` then `if cond && t < b { t := b; }` per rule | E128, W1 |
| prove `!P(s)` for a `forall` predicate `P` | `var g := s;` then `assert g[j] < g[i] + D;` naming the broken pair | R2 |
| two rules, two cases | `if` on the first rule's bound, one witness assert per branch | R2 |
| a fact for every `u` in a range | `forall u \| lo <= u < hi ensures Q(u) { L(u); }` | R3 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
