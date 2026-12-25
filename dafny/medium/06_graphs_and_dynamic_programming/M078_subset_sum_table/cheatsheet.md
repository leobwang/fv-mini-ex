# M078 · Subset sum: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `if`, `for` loops with
invariants, sequences and slices `s[..k]`, ghost functions, sequence extensionality
(`assert s == t;`); `x :| P(x)` (E026, recapped in R2); rows built with
`seq(n, i requires 0 <= i < n => e)` (M033, recapped in R5); a `forall` statement with an
`ensures` (M010). **New here:** the topic's first DP that decides an existential: its spec is
an iff with an `exists` over masks, so a `false` answer must be proved too. It is decided by
rows of booleans whose meaning is a ghost predicate that wraps an `exists`; witnesses for that
`exists` one element longer or shorter (R3, R4); and the lemma plus `forall … ensures` that
carries a row's meaning to the next row (W1, W2).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M078` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return the context does not give the `ensures`; for an `exists`, often no witness term is in the proof | assert a fact about the witness (R1, R3, R4); for a loop, an invariant |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then the body, do not give the invariant for `i + 1` | prove the new row with a `forall … ensures` (W2) |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q(s)` does not prove `Q(s)` | the lemma call in the body, or the invariant it relies on |
| index out of range | `row[s]` with `s` not known to be below `\|row\|` | a length invariant; a `requires` on the comprehension's lambda (R5) |
| function precondition could not be proved | `Picked(items, m)` (or `Makes(items, i, s)`) where `\|m\| <= \|items\|` (or `i <= \|items\|`) is not known | a `requires` on your predicate or lemma |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var m :\| P(m);` where `exists m :: P(m)` is not known | put the `:\|` inside `if Makes(…) { … }` (R2) |
| Verification of 'Step' timed out after 30 seconds | the solver gave up on that lemma | the extensionality form of the extension step (Traps) |
| a call to a ghost function is allowed only in specification contexts | code calls `Picked`; rejected before verification | compute with booleans in a row; `Picked` belongs in specs and lemmas |

---

## Part 1 · `SubsetSum`

**The DP model** (a spec over explicit objects, like M074's chains; M074 states a witness plus
a bound, this one is an iff with an `exists`, which the DP decides). The answer is not given by
a recurrence. It is a statement about masks: `items[k]` is the size of item `k`;
a **mask** `mask: seq<bool>` picks item `k` when `mask[k]` is true; `Picked(items, mask)` is the
sum of the picked sizes, defined on the last bit (`Picked(items, mask[..|mask| - 1])` plus the
last item if its bit is set). The ensures says `ok` is true exactly when some mask of length
`|items|` picks `target`: a `true` answer must have a witness mask, and a `false` answer is a
proof that **no** mask works. The recurrence that the table follows is yours: you state it as a
ghost predicate and a lemma, and prove it from `Picked`. A **row** is a `seq<bool>` with
`target + 1` entries; row `i` is right when entry `s` is true exactly when the first `i` items
have a subset that sums to `s`.

Statement: write `SubsetSum` so that its `ensures` holds. `Picked` is ghost, so code cannot call
it; code builds rows of booleans, and the proof ties them to masks.

### Naming the row's meaning

**R1 · an `exists` goal** changes the **goal**: some value must make the body true. The verifier
tries only terms already in the proof; it never invents a witness. Asserting a fact about a
concrete witness (`assert Pos(d, [true]) == d;`) puts the term in, and the `exists` follows. Wrap
the `exists` in a `ghost predicate` (`Lands` in the guide, your `Makes` in the exercise) so the
lemmas and invariants can name it. The probes are the exercise's row 0: with no choices the only
sequence is `[]`, and the verifier knows both `Lands(d, 0, 0)` and `!Lands(d, 0, 1)` with no step.
Placeholders: `Pos(d, h)`, where a frog that starts at 0 ends after the choices `h` (rest on
`false`, hop `d` on `true`), recursive on the last choice; `Lands(d, k, x)`: some `k` choices end
at `x`.

| Experiment | Verifier |
|---|---|
| off R1 `assert Pos(d, [true]) == d;` | ✗ postcondition `ensures Lands(d, 1, d)` |
| probe `assert Lands(d, 0, 0);` | ✓ known |
| probe `assert !Lands(d, 0, 1);` | ✓ known |

**R2 · `var h :| P(h);`** (assign such that; a recap of E026) changes the **context**: from a
known `exists h :: P(h)` it names one such `h`. Afterwards `P(h)` is known and nothing else about
`h`. It first adds the goal that such an `h` exists; here the `requires Lands(d, k, x)` gives it,
in the exercise an `if Makes(…)` around it. Placeholders: `d k x: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Pos(d, h) == x;` | ✓ known |
| probe `assert k > 0 ==> !h[0];` | ✗ unknown |

**R3 · `assert (h + [b])[..k] == h;`** (with `k == |h|`) changes the **context**: it puts the
longer sequence `h + [b]` into the proof, a witness one choice longer (R1), with its prefix `h`.
The probe asks for `Pos(d, h + [true])` directly, before the step: it is known, so what the
postcondition lacks without the step is the witness term, not the arithmetic. Asserting that
value would also supply the term here; see Traps for why the exercise uses the extensionality
form. Placeholders: `h` with `|h| == k`, `Pos(d, h) == x`.

| Experiment | Verifier |
|---|---|
| probe `assert Pos(d, h + [true]) == x + d;` | ✓ known |
| off R3 `assert (h + [true])[..k] == h;` | ✗ postcondition `ensures Lands(d, k + 1, x + d)` |

**R4 · a witness one element shorter** changes the **context**. `h` has `k + 1` choices; its
prefix `h[..k]` is a witness for `k` choices, at `Pos(d, h[..k])`. `Pos(d, h)` unfolds to exactly
that prefix by itself (the step's assert verifies), but the term `Pos(d, h[..k])` must be in the
proof before the verifier can use `h[..k]` as a witness (R1). Asserting the one-level unfolding
puts it in. The probe shows the same: naming the witness term is all it takes. Placeholders:
`h` with `|h| == k + 1`, `Pos(d, h) == x`.

| Experiment | Verifier |
|---|---|
| probe `assert Lands(d, k, Pos(d, h[..k]));` | ✓ known |
| off R4 `assert Pos(d, h) == Pos(d, h[..k]) + (if h[k] then d else 0);` | ✗ postcondition `ensures Lands(d, k, x) \|\| (d <= x && Lands(d, k, x - d))` |

### Building rows

**R5 · `seq(n, x requires … => e)`** (a recap of M033 R1) changes the **context**: the length
`n` and every element `e` at `x` are known afterwards. The lambda body is checked on its own, for
every `x`, so indexing another sequence inside it (`a[x]`, `a[x - 1]`) needs a `requires` that
bounds `x`, and that `requires` must then hold for every `x` below `n`. In the exercise the lambda
reads the old row at `s` and `s - c`. Placeholders: `a b: seq<bool>`, `b[x]` is `a[x]` or its left
neighbour.

| Experiment | Verifier |
|---|---|
| off R5 `requires 0 <= x < \|a\|` | ✗ index `=> a[x] \|\| (x >= 1 && a[x - 1]));` |
| probe `assert \|a\| > 2 ==> (b[2] <==> a[2] \|\| a[1]);` | ✓ known |

### Worked combinations

**W1 · R2 + R3 + R4: how `k + 1` choices follow from `k`.** The frog is at `x` after `k + 1`
choices exactly when it was at `x` after `k` (and rested) or at `x - d` (and hopped). The lemma
proves both directions with one `if` per known fact. Each `if` names a witness with `:|` (R2).
The long sequence gives its prefix (R4); a short one is extended by `false` or by `true` (R3).
Each assert covers one case, and each is needed.

| Experiment | Verifier |
|---|---|
| off W1 `assert Pos(d, h) == Pos(d, h[..k]) + (if h[k] then d else 0);` | ✗ postcondition `ensures Lands(d, k + 1, x) <==> Lands(d, k, x) \|\| (d <= x && Lands(d, k, x - d))` |
| off W1 `assert (h + [false])[..k] == h;` | ✗ postcondition `ensures Lands(d, k + 1, x) <==> Lands(d, k, x) \|\| (d <= x && Lands(d, k, x - d))` |
| off W1 `assert (h + [true])[..k] == h;` | ✗ postcondition `ensures Lands(d, k + 1, x) <==> Lands(d, k, x) \|\| (d <= x && Lands(d, k, x - d))` |

The error always points at the `ensures` (reported at the lemma's last `if`), whichever case is
missing. Turn the assertions back on one at a time to find the case.

**W2 · R5 + W1: one row to the next.** `row[x]` says whether the frog can be at `x` after `k`
choices; `next` must say the same for `k + 1`. Build `next` with a comprehension (R5). Then prove
it right for every `x` with one `forall` statement that calls W1 at `x` and carries an `ensures`:
each `x` is proved on its own, with W1's `ensures` as a plain fact at that `x`. The bare form,
`forall x | … { W1_step(d, k, x); }` (the step turned off), concludes W1's `ensures` for all `x`
as one quantified fact, which the verifier uses only where its trigger matches. Dafny chooses
that trigger itself. Hover the `forall`, or run `dafny verify --show-hints guide.dfy`, to see
`Selected triggers: {Lands(d, k, _t#0), Lands(d, k, x)} where _t#0 := x - d`. `_t#0` is Dafny's
stand-in name for the subterm `x - d`, and the braces hold ONE trigger made of two terms: an
instance needs both `Lands(d, k, x)` and `Lands(d, k, x - d)` in the proof for the same `x`.
The term the postcondition asks about, `Lands(d, k + 1, x)`, is not in the trigger, so the goal
does not fire the fact, and here the postcondition fails. (In the exercise the hint reads
`{Makes(items, i, _t#0), Makes(items, i, s)} where _t#0 := s - items[i]`.)

| Experiment | Verifier |
|---|---|
| off W2 `ensures next[x] <==> Lands(d, k + 1, x)` | ✗ postcondition `ensures forall x :: 0 <= x < \|row\| ==> (next[x] <==> Lands(d, k + 1, x))` |

The exercise is W1 and W2 with `items[i]` for `d` and masks for the frog's choices, plus the
loop around W2: one pass per item, with an invariant for the row's length and one for its
meaning. Row 0 needs no step (R1's probes), and after the loop the meaning invariant at
`i = |items|` unfolds to the `ensures` by itself.

## Traps

- **The bare `forall` statement.** `forall s | 0 <= s <= target { Step(items, i, s); }` looks
  like it proves the row, but the meaning invariant is "not maintained" (W2). Give the `forall`
  an `ensures next[s] <==> Makes(items, i + 1, s)`.
- **Ask for the extension with the extensionality assert.** In Step,
  `assert Picked(items, m + [false]) == s;` (and the same for `true`) in place of the two
  extensionality asserts verifies with the default solver seed, but with seeds 6 and 7 of 1–8
  (`--boogie -randomSeed:N`) it timed out ("Verification of 'Step' timed out after 30
  seconds"): a proof that is fragile and may fail after an unrelated edit.
  `assert (m + [false])[..i] == m;` and `assert (m + [true])[..i] == m;` verified at every seed
  tried (1–10).
- **`Makes` needs `requires i <= |items|`.** Without it, `Picked(items, m)` in its body gives
  "function precondition could not be proved": `|m| == i` may exceed `|items|`.
- **`Picked` is ghost.** `ok := exists mask: seq<bool> :: … Picked(items, mask) == target;` is
  rejected before verification, both because the quantifier is not compilable and because code
  calls a ghost function.
- **The spec cannot force a table.** A compiled recursive function `Can(items, i, s): bool`
  with `ensures Can(items, i, s) <==> Makes(items, i, s)`, which calls `Step` and tries both
  choices for the last item, also verifies. It takes time exponential in `|items|`. Write the
  rows: that is the exercise.
- **The length invariant.** The loop replaces `row`, so `|row| == target + 1` is forgotten
  unless an invariant restates it; without it every `row[s]` is "index out of range".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier one was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name what a row means | `ghost predicate Makes(items: seq<nat>, i: nat, s: nat) requires i <= \|items\| { exists m: seq<bool> :: … }` | R1 |
| prove an `exists` | assert a fact about the witness: `assert Pos(d, [true]) == d;` | R1 |
| use a known `exists` | `if Makes(…) { var m :\| \|m\| == i && Picked(items, m) == s; … }` | R2 |
| a witness one element longer | `assert (m + [b])[..i] == m;` | R3 |
| a witness one element shorter | `assert Picked(items, m) == Picked(items, m[..i]) + (if m[i] then items[i] else 0);` | R4 |
| a new row from the old one | `seq(n, s requires 0 <= s < n => …)` | R5 |
| how row `i + 1` follows from row `i` | one lemma, one `if` per known fact, both directions of `<==>` | W1 |
| prove a whole row from that lemma | `forall s \| 0 <= s < n ensures next[s] <==> Makes(…) { Step(…); }` | W2 |
| row 0 | `seq(target + 1, s => s == 0)`, no step | R1 |
| loop invariants | `\|row\| == target + 1` and `forall s :: 0 <= s <= target ==> (row[s] <==> Makes(items, i, s))` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
