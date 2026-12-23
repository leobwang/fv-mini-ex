# M010 · Triggers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, quantifiers `forall x :: …`, sequences.
**New here:** how the verifier uses a quantified hypothesis (instances added only when the
trigger's terms occur), multi-triggers, mentioning a term so that an instance is added, chained
comparisons, the forall statement as the way to prove a quantified goal, and explicit
`{:trigger}` attributes.

A **trigger** of `forall x :: B(x)` is a set of terms containing `x` (function or predicate
applications or sequence indexing, such as `f(x)` or `s[x]`). The verifier adds the instance `B(t)`
to what it knows only when, for some `t`, every term of the trigger with `x := t` already occurs in
the proof; "the instance **fires**" means exactly this: the verifier adds it. An
**uninterpreted** function (`ghost function f(x: int): int` with no body) is one the verifier
knows nothing about except what the hypotheses say.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M010` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | no instance of the hypothesis that would prove the `ensures` was added: some trigger term never occurs | mention the missing term (R1), or chain the links (R2) |
| possible violation of postcondition of forall statement | inside a forall statement, the block does not prove its `ensures` for the arbitrary variable | mention, in the block, the term at that variable (R3) |
| assertion might not hold | the asserted fact is not known there (here: a probe placed before the term is mentioned) | the step that would supply it, placed before the assert |
| Warning: Could not find a trigger for this quantifier (an error under the checker) | a quantifier you wrote (e.g. `assert forall x :: …`) has no term Dafny can use as a trigger | prove it with a forall statement instead (R3), or add `{:trigger …}` |
| Info: Selected triggers: {f(_t#0), f(x)} where _t#0 := x + 1 | not an error: the trigger Dafny picked, printed by `.toolchain/dafny/dafny /compile:0 /printTooltips FILE` | read it to see which terms an instance needs |

For the exercise, `/printTooltips` prints `{f(_t#0), f(x)} where _t#0 := x + 1` for the
hypothesis of `Chain` and `SkipOne`: the multi-trigger `{f(x), f(x + 1)}`.

---

## Part 1 · `Chain`

Statement: from `forall x :: f(x) < f(x + 1)` with `f` uninterpreted, prove `f(0) < f(3)`.

### Triggers and mentioning a term

**R1 · the trigger of a quantified hypothesis** (and **mentioning a term**) changes the
**context**. A `requires forall n :: …` is not used at every `n`: the verifier adds the instance
at `n := t` only when the terms of the quantifier's trigger occur with `n := t`. Dafny picks the
trigger from the body. For `h(n + 1) == h(n) + 2` it is the pair `{h(n), h(n + 1)}` (a
**multi-trigger**), so the instance at `t` needs both `h(t)` and `h(t + 1)`. The goal
`h(2) == h(0) + 4` mentions only `h(0)` and `h(2)`, so no instance fires. A ghost `var mid := h(1);`
makes `h(1)` occur, which completes the instances at `0` (`h(0)`, `h(1)`) and at `1` (`h(1)`,
`h(2)`). This mention helps only the lines after it (Traps). A reflexive fact such as
`assert h(1) == h(1);` mentions nothing: it is simplified to `true` first (lemma `R1_reflexive`).
Placeholders: the uninterpreted `h: int -> int`.

| Experiment | Verifier |
|---|---|
| probe `assert h(2) == h(0) + 4;` | ✗ unknown |
| off R1 `var mid := h(1);` | ✗ postcondition `ensures h(2) == h(0) + 4` |
| probe `assert h(1) == h(0) + 2;` | ✓ known |
| probe `assert h(2) - h(0) == 4;` | ✗ unknown |

The first probe sits before the step: the step is still there, but this mention, in a `var` later in
the body, does not help the assert above it. The last probe is in `R1_reflexive`, after
`assert h(1) == h(1);`.

### Chained comparisons

**R2 · `assert a <= b <= c;`** (a chained comparison, `a <= b && b <= c`) changes the **goal**,
then the **context**. Each link is its own goal, and writing a link mentions both of its terms, so
the link's instance of the hypothesis fires (R1) and proves it. Afterwards every link is known, and
`a <= c` follows. Placeholders: `h` with `forall n :: h(n + 1) <= h(n)` (never increasing).

| Experiment | Verifier |
|---|---|
| probe `assert h(4) <= h(1);` | ✗ unknown |
| probe `assert h(3) <= h(2);` | ✓ known |
| off R2 `assert h(4) <= h(3) <= h(2) <= h(1);` | ✗ postcondition `ensures h(4) <= h(1)` |

The second probe is one link on its own: it is provable as soon as it is written.

### Worked combination

**W1 · R1 + R2:** a sequence sorted between neighbours (`s[i] <= s[i + 1]`) is sorted three apart,
`s[0] <= s[3]`. The hypothesis's trigger is `{s[i], s[i + 1]}`, and the goal mentions only `s[0]`
and `s[3]`, so write the chain through the terms in between.

| Experiment | Verifier |
|---|---|
| probe `assert s[0] <= s[1];` | ✓ known |
| off W1 `assert s[0] <= s[1] <= s[2] <= s[3];` | ✗ postcondition `ensures s[0] <= s[3]` |

`Chain` is W1's move on `f`.

## Part 2 · `SkipOne`

Statement: from the same hypothesis, prove `forall x :: f(x) < f(x + 2)`.

### The forall statement

**R3 · `forall n ensures Q(n) { … }`** (the forall statement) changes the **goal**: to prove
`forall n :: Q(n)`, prove `Q(n)` for one arbitrary `n` inside the block, where `n` is a name you can
write terms with. Afterwards `forall n :: Q(n)` is known. When the instance you need is at `n` (or
`n + 1`), only the block can mention it. Placeholders: the uninterpreted predicate `P`, with
`forall n :: P(n) ==> P(n + 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert P(n) ==> P(n + 2);` | ✗ unknown |
| off R3 `assert P(n) ==> P(n + 1);` | ✗ forall postcondition `ensures P(n) ==> P(n + 2)` |
| probe `assert forall n :: P(n) ==> P(n + 2);` | ✓ known |

Without the step the block is empty, and the error is on the forall statement's own `ensures`. The
last probe is after the forall statement.

### Worked combination

**W2 · R3 + R2:** from sorted-between-neighbours, every element is at most the one three ahead. A
forall statement with a range, `forall i | 0 <= i < |s| - 3 ensures …`, proves it for one arbitrary
`i`; the chain in its block mentions the terms in between.

| Experiment | Verifier |
|---|---|
| off W2 `assert s[i] <= s[i + 1] <= s[i + 2] <= s[i + 3];` | ✗ forall postcondition `ensures s[i] <= s[i + 3]` |

`SkipOne` is W2's shape on `f`, with one term in between instead of two.

## Part 3 · `UseMarked`

Statement: from `forall i {:trigger Marked(i)} :: 0 <= i < |s| ==> s[i] > 0` and `|s| > 2`, prove
`s[2] > 0`.

### Explicit triggers

**R4 · `forall k {:trigger Tagged(k)} :: …`** (an explicit trigger) replaces the trigger Dafny would
pick. The instance at `k := t` is added only when a term `Tagged(t)` occurs, even when `Tagged` is
not in the body at all and `h(t)` is right there in the goal. A tautology that mentions the term,
`assert Tagged(5) || !Tagged(5);`, changes the **context** like R1. Placeholders: `h`, the
uninterpreted predicate `Tagged`, and `forall k {:trigger Tagged(k)} :: 0 <= k ==> h(k) >= k`.

| Experiment | Verifier |
|---|---|
| probe `assert h(5) >= 5;` | ✗ unknown |
| off R4 `assert Tagged(5) \|\| !Tagged(5);` | ✗ postcondition `ensures h(5) >= 5` |

The probe mentions `h(5)` and still fails: `h(k)` is not the trigger. The lemma `R4_default` has
the same hypothesis without the attribute; Dafny then picks `{h(k)}`, and the empty body verifies.

### Worked combination

**W3 · R3 + R4:** the explicit-trigger hypothesis used for every `k` in `0 .. 9`. Each `k` needs
its own `Tagged(k)` term, so the tautology goes inside a forall statement.

| Experiment | Verifier |
|---|---|
| off W3 `assert Tagged(k) \|\| !Tagged(k);` | ✗ forall postcondition `ensures h(k) >= k` |

`UseMarked`'s hypothesis has R4's shape: an explicit trigger on a predicate the goal never
mentions.

## Traps

- **A reflexive mention is no mention.** `assert h(1) == h(1);` (or `Tagged(5) == Tagged(5)` in
  place of R4's step) is simplified to `true` before the verifier looks for terms, so no instance
  fires (`R1_reflexive`). Use a ghost `var mid := h(1);`, a real fact that contains the term (a chain
  link), or a tautology such as `Tagged(5) || !Tagged(5)`.
- **The explicit trigger in `UseMarked`.** Its hypothesis is written with `{:trigger Marked(i)}`,
  and `Marked` is uninterpreted and does not occur in the body. The goal's `s[2]` is therefore no
  help (`var t := s[2];` still fails): only a term `Marked(2)` adds the instance at `2`.
- **`assert forall …` is not a forall statement.** In `SkipOne`,
  `assert forall x :: f(x) < f(x + 1) < f(x + 2);` gives "Could not find a trigger for this
  quantifier", an error under the checker, and the postcondition still fails. Use
  `forall x ensures … { … }` (R3).
- **A mention belongs before the line that needs it.** The step `var mid := h(1);` does not help an
  assert above it (R1's first probe). A term in a later `assert` of the same body can: with
  `assert h(1) == h(0) + 2;` in place of the step, that same probe verifies. So such a probe can
  pass although its fact does not follow from the lines above it.
- **A chain may stop early.** A term the goal already mentions needs no help: in `R2_chain`,
  `assert h(4) <= h(3) <= h(2);` in place of the step still verifies, since `h(1)` occurs in the
  goal.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Here the missing fact is almost always an instance whose trigger term never occurs.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see the trigger Dafny picked | `.toolchain/dafny/dafny /compile:0 /printTooltips FILE` → `Selected triggers: …` | |
| make an instance at `t` fire | mention every trigger term at `t`: `var mid := h(1);` | R1 |
| use a hypothesis several times in a row | `assert a < b < c < d;` (each link one instance) | R2 |
| prove a `forall` goal | `forall x ensures Q(x) { … }` | R3 |
| prove a `forall` goal over a range | `forall i \| 0 <= i < n ensures Q(i) { … }` | W2 |
| fire an explicit `{:trigger M(i)}` at `t` | `assert M(t) \|\| !M(t);` | R4 |
| fire it for every `k` | that tautology inside a forall statement | W3 |
| not a mention | `assert h(1) == h(1);` (simplified away) | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
