# H067 · Parallel-prefix (Sklansky) adder: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M118: lemmas, `requires`/`ensures`, sequences and slices, induction by a recursive
lemma call under `{:induction false}`, extensionality steps that rewrite an append, `Val`, and
the helper `ValSnoc` (a bit appended at the end weighs 2^|u|). **New here:** induction on a
function built from the end, applied to an append; induction by halves (two hypotheses); a
comprehension on a prefix; associativity decided by the verifier; `{:isolate_assertions}`.

**Symbols.** Bits are a `seq<bool>`, least significant first. `B(x)` is 1 for `true` and 0 for
`false`; `Val(s) = B(s[0]) + 2 * Val(s[1..])` is the number `s` denotes. A **block** is a run of
bit positions of an adder. It **generates** (`g`) when it sends a carry out of its top with
carry-in 0, and **propagates** (`p`) when a carry-in passes straight through it. For one position
k, `g = a[k] && b[k]` and `p = a[k] xor b[k]`; `Gp(a, b)` lists these pairs.

| Spec function | Meaning |
|---|---|
| `Op(hi, lo)` | the pair of block `lo` with block `hi` on top: `g = hi.g \|\| (hi.p && lo.g)`, `p = hi.p && lo.p` |
| `Scan(xs)` | sequential prefixes: `Scan(xs)[k]` is the pair of positions 0..k; defined by recursion on the last element, so it grows upward from bit 0, one position per step |
| `Below(ys, t)` | `Op(ys[k], t)` at every k: the pair `t` put under every element |
| `Sk(xs)` | the Sklansky network: prefixes of both halves, then the low half's last prefix put under every prefix of the high half |
| `Carry(pre, cin, k)` | the carry into bit k: `cin` at k = 0, else `pre[k-1].g \|\| (pre[k-1].p && cin)` |
| `SumLogic(gp, pre, cin)` | `\|gp\| + 1` bits: sum bit k is `gp[k].p xor Carry(pre, cin, k)`, the last bit is the carry out |
| `PrefixAdd(a, b, cin)` | `SumLogic(Gp(a, b), Sk(Gp(a, b)), cin)` |

A ripple-carry adder (M118) needs w full-adder delays for w bits, because each carry waits for
the one below. A prefix network computes all the carries at once: Sklansky's network has
⌈log2 w⌉ levels. Its correctness rests on one fact, that `Op` is **associative**, so the
prefixes may be combined in any grouping. The spec states that fact as `OpAssoc`, a frozen check
whose empty body verifies. You prove `Sk(xs) == Scan(xs)` (`SkIsScan`: the network computes the
same prefixes as the one-at-a-time chain), and that the prefix adder adds (`PrefixAddCorrect`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H067` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the missing induction hypothesis (R1, R5) or extensionality step (R2, R3, R4, R6) |
| assertion might not hold | the asserted fact is not known there | the step before it that supplies it (in `ScanAdderValue`, the pairs equation) |
| Verification out of resource (Name) | the solver gave up inside `Name` within its resource budget. Not "false": the proof is too expensive as written | a missing step often shows this way; else `{:isolate_assertions}` on the lemma, or split it into helper lemmas (Traps) |
| index out of range | an index not known to be below the length | the length `ensures` of the function (already in the spec) or a guard `if \|xs\| > 1` |
| cannot prove termination; try supplying a decreases clause | a recursive call whose argument is not a slice of the parameter (or the parameter itself) | recurse on `xs[..n]`, `xs[..m]`, `xs[m..]`: slices count as smaller |

---

## Part 1 · `SkIsScan` and the milestone `ScanAppend`

Statement: `Sk(xs) == Scan(xs)` for every `xs`: the Sklansky network computes the sequential
prefixes. `Sk` splits `xs` in halves and `Scan` grows from the end, so the proof needs the
milestone `ScanAppend` (the scan of a concatenation).

### Induction from the end

**R1 · a recursive call on the prefix `xs[..n]`** (`n == |xs| - 1`, in a `{:induction false}`
lemma) changes the **context**: the lemma's `ensures` at `xs[..n]` becomes known, the
induction hypothesis. A function built from the end (`RMax` in the guide, `Scan` in the
exercise) unfolds to its value on `xs[..n]` plus one entry, so this is the hypothesis it needs.
A slice of `xs` counts as smaller: no `decreases`. Placeholders: `xs: seq<int>`, `k < |xs|`.

| Experiment | Verifier |
|---|---|
| probe `assert xs[..n][k] == xs[k];` | ✓ known |
| off R1 `R1_top(xs[..n], k);` | ✗ postcondition `ensures xs[k] <= RMax(xs)[\|xs\| - 1]` |

**R2 · `assert (xs + ys)[..|xs + ys| - 1] == xs + ys[..|ys| - 1];`** changes the **context**.
To unfold a function built from the end on an append, the verifier must see that `xs + ys`
without its last element is `xs + ys[..|ys| - 1]`. It knows the last element (the probe) but
does not compare the two sequences by itself. After the assert, `RMax(xs + ys)` unfolds one
entry. Placeholders: `xs ys: seq<int>`, both nonempty.

| Experiment | Verifier |
|---|---|
| probe `assert (xs + ys)[\|xs + ys\| - 1] == ys[\|ys\| - 1];` | ✓ known |
| off R2 `assert (xs + ys)[..\|xs + ys\| - 1] == xs + ys[..\|ys\| - 1];` | ✗ postcondition `RMax(xs + ys[..\|ys\| - 1]) + [Max(` |

**R3 · `assert (xs + ys)[1..] == xs[1..] + ys;`** changes the **context**: R2's mirror image,
for a function that peels off the first element (`Cnt` in the guide, `Val` in `ValSnoc`).
The exercise needs it only in Part 2, for `ValSnoc`; the guide's R4 and W2 use its lemma.
Afterwards `Cnt(xs + ys)` unfolds to `xs[0]`'s part plus `Cnt(xs[1..] + ys)`, which the
recursive call covers. Placeholders: `xs ys: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R3 `assert (xs + ys)[1..] == xs[1..] + ys;` | ✗ postcondition `ensures Cnt(xs + ys) == Cnt(xs) + Cnt(ys)` |

### Induction by halves

**R4 · `assert xs == xs[..m] + xs[m..];`** changes the **context**. A lemma about appends speaks
of `F(xs[..m] + xs[m..])`, the goal of `F(xs)`; to the verifier they are different terms (the
probe) until the assert compares the sequences. The same move writes a sequence as its prefix
plus its last elements, `assert s == s[..n] + [s[n]];`, so that `ValSnoc` applies to it.
Placeholders: `xs: seq<int>`, `m <= |xs|`.

| Experiment | Verifier |
|---|---|
| probe `assert Cnt(xs[..m] + xs[m..]) == Cnt(xs);` | ✗ unknown |
| off R4 `assert xs == xs[..m] + xs[m..];` | ✗ postcondition `ensures Cnt(xs) == Cnt(xs[..m]) + Cnt(xs[m..])` |

**R5 · two recursive calls, on `xs[..m]` and on `xs[m..]`,** change the **context**: one
induction hypothesis per half. A function defined by halves (`AllPos`, `HCnt`, the exercise's
`Sk`) unfolds to its two halves, and each needs its own hypothesis. For `|xs| > 1` and
`m == |xs| / 2`, both halves are proper slices, so both calls terminate. Placeholders:
`xs: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R5 `R5_halves(xs[..m]);` | ✗ postcondition `ensures AllPos(xs) <==> forall k :: 0 <= k < \|xs\| ==> xs[k] > 0` |
| off R5 `R5_halves(xs[m..]);` | ✗ postcondition `ensures AllPos(xs) <==> forall k :: 0 <= k < \|xs\| ==> xs[k] > 0` |

### Datatype equations

**R7 · an equation between datatype values with `bool` fields** changes nothing: the verifier
decides it by itself, by splitting on the booleans and comparing field by field. The guide's
`Fn` stores a function from `bool` to `bool` as its table, and `Comp` composes two of them, so
associativity holds and needs no lemma. Order still matters: `Comp` is not commutative. A pair
`(g, p)` also acts on a carry-in (carry-out = `g || (p && cin)`), but it is not a table: `(true,
true)` and `(true, false)` act the same way, so `Op`'s associativity does not follow from
`Comp`'s. It is a different equation of the same kind, between datatype values with `bool`
fields, and the verifier decides it the same way: the spec states it as the frozen check
`OpAssoc`. `Op` is not commutative either:
`Op(GP(false, false), GP(true, false))` has `g == false`, the other order `g == true`.
Placeholders: `f g h: Fn`.

| Experiment | Verifier |
|---|---|
| probe `assert Comp(f, Comp(g, h)) == Comp(Comp(f, g), h);` | ✓ known |
| probe `assert Comp(f, g) == Comp(g, f);` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2:** the running maximum of `xs + ys` starts with the running maximum of `xs`.
Induction on `ys` from the end. For the empty `ys`, `xs + ys` is `xs`, but only once that is
asserted. Otherwise the hypothesis on `ys[..n]` (R1) and the unfolding step (R2). `ScanAppend`
has the same three steps; its statement also says what happens after `xs`'s part.

| Experiment | Verifier |
|---|---|
| off W1 `assert xs + ys == xs;` | ✗ postcondition `ensures RMax(xs + ys)[..\|xs\|] == RMax(xs)` |
| off W1 `W1_stable(xs, ys[..n]);` | ✗ postcondition `ensures RMax(xs + ys)[..\|xs\|] == RMax(xs)` |
| off W1 `assert (xs + ys)[..\|xs + ys\| - 1] == xs + ys[..n];` | ✗ postcondition `ensures RMax(xs + ys)[..\|xs\|] == RMax(xs)` |

**W2 · R3 + R4 + R5:** counting by halves gives the count. One hypothesis per half (R5), then
`R4_split`, which is R3's append lemma with R4's split of `xs` already inside it, so it speaks
of `Cnt(xs)` and not of `Cnt(xs[..m] + xs[m..])`. `SkIsScan` has the same shape, but its
append lemma `ScanAppend` comes without the split: write R4's step yourself.

| Experiment | Verifier |
|---|---|
| off W2 `W2_hcnt(xs[..m]);` | ✗ postcondition `ensures HCnt(xs) == Cnt(xs)` |
| off W2 `W2_hcnt(xs[m..]);` | ✗ postcondition `ensures HCnt(xs) == Cnt(xs)` |
| off W2 `R4_split(xs, m);` | ✗ postcondition `ensures HCnt(xs) == Cnt(xs)` |

## Part 2 · `PrefixAddCorrect` and the milestones `ValSnoc`, `ScanAdderValue`

Statement: for `|a| == |b|`, `PrefixAdd(a, b, cin)` has `|a| + 1` bits and
`Val(PrefixAdd(a, b, cin)) == Val(a) + Val(b) + B(cin)`. The length clause is automatic (the
comprehension has that length). The value clause is the work. `SkIsScan` replaces `Sk` by `Scan`;
two milestones do the rest: `ValSnoc` (M118's: a recursive call on `u[1..]` and R3) and
`ScanAdderValue` (the adder on `Scan` adds). `Pow2(n)` = 2^n is given for `ValSnoc`.

### Comprehensions

**R6 · `assert Dbl(a[..n]) == Dbl(a)[..n];`** changes the **context**. The induction hypothesis
is about the comprehension built on the prefix, `Dbl(a[..n])`; unfolding the function on
`Dbl(a)` gives the prefix of the comprehension, `Dbl(a)[..n]`. They agree element by element
(the probe), but the verifier compares the two sequences only when asked. In the exercise the
comprehension is `Gp`. Placeholders: `a: seq<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| probe `assert Dbl(a[..n])[n - 1] == Dbl(a)[n - 1];` | ✓ known |
| off R6 `assert Dbl(a[..n]) == Dbl(a)[..n];` | ✗ postcondition `ensures RMax(Dbl(a))[\|a\| - 1] == 2 * RMax(a)[\|a\| - 1]` |

`ScanAdderValue` combines R1, R6 and R4 with M118's `ValSnoc`: the hypothesis on the low bits,
the pairs equation, and five appends.

## Traps

- **`SkIsScan` and the milestones carry `{:induction false}`.** It turns off Dafny's automatic
  induction, so the induction hypothesis exists only where you call the lemma on a smaller
  argument. Without the attribute none of the five holes is proved with an empty body anyway (measured), so the
  attribute costs nothing and keeps every hypothesis visible.
- **No call of `OpAssoc` is needed.** `ScanAppend` is true because `Op` is associative, and
  its new last element needs `Op(y, Op(s, t)) == Op(Op(y, s), t)`. The verifier decides that
  equation by itself (R7). If `ScanAppend` fails, look for a missing unfolding step (R2) or the
  empty-`ys` case, not for associativity.
- **`Op` is not commutative.** `Below(ys, t)` puts `t` under each element, `Op(ys[k], t)`; the
  low part's prefix is always the second argument.
- **`xs + []` is not `xs` to the verifier** until you say so: `ScanAppend`'s `|ys| == 0` case
  needs `assert xs + ys == xs;` (W1).
- **Recurse on slices.** `Scan` and `Sk` are defined on `xs[..|xs| - 1]`, `xs[..m]`,
  `xs[m..]`; the hypotheses must be on the same slices, so the unfolded definition mentions
  them. A call on a sequence that is not longer but is not a slice either, such as
  `SkIsScan(xs[m + 1..] + [xs[m]])` in place of `SkIsScan(xs[m..])`, gives "cannot prove
  termination; try supplying a decreases clause".
- **The low adder's top bit is a carry out.** `SumLogic` of width n ends with the carry out of
  the n low bits. In the width-(n+1) adder that same bit is the carry *into* bit n, and the sum
  bit n sits in its place. So the two outputs share only their first n bits: write them as
  `s + [c]` and `s + [sum bit n] + [carry out]` with `s` the big output's prefix (R4).
- **`{:isolate_assertions}` on `ScanAdderValue`.** Without it, the verifier checks the whole
  lemma body in one query; with it, each `assert` and each `ensures` is a separate query with
  its own resource budget, assuming the asserts above it. The reference proof needs about 5.6M
  resource units in one query: `./check` (10M) accepts it, the stricter 5M limit reference
  solutions must meet does not ("Verification out of resource (ScanAdderValue)"). With the
  attribute the largest single query needs about 2.4M. A side effect: a failing lemma reports
  every failing assert separately, which helps find the missing step. The checker allows the
  attribute; it is not a way to skip a proof.
- **Test one step at a time:** delete it from a copy of your file and run
  `tools/check-file <copy>`. A passing `assert` is a known fact for the lines after it.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what
  it knows. In an induction, look for the missing hypothesis or unfolding step.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hypothesis for a function built from the end | `L(xs[..n]);` with `n == \|xs\| - 1`, in a `{:induction false}` lemma | R1 |
| unfold a from-the-end function on an append | `assert (xs + ys)[..\|xs + ys\| - 1] == xs + ys[..\|ys\| - 1];` | R2 |
| unfold a from-the-front function on an append | `assert (xs + ys)[1..] == xs[1..] + ys;` | R3 |
| apply an append lemma to `xs` | `assert xs == xs[..m] + xs[m..];` | R4 |
| write a sequence as prefix + last elements | `assert s == s[..n] + [s[n]];` | R4 |
| induction by halves | `L(xs[..m]); L(xs[m..]);` with `m == \|xs\| / 2`, under `if \|xs\| > 1` | R5 |
| a comprehension on a prefix | `assert F(a[..n]) == F(a)[..n];` | R6 |
| associativity of a bool-field datatype operator | nothing: the verifier decides it | R7 |
| `xs + []` is `xs` | `assert xs + ys == xs;` when `\|ys\| == 0` | W1 |
| a lemma too expensive in one query | `lemma {:induction false} {:isolate_assertions} L(..)` | Traps |
| test one step | delete it from a copy, check with `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
