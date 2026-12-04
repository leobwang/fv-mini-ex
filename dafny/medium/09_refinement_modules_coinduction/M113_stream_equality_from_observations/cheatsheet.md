# M113 · Stream equality from finite observations: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E104 (`codatatype Stream<T>`, corecursive functions, `Nth`, `Map`, equality of two
streams), lemmas that call themselves, `{:induction false}`, `forall` statements with `ensures`,
and lemma calls. **New here:** induction on a cycle index into a stream, prefix equality
`s ==#[k] t` with `k: nat`, making a `forall` hypothesis fire at the cycle you need, shifting a
hypothesis to the tails, and concluding `s == t` from every prefix.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole declaration lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M113` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at the body's `{` (+ related location: `ensures Nth(Map(f, s), n) == …`) | the statement at an arbitrary cycle `n` needs the statement one cycle earlier | the recursive call at the tail and `n - 1` (R1) |
| a postcondition could not be proved on this return path, at `if k > 0 {` (+ related locations: `ensures s ==#[k] t`, and "this proposition could not be proved" at `Cons(head: T, tail: Stream<T>)` in the `codatatype` declaration) | the prefix of depth `k` was unfolded into heads and tails; one of the two was not shown | the heads: an assert at cycle 0 (R3); the tails: the recursive call at the tails and `k - 1` (R2) |
| a postcondition could not be proved on this return path, at the body's `{` (+ related location: `ensures s == t`) | nothing says the two streams agree on every prefix | `forall k: nat ensures s ==#[k] t { … }` (R5) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` at an arbitrary `n` | the fact at `n` that its `ensures` needs: the hypothesis at `n + 1` (R4), or the per-cycle lemma calls (W3) |
| a precondition for this call could not be proved (+ related location: `requires forall n: nat :: Nth(s, n) == Nth(t, n)`) | the call needs the hypothesis for the streams you pass, here the tails | a `forall` statement that proves it first (R4) |
| cannot prove termination; try supplying a decreases clause (+ "decreases expression at index 0 must be bounded below by 0") | the default `decreases` starts with an `int` parameter that is not going down | put `decreases k` (the depth) on your helper (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| `./check` FAIL with `! line N: banned for this problem: greatest` | a `greatest lemma` (or its old spelling `colemma`, or `ORDINAL`) outside the spec regions | prove it from prefixes (R5) |

---

## Part 1 · `NthMap`

Statement: a signal is a `Stream<T>`, and its value at clock cycle `n` is `Nth(s, n)` (cycle 0 is
`head`). `Map(f, s)` passes the signal through a gate `f: T -> U` at every cycle. Prove that the
gate acts cycle by cycle: `Nth(Map(f, s), n) == f(Nth(s, n))` for every `n`. The lemma carries
`{:induction false}`, so the induction on `n` is yours to write.

### Induction on the cycle index

**R1 · induction on a position `i`** changes the **context**. `At(Shift(k, s), i)` unfolds one step
to `At(Shift(k, s.tl), i - 1)`: the same statement for the tail stream, one position earlier. The
recursive call at `(s.tl, i - 1)` adds exactly that fact. The verifier unfolds a fixed position
(1, 2) by itself, never an arbitrary `i`. `{:induction false}` keeps Dafny from doing the
induction by itself, so the call is needed. Placeholders: the guide's
`codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)`, `Shift(k, s)` (adds `k` to every element)
and `At(s, i)` (the element at position `i`), with `k: int`, `i: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert At(Shift(k, s), 1) == At(s, 1) + k;` | ✓ known |
| off R1 `R1_at_shift(k, s.tl, i - 1);` | ✗ postcondition `ensures At(Shift(k, s), i) == At(s, i) + k` |

The call goes at the **tail** `s.tl`, not at `s`: position `i` of `s` is position `i - 1` of its
tail. In the exercise that is `NthMap(f, s.tail, n - 1)`.

## Part 2 · `PrefixEq`

Statement: `s ==#[k] t` (prefix equality, `k: nat`) says `s` and `t` agree on cycles
`0 .. k - 1`. Given that `s` and `t` agree at every cycle (`forall n: nat :: Nth(s, n) == Nth(t, n)`),
prove `s ==#[k] t` for any `k`. A test bench can check this for each `k`; the hypothesis is
about single cycles, the goal about a prefix.

### Prefix equality

**R2 · `s ==#[k] t` with `k: nat`** changes the **goal**. For `k == 0` it holds by itself. For
`k > 0` it means `s.hd == t.hd` and `s.tl ==#[k - 1] t.tl`: the heads now, and the tails one level
shallower. So it is proved by induction on `k`, with the recursive call at the tails and `k - 1`.
The verifier unfolds a small fixed `k` (2) by itself, never an arbitrary one. Stream parameters do
not count in the default `decreases` (a `codatatype` has no well-founded order): for
`R2_prefix(k: nat, n: int)` it is `(k, n)`, and `k` goes down. Put an `int` before `k` and the
default starts with that `int`, which grows. Placeholders: `Up(n)` (`n, n + 1, …`), `Shift`, `k: nat`,
`n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Shift(0, Up(n)) ==#[2] Up(n);` | ✓ known |
| off R2 `R2_prefix(k - 1, n + 1);` | ✗ postcondition `ensures Shift(0, Up(n)) ==#[k] Up(n)` |
| probe `lemma {:induction false} R2_order(n: int, k: nat) ensures Shift(0, Up(n)) ==#[k] Up(n) { if k > 0 { R2_order(n + 1, k - 1); } }` | ✗ termination `R2_order(n + 1, k - 1)` |

Without the call, the error has a second related location, "this proposition could not be proved"
at the constructor in the `codatatype` declaration: the heads were matched, the tails were not.
The probe lemma gives two errors at its call, "cannot prove termination; try supplying a decreases
clause" and "decreases expression at index 0 must be bounded below by 0": the default `decreases`
starts with `n`. In the exercise the frozen order is `(s, t, k)`, so the default is `k` and
`PrefixEq` needs no `decreases`.

### Making a hypothesis fire

**R3 · `assert At(s, 0) == At(t, 0);`** changes the **context**. A `forall` hypothesis is used only
at terms already in the proof that match its trigger, here `At(s, i)`. The goal `s.hd == t.hd` has
no `At` in it, so the hypothesis is never used. The assert mentions `At(s, 0)`: the hypothesis
fires at `i = 0`, and `At(s, 0)` unfolds to `s.hd`. Placeholders: `s t: IStream<int>` with
`requires forall i: nat :: At(s, i) == At(t, i)`.

| Experiment | Verifier |
|---|---|
| probe `assert s.hd == t.hd;` | ✗ unknown |
| off R3 `assert At(s, 0) == At(t, 0);` | ✗ postcondition `ensures s.hd == t.hd` |

### Shifting a hypothesis to the tails

**R4 · `forall i: nat ensures Q(i) { … }`** changes the **context**: afterwards
`forall i: nat :: Q(i)` is known. Here `Q(i)` is the hypothesis for the **tails**,
`At(s.tl, i) == At(t.tl, i)`. It is the hypothesis at `i + 1`, but nothing mentions `At(s, i + 1)`
until the body's assert does; then `At(s, i + 1)` unfolds to `At(s.tl, i)`. Same placeholders as R3.

| Experiment | Verifier |
|---|---|
| probe `assert At(s.tl, 0) == At(t.tl, 0);` | ✗ unknown |
| off R4 `assert At(s, i + 1) == At(t, i + 1);` | ✗ forall postcondition `forall i: nat ensures At(s.tl, i) == At(t.tl, i)` |

The probe fails for R3's reason: no term `At(s, 1)` is around. In the exercise this `forall` comes
before the recursive call, whose `requires` is the hypothesis for `s.tail` and `t.tail`.

## Part 3 · `EqFromNth`

Statement: under the same hypothesis as `PrefixEq`, prove `s == t`. Two signals that agree at
every cycle are the same signal.

### Equality from every prefix

**R5 · `forall k: nat ensures s ==#[k] t { L(k); }`** changes the **context**: `s` and `t` agree
on every finite prefix, and from that Dafny concludes `s == t` (two streams that agree on every
prefix are equal). This is equality from finite observations: no `greatest lemma` and no hidden
depth. The prefix lemma `L` supplies each prefix. Placeholders: `n: int`, the R2 lemma as `L`.

| Experiment | Verifier |
|---|---|
| probe `assert Shift(0, Up(n)) ==#[5] Up(n);` | ✗ unknown |
| off R5 `forall k: nat ensures Shift(0, Up(n)) ==#[k] Up(n) { R2_prefix(k, n); }` | ✗ postcondition `ensures Shift(0, Up(n)) == Up(n)` |

The probe asks for a prefix of depth 5, deeper than the verifier unfolds by itself (R2's probe
shows depth 2). E104 proved `Shift(0, Up(n)) == Up(n)` only with a greatest lemma; R5 gets it
from R2's induction on `k`.

## Part 4 · `MapFusion`

Statement: gate `g` then gate `f` is the single gate `x => f(g(x))` (a lambda: the function that
maps `x` to `f(g(x))`): `Map(f, Map(g, s)) == Map(x => f(g(x)), s)`. Nothing new to learn here: it
is W3's shape, with `NthMap` as the per-cycle lemma and `EqFromNth` as the equality lemma.

### Worked combinations

**W1 · R2 + R3 + R4:** a stream that holds `m + i` at every position `i` agrees with `Up(m)` on
the first `k` elements. For `k > 0`: the heads from the hypothesis at 0 (R3), the hypothesis for
the tail, where position `i` holds `(m + 1) + i`, from a shifting `forall` (R4), then the call at
the tails and `k - 1` (R2). `k` comes before `m`, so the default `decreases` is `(k, m)`. This is
the shape of `PrefixEq`.

| Experiment | Verifier |
|---|---|
| off W1 `assert At(s, 0) == m;` | ✗ postcondition `ensures s ==#[k] Up(m)` |
| off W1 `assert At(s, i + 1) == m + i + 1;` | ✗ forall postcondition `forall i: nat ensures At(s.tl, i) == m + 1 + i` |
| off W1 `W1_up_prefix(s.tl, k - 1, m + 1);` | ✗ postcondition `ensures s ==#[k] Up(m)` |

**W2 · R5 + W1:** such a stream is `Up(m)`, from every prefix. This is the shape of `EqFromNth`.

| Experiment | Verifier |
|---|---|
| off W2 `forall k: nat ensures s ==#[k] Up(m) { W1_up_prefix(s, k, m); }` | ✗ postcondition `ensures s == Up(m)` |

**W3 · R1 + W2:** `Shift(k, Up(n)) == Up(n + k)`, which E104 proved by coinduction, from what one
sees at each position. A `forall` statement over `i` whose body calls the position lemmas (R1 for
`Shift`, and for `Up` the guide's lemma `AtUp(n, i)`, which proves `At(Up(n), i) == n + i` by the
same induction) gives `At(Shift(k, Up(n)), i) == n + k + i` for every `i`;
then W2 on the stream. The verifier applies a lambda to an argument by itself (the probe), so
`NthMap` at the lambda `x => f(g(x))` gives `f(g(Nth(s, n)))` with no extra step.

| Experiment | Verifier |
|---|---|
| probe `assert ((x: int) => x + k)(n) == n + k;` | ✓ known |
| off W3 `R1_at_shift(k, Up(n), i);` | ✗ forall postcondition `forall i: nat ensures At(Shift(k, Up(n)), i) == n + k + i` |
| off W3 `AtUp(n, i);` | ✗ forall postcondition `forall i: nat ensures At(Shift(k, Up(n)), i) == n + k + i` |
| off W3 `W2_up_eq(Shift(k, Up(n)), n + k);` | ✗ postcondition `ensures Shift(k, Up(n)) == Up(n + k)` |

`MapFusion` is W3 with three per-cycle calls: `NthMap` for `f` on `Map(g, s)`, for `g` on `s`, and
for the lambda on `s`. Each one is needed: drop any and the `forall` statement's `ensures` fails.

## Traps

- **`{:induction false}` on all four lemmas.** It stops Dafny from inducting by itself, so the
  stub's empty `NthMap` fails until you write the recursive call (R1). The frozen attribute is
  part of the statement: moving the statement into a helper lemma without it hands the
  induction back to Dafny and skips Part 1, which is not the exercise.
- **`greatest` and `ORDINAL` are banned** (and the old spellings `colemma` and `copredicate`).
  `ORDINAL` is the type of a greatest lemma's hidden prefix depth `_k` (E075). A greatest lemma
  with one recursive call proves `MapFusion`'s statement directly (E104's method), and the
  checker rejects it ("banned for this problem"). This problem is the other view: equality as the limit of prefixes of finite depth.
- **The heads need the assert at cycle 0** (R3). The hypothesis fires only at a term `Nth(s, _)`,
  and `s.head == t.head` has none. Without it: a postcondition error at `if k > 0 {`, with the
  related location at the constructor `Cons(head: T, tail: Stream<T>)`.
- **`assert forall n: nat :: Nth(s.tail, n) == Nth(t.tail, n);` fails** ("assertion might not
  hold"): nothing mentions `Nth(s, n + 1)`. Use a `forall` statement whose body asserts the
  hypothesis at `n + 1` (R4).
- **Call at the tail.** `NthMap(f, s, n - 1)` instead of `NthMap(f, s.tail, n - 1)` fails at
  `if n > 0 {`: cycle `n` of `s` is cycle `n - 1` of `s.tail`.
- **No `decreases` in `PrefixEq`, but maybe in a helper.** Streams do not count in the default
  `decreases`, so for `(s, t, k)` it is `k`. A helper with an `int` parameter before `k` gets
  "cannot prove termination"; add `decreases k` (R2's probe lemma).
- **The lambda may be written again.** `x => f(g(x))` in your `forall` and in the calls can be
  spelled `y => f(g(y))` and the proof still verifies: the verifier compares what the lambdas do.
- **A `forall` over `k` without `ensures` also works in `EqFromNth`** when its body is the single
  call `PrefixEq(s, t, k);`: Dafny takes that lemma's `ensures` as the conclusion.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact at every cycle `n` of a stream | `if n > 0 { L(…, s.tail, n - 1); }` with `{:induction false}` | R1 |
| `s` and `t` agree on the first `k` cycles | `s ==#[k] t`, `k: nat`; `k == 0` is free | R2 |
| prove `s ==#[k] t` for any `k` | `if k > 0 { heads; tails' hypothesis; L(s.tail, t.tail, k - 1); }` | R2, W1 |
| default `decreases` | the non-stream parameters in order; else `decreases k` | R2 |
| use `forall n :: P(s, n)` at cycle 0 | `assert Nth(s, 0) == Nth(t, 0);` (mention the term) | R3 |
| the hypothesis for the tails | `forall n: nat ensures Nth(s.tail, n) == Nth(t.tail, n) { assert Nth(s, n + 1) == Nth(t, n + 1); }` | R4 |
| `s == t` from all prefixes | `forall k: nat ensures s ==#[k] t { PrefixLemma(s, t, k); }` | R5 |
| `s == t` from all cycles | a `forall n` with per-cycle lemma calls, then the equality lemma | W3 |
| a lambda | `x => f(g(x))`; applied to an argument, the verifier evaluates it | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
