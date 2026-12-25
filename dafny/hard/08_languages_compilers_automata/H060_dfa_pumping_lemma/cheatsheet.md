# H060 · Pumping lemma for DFAs: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, recursive functions, lemmas, `requires`/`ensures`,
sequences, concatenation `s + t` and slices `s[i..j]`; E100 (`RunAppend`: induction on a word
read front first, from a new start, with the two extensionality asserts). **New here:**
sequence comprehensions, `decreases` on a lemma, the `forall` statement, `exists` in and out
(`:|` and witness terms), induction on a counter, a case split on an `exists`, and proving an
`exists` over a ghost predicate.

A **DFA** (deterministic finite automaton) reads a word one character at a time, moving from
state to state by `delta`; it **accepts** the word when the state it ends in passes `acc`.
`Run(d, q, w)` is the state after reading `w` from `q`, first character first. The automaton is
E100's generic `DFA<!S>` with `S = nat`, and the state count `n` is a separate parameter, not a
field: `WF(d, n)` says the numbers `0 .. n - 1` contain the start and `delta` never leaves them,
so every run from the start stays below `n`. The **pumping lemma**: every accepted word `w` with
`|w| >= n` has a nonempty piece `y` within its first `n` characters (`w = x + y + z`,
`|x + y| <= n`) that can be repeated any number of times `k >= 0`, `x + Rep(y, k) + z`, and the
word is still accepted. The reason is the **pigeonhole principle**: `n + 1` prefixes lead to
`n + 1` states, but there are only `n` states, so two prefixes `x` and `x + y` lead to the same
state, and `y` is a loop.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H060` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in that branch of the proof, what the verifier knows does not give the `ensures` | the missing induction hypothesis (a recursive call), a helper-lemma call, or a witness (R4, R7) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the fixed `i` (or `k`) | the lemma call or `assert` inside the body (R3) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma's `requires` is not known at the call | the fact first: a `forall` statement (R3), an append call, or the `else` of a case split (R6) |
| cannot prove termination; try supplying a decreases clause | the default measure (the parameters in order) does not go down at a recursive call | `decreases` with the quantity that does (R2) |
| decreases expression at index 0 must be bounded below by 0 | comes with the one above when the first parameter is an `int` | the same `decreases` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var i :\| P(i);` where `exists i :: P(i)` is not known | the lemma call or case split that gives the `exists` first (R4, R6) |
| assertion might not hold (+ related location: one clause of a predicate's body) | the asserted fact, or that clause of it, is not known | the step that supplies it; for `PumpSplit`, check the clause the related location points to |
| index out of range / upper bound below lower bound or above length of sequence | `s[i]` or `s[..i]` with `i` not known to be in range, often inside a lambda | a `requires` on the lambda (R1), or a bound first |

---

## Part 1 · `Pumping` and its milestones

Statement: `Pumping(d, n, w)`: if `WF(d, n)`, `d` accepts `w` and `|w| >= n`, then
`exists x, y, z :: PumpSplit(d, n, w, x, y, z)`, where `PumpSplit` says `w == x + y + z`,
`|y| > 0`, `|x + y| <= n` and `forall k: nat :: Accepts(d, x + Rep(y, k) + z)`. `Rep(y, k)` is
`y` written `k` times, the new copy in front: `Rep(y, k) = y + Rep(y, k - 1)`. Four milestones
come first: `RunAppend` (E100), `RunIn` (a run never leaves `0 .. n - 1`), `Pigeon`
(pigeonhole on a `seq<nat>`) and `RunRep` (a loop can be repeated). Every lemma carries
`{:induction false}`, so each induction hypothesis is a call you write.

The guide's objects stand in for the DFA: a **walker** on the integer line reads a word,
`Step(p, c)` moves it one step right on `'R'` and one step left otherwise, and `Walk(p, w)` is
where it ends from `p`, reading `w` front first, as `Run` does. `Copies(u, m)` is `u` written
`m` times with the new copy at the END (the other order from `Rep`). `WalkAppend` is E100's
lemma for the walker, given with its proof.

### Building the sequence of states

**R1 · `seq(n, i requires 0 <= i < n => F(i))`** changes the **context**: a sequence of length
`n` whose element `i` is `F(i)`, and the verifier knows both facts at every `i`. The `requires`
on the lambda limits `i` to the valid indices, so `F` may index or slice with it. Without it the
comprehension itself is an error (last probe). In the exercise this builds the states after the
prefixes of `w` (Pumping) and the renamed sequence (Pigeon). Placeholders: `ps`, the positions
after each prefix `w[..i]` of `w`, `0 <= i <= |w|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|ps\| == \|w\| + 1;` | ✓ known |
| probe `assert ps[0] == p;` | ✓ known |
| probe `assert ps[\|w\|] == Walk(p, w);` | ✗ unknown |
| probe `var bad := seq(\|w\|, i => Step(p, w[i]));` | ✗ index `var bad := seq(\|w\|, i => Step(p, w[i]));` |

The third probe fails because `ps[|w|]` is `Walk(p, w[..|w|])`, and `w[..|w|]` is not known to be
`w` without an extensionality assert. Facts about `ps[i]` are facts about the prefix `w[..i]`, as
written; the exercise only uses them in that form.

### Recursion the default measure does not see

**R2 · `decreases e`** on a lemma changes the **goal list**: each recursive call must make `e`
smaller, instead of the default measure, which is the parameters in order. `R2_near` calls
itself from `Step(p, u[0])`, and its first parameter `p` does not go down; `|u|` does.
`RunIn` is the same (its state `q` moves); there `q` is a `nat`, so you get only the first
of the two errors. `RunAppend` needs no `decreases`: its state `q` has the type parameter `S`,
which the default measure skips, so the measure sees `u` go down (adding `decreases |u|` does
no harm; both measured). `Pigeon` rebuilds its sequence with R1 instead of cutting it, and the default
does not see the new sequence as smaller: name `n`. Placeholders: `p: int`, `u: seq<char>`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases \|u\|` | ✗ termination `R2_near(Step(p, u[0]), u[1..]);` |

The row stands for two errors at the recursive call: "cannot prove termination" and "decreases
expression at index 0 must be bounded below by 0" (`p` is an `int`).

### A lemma call for every index

**R3 · `forall i | R(i) ensures P(i) { L(i); }`** changes the **context**: afterwards
`forall i :: R(i) ==> P(i)` is known. Inside the body `i` is one fixed index, and a lemma call
proves `P(i)` for it. A lemma call is a statement, so it cannot sit inside a quantifier; the
`forall` statement is how one call covers every `i`. With no range, `forall k: nat ensures P(k)
{ … }` proves a fact for every `k` (W2, and the `forall k` inside `PumpSplit`). In the exercise:
every state in the sequence is below `n` (with `RunIn`), and every `k` is accepted.
Placeholders: `ps` from R1, the bound lemma `R2_near`.

| Experiment | Verifier |
|---|---|
| off R3 `R2_near(p, w[..i]);` | ✗ forall postcondition `forall i \| 0 <= i <= \|w\| ensures p - i <= ps[i] <= p + i {` |
| probe `assert forall i :: 0 <= i <= \|w\| ==> ps[i] <= p + \|w\|;` | ✓ known |

The probe shows the quantified fact in use after the statement.

### Exists, in and out

**R4 · `var i :| P(i);` and witness terms** change the **context**. When `exists i :: P(i)` is
known (from a `requires`, or a lemma's `ensures` such as `Pigeon`'s), `var i :| P(i);` names one
such `i`, with `P(i)` known. When it is not known, the line itself fails (last probe). To
**prove** an `exists`, the verifier needs the witness as a term it has seen: `u = w[..i]` is in
the context, but `v = w[i..]` appears only in the step, which also proves the cut `w == u + v`.
In the exercise: name the repeat that `Pigeon` gives, and prove `w == x + y + z`. Placeholders:
`p`, `w`, and a prefix `w[..i]` on which the walker is at `0`.

| Experiment | Verifier |
|---|---|
| probe `assert Walk(p, w[..i]) == 0;` | ✓ known |
| off R4 `assert w == w[..i] + w[i..];` | ✗ postcondition `ensures exists u, v :: w == u + v && Walk(p, u) == 0` |
| probe `var j :\| 0 <= j <= \|w\| && Walk(p, w[..j]) == 1;` | ✗ unknown |

The last probe fails with "cannot establish the existence of LHS values that satisfy the
such-that predicate".

### Induction on a counter

**R5 · `if k > 0 { L(.., k - 1); }`** changes the **context**: the lemma's `ensures` at `k - 1`,
the induction hypothesis for a `nat` counter. `Copies(y, k)` unfolds one level by itself (first
probe), but even on the literal `2` the verifier does not compute `Copies(y, 2)` down to `y + y`
(second probe). A fact about every `k` goes through the hypothesis at `k - 1`. `RunRep` is an
induction on `k`. Placeholders: `y: seq<char>`, `k: nat`, `Copies`.

| Experiment | Verifier |
|---|---|
| probe `assert Copies(y, k) == Copies(y, k - 1) + y;` | ✓ known |
| off R5 `R5_len(y, k - 1);` | ✗ postcondition `ensures \|Copies(y, k)\| == k * \|y\|` |
| probe `assert Copies(y, 2) == y + y;` | ✗ unknown |

### Pigeonhole: a case split on an exists

**R6 · `if exists i :: P(i) { … } else { … }`** changes the **context** of each branch. In the
first, `exists i :: P(i)` is known, so `:|` can name a witness (R4). In the second its negation
is known, `forall i :: !P(i)`: a fact about every index, which instantiates at any index you
mention (the third probe, at index `2`). After the `if`, neither is known (the last probe, the
second one again after the `if`). In `Pigeon` the split
is on "the last element `s[m]` equals an earlier one". If it does, the goal's witnesses are
there and Dafny finds them. If not, every earlier element avoids the value `s[m]`, which is what
makes the renamed sequence's values smaller than `n - 1`. Placeholders: `p`, `w`, a nonempty
prefix on which the walker is back at `p`.

| Experiment | Verifier |
|---|---|
| probe `var i :\| 1 <= i <= \|w\| && Walk(p, w[..i]) == p;` | ✓ known |
| probe `assert forall i :: 1 <= i <= \|w\| ==> Walk(p, w[..i]) != p;` | ✓ known |
| probe `assert \|w\| >= 2 ==> Walk(p, w[..2]) != p;` | ✓ known |
| probe `assert forall j :: 1 <= j <= \|w\| ==> Walk(p, w[..j]) != p;` | ✗ unknown |

`Pigeon`, step by step (SKELETON step 3): with `m = |s| - 1`, in the `else` branch build `t` of
length `m` from `s[..m]` (R1), replacing the value `n - 1` by `s[m]`. Then every value of `t` is
below `n - 1`: a value that was `n - 1` became `s[m]`, which is below `n` and is not `n - 1`
(if some `s[i]` with `i < m` equals `n - 1`, then `s[m] != s[i]` says `s[m] != n - 1`; if none
does, nothing was renamed). The call on `t` and `n - 1`
needs `decreases n` (R2). A repeat `t[i] == t[j]` is a repeat `s[i] == s[j]`, since the renaming
is one-to-one on values that avoid `s[m]`; Dafny sees this by itself.

### Proving an exists over a ghost predicate

**R7 · `assert G(args);`** for a ghost predicate `G` changes the **context**: `G(args)` is
known, and that term is what the verifier matches against an `exists v :: G(v)` goal. In
`R7_witness` the `requires` is `Balanced(u)`'s body word for word (the probe uses it), yet
without the step the goal is not proved: nothing in the context has the form `Balanced(…)`, so
no witness is tried. `Pumping`'s goal is `exists x, y, z :: PumpSplit(d, n, w, x, y, z)`: end
with `assert PumpSplit(d, n, w, x, y, z);` for your three pieces. If that assert fails, its
related location points at the clause of `PumpSplit` that is missing. Placeholders: `Balanced(u)`
(every start comes back), `u: seq<char>`.

| Experiment | Verifier |
|---|---|
| probe `assert Walk(5, u) == 5;` | ✓ known |
| off R7 `assert Balanced(u);` | ✗ postcondition `ensures exists v :: Balanced(v)` |

### Worked combinations

**W1 · R5 + `WalkAppend`:** a word `y` that brings the walker back to `p` brings it back however
often it is repeated. Induction on `k`: `Copies(y, k)` is `Copies(y, k - 1) + y`, so split there
with the append lemma; the first part comes back by the hypothesis, the last `y` by the
`requires`. `RunRep` is this with `Rep`'s copy in FRONT: split at `y`, then `Rep(y, k - 1)`.

| Experiment | Verifier |
|---|---|
| off W1 `W1_back(p, y, k - 1);` | ✗ postcondition `ensures Walk(p, Copies(y, k)) == p` |
| off W1 `WalkAppend(p, Copies(y, k - 1), y);` | ✗ postcondition `ensures Walk(p, Copies(y, k)) == p` |

**W2 · R4 + R3 + W1 + R7:** a word with a nonempty prefix `u` that brings the walker back to
`p` splits as `u + v`, and repeating `u` any number of times `k` (even `0`) ends where `w` ends.
Name the prefix's length with `:|` (R4); cut `w` and prove the cut (R4); one `forall k: nat`
statement (R3) with W1 at `k` and two append calls inside: one cuts `Copies(u, k) + v`, the
other cuts `w = u + v`; then the witness through the ghost predicate `Loops` (R7).

| Experiment | Verifier |
|---|---|
| off W2 `assert w == u + v;` | ✗ forall postcondition `forall k: nat ensures Walk(p, Copies(u, k) + v) == Walk(p, w) {` |
| off W2 `W1_back(p, u, k);` | ✗ forall postcondition `forall k: nat ensures Walk(p, Copies(u, k) + v) == Walk(p, w) {` |
| off W2 `WalkAppend(p, Copies(u, k), v);` | ✗ forall postcondition `forall k: nat ensures Walk(p, Copies(u, k) + v) == Walk(p, w) {` |
| off W2 `WalkAppend(p, u, v);` | ✗ forall postcondition `forall k: nat ensures Walk(p, Copies(u, k) + v) == Walk(p, w) {` |
| probe `assert Walk(p, Copies(u, 0) + v) == Walk(p, w);` | ✓ known |
| off W2 `assert Loops(p, w, u, v);` | ✗ postcondition `ensures exists u, v :: Loops(p, w, u, v)` |

The probe is the forall statement's fact at `k = 0`: dropping the loop is covered too.

The exercise adds what W2 assumes. W2 is given the prefix that comes back; `Pumping` must find
it: R1 for the states after the first `n + 1` prefixes, R3 with `RunIn` for "all below `n`",
`Pigeon` (R6, R1, R2) for the repeat, then W2's shape with three pieces `x + y + z` instead of
two, and two more `RunAppend` calls (at `(x, y)` and at `(x + y, z)`) before the `forall`.

## Traps

- **`{:induction false}` on every lemma.** `Pumping` and the four milestones carry it, as every
  automaton lemma of this topic. Without it, Dafny's automatic induction would prove `RunIn` with
  an empty body and supply `RunRep`'s recursive call by itself (measured). With it, each
  recursive call is an induction hypothesis you write, and leaving one out gives "a postcondition
  could not be proved" in the branch that lost it.
- **`n + 1` states, from the first `n + 1` prefixes.** With only `n` states `Pigeon`'s
  `requires |s| > n` fails. With a state for every prefix of `w` (`|w| + 1` of them), the
  repeat may lie past position `n`, and the final `assert PumpSplit(…)` fails with its related
  location at the clause `|x + y| <= n`.
- **Prove the cut once, before the `forall`.** `assert w == x + y + z;` feeds both `RunRep`'s
  `requires` (through the `RunAppend` at `(x, y)`) and the accepted run on `w`. Without it you get
  two errors: the `forall` statement's postcondition and `RunRep`'s precondition. With it, Dafny
  derives `x + y == w[..j]` (the prefix behind `s[j]`) by itself; an extra assert of it is
  harmless but not needed (measured).
- **Rep's copy is in front, Copies' at the end.** `RunRep` splits `Rep(y, k)` as `y`, then
  `Rep(y, k - 1)`. W1's order (`Rep(y, k - 1)`, then `y`) fails with "a postcondition could not
  be proved" at `if k > 0`.
- **`decreases` is not inferred here.** `RunIn` (its state moves) and `Pigeon` (its sequence is
  rebuilt) each give "cannot prove termination" at the recursive call until you add
  `decreases |u|` and `decreases n` (R2). `RunAppend<S>` needs none: the default measure skips
  its state `q: S` (a type parameter) and sees `u` go down.
- **The case split is what makes the renaming legal.** Building `t` and calling `Pigeon(t, n - 1)`
  without the `if !exists …` fails at that call: the precondition `forall … s[i] < n` for `t` needs
  "every earlier element avoids `s[m]`", which only the `else` branch knows (R6).
- **The witness of an `exists` over a ghost predicate must be asserted** (R7). Whether Dafny finds
  it without help depends on the terms around: in `Pumping` it does not, so end with
  `assert PumpSplit(d, n, w, x, y, z);`.
- **Write the lambda's `requires`.** `seq(n + 1, i => Run(d, d.start, w[..i]))` is rejected with
  "upper bound below lower bound or above length of sequence" at `w[..i]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sequence with element `i` equal to `F(i)` | `seq(n, i requires 0 <= i < n => F(i))` | R1 |
| the states after the prefixes `w[..0]` … `w[..n]` | `seq(n + 1, i requires 0 <= i <= n => Run(d, d.start, w[..i]))` | R1 |
| recursion where the first parameter does not go down | `decreases \|u\|` or `decreases n` before the body | R2 |
| a lemma's fact at every index | `forall i \| 0 <= i <= n ensures P(i) { L(i); }` | R3 |
| a fact for every `k: nat` | `forall k: nat ensures P(k) { … }` | R3 |
| name the witness of a known `exists` | `var i, j :\| 0 <= i < j <= n && s[i] == s[j];` | R4 |
| prove an `exists` | mention the witness terms: `assert w == w[..i] + w[i..];` | R4 |
| induction on a counter | `if k > 0 { L(.., k - 1); }` | R5 |
| case split on an `exists` | `if !exists i :: 0 <= i < m && s[i] == s[m] { … }` | R6 |
| an `exists` over a ghost predicate | `assert G(x, y, z);` | R7 |
| repeating a loop word | induction on `k` with the append lemma at the copy boundary | W1 |
| cut a word and prove a `forall k` about the pieces | `:\|`, cut assert, `forall k: nat` with append calls, `assert G(…)` | W2 |
| pigeonhole on `seq<nat>` below `n` | induction on `n`: split on the last element repeating; else rename `n - 1` to it and recurse | R6, R1, R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
