# M084 · Binary round trip: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1's step is
the `ensures` line of the guide function `Halves`). Toggle its step and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions, sequences, slices
`s[1..]` and concatenation `[x] + s`. **New here:** the `ensures` of a recursive function, proof
by induction (a lemma that calls itself) on `n / 2` and on `s[1..]`, `{:induction false}`, and a
`requires` that must survive the recursive call.

**Words.** A bit sequence `b: seq<bool>` is read **least significant bit first**: `b[0]` is worth
1, `b[1]` is worth 2, and so on, so `FromBin([true, false, true]) == 5`. It is **canonical** when
it has no trailing `false` (its last bit is `true`, or it is empty). Every `n` has exactly one
canonical encoding; `0`'s is `[]`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M084` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that branch does not imply that `ensures` | the induction hypothesis (a recursive call, R2, R3), or the fact Dafny is missing as an `assert` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (often the recursive call) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the verifier does not know the callee's `requires` at that argument | call at an argument that keeps the property (R3), or `assert` it first |
| cannot prove termination; try supplying a decreases clause | the recursive call's argument is not known to be smaller | call at `n / 2` (with `n > 0`) or at `s[1..]` (with `\|s\| > 0`) |

---

## Part 1 · `ToBin`

Statement: write `ToBin(n)`, the bits of `n` least significant first, ending in `true` (or empty),
so that the frozen `ensures` (canonical result) holds.

**R1 · `ensures` on a recursive function** changes the **context** at every call: Dafny proves the
`ensures` once, for the body, and every use of the function then knows it. Inside the body the
recursive call already satisfies it, so proving it is an induction Dafny does by itself. In the
guide, `Halves(n)` is the chain `n, n / 2, …, 1`, built as `[n] + Halves(n / 2)`; its `ensures`
says the chain ends in 1. The cons `[n] + Halves(n / 2)` ends where `Halves(n / 2)` ends, or in `n`
itself when `n / 2 == 0`, that is `n == 1`. The step is that `ensures` line: without it, the lemma
`R1_ensures`, which knows only what Halves promises plus one unfolding, cannot see the last element.
Placeholders: `n: nat` with `n > 0`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures \|Halves(n)\| == 0 \|\| Halves(n)[\|Halves(n)\| - 1] == 1` | ✗ postcondition `ensures Halves(n)[\|Halves(n)\| - 1] == 1` |
| probe `assert Halves(n) == [n] + Halves(n / 2);` | ✓ known |
| probe `assert Halves(1) == [1];` | ✓ known |

The exercise's `ToBin` has the same shape: a base case for `0`, and one new element consed in front
of the result for `n / 2`. Its frozen `ensures` plays the part of the line above.

## Part 2 · `FromTo`

Statement: decoding the encoding of `n` gives back `n`.

**R2 · a lemma that calls itself at `n / 2`** changes the **context**: the call puts the lemma's
own `ensures` at `n / 2` into the context (the induction hypothesis). `n / 2 < n` when `n > 0`, so
the recursion terminates and the proof is an induction on `n`. `{:induction false}` turns off
Dafny's **automatic induction** (its attempt to supply such a call by itself), so this call is the
only source of the hypothesis. Division and remainder by the literal 2 need no lemma:
`n % 2 + 2 * (n / 2) == n` and `(bit + 2 * k) / 2 == k` are known. Placeholders: `n: nat`, the guide
function `Halvings(n)` (how many halvings reach 0).

| Experiment | Verifier |
|---|---|
| probe `assert Halvings(n / 2) <= n / 2;` | ✗ unknown |
| off R2 `R2_halving(n / 2);` | ✗ postcondition `ensures Halvings(n) <= n` |
| probe `assert n / 2 < n;` | ✓ known |
| probe `assert n % 2 + 2 * (n / 2) == n;` | ✓ known |
| probe `assert (1 + 2 * n) / 2 == n && (1 + 2 * n) % 2 == 1;` | ✓ known |

The first probe sits before the call: the hypothesis at `n / 2` is not known until the call puts it
in the context.

### Worked combination

**W1 · R1's `Halves` + R2:** a sequence built by consing over `n / 2`, read back by a function that
peels the first element (`SumSeq`). `Halves(n)` unfolds to `[n] + Halves(n / 2)`, Dafny sees by
itself that the tail of that cons is `Halves(n / 2)`, and the hypothesis at `n / 2` bounds the rest.

| Experiment | Verifier |
|---|---|
| probe `assert Halves(n)[1..] == Halves(n / 2);` | ✓ known |
| probe `assert SumSeq(Halves(n / 2)) <= 2 * (n / 2);` | ✗ unknown |
| off W1 `W1_sum_halves(n / 2);` | ✗ postcondition `ensures SumSeq(Halves(n)) <= 2 * n` |

`FromTo` is this shape: unfold the encoding of `n` one level, call the lemma at `n / 2`, and the
arithmetic of the last bit and `2 * (n / 2)` closes it.

## Part 3 · `ToFrom`

Statement: encoding the value of a canonical bit sequence gives back the same sequence.

**R3 · a lemma with a `requires` that calls itself at `s[1..]`** changes the **context** as R2
does, and adds a **goal**: the `requires` at `s[1..]` must hold at the call. So the property the
lemma assumes must survive dropping the first element. "Every entry is true" does, and the verifier
checks it by itself. The argument must be smaller: a call at `s` itself is rejected (termination).
The call at `[false] + s[1..]` fails twice: it is no smaller than `s` (termination), and its `false`
entry breaks the `requires` (precondition). Placeholders:
`s: seq<bool>` with every entry true, the guide function `CountTrue(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < \|s[1..]\| ==> s[1..][i];` | ✓ known |
| probe `R3_seq(s);` | ✗ termination `R3_seq(s);` |
| probe `R3_seq([false] + s[1..]);` | ✗ termination `R3_seq([false] + s[1..]);` · ✗ precondition `R3_seq([false] + s[1..]);` |
| off R3 `R3_seq(s[1..]);` | ✗ postcondition `ensures CountTrue(s) == \|s\|` |
| probe `assert s == [s[0]] + s[1..];` | ✓ known |
| probe `assert ([true] + s)[1..] == s;` | ✓ known |

The last two probes show that Dafny already knows how a sequence splits into its first element and
its tail, and the tail of a cons, so neither needs an extensionality `assert` here.

### Worked combination

**W2 · R3: a round trip through the unary encoding.** `Unary(n)` is `n` copies of `true`, and only
all-true sequences are encodings, so the `requires` says so; it survives dropping the first element
(R3). The hypothesis says `Unary(CountTrue(s[1..])) == s[1..]`. `CountTrue(s)` is one more, so it is
positive, `Unary` takes its second branch, and the `true` goes back in front.

| Experiment | Verifier |
|---|---|
| probe `assert CountTrue(s) > 0;` | ✓ known |
| probe `assert Unary(CountTrue(s)) == [true] + Unary(CountTrue(s) - 1);` | ✓ known |
| off W2 `W2_unary_round_trip(s[1..]);` | ✗ postcondition `ensures Unary(CountTrue(s)) == s` |
| probe `assert s == [true] + s[1..];` | ✓ known |

`ToFrom` is this shape with binary instead of unary. The canonical form is what makes it true:
the tail of a canonical sequence is canonical (the empty sequence counts), and a canonical
non-empty sequence has a positive value, so `ToBin` of it takes its second branch. With the
hypothesis in the context, Dafny works out that positivity by itself at this version.

## Traps

- **`{:induction false}` on the spec lemmas.** Without it, Dafny's automatic induction proves
  `FromTo` with an empty body (and on `ToFrom` it runs out of resources). With it, an empty body
  fails with "a postcondition could not be proved", and the recursive call is required. The
  guide's induction lemmas carry it too: without it, `R2_halving` verifies with its step
  commented out, so toggling the call would show nothing.
- **Fix `ToBin` first: while its `ensures` fails, the lemmas may verify for the wrong reason.** The
  frozen `ensures Canonical(ToBin(n))` is assumed at every use of `ToBin`, even while its body
  breaks it. With `[false]` as the whole body (or as the base case), the only error is in `ToBin`:
  `FromTo` and `ToFrom` show green with empty bodies, because the false assumption makes the
  context contradictory. Trust the lemmas only once `ToBin` verifies.
- **The base case of `ToBin` is `[]`.** `[false]` for `0` is a trailing false: the frozen `ensures`
  fails with "a postcondition could not be proved on this return path".
- **Least significant bit first.** The new bit goes in front (`[bit] + rest`), because `FromBin`
  reads `b[0]` as the ones bit. Appending at the end builds the most significant bit first: the
  frozen `ensures` fails, and so do both lemmas.
- **The bit is `n % 2 == 1`.** `n % 2 == 0` makes `ToBin(1)` end in `false`, and the `ensures`
  fails.
- **Canonical includes the empty sequence.** That is why the tail of a canonical sequence stays
  canonical and the recursive call's `requires` holds at `b[1..]` even when `|b| == 1`.
- **Dafny may need help on other versions.** At the pinned version it finds the tail of the cons,
  the `/ 2` and `% 2` facts, and the positivity of `FromBin(b)` by itself. If it stalls, add them as
  `assert`s (and `FromBin(b) > 0` for canonical non-empty `b` as its own induction lemma), as the
  reference solution does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive function with a guarantee its callers can use | `function F(n: nat): T ensures P(F(n)) { … F(n / 2) … }` | R1 |
| one element in front of a sequence | `[x] + s` | R1 |
| induction on `n` by halving | `if n > 0 { L(n / 2); }` inside lemma `L` | R2 |
| `n` from its last bit and the rest | `n % 2 + 2 * (n / 2) == n` (known for the literal 2) | R2 |
| induction on a sequence | `if \|s\| > 0 { L(s[1..]); }` inside lemma `L` | R3 |
| a `requires` that the recursive call can meet | a property that survives dropping `s[0]` | R3 |
| make the recursive call required (no automatic induction) | `lemma {:induction false} L(…)` | R2 |
| a round trip on canonical encodings | induction on the encoding, call at the tail (as in W2) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
