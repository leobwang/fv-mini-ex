# E073 · Stream of evens: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** `datatype` declarations with named fields (`Cons(head: int, tail: …)`, read as
`s.head`, `s.tail`), recursive functions and lemmas, a lemma that calls itself for an induction
step, and `decreases e` (one number that goes down at each recursive call and stays at least 0).
**New here:** `codatatype` (a datatype whose values may be infinite), a corecursive function (one
that calls itself forever, under a constructor), and induction on an index into a stream.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a piece of code rather than an `assert` lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E073` checks that. A termination error
points at the recursive call that does not make the measure smaller.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| cannot prove termination; try supplying a decreases clause | there is no `decreases` clause, and the default measure (the parameters in order, streams left out) does not go down at this call | write `decreases` on the index (R2) |
| … (note that the call is not sufficiently guarded to be used co-recursively) | the call is not directly inside a constructor of the result, so it is an ordinary call and must terminate | put the call inside the constructor, or give a measure for it (R1) |
| decreases expression at index 0 must be bounded below by 0 | the measure (here the default: an `int` parameter) may go below 0 | measure a `nat`, such as the index (R2) |
| decreases clause might not decrease | the `decreases` written (or a stream in it) is not shown to go down at this call | measure something that goes down at every call; never a stream (W1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the context at that return does not imply the `ensures` | the recursive lemma call on the tail (R2) |

---

## Part 1 · `Evens`

Statement: `Stream` is a `codatatype`: every value is `Cons(head, tail)` forever, with no empty
stream. `Evens(n)` is the stream `2n, 2n + 2, 2n + 4, …`; its element at index `k`, `Nth(Evens(n), k)`,
is `2 * (n + k)`. `Evens` has no `ensures`: the lemma `NthEvens` (Part 2) is what pins it down.

### Infinite values and corecursion

**R1 · a corecursive function into a `codatatype`** changes the **goal list**. `codatatype T =
C(x: int, rest: T)` is declared like a `datatype`, but its values may be infinite, so a function
may build one by calling itself forever. A call that sits directly inside a constructor of the
result, as `SCons(n, R1_Odds(n + 2))`, is **guarded**: it hands out one element before recursing,
so Dafny makes **no** termination goal for it. Any other call is an ordinary recursive call and gets
the usual goal that a `decreases` measure goes down. Placeholders: the guide's
`codatatype IntStream = SCons(hd: int, tl: IntStream)`; `R1_Odds(n)` = the odd numbers from `n`
upward, where an even `n` first steps to `n + 1` with an unguarded call, measured by `1 - n % 2`
(1 for even `n`, 0 for odd `n`). The guide's `Down(n) = SCons(n, Down(n - 1))` has only a guarded
call and needs no measure at all; so does `Evens`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases 1 - n % 2` | ✗ termination `if n % 2 == 0 then R1_Odds(n + 1)` |
| probe `if n > 100 then R1_Odds(n + 2) else` | ✗ termination `if n > 100 then R1_Odds(n + 2) else` |

Without the measure, both errors (no termination proof, and the default measure not bounded below)
point at the unguarded call only: the guarded call `R1_Odds(n + 2)` inside `SCons` is never
flagged, although it never stops. The probe adds an unguarded call that runs forward forever; the
message says "the call is not sufficiently guarded to be used co-recursively".

## Part 2 · `NthEvens`

Statement: for every start `n` and index `k`, `Nth(Evens(n), k) == 2 * (n + k)`. The lemma carries
`{:induction false}`, so Dafny does not try an induction of its own; the termination measure goes in
the gap after its spec region.

### Induction on the index

**R2 · induction on an index into a stream** changes the **goal list**. A stream has no last
element and no "smaller" order, so a fact about every element is proved by induction on the
**index** `i`: for `i > 0` the lemma calls itself at `i - 1` on the tail, and that call's `ensures`
becomes known. `decreases i` makes the termination goal for that call "`i` went down", which
holds. Without it, Dafny measures the parameters in order, leaving out stream parameters; the first
one here is the `int` `n`, which may go below 0 (and in the exercise goes **up**, to `n + 1`, which
adds "cannot prove termination"). Placeholders: `Get(s, i)` = element `i` of `s`; the lemma
`Get(Down(n), i) == n - i`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases i` | ✗ termination `R2_get_down(n - 1, i - 1);` |
| probe `assert Get(Down(n), i) == Get(Down(n - 1), i - 1);` | ✓ known |
| probe `assert Get(Down(n - 1), i - 1) == n - i;` | ✗ unknown |
| off R2 `R2_get_down(n - 1, i - 1);` | ✗ postcondition `ensures Get(Down(n), i) == n - i` |

The first probe shows what the verifier does by itself: it unfolds `Get` one step and `Down(n)` one
step, so element `i` of `Down(n)` is element `i - 1` of `Down(n - 1)`. The second probe is the
induction hypothesis, which only the recursive call supplies.

### Worked combinations

**W1 · R1 + R2:** the pointwise sum `Add(s, t)` of two streams (one guarded call, R1) and
`Get(Add(s, t), i) == Get(s, i) + Get(t, i)` by induction on `i`, moving both streams to their tails
(R2). This lemma needs no `decreases` line: its first two parameters are streams, which Dafny
leaves out of the default measure, so the default is `i`. A stream written into the measure is
rejected.

| Experiment | Verifier |
|---|---|
| probe `decreases s, i` | ✗ termination `W1_get_add(s.tl, t.tl, i - 1);` |
| off W1 `W1_get_add(s.tl, t.tl, i - 1);` | ✗ postcondition `ensures Get(Add(s, t), i) == Get(s, i) + Get(t, i)` |

The exercise is R1 then R2: `Evens` is a one-constructor corecursive body like `Down`, and
`NthEvens` is `R2_get_down` with the tail's start going up instead of down, which is why its
measure must be written out.

## Traps

- **`{:induction false}` on `NthEvens`.** Without it, Dafny proves the lemma with an empty body by
  an induction of its own, so the exercise would teach nothing. With it, the recursive call is
  needed.
- **The default measure is the first parameter, `n: int`.** Stream parameters are left out, `nat`
  and `int` ones are not. The call `NthEvens(n + 1, k - 1)` makes `n` go up, so without a clause you
  get two errors at the call: "cannot prove termination; try supplying a decreases clause" and
  "decreases expression at index 0 must be bounded below by 0". Write `decreases` on the index.
- **The checker cannot force the `decreases` line.** A helper lemma whose parameters are in the
  order `(k: nat, n: int)` terminates by its default measure, and a helper without
  `{:induction false}` is proved by Dafny's own induction; calling either from `NthEvens` also
  verifies. The intended answer (H3) is the measure in the gap and the recursive call.
- **Only a call directly inside the constructor is guarded.** `Cons(2 * n, Evens(n + 1))` needs no
  measure; `if … then Evens(n + 1) else Cons(…)` makes the first call an ordinary one that must
  terminate (R1's probe).
- **The error for a wrong `Evens` shows up in the lemma.** `Evens` has no `ensures`, so a wrong first
  element (the stub's `0`) is reported as a postcondition failure of `NthEvens`.
- **The verifier unfolds a corecursive function only a little.** It sees one or two levels from a
  term in the proof (`Down(n).tl` is `Down(n - 1)`), not "element 5 of `Down(n)`". Facts about an
  arbitrary index always need the induction of R2.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an infinite data type | `codatatype Stream = Cons(head: int, tail: Stream)` | R1 |
| an infinite value | `function F(n: int): Stream { Cons(e, F(n + 1)) }` (self-call inside the constructor) | R1 |
| a call outside the constructor | it must terminate: give it a `decreases` measure | R1 |
| element `k` of a stream | recurse on `k: nat` down the tails: `if k == 0 then s.head else Nth(s.tail, k - 1)` | R2 |
| a fact about every element | induction on the index: `if k > 0 { L(next start, k - 1); }` | R2 |
| terminate that induction | `decreases k` when an `int` parameter comes before `k` | R2 |
| know the default measure | the parameters in order, stream parameters left out | W1 |
| a lemma that must call itself | `lemma {:induction false} L(...)` (frozen in the exercise) | R2 |
