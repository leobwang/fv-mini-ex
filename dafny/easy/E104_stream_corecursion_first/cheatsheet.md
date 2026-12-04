# E104 · A first infinite stream: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** recursive functions, generic types `<T>` and function types `T -> U` (E023, E038),
lemmas that call themselves, `{:induction false}`, and a first `codatatype` with a corecursive
function (E073). **New here:** a corecursive function that keeps its state in its arguments,
equality of two infinite streams as the conclusion of a `greatest lemma`, and this topic's
conventions for signals: `Stream<T>`, the value at cycle `n` as `Nth(s, n)`, and a gate as `Map`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E104` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures` `s == t`, and "this proposition could not be proved" at the constructor in the `codatatype` declaration, `Cons(head: T, tail: Stream<T>)`) | the two streams were unfolded once; the heads are known equal, the tails are not | in a greatest lemma, call the lemma at the arguments the two tails start at (R2) |
| a postcondition could not be proved on this return path, on an `ensures` such as `Alternate(a, b).tail == Alternate(b, a)` | the function's body does not unfold to the stream the `ensures` describes | fix the body: the value now, then the call at the next state (R1) |
| cannot prove termination; try supplying a decreases clause (note that the call is not sufficiently guarded to be used co-recursively) | a call of the function to itself that is not directly inside a constructor, so it is an ordinary recursive call and must terminate | put the call inside `Cons(…, here)` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Alternate`

Statement: a signal is a `Stream<T>`, a `codatatype` value `Cons(head, tail)` that never ends. Its
value at clock cycle `n` is `Nth(s, n)` (cycle 0 is `head`). `Alternate(a, b)` is the output of a
register that toggles between `a` and `b`: `a, b, a, b, …`, so `a` at even cycles and `b` at odd
ones. The frozen lemma `AlternateFacts` (empty body, proved by the verifier once `Alternate` is
right) pins it down: the head is `a`, the tail is `Alternate(b, a)`, and the value at cycle 3 is
`b`. Write the body of `Alternate`.

### A stream whose state is its arguments

**R1 · a corecursive function that keeps its state in its arguments** changes the **context**.
`Rot(a, b, c) = SCons(a, Rot(b, c, a))` is `a, b, c, a, b, c, …`: the element of this step, then
the rest of the stream as the same function at the **next state** `(b, c, a)`. The call sits
directly inside the constructor `SCons`, so it is **guarded**: it may go on forever, and no
termination goal is made for it. A self-call anywhere else is an ordinary recursive call and must
terminate. Wherever `Rot(a, b, c)` appears, the verifier knows it equals `SCons(a, Rot(b, c, a))`.
So it knows `Rot(a, b, c).tl == Rot(b, c, a)`: an equality of two infinite streams, known because
unfolding makes both sides the **same call**. It unfolds about two levels by itself, not three,
and never "forever": two different functions that produce the same stream are not known equal by
unfolding. That takes a greatest lemma (R2). Placeholders: the guide's
`codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)`, `Up(n) = n, n + 1, …`, and
`Shift(k, s)`, which adds `k` to every element.

| Experiment | Verifier |
|---|---|
| probe `function R1_Bad<T>(a: T, b: T, c: T): IStream<T> { R1_Bad(b, c, a) }` | ✗ termination `R1_Bad(b, c, a)` |
| probe `assert Rot(a, b, c).hd == a;` | ✓ known |
| probe `assert Rot(a, b, c).tl == Rot(b, c, a);` | ✓ known |
| probe `assert Rot(a, b, c) == SCons(a, SCons(b, Rot(c, a, b)));` | ✓ known |
| probe `assert Rot(a, b, c).tl.tl.tl == Rot(a, b, c);` | ✗ unknown |
| probe `assert Shift(0, Up(a)) == Up(a);` | ✗ unknown |

The first probe drops the constructor: "cannot prove termination; try supplying a decreases clause
(note that the call is not sufficiently guarded to be used co-recursively)". The next three are
one and two unfoldings. The fourth needs three, one more than the verifier does by itself, and the
last is true but compares two different functions.

## Part 2 · `MapAlternate`

Statement: `Map(f, s)` is the signal `s` passed through a gate `f` (any function `T -> U`), applied
at every cycle. Prove that a gate after the toggle is the toggle between the gate's two outputs:
`Map(f, Alternate(a, b)) == Alternate(f(a), f(b))`. Both sides are infinite, so this is a
`greatest lemma`. It carries `{:induction false}`: without it Dafny may find the coinduction by
itself (R2's second probe lemma), and the attribute keeps the recursive call yours.

### Equality by coinduction

**R2 · `greatest lemma L(x) ensures s == t`** changes the **goal list**. Equality of codatatype
values is coinductive: two streams are equal when their heads are equal and their tails are
equal, forever. A greatest lemma proves it up to a hidden depth `_k`, for every `_k` at once: the
goal unfolds to "the heads are equal" and "the tails are equal up to depth `_k - 1`". A recursive
call `L(y)` gives exactly that second fact for the streams at `y`, so call it at the arguments the
two tails start at. In the guide, the tail of `Shift(k, Up(n))` is `Shift(k, Up(n + 1))` and the
tail of `Up(n + k)` is `Up(n + 1 + k)`, so the call is `R2_shift_up(k, n + 1)`. No `decreases` is
needed: the call is one level down. Placeholders: `k n: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Shift(k, Up(n)).tl == Shift(k, Up(n + 1));` | ✓ known |
| off R2 `R2_shift_up(k, n + 1);` | ✗ postcondition `ensures Shift(k, Up(n)) == Up(n + k)` |
| probe `greatest lemma {:induction false} R2_same(k: int, n: int) ensures Shift(k, Up(n)) == Up(n + k) { R2_same(k, n); }` | ✗ postcondition `R2_same(k, n)` |
| probe `greatest lemma R2_auto(n: int) ensures Shift(0, Up(n)) == Up(n) { }` | ✓ known |

The first probe: the verifier unfolds `Shift` and `Up` one step by itself. Without the call, the
error's related location is the constructor in the `codatatype` declaration: the heads match, the
tails are not shown equal. `R2_same` calls itself at the same arguments, which gives the statement
for the same streams, not for their tails. `R2_auto` has no `{:induction false}` and an empty body,
and verifies: Dafny tried the coinduction itself. That is why every spec greatest lemma in this
topic carries the attribute.

### Worked combinations

**W1 · R1 + R2:** shifting the rotating stream shifts each of its three values,
`Shift(k, Rot(a, b, c)) == Rot(a + k, b + k, c + k)`. Unfolding both sides once (R1) leaves the
tails `Shift(k, Rot(b, c, a))` and `Rot(b + k, c + k, a + k)`: the statement at the next state
`(b, c, a)`. The recursive call passes that state (R2).

| Experiment | Verifier |
|---|---|
| off W1 `W1_shift_rot(k, b, c, a);` | ✗ postcondition `ensures Shift(k, Rot(a, b, c)) == Rot(a + k, b + k, c + k)` |
| probe `greatest lemma {:induction false} W1_same(k: int, a: int, b: int, c: int) ensures Shift(k, Rot(a, b, c)) == Rot(a + k, b + k, c + k) { W1_same(k, a, b, c); }` | ✗ postcondition `W1_same(k, a, b, c)` |

The probe calls at the same state `(a, b, c)` and fails: `Rot` comes back to `(a, b, c)` only after
three steps, more than the verifier unfolds by itself (R1).

The exercise is R1 for `Alternate` (a register with two values instead of three) and W1 for
`MapAlternate`, with the gate `Map(f, ·)` in place of `Shift(k, ·)`.

## Traps

- **`{:induction false}` on `MapAlternate`.** On this lemma Dafny's own coinduction happens to fail,
  so the empty body would fail without the attribute too. On lemmas of the same shape it succeeds
  (R2's `R2_auto` probe), so every spec greatest lemma in this topic carries the attribute, and the
  recursive call is yours.
- **Only a call directly inside the constructor is guarded.** A body `Alternate(b, a)` with no
  `Cons` around it is rejected: "cannot prove termination; try supplying a decreases clause (note
  that the call is not sufficiently guarded to be used co-recursively)", plus postcondition errors
  in both lemmas.
- **The same stream, written differently, is not enough.** `Cons(a, Cons(b, Alternate(a, b)))` is
  the signal `a, b, a, b, …` too, but `AlternateFacts` fails on its first `ensures`: the tail is then
  `Cons(b, Alternate(a, b))`, and the verifier cannot unfold that and `Alternate(b, a)` into the same
  call (R1's last probe). `MapAlternate` fails as well. Write the body so that the tail is a single
  call at the next state.
- **`MapAlternate(f, a, b);` also verifies.** `Alternate` comes back to `(a, b)` after two steps,
  which the verifier unfolds by itself (R1's two-level probe). This is luck of the period: with
  three values (W1's probe) or a stream that never repeats (R2's `R2_same`), only the call at the
  next state works. H3's answer is the next state, `(b, a)`.
- **The error for a wrong `Alternate` shows up in the lemmas.** `Alternate` has no `ensures` of its
  own; a wrong body is reported as a postcondition failure of `AlternateFacts` (and of
  `MapAlternate`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a signal (infinite stream) of `T` values | `codatatype Stream<T> = Cons(head: T, tail: Stream<T>)` | R1 |
| the value at cycle `n` | `Nth(s, n)`: `head` at 0, else `Nth(s.tail, n - 1)` | R1 |
| a stream driven by a state | `function F(state): Stream<T> { Cons(output(state), F(next(state))) }` | R1 |
| what the verifier knows about it | `F(x).head` and `F(x).tail == F(next x)`, about two levels deep | R1 |
| a call outside the constructor | rejected unless it terminates ("not sufficiently guarded") | R1 |
| prove two streams equal | `greatest lemma {:induction false} L(x) ensures s(x) == t(x)` | R2 |
| the recursive call in it | `L(arguments the two tails start at);`, no `decreases` | R2 |
| a gate applied at every cycle | `Map(f, s)`, with `Map(f, s).tail == Map(f, s.tail)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
