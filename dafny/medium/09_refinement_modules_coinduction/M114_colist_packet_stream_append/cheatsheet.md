# M114 · Byte streams that may or may not close: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E104 (a `codatatype`, corecursive functions, a `greatest lemma {:induction false}`
proving two streams equal by a call at the arguments the tails start at); E075 and M112 (a
`greatest predicate`, what a known one unfolds to, a `greatest lemma` proving one, a greatest
predicate in a `requires`); and Dafny basics: recursive functions and lemmas on sequences
(`xs[0]`, `xs[1..]`, `xs + ys`), `{:induction false}`. R1, R4 and R5 recap those on a colist.
**New here:** a `codatatype` with a base constructor, so a value may end or go on forever (a
**colist**); what that end changes (a greatest predicate unfolds to `false` on a value that ends
soon, R1; a known one also gives the case test, R5); a case split inside a greatest lemma (R6);
and the choice between **induction** (facts about finite data, R2, W1, W2) and **coinduction**
(facts about what never ends, R4, W3).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M114` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures` only) | in a plain lemma: the case it points at (the `{` of a branch) is not proved | the recursive call on `xs[1..]`, or a sequence step (R3) in that branch |
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, and "this proposition could not be proved" at `Infinite(l.tail)` in the body of `Infinite`) | in a greatest lemma: the verifier unfolded `Infinite` one level; the head part holds, the tail part is not shown | call the lemma at the arguments the tail starts at (R4) |
| the same, with "this proposition could not be proved" at `Cons(head: T, tail: Colist<T>)` in the `codatatype` declaration | in a greatest lemma proving `s == t`: the heads are equal, the tails are not shown equal | call the lemma at the arguments the two tails start at (R4, W3) |
| lower bound out of range (at `xs[1..]`) | `xs[1..]` where `xs` may be empty | put the call inside `if \|xs\| > 0 { … }` (R2) |
| destructor 'tail' can only be applied to datatype values constructed by 'Cons' | `a.tail` where `a` may be `Nil` | put the call inside `if a.Cons? { … }` (R6) |
| cannot prove termination; try supplying a decreases clause | an ordinary `lemma` calls itself on a colist's tail: a colist has no size that shrinks | recurse on finite data (`xs[1..]`), or make it a greatest lemma (W1's probe) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `FinNotInf`

Statement: a connection's byte stream is a `Colist<T>`, with `T` the type of one byte (no lemma
looks at the bytes, so `T` stays generic). `Nil` means the sender closed; `Cons(head, tail)` is the byte `head`, then the stream
`tail`. Unlike E104's `Stream`, a colist may end, or never end. `Infinite(l)` says `l` never
closes, and `FromSeq(xs)` sends the finite message `xs` and closes. Prove
`!Infinite(FromSeq(xs))`: a finite message closes.

### A predicate checked forever (recap of E075 and M112, on a colist)

**R1 · `greatest predicate P(t) { body }`** changes the **context**. `P` is the *largest* predicate
with `P(t) == body`, so it can hold of a value that never ends: it is checked forever, never
finished. Where `P(t)` is known, the verifier unfolds it: in the guide, `Pos(t)` gives `t.More?`,
`t.hd > 0` and `Pos(t.tl)`, and once more inside `Pos(t.tl)` (about two levels, not three). On a
value that ends after a few known steps it unfolds to `false` by itself. On a value that never
ends it cannot prove `P` by unfolding, which would never stop: that takes a greatest lemma (R4). The
exercise's `Infinite` is the same shape with only `l.Cons?` in the head part. Placeholders: the
guide's `codatatype Tape<T> = Done | More(hd: T, tl: Tape<T>)`, `Pos(t)` (never ends, every value
positive), `Down(n) = n, …, 1, Done` and `Up(n) = n, n + 1, …`.

| Experiment | Verifier |
|---|---|
| probe `assert t.More? && t.hd > 0;` | ✓ known |
| probe `assert Pos(t.tl);` | ✓ known |
| probe `assert Pos(t.tl.tl);` | ✓ known |
| probe `assert t.tl.tl.More?;` | ✗ unknown |
| probe `assert !Pos(Done);` | ✓ known |
| probe `assert !Pos(Down(1));` | ✓ known |
| probe `assert Pos(Up(1));` | ✗ unknown |

The first four probes have `requires Pos(t)`: two unfoldings are known, the third is not. The last
three have no `requires`: a tape that ends soon is ruled out by unfolding, a tape that never ends
is not ruled in.

### Finite data: induction

**R2 · a plain `lemma` with a recursive call** changes the **context**: the call is the induction
hypothesis at a smaller argument. A colist built from finite data (`Down(n)` from a `nat`,
`FromSeq(xs)` from a `seq`) ends, so a fact about it is an ordinary induction on that data. In the
guide, `Pos(Down(n))` unfolds to `Pos(Down(n - 1))` for `n > 0`, which the call rules out, and to
`false` for `n == 0` (R1). The case test keeps `n - 1` a `nat`; for a `seq`, it keeps `xs[1..]`
defined. Placeholders: `n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_down_ends(n - 1);` | ✗ postcondition `ensures !Pos(Down(n))` |
| probe `lemma R2_auto(n: nat) ensures !Pos(Down(n)) { }` | ✓ known |

`R2_auto` has no `{:induction false}` and an empty body, and verifies: Dafny found the induction
itself. The exercise's lemmas carry the attribute, so the call is yours. In `FinNotInf` the call
goes at `xs[1..]`, because `FromSeq(xs)`'s tail is `FromSeq(xs[1..])`.

## Part 2 · `AppFin`

Statement: `Append(a, b)` is `b` queued behind `a` on the same connection: `a`'s bytes, then, once
`a` closes, `b`'s. `xs + ys` is sequence concatenation. Prove
`Append(FromSeq(xs), FromSeq(ys)) == FromSeq(xs + ys)`: two finite messages back to back are one
message. Both sides are finite, so this is an induction on `xs` (R2, W1), with two sequence facts.

### Rewriting a concatenation

**R3 · `assert (xs + ys)[1..] == xs[1..] + ys;`** changes the **context**. A function that peels
off the first element (`Total` in the guide, `FromSeq` in the exercise) unfolds `F(xs + ys)` to
something about `(xs + ys)[1..]`. The verifier does not see by itself that this is `xs[1..] + ys`,
the sequence the recursive call talks about. The assert makes it compare the two element by element
(extensionality); afterwards one can be used for the other. When `xs` is empty, the same goes for
`xs + ys == ys`. Placeholders: `Total(xs)`, the sum of `xs`; `xs ys: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R3 `assert (xs + ys)[1..] == xs[1..] + ys;` | ✗ postcondition `ensures Total(xs + ys) == xs[0] + Total(xs[1..] + ys)` |
| off R3 `assert xs + ys == ys;` | ✗ postcondition `ensures Total(xs + ys) == Total(ys)` |

The rest of `AppFin` is W1 (an equality of finite colists by induction) and W2 (an induction on
`xs` that needs both R3 steps).

## Part 3 · `RepInf`

Statement: `Repeat(x)` is a line that sends the fill byte `x` forever. Prove `Infinite(Repeat(x))`. It never
ends, so this is a `greatest lemma`, proved by coinduction.

### Proving a predicate checked forever (recap of E075 and M112)

**R4 · `greatest lemma {:induction false} L(x) ensures P(F(x))`** changes the **goal list**. It
proves `P(F(x))` up to a hidden depth `_k`, for every `_k` at once. The verifier unfolds `F(x)` and
`P` one level, proves the head part itself, and is left with `P` of the tail at depth `_k - 1`. A
recursive call `L(y)` gives exactly that for `F(y)`, so call it at the argument the tail starts
at. In the guide the tail of `Up(n)` is `Up(n + 1)`. No `decreases` is needed: the call is one
level down. Placeholders: `n: int` with `n > 0`.

| Experiment | Verifier |
|---|---|
| off R4 `R4_up_pos(n + 1);` | ✗ postcondition `ensures Pos(Up(n))` |
| probe `greatest lemma {:induction false} R4_same(n: int) requires n > 0 ensures Pos(Up(n)) { R4_same(n); }` | ✗ postcondition `R4_same(n)` |
| probe `greatest lemma R4_auto(n: int) requires n > 0 ensures Pos(Up(n)) { }` | ✓ known |

Without the call, the error's related location is `Pos(t.tl)` in `Pos`'s body: the tail part.
`R4_same` calls itself at the same `n`, which gives `Pos(Up(n))` again, not `Pos(Up(n + 1))`.
`R4_auto` has no `{:induction false}` and verifies: Dafny tried the coinduction itself. In
`RepInf`, ask what `Repeat(x)`'s tail is: there the next argument is the same as the current one.

## Part 4 · `AppInf`

Statement: if `a` never closes, `Append(a, b) == a`: data queued behind a stream that never closes
is never delivered. An equality of colists that may be infinite: a greatest lemma.

### A greatest predicate in `requires` (recap of M112; new: it gives the case test)

**R5 · `requires P(t)` in a greatest lemma** changes the **context**. `P(t)` is known in full (not
only to depth `_k`), so it unfolds as in R1: in the guide, `t.More?`, `t.hd > 0` and `Pos(t.tl)`.
`t.More?` makes `t.tl` defined, and `Pos(t.tl)` is exactly the `requires` of the recursive call at
`t.tl`. So the call's precondition needs no `assert`. Placeholders: `k: nat`, `Add(k, t)` (adds `k`
to every value of `t`).

| Experiment | Verifier |
|---|---|
| probe `assert t.More? && Pos(t.tl);` | ✓ known |
| off R5 `R5_add_pos(k, t.tl);` | ✗ postcondition `ensures Pos(Add(k, t))` |

In `AppInf`, `Infinite(a)` unfolds to `a.Cons?` and `Infinite(a.tail)`. The first makes
`Append(a, b)` unfold to `Cons(a.head, Append(a.tail, b))`, so the heads agree and the tails are
an equality one level down, as in W3; the second is the `requires` of the call that proves it.

## Part 5 · `AppInfR`

Statement: if `b` never closes, neither does `Append(a, b)`, whatever `a` is. Here `a` may close,
or not.

### A case split in a greatest lemma

**R6 · `if t.More? { L(…, t.tl); }`** changes the **goal list**: one goal per case. If the value
has ended, the goal is known by unfolding (in the guide both sides are `Done`), so that case needs
nothing. If it goes on, the heads match and the tails are the statement at `t.tl`: the recursive
call. Outside the test `t.tl` is not defined, and the call is rejected ("destructor 'tl' can only
be applied to datatype values constructed by 'More'"). Placeholders: `j k: int`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_add_add(j, k, t.tl);` | ✗ postcondition `ensures Add(j, Add(k, t)) == Add(j + k, t)` |

In `AppInfR`, the case where `a` is `Nil` is `Infinite(b)`, the `requires`; the other case is a
call at `a.tail`.

## Worked combinations

**W1 · R2 on an equality:** two finite colists are equal by an ordinary induction.
`Add(0, Down(n))` and `Down(n)` both unfold to `More(n, …)`; the call makes the tails equal, and
equal heads with equal tails are equal values. The probe states it for every tape, finite or not,
in an ordinary lemma: the call on `t.tl` has nothing that shrinks.

| Experiment | Verifier |
|---|---|
| off W1 `W1_add_zero_down(n - 1);` | ✗ postcondition `ensures Add(0, Down(n)) == Down(n)` |
| probe `lemma {:induction false} W1_all(t: Tape<int>) ensures Add(0, t) == t { if t.More? { W1_all(t.tl); } }` | ✗ termination `W1_all(t.tl)` |

**W2 · R2 + R3:** `Total(xs + ys) == Total(xs) + Total(ys)` by induction on `xs`. Empty `xs`:
R3's `xs + ys == ys`. Otherwise the call at `xs[1..]` and R3's other step.

| Experiment | Verifier |
|---|---|
| off W2 `assert xs + ys == ys;` | ✗ postcondition `ensures Total(xs + ys) == Total(xs) + Total(ys)` |
| off W2 `W2_total_concat(xs[1..], ys);` | ✗ postcondition `ensures Total(xs + ys) == Total(xs) + Total(ys)` |
| off W2 `assert (xs + ys)[1..] == xs[1..] + ys;` | ✗ postcondition `ensures Total(xs + ys) == Total(xs) + Total(ys)` |

`AppFin` is W1 and W2 together: the induction of W2, on colists built by `FromSeq`, with W1's
"equal heads, equal tails".

**W3 · R4 + R6:** an equality of two tapes that never end: `Pad(Up(n)) == Up(n)`. `Pad` would add
a `0` at the end, but `Up(n)` has none. Both sides unfold to `More(n, …)`, with tails
`Pad(Up(n + 1))` and `Up(n + 1)`: the statement at `n + 1`, R4's argument. Equal heads and equal
tails are equal tapes, as in R6, with no case test, because `Up(n)` never ends.

| Experiment | Verifier |
|---|---|
| off W3 `W3_pad_up(n + 1);` | ✗ postcondition `ensures Pad(Up(n)) == Up(n)` |
| probe `greatest lemma {:induction false} W3_same(n: int) ensures Pad(Up(n)) == Up(n) { W3_same(n); }` | ✗ postcondition `W3_same(n)` |

Without the call the related location is the `More(hd: T, tl: Tape<T>)` constructor: the tails
are not shown equal. `W3_same` calls itself at the same `n`, which gives the statement again, not
the tails' equality. W3's tape never ends because of how it is built, so it needs no `requires`.
In `AppInf`, `a` never ends because the `requires` says so: R5 turns that `requires` into
`a.Cons?` (so `Append(a, b)` unfolds) and into the `requires` of the call at `a.tail`.

## Traps

- **`{:induction false}` is on every lemma for a reason.** Without it, Dafny's own (co)induction
  proves `FinNotInf`, `RepInf`, `AppInf` and `AppInfR` with empty bodies (only `AppFin` still
  fails), as `R2_auto` and `R4_auto` show. With it, each recursive call is yours.
- **No helper lemmas about the colists.** A copy of a statement as your own lemma, without the
  attribute, would verify by that automatic (co)induction, and the spec lemma's body would be one
  call to it. So `Colist`, `Infinite`, `Append`, `FromSeq` and `Repeat` are `BANNED` outside the
  spec regions, and `./check` reports "banned for this problem" at any use. No proof needs them:
  the bodies are recursive calls, case tests (`|xs| > 0`, `a.Cons?`) and the two sequence facts
  of R3. To look at an intermediate fact, assert it on a scratch copy.
- **Induction for finite data, coinduction for what never ends.** `FinNotInf` and `AppFin` are
  plain lemmas: recurse on `xs[1..]`, which shrinks. A plain lemma that recurses on a colist's
  `tail` fails with "cannot prove termination" (W1's probe). The other three are greatest lemmas:
  their call needs no `decreases`.
- **The calls on `xs[1..]` and `a.tail` sit inside a case test.** `FinNotInf(xs[1..]);` alone gives "lower bound out of
  range" at `xs[1..]`; in `AppFin` it also leaves the postcondition error. `AppInfR(a.tail, b);`
  alone gives "destructor 'tail' can only be applied to datatype values constructed by 'Cons'".
  In `AppInf` no test is needed: `Infinite(a)` already says `a.Cons?` (R5).
- **Call at the arguments the tails start at, not at the same ones.** `AppInf(a, b);` fails like
  the empty body (the tails are not shown equal). `RepInf(x);` is right, but only because the tail
  of `Repeat(x)` is `Repeat(x)` itself: the next argument happens to be the current one.
- **`AppFin` reports one branch at a time.** With the call but neither R3 step, there is one error,
  at the `else` branch; once that branch is fixed, the error moves to the empty case.
- **`Infinite` of a concrete infinite value cannot be asserted.** Unfolding never ends (R1's
  `Pos(Up(1))` probe). Prove it with a greatest lemma, as `RepInf` does.
- **The definitions are frozen.** `Append`, `FromSeq` and `Repeat` are the model; the five
  lemmas are about them. Fix a failing lemma in its body.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a stream that may close (a colist) | `codatatype Colist<T> = Nil \| Cons(head: T, tail: Colist<T>)` | R1 |
| "never closes" | `greatest predicate Infinite<T>(l: Colist<T>) { l.Cons? && Infinite(l.tail) }` | R1 |
| what `P(t)` gives when known | its body, about two levels deep | R1, R5 |
| a fact about a finite colist | plain `lemma {:induction false}`, `if \|xs\| > 0 { L(xs[1..]); }` | R2 |
| `(xs + ys)[1..]` as `xs[1..] + ys` | `assert (xs + ys)[1..] == xs[1..] + ys;` (empty `xs`: `assert xs + ys == ys;`) | R3 |
| prove `P` of a value that never ends | `greatest lemma {:induction false} L(x) ensures P(F(x)) { L(argument the tail starts at); }` | R4 |
| use a `requires P(t)` in a greatest lemma | call `L(t.tl)`: `P(t.tl)` and `t.More?` are known | R5 |
| a colist that may end | `if t.More? { L(…, t.tl); }`; the ended case unfolds by itself | R6 |
| two finite colists equal | plain lemma, induction; equal heads and tails give equal values | W1 |
| two possibly infinite colists equal | greatest lemma, call at the tails' arguments | W3 |
| a colist known to never end, in an equality | `requires P(a)`: gives `a.Cons?` and the call's `requires` at `a.tail` | R5, W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
