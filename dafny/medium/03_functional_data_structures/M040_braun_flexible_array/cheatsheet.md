# M040 · Braun tree as a flexible array: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, `match`, recursive functions with `requires`/`ensures`,
lemmas, sequences and slices `s[1..]`, and a lemma proved by induction with `{:induction false}`
(M035). **New here:** a `decreases` clause for a recursion that swaps its arguments, lemma calls
inside a function body (`L(x); e`), the function's own `ensures` at its recursive call, and an
index lemma (an `ensures` that indexes a sequence, stated by parity).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M040` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and maybe a part of a predicate such as `Size(r) <= Size(l) <= Size(r) + 1`) | at that branch, what the verifier knows does not imply the `ensures`; the second related location is the part of the predicate that fails | a lemma call before the expression (R2), or the missing induction call |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | a lemma call whose `requires` is not known at that point | a lemma call before it that supplies the fact (R2) |
| function precondition could not be proved | a function is applied (here a recursive call) where its `requires` is not known | a lemma call before the application (R2) |
| index out of range (on an `ensures`) | the `ensures` indexes a sequence whose length is not known from the `requires` and the `ensures` above it | a length `ensures` first (R3) |
| cannot prove termination; try supplying a decreases clause | the recursive call does not lower the default measure, the parameters in order | `decreases` on what goes down: `\|a\| + \|b\|`, or the index (R1) |
| decreases expression at index 0 must be bounded below by 0 | the first parameter, part of the default measure, is an `int` that may be negative | the same `decreases` clause (W1) |
| assertion might not hold | the asserted fact is not known at that point | the lemma call that supplies it, placed before the assert |

---

## Part 1 · `Cons`

Statement: a Braun tree `Node(l, x, r)` stores a sequence: `x` first, then the elements of `l` and
`r` taken in turns, `l` first: `ToSeq(Node(l, x, r)) == [x] + Interleave(ToSeq(l), ToSeq(r))`.
`Interleave(a, b)` is `a[0], b[0], a[1], b[1], …` with the rest of the longer one at the end; its
recursive call swaps the arguments, `Interleave(b, a[1..])`. `Size(t)` counts the nodes and
`Braun(t)` says that at every node `Size(r) <= Size(l) <= Size(r) + 1`. Write `Cons(x, t)`, which
puts `x` in front and keeps the shape. Its `decreases t` is frozen: the call `Cons(y, r)` changes
`x`, so the default measure `(x, t)` would not go down.

### Recursion that swaps its arguments

**R1 · `decreases |s| + |t|`** on a lemma whose recursive call swaps its arguments changes the
**goal list**. With no clause, the measure is the parameters in order, `(s, t)`, compared
lexicographically. The call `R1_turns(t, s[1..])` puts `t` first, which is not a part of `s`, so the
termination goal fails. The sum of the two lengths goes down by one at every call. A function with
such a call needs the clause too (`Turns` carries it, as `Interleave` does in the exercise).
`{:induction false}` makes the call the only induction hypothesis: the last probes show that
automatic induction proves the lemma with an empty body, but only *with* the clause. The first
probe shows that a function peeling the first element unfolds by itself on `[5] + s`, to the rest
`s`, with no extensionality step. Placeholders: `s t: seq<int>`, `Turns(s, t)` = the number of
draws when two players draw from their own piles in turns, `s` first, until the one to draw has
none.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\| + \|t\|` | ✗ termination `R1_turns(t, s[1..]);` |
| probe `assert Turns([5] + s, t) == 1 + Turns(t, s);` | ✓ known |
| probe `assert Turns(s, t) == 1 + Turns(t, s[1..]);` | ✓ known |
| off R1 `R1_turns(t, s[1..]);` | ✗ postcondition `ensures Turns(s, t) <= \|s\| + \|t\|` |
| probe `lemma R1_auto(s: seq<int>, t: seq<int>) ensures Turns(s, t) <= \|s\| + \|t\| decreases \|s\| + \|t\| { }` | ✓ known |
| probe `lemma R1_auto_default(s: seq<int>, t: seq<int>) ensures Turns(s, t) <= \|s\| + \|t\| { }` | ✗ postcondition `lemma R1_auto_default` |

The exercise's length lemma `|Interleave(a, b)| == |a| + |b|` is R1's shape, with the call on
`(b, a[1..])`. The model's length lemma `|ToSeq(t)| == Size(t)` is an ordinary tree induction:
the calls on `l` and `r`, and the Interleave length lemma at `ToSeq(l)`, `ToSeq(r)`.

### Lemma calls inside a function body

**R2 · a lemma call inside a function body, `L(x); e`,** changes the **context**: `L`'s `ensures`
at `x` is known while `e` is checked, so it serves the function's own `ensures` and the `requires`
of every call in `e`. Two facts need no step. The function's own `ensures` at its recursive call
(`Flat(R2_push(x, a)) == [x] + Flat(a)`, the first probe) is known by itself: an induction
hypothesis for free. And `Flat` of a `Cat` unfolds by itself. A fact about the *size* of the
recursive result is not known (the second probe): `Len(R2_push(x, a))` comes from the length of
`Flat`, through `LenOk` on both ropes. In `R2_at`, the recursive call's `requires` is about the
abstraction (`i < |Flat(f)|`) while the code tests the compiled count (`i < Len(f)`): `LenOk(f)`
links them. Placeholders: `Rope = Chunk(c) | Cat(front, back)`, `Flat(r)` its sequence, `Len(r)`
a compiled count, `FrontHeavy(r)` = at every `Cat`, `Len(back) <= Len(front)`, and the lemma
`LenOk(r)`: `Len(r) == |Flat(r)|`.

| Experiment | Verifier |
|---|---|
| probe `assert Flat(R2_push(x, a)) == [x] + Flat(a);` | ✓ known |
| probe `assert Len(R2_push(x, a)) == Len(a) + 1;` | ✗ unknown |
| off R2 `LenOk(R2_push(x, a));` | ✗ postcondition `ensures FrontHeavy(R2_push(x, r)) && Flat(R2_push(x, r)) == [x] + Flat(r)` |
| off R2 `LenOk(a);` | ✗ postcondition `ensures FrontHeavy(R2_push(x, r)) && Flat(R2_push(x, r)) == [x] + Flat(r)` |
| off R2 `LenOk(f);` | ✗ precondition `R2_at(f, i)` · ✗ precondition `R2_at(g, i - Len(f))` · ✗ postcondition `ensures R2_at(r, i) == Flat(r)[i]` |

Without either `LenOk` call in `R2_push`, the error's second related location is
`Len(b) <= Len(a)` in `FrontHeavy`: the shape, not the sequence, is what fails. `Cons` is
`R2_push`'s shape: the sequence part of its `ensures` needs no step, and the shape needs
`Size(Cons(y, r)) == Size(r) + 1` from the model's length lemma at `Cons(y, r)` and at `r`.

## Part 2 · `GetOk`

Statement: `Get(t, i)` is given. It walks one path: index 0 is the root's key, odd `i` is at
`(i - 1) / 2` in the left subtree, even `i > 0` at `i / 2 - 1` in the right one, and a `Leaf`
gives 0. Prove `GetOk`: on a Braun tree, for `i < |ToSeq(t)|`, `Get(t, i) == ToSeq(t)[i]`. The
step from a subtree to the whole tree is a fact about the element of an interleaving at a
position, so the proof needs an index lemma about `Interleave`.

### Index lemmas

**R3 · an index lemma** changes the **goal list** twice. Its `ensures` reads `Pad(s)[k]`, and an
`ensures` is checked for well-formedness assuming only the `requires` and the `ensures` above it.
So the length `ensures` must come first, and the lemma must then prove it too (here by calling
`PadLen`). The element is stated by parity, `if k % 2 == 0 then … else …`, with `k / 2` for the
position in `s`. The induction is on the index: for `k >= 2`, the element of
`[s[0], 0] + Pad(s[1..])` at `k` is the element of `Pad(s[1..])` at `k - 2` (the probe: known by
itself), and the call at `s[1..], k - 2` gives it. `k / 2` and `k % 2` then line up by themselves.
Placeholders: `s: seq<int>`, `k: nat`, `Pad(s)` = `s` with a `0` after every element.

| Experiment | Verifier |
|---|---|
| off R3 `ensures \|Pad(s)\| == 2 * \|s\|` | ✗ index `ensures Pad(s)[k] == if k % 2 == 0 then s[k / 2] else 0` |
| off R3 `PadLen(s);` | ✗ postcondition `ensures \|Pad(s)\| == 2 * \|s\|` |
| probe `assert Pad(s)[k] == Pad(s[1..])[k - 2];` | ✓ known |
| off R3 `R3_pad(s[1..], k - 2);` | ✗ postcondition `ensures Pad(s)[k] == if k % 2 == 0 then s[k / 2] else 0` |

### Worked combination

**W1 · R1 + R3:** an index lemma for a function whose recursive call swaps two arguments.
`Alt(x, y, n)` is `n` entries alternating `x, y, x, …`, and its call is `Alt(y, x, n - 1)`. The
element at `k > 0` is the element of `Alt(y, x, n - 1)` at `k - 1` (the probe). The call swaps `x`
and `y` *and* flips the parity of the index, so the two flips cancel. The default measure
`(x, y, n, k)` fails at the swap, twice over: `y` is not smaller than `x`, and `x` is an `int` that
may be negative. Write a `decreases` clause on what goes down: here `decreases k` (R1); any
measure that drops at the call works. Placeholders: `x y: int`, `n k: nat`.

| Experiment | Verifier |
|---|---|
| off W1 `decreases k` | ✗ termination `W1_alt(y, x, n - 1, k - 1);` · ✗ termination `W1_alt(x: int, y: int, n: nat, k: nat)` |
| probe `assert Alt(x, y, n)[k] == Alt(y, x, n - 1)[k - 1];` | ✓ known |
| off W1 `W1_alt(y, x, n - 1, k - 1);` | ✗ postcondition `ensures Alt(x, y, n)[k] == if k % 2 == 0 then x else y` |

The exercise's index lemma is W1 with R3's two `ensures`: for `|b| <= |a| <= |b| + 1` and
`k < |a| + |b|`, the element of `Interleave(a, b)` at `k` is `a[k / 2]` for even `k` and `b[k / 2]`
for odd `k`, with the call on `(b, a[1..], k - 1)` and a `decreases` clause: `decreases k` and
`decreases |a| + |b|` both verify. The balance condition is what keeps the parity pattern going to
the end: without it, the rest of the longer sequence is appended and the pattern breaks. `GetOk`
calls it at `ToSeq(l)`, `ToSeq(r)`, `i - 1`, after the length lemmas (R2), and then calls itself
where `Get` calls itself: at `(l, (i - 1) / 2)` for odd `i`, at `(r, i / 2 - 1)` for even `i`.

## Traps

- **`Cons`'s `decreases t` is frozen for a reason.** Dafny's default measure is the parameters in
  order, `(x, t)`, and the call `Cons(y, r)` replaces `x` by `y`, which need not be smaller (W1's
  second termination error is the same problem). The clause names what goes down.
- **No extensionality step in `Cons`.** `Interleave([y] + ToSeq(r), ToSeq(l))` unfolds by itself
  to `[y] + Interleave(ToSeq(l), ToSeq(r))` (R1's first probe is the same fact for `Turns`). Only
  the sizes need lemma calls.
- **Braun is about `Size`, the contracts about `ToSeq`.** Every step from one to the other is a
  call of the model's length lemma, `|ToSeq(t)| == Size(t)`, at the trees involved: `Cons(y, r)` and
  `r` in `Cons`, `l` and `r` in `GetOk`.
- **The index lemma's `ensures` order.** With the element `ensures` alone, its own well-formedness
  fails ("index out of range"), whatever the body does. Put the length first.
- **Without `{:induction false}`** the Interleave length lemma verifies with an empty body (with the
  `decreases` clause; R1's last probes), and the model's length lemma with only the Interleave call.
  The index lemma needs its call either way.
- **One `match` case in `GetOk` is enough.** The `requires i < |ToSeq(t)|` rules out `Leaf`
  (`ToSeq(Leaf)` is empty), so `match t case Node(l, x, r) => …` is complete. An empty
  `case Leaf =>` also verifies: the verifier knows it is unreachable.
- **`Get` is part of the spec.** Its walk is fixed and `GetOk` is about that walk; the work is the
  proof. `Get(Leaf, i)` returns 0 only to make `Get` total: `GetOk`'s `requires` never reaches it.
- **Positions in the subtrees.** Odd `i` is at `(i - 1) / 2` on the left, even `i > 0` at
  `i / 2 - 1` on the right. The index lemma at `i - 1` gives exactly these.
- **`GetOk` has no `{:induction false}`.** Its empty body fails anyway, so it needs none. Dafny's
  automatic induction then supplies the calls on `l` and `r`: `GetOk` verifies without them. With
  them written, their `requires` (`Braun` of the subtree and the index bound) need the length
  lemmas, which the index lemma's call needs as well.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing lemma call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursion whose call swaps its arguments | `decreases \|a\| + \|b\|` (or the index that goes down) | R1 |
| a lemma that follows such a function | the same `decreases`, the call on the swapped arguments | R1 |
| a lemma fact inside a function body | `L(x); e` before the expression that needs it | R2 |
| the function's own `ensures` at its recursive call | nothing: known by itself | R2 |
| the size of a recursive result | the length lemma at the result and at its argument | R2 |
| an `ensures` that indexes `F(s)` | a length `ensures` first, proved too | R3 |
| an element stated by parity | `ensures F(s)[k] == if k % 2 == 0 then … else …` | R3 |
| induction on an index with swapped roles | the call on `(b, a[1..], k - 1)`; a `decreases`, e.g. `decreases k` | W1 |
| link `Size` and `ToSeq` | a length lemma: an ordinary tree induction, calls on `l`, `r` and the Interleave length lemma | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
