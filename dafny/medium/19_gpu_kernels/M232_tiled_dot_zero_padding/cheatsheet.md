# M232 · Tiled K-loop with zero-padded tail equals the naive dot product: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sequences, recursive functions with
`decreases`, helper lemmas called from a proof. Seq comprehensions with a partial lambda (E132).
**New here:** a masked seq comprehension (zero padding), clamping a bound with `Min` so that one
statement covers a ragged tail, induction on an int with `{:induction false}`, using a lemma at a
chosen argument, and the ceil-div tile count.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M232` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the `ensures`) | on that path (an `if` branch is its own path) the context does not give the `ensures` | the recursive call (R3), or a helper lemma called at the right argument (R4) |
| function precondition could not be proved (related location: `requires 0 <= n <= \|a\|`) | a `Dot(a, b, n)` (or `Mass(w, n)`) whose `n` may pass the end of the sequence | clamp the bound: `Min(n, \|a\|)` (R2) |
| a precondition for this call could not be proved | your helper's `requires` does not hold where you call it; here, a full-tile requires at the ragged last tile | weaken the helper's requires by clamping its bounds (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `KLoop`

Statement: a Triton kernel runs as a grid of programs (instances of the kernel). In Triton's
matmul tutorial each program computes one output tile, and each element of it is a dot product
of length `K = |a|`. The K-loop loads `a` and `b` in tiles of `TILE = 16` elements and adds the 16
products of each pair of tiles to an accumulator. `Dot(a, b, n)` is the naive sum
`a[0] * b[0] + … + a[n - 1] * b[n - 1]`, peeling off the last product. `LoadTile(a, t)` is the
masked load of tile `t`: slot `k` holds `a[t * TILE + k]` when that index is below `|a|`, else 0
(`other=0`). `Acc(a, b, t)` is the accumulator after `t` iterations, and `Kernel(a, b)` runs
`NumTiles(|a|) = ceil(|a| / TILE)` of them. Prove `Kernel(a, b) == Dot(a, b, |a|)` for every
length, including the ragged case where `|a|` is not a multiple of 16.

There is no barrier phase whose threads all read pre-phase memory (the topic's
synchronous-semantics model): the loop is one program's own work in registers. Values are
`int`, so the equality is exact (floats and overflow are out of scope). The idea of the proof: tile `t` contributes exactly the products
of indices `t * TILE .. t * TILE + 15` that exist, and the padding contributes 0. Writing the
range ends as `Min(…, |a|)` turns "exist" into arithmetic the verifier does by itself.

### The masked tile

**R1 · a masked `seq(n, k requires 0 <= k < n => if … then … else 0)`** changes the
**context**: the length and every slot are known with no step. A slot is the element when the
mask holds and 0 when it does not, and a tile (carton) entirely past the end is all zeros. In
the exercise this is `LoadTile`: nothing about it needs a step. Placeholders: `w: seq<int>`,
carton `c >= 0`, slot `0 <= k < CARTON`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Carton(w, c)\| == CARTON;` | ✓ known |
| probe `assert Carton(w, c)[k] == w[c * CARTON + k];` | ✓ known |
| probe `assert Carton(w, c)[k] == 0;` | ✓ known |

The second probe sits in the branch `c * CARTON + k < |w|`, the third in the other branch.

### Clamping a bound

**R2 · a clamped bound `Min(n, |w|)`** changes the **goal**. Every application `Mass(w, n)` adds
the goal `0 <= n <= |w|` (Mass's `requires`; Dot's in the exercise), so a statement about a
position that may pass the end is not even well-formed: the first probe shows the error.
Clamped to `|w|`, the bound is always in range (second probe), and the clamped total grows by the
next element, or by 0 past the end, with no step: the lemma's own `ensures` verifies with an
empty body. That is the zero padding in arithmetic form. Define `Min` yourself in the exercise
(`function Min(x: int, y: int): int { if x < y then x else y }`); there is no library.
Placeholders: `w: seq<int>`, `n >= 0`.

| Experiment | Verifier |
|---|---|
| probe `var bad := Mass(w, n + 1);` | ✗ precondition `var bad := Mass(w, n + 1);` |
| probe `assert 0 <= Min(n + 1, \|w\|) <= \|w\|;` | ✓ known |

### Induction and instantiation

**R3 · `{:induction false}` with a recursive call on a smaller int** changes the **context**.
With the attribute, the lemma's own `ensures` at a smaller argument is known only where the body
calls the lemma: the call is the induction hypothesis (the probe shows it is unknown before),
and `decreases n` is its termination measure. The guide's lemma: if every egg weighs at least
50 g, the first `n` eggs weigh at least `50 * n`. Without the attribute Dafny's automatic
induction proves lemmas of this shape by itself, the exercise's two helpers included.
Placeholders: `w: seq<int>`, `0 <= n <= |w|`.

| Experiment | Verifier |
|---|---|
| probe `assert Mass(w, n - 1) >= 50 * (n - 1);` | ✗ unknown |
| off R3 `R3_heavy(w, n - 1);` | ✗ postcondition `ensures Mass(w, n) >= 50 * n` |

**R4 · a lemma call at a chosen argument, `L(w, 24);`** changes the **context**: `L`'s `ensures`
at that argument becomes known, and its `requires` there becomes a goal. A lemma proved for every
`n` is used at the one `n` you need; in the exercise, the per-tile helper at `j = TILE` (the whole
tile) and the loop helper at `t = NumTiles(|a|)`. Placeholders: `w: seq<int>` with `|w| >= 24`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_heavy(w, 24);` | ✗ postcondition `ensures Mass(w, 24) >= 1200` |

### The tile count

**R5 · a ceil-div count `(n + CARTON - 1) / CARTON`** needs no step: division by a constant is
linear arithmetic, so both bounds are known, and the clamp `Min(Boxes(n) * CARTON, n)` is `n` by
itself (the lemma's `ensures` verifies with an empty body). In the exercise the same holds for
`NumTiles(|a|) * TILE`. Placeholders: `n >= 0`, `Boxes(n) = (n + 11) / 12`.

| Experiment | Verifier |
|---|---|
| probe `assert Boxes(n) * CARTON >= n;` | ✓ known |
| probe `assert Boxes(n) * CARTON < n + CARTON;` | ✓ known |

### Worked combinations

**W1 · R1 + R3:** one FULL carton, slot by slot. If carton `c` holds 12 real eggs
(`(c + 1) * CARTON <= |w|`), its first `j` slots weigh what eggs `c * CARTON ..
c * CARTON + j - 1` weigh. Induction on `j` with the recursive call at `j - 1`; that slot `j - 1`
is the egg (R1, the probe) needs no step. Because the carton is full, no clamp is needed here.

| Experiment | Verifier |
|---|---|
| probe `assert Carton(w, c)[j - 1] == w[c * CARTON + j - 1];` | ✓ known |
| off W1 `W1_full(w, c, j - 1);` | ✗ postcondition `ensures Mass(Carton(w, c), j) == Mass(w, c * CARTON + j) - Mass(w, c * CARTON)` |

**W2 · R3 + R4 + W1:** the first `c` cartons, all full (`c * CARTON <= |w|`), weigh what their
eggs weigh: `Shipped(w, c) == Mass(w, c * CARTON)`. Induction on `c`: the recursive call at
`c - 1`, then W1 at carton `c - 1` with every slot (`j = CARTON`). Both calls are needed.

| Experiment | Verifier |
|---|---|
| off W2 `W2_cartons(w, c - 1);` | ✗ postcondition `ensures Shipped(w, c) == Mass(w, c * CARTON)` |
| off W2 `W1_full(w, c - 1, CARTON);` | ✗ postcondition `ensures Shipped(w, c) == Mass(w, c * CARTON)` |

**W3 · R5 + W2:** when the eggs fill whole cartons (`|w| % CARTON == 0`), `Boxes(|w|)` cartons
weigh all the eggs: W2 at `c = Boxes(|w|)`, and `Boxes(|w|) * CARTON == |w|` needs no step (the
probe).

| Experiment | Verifier |
|---|---|
| probe `assert Boxes(\|w\|) * CARTON == \|w\|;` | ✓ known |
| off W3 `W2_cartons(w, Boxes(\|w\|));` | ✗ postcondition `ensures Shipped(w, Boxes(\|w\|)) == Mass(w, \|w\|)` |

W1 to W3 are the exercise for lengths that are multiples of the tile size. The exercise allows
any length, so its last tile may be partly padding, and its helpers cannot require full tiles:
state W1 and W2 with every bound clamped (R2) and drop the full-tile `requires`. The proofs
keep the same calls.

## Traps

- **KLoop has no smaller instance.** It is about all `NumTiles(|a|)` iterations at once. Prove
  the fact for every iteration count `t` (and, inside a tile, every prefix `j`), then use it once.
- **Full-tile helpers fail on the ragged tail.** A helper that requires `(t + 1) * TILE <= |a|`
  (as W1 does for cartons) verifies, but the call at the last tile fails with "a precondition for
  this call could not be proved" when `|a|` is not a multiple of 16.
- **An unclamped bound is not well-formed.** `Acc(a, b, t) == Dot(a, b, t * TILE)` gives
  "function precondition could not be proved": `t * TILE` may exceed `|a|`. Clamp both ends of a
  tile with `Min(…, |a|)`; the start needs it too, for tiles past the end.
- **The padding needs no case split.** With the clamped statement, the verifier handles a real
  slot, a padded slot, and a tile past the end by itself; only the recursive calls and the
  per-tile call at `j = TILE` are yours.
- **`{:induction false}` makes the recursive call yours.** Without it Dafny's automatic induction
  proves both helpers by itself (the loop helper still needs its call of the per-tile helper).
  With it, as in the guide, every hypothesis is a call you can see.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: usually a recursive
  call, a helper at the right argument, or a missing clamp.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a masked tile (zero padding) | `seq(T, k requires 0 <= k < T => if k < \|a\| - t * T then a[t * T + k] else 0)`: length and slots known | R1 |
| a bound that may pass the end | `Min(n, \|a\|)` with your own `function Min(x: int, y: int): int { if x < y then x else y }` | R2 |
| the clamped total grows by the next element or 0 | nothing: known once the bound is clamped | R2 |
| an induction hypothesis on a smaller int | `{:induction false}`, `decreases n`, then `L(…, n - 1);` in `if n > 0 { … }` | R3 |
| a lemma at the argument you need | `L(w, 24);`, e.g. the per-tile helper at `j = TILE` | R4 |
| ceil-div tile count covers the length | nothing: `(n + T - 1) / T * T >= n` is known | R5 |
| one full tile, slot by slot | induction on `j`, call at `j - 1` | W1 |
| the first `c` tiles | induction on `c`: call at `c - 1`, then the per-tile lemma at `c - 1` | W2 |
| the whole loop | the loop lemma at the tile count | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
