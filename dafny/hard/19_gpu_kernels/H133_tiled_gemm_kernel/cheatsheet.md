# H133 · Shared-memory tiled GEMM kernel equals naive GEMM: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** the topic's race model (Access, Conflict, RaceFree) and a race witness (the
warp-tail race), the tiled K-loop with a zero-padded tail and the clamp `Min(…, K)` (the 1-D
tiled dot product), and Dafny basics: lemmas with `requires`/`ensures`, datatypes, sets and set
comprehensions, sequences, recursive functions, helper lemmas. **New here:** reading shared
memory through the threads that wrote it, with the memory an `opaque` seq comprehension that
must be revealed in one place and used through a lemma call everywhere else; the clamped
K-loop induction lifted to a 2-D tile; a race that only exists *across* two phases; and a
`forall` statement whose body names a set-comprehension witness through a lemma call.

**The kernel.** `C = A * B` with `A` an `M x K` matrix and `B` a `K x N` matrix. The naive
kernel has one thread per element of `C`, and thread `(row, col)` reads all of row `row` of `A`
and all of column `col` of `B` from global memory (DRAM), `2K` slow loads per thread. The tiled
kernel of the CUDA Programming Guide groups threads into blocks of `TILE x TILE = 16 x 16`
(threads `(tx, ty)`, blocks `(bx, bY)`; `bY` because `by` is a Dafny keyword). A block computes
one `16 x 16` tile of `C`. It walks `K` in steps of 16: in step `t` each thread copies ONE
element of `A` into the shared array `As` and one element of `B` into `Bs` (shared memory is a
small fast memory that all threads of a block see), and then every thread reads a whole row of
`As` and a whole column of `Bs`: 16 reads of elements that **other threads** loaded. Each
global element is loaded once per block instead of 16 times. Two barriers (`__syncthreads()`:
no thread of the block passes until all have arrived) make this correct:

- the first, after the loads, so that nobody reads `As[ty][k]` before thread `(k, ty)` has
  written it (a read-after-write race without it);
- the second, after the compute loop, so that nobody overwrites `As` with step `t + 1`'s tile
  while a slower thread still reads step `t`'s (a write-after-read race without it).
  `SecondBarrierNeeded` is this race. Its access set is the union `ComputeStep() + LoadStep()`,
  the same union as a missing first barrier gives.

Loads outside the matrices store 0 (`LoadA`, `LoadB`), so `M`, `K` and `N` need not be multiples
of 16; a zero contributes nothing to a sum of products. `Smem(g, bx, bY, t)` is the block's
shared memory after the load phase of step `t`: 512 ints, `As` at addresses `AsAt(i, j) =
16 i + j`, then `Bs` at `BsAt(i, j) = 256 + 16 i + j`. Each phase is modeled **synchronously**
(every thread reads the memory as it was before the phase, all writes land at the barrier). That
is sound because each phase on its own is race-free: `RaceFree(LoadStep())` and
`RaceFree(ComputeStep())` verify with empty proofs, and H130 proves that a race-free phase
leaves the same memory in every thread order as the synchronous model. (`LoadStep()` and
`ComputeStep()` are listed by hand from the same CUDA lines as `LoadA`/`LoadB` and `TileDot`;
nothing formal ties them together.) `Smem` is `opaque`, so its body is known only after
`reveal Smem();`. Without that, every proof that mentions the accumulator would see all 512
slots: measured on the solution with `Smem` transparent, `TiledEqualsNaive` runs out of
resource even at the checker's learner limit (10M), the one `./check` uses.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H133` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, related location `ensures !RaceFree(…)` | the verifier has no pair of conflicting accesses in its context | assert the two accesses' membership (R1) |
| assertion might not hold, on a membership assert | the Access is not written the way the comprehension builds it (plain numbers) | write every field with the named functions: `Tid(…)`, `AsAt(…)` (R1) |
| a postcondition could not be proved on this return path (related location: an `ensures` about `Smem(…)[…]`) | `Smem` is opaque: no slot of it is known | `reveal Smem();` where the slot is read (R2), or a call of the lemma that does (R6) |
| a postcondition could not be proved on this return path, on the `if j > 0` or `if t > 0` path | a missing induction hypothesis (the recursive call) or a missing per-step fact | the recursive call (R4), or a call of the helper at the right argument (R6, W2) |
| function precondition could not be proved (related location: "this proposition could not be proved" at `Dot`'s requires) | a `Dot` bound may pass `K` | clamp it, `Min(…, g.K)` (R5) |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q` statement does not prove `Q` for an arbitrary `(r, c)` | in its body, the lemma call at the witness thread (R8) |
| a precondition for this call could not be proved (related location: `requires Row(bY, ty) < g.M && …`) | a lemma called at one fixed thread, which may be outside the matrix | call it at the witness, inside a `forall` statement (R8) |

---

## Part 1 · `SecondBarrierNeeded`

Statement: `!RaceFree(ComputeStep() + LoadStep())`: some two accesses of the union conflict.
`ComputeStep()` has thread `(tx, ty)` reading `As[ty][k]` and `Bs[k][tx]` for every `k`;
`LoadStep()` has it writing `As[ty][tx]` and `Bs[ty][tx]`. Thread ids are `Tid(tx, ty) =
16 ty + tx`, addresses `AsAt(i, j)` and `BsAt(i, j)`.

### A race witness

**R1 · `assert Op(…) in S;` (a witness)** changes the **context**. The goal `!Clean(S)` (the
guide's `Clean` is the exercise's `RaceFree`) says "some pair of `S` clashes". The verifier never
invents the pair. Asserting that two particular Ops are members puts them in the context, and
then membership in the union, the clash and the negated `forall` follow by themselves. Write
each Op exactly as its comprehension builds it, with the named cell function (`Next(0)`, not
`1`): the verifier matches the comprehension's term, and the same value written as plain
numbers is not found (the probe). In the exercise the fields are `Tid(…, …)` and `AsAt(…, …)`.
Placeholders: the crew's `PaintStep()` (worker `t` stores `Mine(t) = t`) and `CheckStep()`
(worker `t` loads `Next(t) = t + 1`).

| Experiment | Verifier |
|---|---|
| probe `assert Op(0, 1, false) in CheckStep();` | ✗ unknown |
| off R1 `assert Op(0, Next(0), false) in CheckStep();` | ✗ postcondition `ensures !Clean(PaintStep() + CheckStep())` |
| off R1 `assert Op(1, Mine(1), true) in PaintStep();` | ✗ postcondition `ensures !Clean(PaintStep() + CheckStep())` |

The crew's race has the exercise's shape: the reader inspects a cell its neighbour writes. In
the kernel, which thread reads `As[0][1]` in the compute phase, and which writes it in the load
phase?

## Part 2 · `ReadShared` (milestone)

Statement: after the load phase of step `t`, the slot `As[ty][k]` that thread `(tx, ty)` reads
holds what thread `(k, ty)` wrote, `LoadA(g, bY, t, k, ty)`, and `Bs[k][tx]` holds what thread
`(tx, k)` wrote, `LoadB(g, bx, t, tx, k)`. This is the "reading other threads' writes after a
barrier" fact, stated once, so that the inductions never look inside `Smem`.

### An opaque seq comprehension

**R2 · `reveal Bus();`** changes the **context**. An `opaque function` is a black box: the
verifier knows its signature and its `ensures` (here the length) but not its body. After
`reveal Bus();` the body is known on every path below it: every slot of the seq comprehension,
with no further step. In the exercise `Smem` is opaque in the same way, and `ReadShared` is the
one place that reveals it. Placeholders: `f: seq<int>` the fares, `b` a bus, `k` a seat.

| Experiment | Verifier |
|---|---|
| probe `assert \|Bus(f, b)\| == SEATS;` | ✓ known |
| probe `assert Bus(f, b)[k] == Board(f, b, k);` | ✗ unknown |
| off R2 `reveal Bus();` | ✗ postcondition `ensures Bus(f, b)[k] == Board(f, b, k)` |

### Decoding a 2-D address

**R3 · `/` and `%` by a constant** change nothing you must prove. A position `b * SEATS + k`
with `0 <= k < SEATS` splits back into `b` (by `/`) and `k` (by `%`), and `i / SEATS`,
`i % SEATS` rebuild `i`, all with no step: division by a constant is linear arithmetic. `Smem`
finds the writer of address `a` as `(a % TILE, a / TILE)`, so after `reveal Smem();` the slot
`AsAt(ty, k)` decodes to the writer `(k, ty)` by itself. Placeholders: `b k i: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Pass(b, k) / SEATS == b;` | ✓ known |
| probe `assert Pass(b, k) % SEATS == k;` | ✓ known |
| probe `assert Pass(i / SEATS, i % SEATS) == i;` | ✓ known |
| probe `assert 0 <= i % SEATS < SEATS;` | ✓ known |

## Part 3 · `TileStep`, `AccPrefix` and `ThreadResult` (milestones)

Statement: `TileStep`: the first `j` products of step `t` add up to the naive dot product from
the clamped start of the tile, `Min(16 t, K)`, to its clamped end, `Min(16 t + j, K)`.
`AccPrefix`: the accumulator after `t` steps is the naive dot product up to `Min(16 t, K)`.
`ThreadResult`: after all `NumTiles(K)` steps it is the full `Dot(g, row, col, K)`. This is the
1-D tiled K-loop argument, now with the tiles read from shared memory.

### Induction with `{:induction false}`

**R4 · `{:induction false}` with a recursive call on a smaller int** changes the **context**.
With the attribute, the lemma's own `ensures` at a smaller argument is known only where the body
calls it: the call is the induction hypothesis (the probe shows it is unknown before the call),
and `decreases n` is its termination measure. Both inductive milestones carry the attribute, so
every hypothesis is a call you write. Placeholders: `f: seq<int>` with non-negative fares,
`n` with `0 <= n <= |f|`.

| Experiment | Verifier |
|---|---|
| probe `assert Fares(f, n - 1) >= 0;` | ✗ unknown |
| off R4 `R4_nonneg(f, n - 1);` | ✗ postcondition `ensures Fares(f, n) >= 0` |

### The clamp

**R5 · a clamped bound `Min(n, |f|)`** changes the **goal**. Every application `Fares(f, n)`
(in the exercise `Dot(g, r, c, n)`) adds the goal `0 <= n <= |f|` from its `requires`, so a
statement about a position that may pass the end is not even well-formed: the first probe shows
the error. Clamped to `|f|` the bound is always in range, and the clamped total grows by the next
element, or by 0 past the end, with no step. That is what lets one statement cover full tiles,
the zero-filled tail tile, and tiles past the end. Placeholders: `f: seq<int>`, `n >= 0`.

| Experiment | Verifier |
|---|---|
| probe `var bad := Fares(f, n + 1);` | ✗ precondition `var bad := Fares(f, n + 1);` |
| probe `assert 0 <= Min(n + 1, \|f\|) <= \|f\|;` | ✓ known |

### One slot of an opaque function, in another proof

**R6 · a lemma call `R2_seat(f, b, k);`** changes the **context**: its `ensures` at `(f, b, k)`
becomes known. With an opaque function this is how one slot's value reaches another proof: the
verifier would otherwise treat `Bus(f, b)[k]` as an unknown number. In `TileStep` the two slots
of the last product reach the induction through one `ReadShared` call. A `reveal Smem();` there does
not do it (measured: the postcondition error stays): the induction needs the slot stated with
its writer, as `ReadShared` states it. Placeholders: `b`, `k` a seat, non-negative fares.

| Experiment | Verifier |
|---|---|
| off R6 `R2_seat(f, b, k);` | ✗ postcondition `ensures Bus(f, b)[k] >= 0` |

### The tile count

**R7 · a ceil-div count `(n + SEATS - 1) / SEATS`** changes nothing you must prove: division by
a constant is linear, so `Buses(n) * SEATS >= n` and the clamp `Min(Buses(n) * SEATS, n) == n`
are known. The exercise's `NumTiles(K)` and the grid bound `c / TILE < NumTiles(N)` are the
same. Placeholders: `n >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Buses(n) * SEATS >= n;` | ✓ known |
| probe `assert Buses(n) * SEATS < n + SEATS;` | ✓ known |

### Worked combinations

**W1 · R4 + R5 + R6:** the first `j` seats of bus `b` take the fares from the bus's clamped first
seat to the clamped seat `j`. Induction on `j`: the recursive call at `j - 1`, and the value of
seat `j - 1`, which is opaque (R6). That the seat holds the fare or 0, and that the clamp moves
by one or stays, need no step (R5). `TileStep` is this, with two slots per step and a product.

| Experiment | Verifier |
|---|---|
| off W1 `W1_bus(f, b, j - 1);` | ✗ postcondition `ensures Fares(Bus(f, b), j) == Fares(f, Min(b * SEATS + j, \|f\|)) - Fares(f, Min(b * SEATS, \|f\|))` |
| off W1 `R2_seat(f, b, j - 1);` | ✗ postcondition `ensures Fares(Bus(f, b), j) == Fares(f, Min(b * SEATS + j, \|f\|)) - Fares(f, Min(b * SEATS, \|f\|))` |

**W2 · R4 + W1:** the first `b` buses take the fares up to the clamped seat count. Induction on
`b`: the recursive call at `b - 1`, then W1 at bus `b - 1` with every seat (`j = SEATS`). This
is `AccPrefix`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_buses(f, b - 1);` | ✗ postcondition `ensures Day(f, b) == Fares(f, Min(b * SEATS, \|f\|))` |
| off W2 `W1_bus(f, b - 1, SEATS);` | ✗ postcondition `ensures Day(f, b) == Fares(f, Min(b * SEATS, \|f\|))` |

**W3 · R7 + W2:** all `Buses(|f|)` buses take every fare: W2 at `b = Buses(|f|)`; the clamp
gives `|f|` by itself (the probe). This is `ThreadResult`.

| Experiment | Verifier |
|---|---|
| probe `assert Min(Buses(\|f\|) * SEATS, \|f\|) == \|f\|;` | ✓ known |
| off W3 `W2_buses(f, Buses(\|f\|));` | ✗ postcondition `ensures Day(f, Buses(\|f\|)) == Fares(f, \|f\|)` |

## Part 4 · `TiledEqualsNaive`

Statement: `CStores(g)` is the set of `(row, col, value)` stores of the whole grid,
`NumTiles(N) x NumTiles(M)` blocks, one per thread that passes the guard
`row < M && col < N`. It must hold `(r, c, Dot(g, r, c, K))` for every element of `C`, and
nothing else: `C` is exactly `A * B`.

### A witness through a lemma call

**R8 · `forall i | R(i) ensures T(i) in S { L(w(i)); }`** changes the **context**. To show that a
value is in a set comprehension the verifier needs the comprehension's term at a witness; it
never inverts the term by itself. A lemma call at the witness whose `ensures` mentions that term
supplies it, and gives the value too. In the guide the term is `(Pass(b, k), Bus(f, b)[k])` and
the witness `b = i / SEATS`, `k = i % SEATS`; `R2_seat` at it mentions `Bus(f, b)[k]` and
`Board`, whose body mentions `Pass(b, k)`. The converse, "nothing else is in the set", then needs
no step: two members with the same first component come from the same seat (linear arithmetic),
so the first `ensures` fixes the value, and the verifier reports only the first `ensures` when
the step is off. Placeholders: `f: seq<int>`, the set `Riders(f)`.

| Experiment | Verifier |
|---|---|
| off R8 `forall i \| 0 <= i < \|f\| ensures (i, f[i]) in Riders(f) { R2_seat(f, i / SEATS, i % SEATS); }` | ✗ postcondition `ensures forall i :: 0 <= i < \|f\| ==> (i, f[i]) in Riders(f)` |

In the exercise, which block and which thread store `(r, c)`? Invert `Row` and `Col` the way the
guide inverts `Pass` (R3); `ThreadResult` at that thread mentions `Row`, `Col` and `Kernel` there.

## Traps

- **The race is between phases, not inside one.** `LoadStep()` and `ComputeStep()` are each
  race-free (both verify with empty proofs). Only their union, one phase without the barrier
  between, has a conflict, and it needs a read and a write: two reads never conflict.
- **Plain numbers are not a witness.** `assert Access(0, 1, false) in ComputeStep();` is the same
  value as `Access(Tid(0, 0), AsAt(0, 1), false)`, but it fails with "assertion might not hold".
  Use the comprehension's own named terms.
- **Opaque means nothing is known.** Without `reveal Smem();` no slot of the shared memory has a
  value, not even its first. Reveal it once, in `ReadShared`, and use `ReadShared` everywhere
  else.
- **A `reveal` in the induction does not replace the read lemma.** `reveal Smem();` in `TileStep`
  in place of the `ReadShared` call leaves the postcondition error. `ReadShared` states the slot
  with its writer, and that is what the induction can use.
- **Tiles past the end and the ragged tail need no case split.** With the clamped statements,
  `LoadA`/`LoadB` giving 0 past `K`, and the clamp staying at `K`, are handled by the verifier;
  only the recursive calls, the `ReadShared` call for the last product in `TileStep`, and the
  `TileStep` call with every product (`j = TILE`) in `AccPrefix` are yours.
- **`{:induction false}` makes the recursive call yours.** `TileStep` and `AccPrefix` carry it,
  as the guide's inductions do: every hypothesis is a call you can see.
- **Rows and columns past the matrix.** A block on the edge has threads with `row >= M` or
  `col >= N`. They still load (zeros where they fall outside) and still compute, but they do not
  store, so `ThreadResult` requires `row < M && col < N`, and `CStores` keeps only those threads.
- **One call is one thread.** `ThreadResult(g, 0, 0, 0, 0);` in `TiledEqualsNaive` gives "a
  precondition for this call could not be proved" (`M` or `N` may be 0) and leaves the
  postcondition error. Every element needs its own witness, inside a `forall` statement over
  `(r, c)` (R8).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: a recursive call, a
  `ReadShared` call, a witness, or a clamp.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a race in a phase built from comprehensions | assert one read and one write are members of their phases, every field by its named function | R1 |
| the value of a slot of an opaque function | `reveal F();` in one helper lemma, which states the slot | R2 |
| split an address `i * C + j` into `i` and `j` (`C` a constant) | nothing: `/` and `%` by a constant are known | R3 |
| an induction hypothesis on a smaller int | `{:induction false}`, `decreases n`, then `L(…, n - 1);` in `if n > 0 { … }` | R4 |
| a bound that may pass the end | `Min(n, g.K)`, with `function Min(x: int, y: int): int { if x < y then x else y }` | R5 |
| a slot fact inside another proof | a call of the helper that revealed it, at that slot | R6 |
| ceil-div tile count covers `K` | nothing: `NumTiles(K) * TILE >= K` is known | R7 |
| a value is in a set comprehension, for every `i` | `forall i \| R(i) ensures T(i) in S { L(witness of i); }`, with `L`'s ensures mentioning the term | R8 |
| "nothing else is stored" | nothing, once the first direction is known | R8 |
| one K-step, product by product | induction on `j`: recursive call, then `ReadShared` for the last product | W1 |
| the first `t` K-steps | induction on `t`: recursive call, then `TileStep` for the last step, every product | W2 |
| the whole K-loop | `AccPrefix` after the last step | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
