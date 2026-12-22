# M279 · Torus Life commutes with translation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_index` and `R1_read`, R2 `R2_sides`, R3 `R3_same`, R4 `R4_one` and `R4_all`,
R5 `R5_rounds`, W1 `W1_tray`, W2 `W2_symmetric`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences, and
`forall … ensures … { }` statements. **New here:** a lemma about indexes alone, used to read a
sequence comprehension `seq(n, i => e)`; equality of sequences of sequences; carrying a fact from
one cell to a whole grid; induction on a number of generations.

**Symbols.** A **torus** is a grid without a border: the last row touches the first, and the last
column touches the first. A **generation** is one update of all cells at once. A simulator is
**translation equivariant** when moving the start and then running gives the same as running and
then moving.

| Name | Meaning |
|---|---|
| `Rect(g, h, w)` | `g` is a grid of `h` rows with `w` cells each; `g[i][j]` is row `i`, column `j` |
| `Wrap(i, n)` | index `i` brought back into `0 .. n - 1`, for `i` at most `n` outside |
| `At(g, h, w, i, j)` | 1 if the cell at `(i, j)` is alive, else 0; `i` and `j` may be one step outside, `At` wraps them |
| `N8(g, h, w, i, j)` | the number of live cells among the 8 neighbours of `(i, j)` |
| `Rule(alive, n)` | the new value of a cell, from its old value and its count `n` |
| `Life(g, h, w)` | the grid one generation later |
| `Gen(g, h, w, t)` | the grid `t` generations later |
| `Shift(g, h, w, dr, dc)` | `g` moved `dr` rows down and `dc` columns right: its cell `(i, j)` **reads** the cell of `g` that is `dr` rows up and `dc` columns left |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M279` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | the lemma call that supplies the fact (R1, R2, R5), or the row-by-row step (R3) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | the lemma call for that one index (R4, W1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| value does not satisfy the subset constraints of 'nat' | a lemma is called with `t - 1` where `t > 0` is not known | put the call under `if t > 0` (R5) |
| Verification out of resource | the verifier gave up before deciding, so this says nothing about true or false. Here the usual cause is too many facts in one lemma | move the inner facts into a lemma of their own (R1, R2) |

---

## Part 1 · `Equivariant`

Statement: moving the grid and then running one generation gives the same grid as running one
generation and then moving.

Both sides are computed from cells of the same `g`, through different index computations. The
proof shows that the computations meet, first for an index, then for a cell, for the count of 8, and
for the whole grid. In the SKELETON every level below the grid is a lemma of your own; the cell and
the count can also share one (Traps).

### An index, then a cell

**R1 · an index lemma and its call** change the **context**. What a sequence comprehension holds at
an index is known with no step. So the bead at place `Round(k + e, |s|)` of the mirrored necklace is
known to be some bead of `s`, but under a number written differently from the one in the `ensures`.
That the two numbers are equal is a fact about integers and `Round` only. The verifier proves it as
soon as it is asked, with an empty body in `R1_index`, but it does not ask by itself. The call puts
the equation into the proof, and equal numbers read equal beads. An `assert` of the equation would
do the same; as a lemma it is stated once and used for every offset `e`. Placeholders:
`s: seq<int>` the necklace, `m` the bead that comes to place 0, `k` a place, `e` an offset in
`-1 .. 1`. Turning over makes the next bead the previous one, so `+ e` becomes `- e`; in the
exercise, work out what a translation does.

| Experiment | Verifier |
|---|---|
| probe `assert Mirror(s, m)[k] == s[Round(m - k, \|s\|)];` | ✓ known |
| probe `assert Mirror(s, m)[Round(k + e, \|s\|)] == s[Round(m - Round(k + e, \|s\|), \|s\|)];` | ✓ known |
| probe `assert Mirror(s, m)[Round(k + e, \|s\|)] == s[Round(Round(m - k, \|s\|) - e, \|s\|)];` | ✗ unknown |
| probe `assert Round(m - Round(k + e, \|s\|), \|s\|) == Round(Round(m - k, \|s\|) - e, \|s\|);` | ✓ known |
| off R1 `R1_index(k, e, m, \|s\|);` | ✗ postcondition `ensures Mirror(s, m)[Round(k + e, \|s\|)] == s[Round(Round(m - k, \|s\|) - e, \|s\|)]` |

### A sum of reads

**R2 · one lemma call per term** changes the **context**. `Sides` adds two reads, and `R1_read` speaks
about one offset at a time, so it is called once for each offset. The two sides may add the terms
in a different order; that needs no step. Placeholders: `s`, `m`, `k` as in R1; `Sides(s, k)` is the
weight of the two beads next to bead `k`.

| Experiment | Verifier |
|---|---|
| probe `assert Sides(Mirror(s, m), k) == Sides(s, Round(m - k, \|s\|));` | ✗ unknown |
| off R2 `R1_read(s, m, k, -1);` | ✗ postcondition `ensures Sides(Mirror(s, m), k) == Sides(s, Round(m - k, \|s\|))` |
| off R2 `R1_read(s, m, k, 1);` | ✗ postcondition `ensures Sides(Mirror(s, m), k) == Sides(s, Round(m - k, \|s\|))` |

### From cells to the whole grid

**R3 · equality of sequences of sequences** changes the **goal**. `s == t` on sequences is proved
element by element. When the elements are sequences again, each pair of rows would need an
element-by-element comparison of its own. The verifier does that for a row you name, not for all
rows at once. A `forall` statement names an arbitrary row: `a[i] == b[i]` is an equality of simple
sequences, proved with an empty body, and all rows equal gives `a == b`. Placeholders:
`a b: seq<seq<int>>` with the same number of rows and `n` entries in every row (`Tray`).

| Experiment | Verifier |
|---|---|
| probe `assert \|a\| > 0 ==> a[0][0] == b[0][0];` | ✓ known |
| probe `assert \|a\| > 0 ==> a[0] == b[0];` | ✓ known |
| probe `assert a == b;` | ✗ unknown |
| off R3 `forall i \| 0 <= i < \|a\| ensures a[i] == b[i] { }` | ✗ postcondition `ensures a == b` |

**R4 · `forall i | R(i) ensures Q(i) { L(i); }`** changes the **context**. The body proves `Q(i)` for
one arbitrary `i`, here by a lemma call; afterwards `Q(i)` is known for every `i` with `R(i)`.
Placeholders: `ws: seq<string>` a list of words; `Echo(w)` is `w` with every letter written twice,
and `R4_one` says that doubles its length.

| Experiment | Verifier |
|---|---|
| probe `assert \|ws\| > 0 ==> \|Echo(ws[0])\| == 2 * \|ws[0]\|;` | ✗ unknown |
| off R4 `R4_one(ws[i]);` | ✗ forall postcondition `forall i \| 0 <= i < \|ws\| ensures \|Echo(ws[i])\| == 2 * \|ws[i]\| {` |

### Worked combination

**W1 · R2 + R3 + R4:** on a tray `a` of necklaces, "every bead gets the weight of its two neighbours"
(`Glow`) and "turn every necklace over" (`MirrorAll`) can be done in either order. The outer `forall`
names a necklace (R3), the inner one a bead (R4), and the innermost body calls the lemma about one
bead (R2). `x` and `y` are short names for the two sides. The definitions of `Glow` and `MirrorAll`
unfold at a given necklace and bead with no step.

| Experiment | Verifier |
|---|---|
| probe `assert x == y;` | ✗ unknown |
| probe `assert x[i][k] == Sides(Mirror(a[i], m), k);` | ✓ known |
| probe `assert y[i][k] == Sides(a[i], Round(m - k, n));` | ✓ known |
| off W1 `R2_sides(a[i], m, k);` | ✗ forall postcondition `forall k \| 0 <= k < n ensures x[i][k] == y[i][k] {` |

The exercise has the same levels. There rows and columns both wrap, a cell has 8 neighbours, and the
symmetry is a translation.

---

## Part 2 · `EquivariantGen`

Statement: moving the grid and then running `t` generations gives the same grid as running `t`
generations and then moving.

**R5 · induction on the number of rounds** changes the **context** twice. The state after `t` rounds is
one round applied to the state after `t - 1`. The recursive call gives the lemma's `ensures` for
`t - 1`, the induction hypothesis. The one-round lemma then handles the last round, and it must be
called on the state that this round is applied to, not on the start. (`R5_rounds` and the exercise's
lemma carry `{:induction false}`, which turns off Dafny's automatic induction; without the attribute
Dafny makes the recursive call by itself.) Placeholders: `w: string` the start word, `t: nat` the
number of rounds; `EchoN(w, t)` is `Echo` applied `t` times.

| Experiment | Verifier |
|---|---|
| probe `R4_one(w); assert \|EchoN(w, t)\| >= \|w\|;` | ✗ unknown |
| off R5 `R5_rounds(w, t - 1);` | ✗ postcondition `ensures \|EchoN(w, t)\| >= \|w\|` |
| off R5 `R4_one(EchoN(w, t - 1));` | ✗ postcondition `ensures \|EchoN(w, t)\| >= \|w\|` |

**W2 · R5 + W1:** a tray that looks the same turned over still does after `t` rounds of `Glow`. The
induction hypothesis speaks about `GlowN(a, n, t - 1)`, and `W1_tray` is called on that same tray.

| Experiment | Verifier |
|---|---|
| off W2 `W2_symmetric(a, n, m, t - 1);` | ✗ postcondition `ensures MirrorAll(GlowN(a, n, t), n, m) == GlowN(a, n, t)` |
| off W2 `W1_tray(GlowN(a, n, t - 1), n, m);` | ✗ postcondition `ensures MirrorAll(GlowN(a, n, t), n, m) == GlowN(a, n, t)` |

## Traps

- **`Shift` says where a cell reads, not where it goes.** The grid moves down by `dr`, so the cell at
  row `i` reads row `i - dr` of `g`. With the opposite sign in the lemma about the count, that
  lemma fails with the postcondition error and `Equivariant` with the forall error.
- **`At` wraps, `g[..][..]` does not.** Give `At` the neighbour's index as it is, up to one step
  outside (`At`'s `requires` allows `-1 .. h`). Every other index must be in range already, so the
  place that `(i, j)` reads has to be wrapped before an offset is added to it.
- **One `forall` over `i` and `j` is not enough.** It gives every cell equal, and the grids are still
  not known equal (R3). The error stays at `Equivariant`'s postcondition although every fact about
  cells is there.
- **Keep the `Wrap` facts out of `Equivariant`.** With the four facts about `Wrap` (rows and
  columns, one step each way) written directly into the innermost body of `Equivariant`, Dafny
  reports "Verification out of resource". The facts are right; there are too many sums, wraps and
  rows in one proof. Put a lemma in between: its caller sees only its `ensures`. One such lemma is
  enough. The same four `Wrap` facts prove the lemma about the count directly, with no lemma about
  `At`. The SKELETON has both because each proof is then small.
- **A `forall` over the offsets does not replace the eight calls.** `forall di, dj | … { L(.., di, dj); }`
  gives "Could not find a trigger for this quantifier", a warning that fails the checker, and the
  count is still not proved: the offsets occur only inside sums such as `i + di`, so the verifier
  has nothing to pick values by. Write the calls out.
- **`{:induction false}` on `EquivariantGen`.** Without it Dafny would supply the induction hypothesis
  by itself. With it, that is a call you write, under `if t > 0`.
- **"Could not be proved" does not mean false**, and neither does "out of resource". The verifier did
  not find a proof with what it knows. For a lemma of the exercise, look for the missing fact, not a
  bug in the statement. A lemma you stated yourself can also be wrong: check its signs and offsets.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two index computations give the same index | a lemma about integers only, body `{ }`, called at the place where the read happens | R1 |
| the value of `seq(n, i => e)` at an index | nothing: known | R1 |
| a fact about a sum of reads | one lemma call per term | R2 |
| `a == b` for sequences of sequences | `forall i \| 0 <= i < \|a\| ensures a[i] == b[i] { … }` | R3 |
| a lemma's fact at every index | `forall k \| 0 <= k < n ensures Q(k) { L(k); }` | R4 |
| two grids equal, from a lemma about one cell | the R4 `forall` inside the R3 `forall` | W1 |
| a fact after `t` rounds | `if t > 0 { Lemma(.., t - 1); OneRound(state after t - 1 rounds); }` | R5, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
