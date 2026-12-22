# M255 · Bitmap agrees with block lists: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `forall` and `exists` in specifications,
maps (`k in m`, `m[k]`, `m[k := v]`), sequences (`x in s`, `s + [x]`, `s[i]`), datatypes and
`assert`. **New here:** proving that an operation keeps a quantified invariant: a bridge `forall`
statement that states the new state through the old one, a witness for an `exists` goal, putting a
term into the proof so that a quantified fact fires, and a `forall` statement with a range and a
body.

**The model.** `type Ino = nat` (an inode number) and `const NB: nat := 16` (blocks are numbered
`0 .. NB - 1`). A state `S(blocks, bm)` has `blocks: map<Ino, seq<nat>>`, the list of blocks each
inode uses, in file order (ext2's block pointers), and `bm: seq<bool>`, the block bitmap: `bm[b]`
means block `b` is allocated. `Owner(s, i, b)` says inode `i` lists block `b`. `Consistent(s)`
is what fsck (the file-system consistency checker) checks, five facts: `|bm| == NB`; every listed block is `< NB`; `bm[b]` holds exactly
when some inode owns `b` (an `exists` on one side of `<==>`); no block has two owners; no inode
lists a block twice. `AppendBlock(s, i, b)` adds the free block `b` at the end of `i`'s list and
sets `bm[b]`. `Truncate(s, i)` empties `i`'s list; its new bitmap, `seq(NB, b … => s.bm[b] &&
b !in s.blocks[i])`, is the old one with the bits of `i`'s blocks cleared. `Owner` is a plain
`predicate`, `Consistent` a `ghost predicate` (its quantifiers range over all `nat`s, so only
specifications and proofs may use it).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M255` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, + "this proposition could not be proved" at one line of `Consistent`) | at the end of the lemma the known facts do not give that conjunct of the invariant for the new state | the bridge (R1), a witness (R2), or a `forall` statement that supplies the missing terms (R3, R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary pair | a step in the body (R4), the bridge above it (R1), or an `ensures` that mentions the terms a quantifier needs (R3) |
| assertion might not hold | the asserted fact is not known at that point | for an asserted `exists`: assert the witness instead (R2) |

---

## Part 1 · `AppendKeeps`

Statement: if `s` is consistent, `i` is an inode and `b` a free block (`b < NB`, `!s.bm[b]`), then
`AppendBlock(s, i, b)` is consistent. All five conjuncts of `Consistent` must be shown for the new
state `t`. Each is a quantifier over `Owner(t, …)` terms; what you know, `Consistent(s)`, is about
`Owner(s, …)` terms. The SKELETON has four steps: name the new state `t`; link the two (R1); prove
"no repeats" for `i`'s new list with a `forall` statement whose body puts in a term the verifier
cannot invent (R4 with R3); and give a witness for the bit just set (R2).

### The bridge

**R1 · a bridge `forall x, y ensures P(t, x, y) <==> … { }`** changes the **context**. A
`forall` statement proves its `ensures` for arbitrary `x, y`; here the empty body is enough,
because for one `x, y` the verifier unfolds the predicate and the map update by itself. Afterwards
the quantified fact is known. Why it is needed: a quantified fact such as `Tidy(r)` (the guide's
invariant) or `Consistent(s)` is used only at terms already in the proof that match its trigger
(the term pattern, chosen from the quantifier's body, that the verifier waits to see before it
uses the fact for those arguments), here `Hung(r, …)` or `Owner(s, …)`. A goal about the new state mentions only `Hung(t, …)`, which
unfolds to map facts and never produces a `Hung(r, …)` term, so the old invariant is never used.
The bridge states the new predicate through the old one: every `Hung(t, m, x)` now brings in
`Hung(r, m, x)`, and the old invariant fires. Placeholders: the cloakroom `r: Room` (`on` maps each
coat to its hook, `taken[h]` is hook `h`'s lamp), `Hang(r, k, h)` (coat `k` goes on hook `h` and
`h`'s lamp is lit), the new room `t`.

| Experiment | Verifier |
|---|---|
| probe `assert forall m: Coat, x: nat :: Hung(t, m, x) && m != k ==> x < HOOKS;` | ✗ unknown |
| off R1 `forall m: Coat, x: nat ensures Hung(t, m, x) <==> (Hung(r, m, x) && m != k) \|\| (m == k && x == h) { }` | ✗ postcondition `ensures forall m: Coat, x: nat :: Hung(Hang(r, k, h), m, x) ==> x < HOOKS` |

The probe sits before the bridge: for a coat other than `k`, the new hook is the old hook, but
without the bridge the verifier does not connect it to `Tidy(r)`'s "every coat is on a real hook".

In the exercise the bridge for `AppendBlock` says: `j` owns `c` in `t` when `j` owned `c` in `s`,
or `j` is `i` and `c` is `b`. With it, "every listed block is `< NB`" and "no block has two
owners" need nothing more (`b` had no owner: its bit was clear).

### A witness for the bit just set

**R2 · a witness `assert P(t);` before an `exists` goal** changes the **context**. The verifier
never invents a witness: to prove `exists m :: Hung(t, m, h)` it tries only terms already in the
proof. Asserting `Hung(t, k, h)` for the coat `k` that is really there puts the term in, and the
`exists` follows. Asserting the `exists` itself does not help: it is the same goal, with no
witness. Placeholders: `Hang(r, k, h)`, the coat `k` and hook `h`.

| Experiment | Verifier |
|---|---|
| off R2 `assert Hung(Hang(r, k, h), k, h);` | ✗ postcondition `ensures exists m: Coat :: Hung(Hang(r, k, h), m, h)` |

In the exercise: after `AppendBlock`, `t.bm[b]` is set, so the bitmap conjunct needs
`exists j :: Owner(t, j, b)`, and `i` is the witness.

### Putting a term into the proof

**R3 · mentioning a term so that a quantified fact fires** changes the **context**. Tidy's "no two
coats share a hook" is `forall k, m, h :: Hung(r, k, h) && Hung(r, m, h) ==> k == m`. Its trigger
is the pair of terms: the verifier uses it only when both `Hung(r, k, h)` and `Hung(r, m, h)`, for
the same `h`, are in the proof. In the guide's lemma the goal `!Hung(r, m, r.on[k])` brings one;
asserting `Hung(r, k, r.on[k])` (true because `k in r.on`) brings the other, and the fact fires:
two coats on one hook are the same coat. The same goes for a one-term trigger: from `!s.bm[b]` and
the bitmap conjunct the verifier knows "no inode owns `b`", but it uses that only at a term
`Owner(s, j, b)` it sees. Placeholders: `r: Room` with `Tidy(r)`, two different coats `k`, `m`.

| Experiment | Verifier |
|---|---|
| off R3 `assert Hung(r, k, r.on[k]);` | ✗ postcondition `ensures !Hung(r, m, r.on[k])` |

The term must be literally there. Stating a fact through its definition (`c !in s.blocks[i]`
instead of `!Owner(s, i, c)`) gives the verifier a different term, and the quantifier does not fire.

### A forall statement with a body

**R4 · `forall x, y | R(x, y) ensures Q(x, y) { step }`** changes the **context**. The body proves
`Q` for one arbitrary pair that satisfies the range `R`, so it may use a step that mentions `x`
and `y`, such as an R3 assert; afterwards `forall x, y :: R(x, y) ==> Q(x, y)` is known. A
quantifier in an `ensures` has no place for such a step. Here: the coats in a queue `q`, with no
coat twice, hang on different hooks (R3's step, for the pair `q[n]`, `q[p]`). Placeholders:
`r: Room` with `Tidy(r)`, a queue `q: seq<Coat>` of hung coats with no repeats.

| Experiment | Verifier |
|---|---|
| probe `assert r.on[q[n]] != r.on[q[p]];` | ✗ unknown |
| off R4 `assert Hung(r, q[n], r.on[q[n]]) && Hung(r, q[p], r.on[q[p]]);` | ✗ forall postcondition `forall n: nat, p: nat \| n < p < \|q\| ensures r.on[q[n]] != r.on[q[p]] {` |

The probe sits first in the body: for the arbitrary pair, the goal is not known until the step.

In the exercise, "no inode lists a block twice" for `i`'s new list is a `forall` statement over the
positions `k < l` of `t.blocks[i]`. Its body asserts that the block at position `k` was already
`i`'s in `s` (R3): an owned block's bit is set and `b`'s bit is clear, so the block at `k` is not
`b`, the new last entry. Two earlier positions differ because they did in `s`.

## Part 2 · `TruncateKeeps`

Statement: if `s` is consistent and `i` is an inode, `Truncate(s, i)` is consistent. The new
bitmap clears the bits of `i`'s blocks. The hard conjunct is the bitmap one, in the direction "bit
clear ⟹ nobody owns the block": a block of `i`'s has its bit cleared, so no other inode may own it.
That is the disjointness argument: in `s` no block has two owners.

The proof reuses the entries of Part 1: the bridge (R1: `j` owns `c` in `t` exactly when `j` owned
`c` in `s` and `j` is not `i`), then a `forall` statement (R4) over the pairs `(j, c)` with `j`
owning `c` in `t`, ensuring that `i` did not own `c` in `s`. The body can stay empty: the range
(through the bridge) brings `Owner(s, j, c)` and the `ensures` brings `Owner(s, i, c)`, the two
terms "no two owners" needs (R3).

### Worked combination

**W1 · R1 + R2 + R3 inside an R4 range:** `Move(r, k, h)` (coat `k` moves from its hook to the free
hook `h`) keeps `Tidy`. One operation both lights a lamp and puts one out, so it needs every entry:
the bridge (R1), a witness for the lamp just lit (R2), and, for the lamp just put out, a `forall`
statement saying no other coat hangs on `k`'s old hook, with the R3 step in its body.

| Experiment | Verifier |
|---|---|
| off W1 `forall m: Coat, x: nat ensures Hung(t, m, x) <==> (Hung(r, m, x) && m != k) \|\| (m == k && x == h) { }` | ✗ postcondition `&& (forall k: Coat, h: nat :: Hung(r, k, h) ==> h < HOOKS)` · ✗ postcondition `&& (forall h: nat :: h < HOOKS ==> (r.taken[h] <==> exists k: Coat :: Hung(r, k, h)))` · ✗ postcondition `&& (forall k: Coat, m: Coat, h: nat :: Hung(r, k, h) && Hung(r, m, h) ==> k == m)` |
| off W1 `assert Hung(t, k, h);` | ✗ postcondition `&& (forall h: nat :: h < HOOKS ==> (r.taken[h] <==> exists k: Coat :: Hung(r, k, h)))` |
| off W1 `assert Hung(r, k, r.on[k]);` | ✗ forall postcondition `forall m: Coat \| m in t.on && m != k ensures !Hung(r, m, r.on[k]) {` |

Without the bridge, three of Tidy's lines fail for the new room, the way three of `Consistent`'s
lines fail in the exercise. The exercise splits W1's work in two: `AppendBlock` only sets a bit
(bridge and witness, plus the no-repeats `forall`), and `Truncate` only clears bits (bridge and
disjointness, for many blocks at once and with no step in the body).

## Traps

- **Without the bridge, nothing about the old state is used.** The errors look like the invariant
  is wrong for the new state ("this proposition could not be proved" on three lines of
  `Consistent`), but the missing piece is the link from `Owner(t, …)` to `Owner(s, …)` (R1).
- **Asserting the `exists` does not prove it.** `assert exists j: Ino :: Owner(t, j, b);` fails
  with "assertion might not hold": the verifier still has no witness. Assert `Owner(t, i, b)` (R2).
- **The term matters, not just the fact.** In `TruncateKeeps`, ensuring `c !in s.blocks[i]` is the
  same fact as `!Owner(s, i, c)` (with `i in s.blocks`), but it fails ("possible violation of
  postcondition of forall statement"): only an `Owner` term makes "no two owners" fire (R3).
- **A `forall` statement with an empty body is not always enough.** The no-repeats `forall` in
  `AppendKeeps` needs its body step; without it, "possible violation of postcondition of forall
  statement" (R4).
- **Proving the bitmap line head-on does not work.** A `forall c: nat | c < NB ensures t.bm[c] <==>
  exists j: Ino :: Owner(t, j, c) { }` in `TruncateKeeps`, with no disjointness `forall`, fails
  the same way: the `exists` side still lacks the second `Owner` term.
- **Give every bound variable a type**, as the spec does. In `forall k, l | k < l <
  |t.blocks[i]| …` Dafny infers `int` for the positions, so `t.blocks[i][k]` gives "index out of
  range" (k may be negative). Write `forall k: nat, l: nat | …`. (Variables passed to `Owner`
  get their type from it, but writing it costs nothing.)
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing term, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a name for the new state | `var t := AppendBlock(s, i, b);` | |
| link the new state's predicate to the old one's | `forall j, x ensures P(t, j, x) <==> (… P(s, j, x) …) { }` | R1 |
| prove `exists x :: P(x)` | `assert P(w);` for a concrete `w`, then the `exists` follows | R2 |
| make a quantified fact fire at a term | mention the term: `assert Owner(s, i, x);`, or put it in an `ensures` | R3 |
| a fact with a two-term trigger | both terms, with the same shared argument, in the proof | R3 |
| prove `forall x :: R(x) ==> Q(x)` with a step per `x` | `forall x \| R(x) ensures Q(x) { step }` | R4 |
| disjointness: what another owner holds now was not `i`'s before | `forall j, x \| P(t, j, x) ensures !P(s, i, x) { }` | R4, R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
