# H071 · Kogge-Stone adder at any width: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `Seq` with `s[i]`,
`s.len()`, `s.drop_first()`, `s.subrange(lo, hi)` and `s + t`, `if`/`else` in proofs. From M132:
induction by a `proof fn` that calls itself, `seq![x] + s` with `=~=`, `by (nonlinear_arith)`.
**New here:** sequences built level by level with `Seq::new`, induction on the level number,
reading `Seq::new` at an index, mentioning a call an unfolding produced, windows as subranges and
splitting them, `assert forall … implies … by { }` with a lemma called per index, and `=~=` for
sequences built by `Seq::new`.

**The model (this topic's convention).** A word of any width is a `Seq<bool>`, **least significant
bit first**. `val`, `b2n`, `pow2`, `full_add` and `ripple` are M132's: `ripple(a, b, cin)` is the
ripple-carry adder, n = `a.len()` full adders with each carry wired into the next. A **block** of
bit positions has a pair `GP { g, p }`: it **generates** (`g`) when it sends out a carry with
carry-in false, and **propagates** (`p`) when a carry-in passes through it. One position i has
`g = a[i] && b[i]`, `p = a[i] ^ b[i]` (`^` on `bool` is xor): `pg(a, b)` lists these.
`comb(hi, lo)` is the pair of block `lo` with block `hi` just above it: `hi` generates, or `hi`
propagates what `lo` generates. A carry-lookahead adder computes the carry into bit i as the `g` of
the block of positions `0 .. i - 1`. The **Kogge-Stone network** computes all those blocks at once
in about log2 n levels: `ks(x, k)` is the network after k levels, where level k combines each node
i with node i - 2^(k-1), when there is one. `ks_carry(a, b, levels, i)` reads the carry into bit i
off node i - 1, and `ks_sum` xors it into the sum bit. The **sequential scan** `scan(x, acc)` computes
the same prefixes one at a time: it keeps a running pair, `acc` at first, and puts `x[0]`, `x[1]`, …
above it. The network may regroup the pairs because `comb` is **associative**; the spec states that as
`comb_assoc`, a frozen check whose empty body verifies. You prove two theorems, each for enough levels
(2^levels >= the number of nodes). `ks_is_scan`: the network computes the same prefixes as the scan
started at the empty block's pair. `ks_adder_correct`: the network's sum is the ripple adder's sum, and
it adds: `val(sum) + b2n(carry out) * 2^n == val(a) + val(b)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H071` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: an induction call (R1), an `=~=` (R2, R5, R7), a mention (R3), a length (R4) |
| assertion failed (on an `assert forall … implies … by { }`) | for an arbitrary index, the block does not prove the conclusion | a lemma call at that index inside the block (R6), or an `=~=` there (W2) |
| assertion failed (on a plain `assert(F);`) | `F` is not known at that point | the step that supplies it |
| the length clause fails together with the forall | nothing is known about the tail: the induction call is missing, or made with the wrong carry or flag | call the lemma on the tails with the value the recursion passes on (W2) |
| could not prove termination | a recursive call's argument is not shown to be smaller | call it at `(k - 1) as nat` (or on `s.drop_first()`) inside `if k > 0` (or `if s.len() > 0`) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. A GP equality splits into its `.g` and `.p` fields |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `x as nat` as `clip(nat, x)`, `s + t` as `s.add(t)`, `s[i]` as
`s.index(i)`, and `old(x)` for a parameter `x` (a proof fn's parameters never change, so `old(x)` is
just `x`).

---

## Part 1 · `ks_is_scan`

Statement: for a sequence `x` of pairs and a level count `levels` with `pow2(levels) >= x.len()`,
`ks(x, levels) == scan(x, GP { g: false, p: true })`: node by node, the network's output is the
sequential scan's. Three milestones carry the work: `fold_concat` (the carry-lookahead merge rule),
`ks_span` (the span invariant) and `scan_window` (node `i` of the scan started at `acc` is the window
`[0, i + 1)` with `acc` below it). `ks_len` (levels keep the length) is given with its proof, which is
R1's; `ks_span` is an induction on `k` too. A given helper names blocks:
`fold_comb(s)` is the pair of the block `s` (`s[0]` lowest; the empty block has `g = false`,
`p = true`), so the window `[lo, hi)` of `x` is `fold_comb(x.subrange(lo, hi))`.

### Induction on the level number

**R1 · a `proof fn` that calls itself at `(k - 1) as nat`** is an induction on the level number
`k`. A level built on the previous one, `lift(x, k)` here and `ks(x, k)` in the exercise, unfolds
one level by itself, to a `Seq::new` whose length is the previous level's. The call changes the
**context**: it adds that length (the hypothesis). `decreases k` makes the call's argument smaller,
which `if k > 0` gives. Placeholders: the guide's `lift(x, k)`, which adds 1 to every node at each
level.

| Experiment | Verifier |
|---|---|
| probe `assert(lift(x, k).len() == lift(x, (k - 1) as nat).len());` | ✓ known |
| off R1 `r1_lift_len(x, (k - 1) as nat);` | ✗ postcondition `lift(x, k).len() == x.len()` |

The probe shows what the unfolding gives: one level's length in terms of the next. Only the
induction reaches `x.len()`.

### The merge rule: a fold over a concatenation

**R2 · `assert((s + t).drop_first() =~= s.drop_first() + t);`** changes the **context**. A fold that
peels off the first element (`any` here, `fold_comb` in the exercise) unfolds on `s + t` to
something about `(s + t).drop_first()`. The verifier does not see by itself that this is
`s.drop_first() + t`. `=~=` compares the two element by element, and then the hypothesis for
`s.drop_first()` applies. The base case (`s` empty) needs nothing. Placeholders: the guide's
`any(s)`, "some bit of `s` is true", and the fact `any(s + t) == (any(s) || any(t))`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_any_concat(s.drop_first(), t);` | ✗ postcondition `any(s + t) == (any(s) \|\| any(t))` |
| off R2 `assert((s + t).drop_first() =~= s.drop_first() + t);` | ✗ postcondition `any(s + t) == (any(s) \|\| any(t))` |

In the exercise the same two lines prove `fold_concat`. `comb` is associative and the verifier
regroups `comb(comb(u, v), w)` into `comb(u, comb(v, w))` by itself, as in the
frozen check `comb_assoc`, so no call is needed: only the shape of the induction.

### A window of one position

**R3 · `assert(!any(w.drop_first()));`** (mentioning a call) changes the **context**. `any(w)`
unfolds one level by itself, to `w[0] || any(w.drop_first())`. The new call `any(w.drop_first())`
stays folded until a line mentions it, even when `w.drop_first()` is known to be empty. Once
mentioned, it unfolds too. Any assert about the call that is not trivially true mentions it.
Placeholders: `x: Seq<bool>`, `0 <= i < x.len()`, and the one-position window
`w = x.subrange(i, i + 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert(x.subrange(i, i + 1)[0] == x[i]);` | ✓ known |
| probe `assert(x.subrange(i, i + 1).drop_first().len() == 0);` | ✓ known |
| off R3 `assert(!any(x.subrange(i, i + 1).drop_first()));` | ✗ postcondition `any(x.subrange(i, i + 1)) == x[i]` · ✘ `old(x).index(old(i))` |

Both probes hold, and the postcondition still fails without the step: the length 0 is known, but
nothing has unfolded the call on the empty rest. `ks_span`'s base case (`k == 0`, a window of one
node) is this situation with `fold_comb`, whose empty block is `GP { g: false, p: true }`. So is node 0
in `scan_window`.

### Reading a level built by `Seq::new`

**R4 · reading `Seq::new(m, f)` at `i`** gives `f(i)` only where `0 <= i < m` is known. Node `i` of
`lift(x, k)` is read from a `Seq::new` of length `lift(x, k - 1).len()`, so the length lemma (R1) at
`k - 1` changes the **context** first. Then the unfolding reaches node `i` of level `k - 1`, and the
hypothesis at the same `i` finishes. Placeholders: `x: Seq<int>`, `k: nat`, `0 <= i < x.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(lift(x, k)[i] == lift(x, (k - 1) as nat)[i] + 1);` | ✗ unknown |
| off R4 `r1_lift_len(x, (k - 1) as nat);` | ✗ postcondition `lift(x, k)[i] == x[i] + k` |
| off R4 `r4_lift_at(x, (k - 1) as nat, i);` | ✗ postcondition `lift(x, k)[i] == x[i] + k` |

The probe sits above the length call, where it fails: without the length, even one level of
unfolding is out of reach. In the exercise `ks_len` plays the part of `r1_lift_len`.

### Splitting a window

**R5 · `assert(x.subrange(lo, hi) =~= x.subrange(lo, mid) + x.subrange(mid, hi));`** changes the
**context**. To use a concatenation lemma (R2) on a window, call it on the two pieces and say that
the window **is** their concatenation. The lemma's `ensures` speak of `any(piece1 + piece2)`, and
without the `=~=` the verifier does not match that to `any(x.subrange(lo, hi))`. Placeholders:
`x: Seq<bool>`, `0 <= lo <= mid <= hi <= x.len()`.

| Experiment | Verifier |
|---|---|
| off R5 `r2_any_concat(x.subrange(lo, mid), x.subrange(mid, hi));` | ✗ postcondition `any(x.subrange(lo, hi)) == (any(x.subrange(lo, mid)) \|\| any(x.subrange(mid, hi)))` |
| off R5 `assert(x.subrange(lo, hi) =~= x.subrange(lo, mid) + x.subrange(mid, hi));` | ✗ postcondition `any(x.subrange(lo, hi)) == (any(x.subrange(lo, mid)) \|\| any(x.subrange(mid, hi)))` |

In `ks_span`'s step the two windows that node `i` combines meet at one position: split the
level-k window there.

### Per index, then the whole sequence

**R6 · `assert forall|i: int| 0 <= i < m implies P(i) by { lemma(i); }`** changes the **context**: it
proves `P(i)` for an arbitrary `i`, with a lemma called **at that `i`** inside the block, and then
the `forall` is known. Two sequences with the same length and equal entries are equal, and an
`ensures s == t` written directly is checked entry by entry. But a fact about a function of them
(`total(..)` here, `val(..)` in the exercise) needs the equality asserted with `=~=` first.
Placeholders: the guide's `total(s)`, the sum of the entries, and
`Seq::new(x.len(), |i: int| x[i] + k)`.

| Experiment | Verifier |
|---|---|
| off R6 `r1_lift_len(x, k);` | ✗ assertion `assert forall\|i: int\| 0 <= i < x.len() implies lift(x, k)[i] == x[i] + k by {` · ✗ assertion `assert(lift(x, k) =~= Seq::new(x.len(), \|i: int\| x[i] + k));` |
| off R6 `r4_lift_at(x, k, i);` | ✗ assertion `assert forall\|i: int\| 0 <= i < x.len() implies lift(x, k)[i] == x[i] + k by {` |
| off R6 `assert(lift(x, k) =~= Seq::new(x.len(), \|i: int\| x[i] + k));` | ✗ postcondition `total(lift(x, k)) == total(Seq::new(x.len(), \|i: int\| x[i] + k))` |

Without the length, both the `assert forall` (R4: no index of `lift(x, k)` can be read) and the
`=~=` (the lengths) fail.

In `ks_is_scan` the lemma called at `i` is `ks_span`. There the `ensures` is the equality of the two
sequences itself, so the lengths and the `forall` are enough: no `=~=` line.

## Part 2 · `ks_adder_correct`

Statement: for bit sequences `a`, `b` of the same length n and a level count `levels` with
`pow2(levels) >= n`, the Kogge-Stone sum `ks_sum(a, b, levels)` equals the ripple adder's sum
`ripple(a, b, false).0`, and its value plus the carry out times 2^n is `val(a) + val(b)`. It uses
`ks_span` again and two more milestones: `ripple_lookahead` (ripple carries are lookahead carries) and
`ripple_value` (M132's theorem). The given helper `lookahead(s, cin)` is the carry out of the block
`s` for carry-in `cin`.

### `=~=` for sequences built by `Seq::new`

**R7 · `assert(neg(s).drop_first() =~= neg(s.drop_first()));`** changes the **context**. A sequence
built by `Seq::new` (`neg` here, `pg` in the exercise) gives two different terms for "built from the
tail" and "the tail of what was built". The verifier treats them as unrelated until `=~=` compares
them element by element. Then the unfolding of `any` on `neg(s)` reaches `any(neg(s.drop_first()))`.
Placeholders: the guide's `neg(s)`, every bit negated, with `s.len() > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(neg(s)[0] == !s[0]);` | ✓ known |
| off R7 `assert(neg(s).drop_first() =~= neg(s.drop_first()));` | ✗ postcondition `any(neg(s)) == (!s[0] \|\| any(neg(s.drop_first())))` |

## Worked combinations for both parts

**W1 · R1 + R4, with offsets that double:** after `k` levels, node `i` of `width(n, k)` has gathered
`min(i + 1, 2^k)` nodes. An induction on `k`. `width`'s length comes first (R1's shape, `w1_len`),
so node `i` of level `k - 1` can be read (R4). Where node `i` combines two nodes of level `k - 1`
(`i >= d` with `d = p2((k - 1) as nat)`), the hypothesis is needed at `i` **and** at `i - d`.
`p2(k) == 2 * p2(k - 1)` is known by itself. This is the counting shadow of the span invariant: it
says how many nodes each window holds, not what they combine to.

| Experiment | Verifier |
|---|---|
| off W1 `w1_len(n, (k - 1) as nat);` | ✗ postcondition `width(n, k).len() == n` |
| probe `assert(p2(k) == 2 * d);` | ✓ known |
| off W1 `w1_len(n, k1);` | ✗ postcondition `width(n, k)[i] == if i + 1 <= p2(k) { i + 1 } else { p2(k) as int }` |
| off W1 `w1_width(n, k1, i);` | ✗ postcondition `width(n, k)[i] == if i + 1 <= p2(k) { i + 1 } else { p2(k) as int }` |
| off W1 `w1_width(n, k1, i - d);` | ✗ postcondition `width(n, k)[i] == if i + 1 <= p2(k) { i + 1 } else { p2(k) as int }` |

`ks_span` is W1's induction with a window in place of a count: in its step the two windows of level
`k - 1` are merged with R5 and `fold_concat`.

**W2 · R6 + R2's idea on windows:** bit `i` of `seen(s, f)` is `f || any(s.subrange(0, i))`. An
induction on `s` in which the flag changes: `seen` passes `f || s[0]` to the tail, so the hypothesis
is called with **that** flag. The bit clause is a `forall`, proved per bit (R6). For `i > 0`, bit
`i` is the tail's bit `i - 1`, and the window `[0, i)` of `s` without its first element is the
window `[0, i - 1)` of the tail: say so with `=~=`.

| Experiment | Verifier |
|---|---|
| off W2 `w2_seen(s.drop_first(), f \|\| s[0]);` | ✗ postcondition `seen(s, f).len() == s.len()` · ✗ assertion `assert forall\|i: int\| 0 <= i < s.len() implies` |
| off W2 `assert(s.subrange(0, i).drop_first() =~= s.drop_first().subrange(0, i - 1));` | ✗ assertion `assert forall\|i: int\| 0 <= i < s.len() implies` |

Calling the hypothesis with the old flag `f` gives the same two errors as leaving the call out.
`scan_window` is W2's shape: `scan` passes the new running pair `comb(x[0], acc)` to the tail as `seen`
passes its flag, and since its windows end at `i + 1`, node 0 needs R3.
`ripple_lookahead` is W2's shape too: `ripple` passes bit 0's carry to the tails as `seen` passes its
flag, and the window of the tails also needs R7, because `pg` is built by `Seq::new`.

The exercise, bottom-up: the given `ks_len` is R1; `fold_concat` is R2; `ks_span` is W1 with R3 in the base
and R5 in the step; `scan_window` is W2 with R3 at node 0; `ks_is_scan` is R6; `ripple_lookahead` is W2
with R7; `ripple_value` is M132's proof; and
`ks_adder_correct` is R6 twice over (per bit, then `=~=` for the value clause), plus one `=~=` that
turns the window of node `a.len() - 1` into the whole word.

## Traps

- **The span lemma is about the whole pair, not only `g`.** Level k reads both fields of the
  nodes of level k - 1: a statement about `.g` alone is not an induction hypothesis that carries.
  When it fails, the ✔/✘ tree splits the GP equality into `.g` and `.p`.
- **Node i combines two nodes only where `i >= d`.** Below `d` the node is kept, and its window
  already starts at 0. Call the second hypothesis (at `i - d`) only in the branch `i >= d`; there
  `i - d` is a valid index.
- **Window starts are clipped at 0.** The window of node i after k levels starts at
  `i + 1 - pow2(k)`, or at 0 when that is negative. In `ks_span`'s statement this is an `if`
  inside the `ensures`; its then-branch is an `int`, so the bare `0` is an `int` too (the given
  `0int` is optional here: measured, `{ 0 }` verifies the same).
- **The hypothesis call takes the new carry.** `ripple` passes bit 0's carry,
  `full_add(a[0], b[0], cin).1`, to the tails, so `ripple_lookahead` must be called on the tails
  with that carry. With `cin` there, the length clause fails and so does the `assert forall`
  (measured; W2 shows the same with `seen`'s flag). `scan_window` is the same with the running pair
  (measured): call it on the tail with `comb(x[0], acc)`, not `acc`.
- **The ensures' `==` between sequences is checked entry by entry, but `val(s) == val(t)` is
  not.** In `ks_adder_correct`, the value clause fails until `ks_sum(a, b, levels) =~=
  ripple(a, b, false).0` is asserted, even though the first clause (the same equality) is proved
  (R6).
- **The whole word is a window too.** `ks_span` at node `a.len() - 1` gives
  `fold_comb(x.subrange(0, n))`, while `ripple_lookahead`'s carry out speaks of `fold_comb(x)`.
  `x.subrange(0, n) =~= x` joins them (as in M037's guide, W1). With `n == 0` there is no node to
  read, and the carry out is `false` on both sides with no help.
- **`a.len()` is a `nat` in spec code,** and `subrange` takes `int`: `let n = a.len() as int;`
  before writing `x.subrange(0, n)` (otherwise E0308 "mismatched types").
- **`ripple_value` is M132's `ripple_correct`.** With the step first (`if a.len() > 0 { … }`, with or
  without an empty `else {}`) its base case fails; keep M132's shape, base case first (M132's Traps).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a level number | `decreases k` and, inside `if k > 0`, `lemma(x, (k - 1) as nat);` | R1 |
| unfold a first-element fold on a concatenation | `assert((s + t).drop_first() =~= s.drop_first() + t);` | R2 |
| unfold the call an unfolding produced | an assert that mentions it: `assert(!f(w.drop_first()));` | R3 |
| read node `i` of a level built by `Seq::new` | the length lemma at the previous level first: `len_lemma(x, (k - 1) as nat);` | R4 |
| use a concatenation lemma on a window | `concat_lemma(x.subrange(lo, mid), x.subrange(mid, hi)); assert(x.subrange(lo, hi) =~= x.subrange(lo, mid) + x.subrange(mid, hi));` | R5 |
| a fact for every index, from a lemma per index | `assert forall\|i: int\| 0 <= i < m implies P(i) by { lemma(i); }` | R6 |
| two sequences equal inside a function | `assert(s =~= t);` after the per-index facts | R6 |
| "built from the tail" vs "the tail of what was built" | `assert(g(s).drop_first() =~= g(s.drop_first()));` | R7 |
| the hypothesis at two nodes of the previous level | `lemma(x, k1, i); if i >= d { lemma(x, k1, i - d); }` | W1 |
| the window `[0, i)` without its first element | `assert(s.subrange(0, i).drop_first() =~= s.drop_first().subrange(0, i - 1));` | W2 |
| the whole sequence as a window | `assert(s.subrange(0, s.len() as int) =~= s);` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
