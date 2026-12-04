# M129 · Run-length encoding: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation, `u8`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, `proof fn`, `=~=`
on sequences. **New here:** a `Vec` of pairs, `Seq::new(n, |_k: int| x)` as "n copies of x", the
unfolding step for a last-element spec fn on `s.push(x)`, an early return before reading `v[0]`, a
`u8` counter capped at 255, a boundary invariant between the last pushed entry and a pending
value, the invariant "closed part, then pending part, is the scanned prefix", and the step
"the scanned prefix grows by `v[i]`" that keeps it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M129` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that carries the fact (R6, the counts invariant), or the unfolding step before the last push (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the unfolding step before a push (R3), or a stronger invariant (R6) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values, or return early on the empty case (R4) |
| precondition not satisfied (at `v[0]`) | the verifier does not know `0 < v.len()` there | return early on the empty case (R4) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a cap in the branch condition (R5) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `s =~= t` followed by `datatype is opaque here` in the tree | a failed `==` between sequences, compared element by element; the tree cannot split it further | find the missing fact: usually the R3 step |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and
`r[k].0` as `r.view().index(k).0`. For a `&mut` parameter `w`, `old(w)` in an `ensures` is `w`
at the start of the function and `final(w)` is `w` when it returns, so `final(w)@` is the
sequence after the call. A bound like
`0 <= k < r.len()` shows up after renaming as `let tmp%% = 0 in let tmp%% = k in … tmp%% <= tmp%% &&
tmp%% < tmp%%`: read it as `0 <= k < r.len()`.

---

## Part 1 · `rle_encode`

Statement: return a `Vec<(u8, u8)>` `r` of pairs `(count, byte)` such that `rle_decode(r@) == v@`,
where `rle_decode` turns each pair into `count` copies of `byte` and concatenates them in order
(defined by peeling off the last pair). Every count is at least 1, and runs are maximal: adjacent
pairs `r[k]`, `r[k + 1]` carry the same byte only when `r[k].0 == 255`, the largest `u8`. So a
run of 300 equal bytes `b` is `(255, b), (45, b)`, and `(1, b)` for every byte fails the third
clause.

### Pairs and repeats

**R1 · a `Vec` of pairs, `w.push((a, b))`** changes the **context** like any push: `w@` is the
old `w@` with the pair appended. In spec code `w[k].0` and `w[k].1` read the two halves of entry
`k`. Placeholders: `w: Vec<(u8, u8)>`, the pairs `(3, 7)` and `(4, 9)`.

| Experiment | Verifier |
|---|---|
| off R1 `w.push((4, 9));` | ✗ postcondition `w.len() == 2` · ✗ postcondition `w[1].0 == 4` · ✗ postcondition `w[1].1 == 9` · ✘ `spec_vec_len(w) == 2` |
| probe `assert(w[0].1 == 7);` | ✓ known |

**R2 · `Seq::new(n, |_k: int| x)`** is `n` copies of `x`. It changes the **context**: the sequence
has length `n` and every entry is `x`. An `==` between sequences written in an `assert`, `ensures`
or `invariant` is compared element by element, so "one copy more", `Seq::new(n + 1, …) ==
s.push(x)`, is known with no step. This covers only the `Seq::new` side: the other side of the
exercise's invariant, the scanned prefix, still needs W2's subrange step. Placeholders: `n: nat`,
`x: u8`, `s` the `n` copies. All three probes are known:

| Experiment | Verifier |
|---|---|
| probe `assert(s.len() == n);` | ✓ known |
| probe `assert(forall\|k: int\| 0 <= k < n ==> s[k] == x);` | ✓ known |
| probe `assert(Seq::new(n + 1, \|_k: int\| x) == s.push(x));` | ✓ known |

### Unfolding the decoder

**R3 · `assert(s.push(c).drop_last() =~= s);`** changes the **context**. A recursive spec fn that
peels the last element (`unary` in the guide, `rle_decode` in the exercise) unfolds on `s.push(c)`
only when the verifier knows that `s.push(c)` without its last element is `s`. It does not see that
by itself; `=~=` makes it compare the two element by element, and afterwards the unfolding works.
Placeholders: `s: Seq<u8>` (a sequence of counts), `c: u8`; `unary` writes each count `c` as `c`
bytes 1 and a byte 0.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.push(c).drop_last() =~= s);` | ✗ postcondition `unary(s.push(c)) == unary(s) + Seq::new(c as nat, \|_k: int\| 1u8).push(0u8)` |

### The empty input

**R4 · an early return on the empty case** changes the **context** of the code after it: there
`v.len() > 0` is known, so `v[0]` can be read and `for i in 1..v.len()` starts at a valid `i`.
Without it the read fails, and the loop's invariant cannot be shown at `i = 1`. Placeholders:
`v: &Vec<u8>`, its maximum `m`.

| Experiment | Verifier |
|---|---|
| off R4 `if v.len() == 0 { return 0; }` | ✗ precondition `let mut m: u8 = v[0];` · ✗ invariant on entry `forall\|k: int\| 0 <= k < i ==> v[k] <= m` |

### A capped counter

**R5 · a cap in the branch condition, `&& c < 255`,** changes the **context** of the branch: there
`c < 255` is known, so the overflow goal of `c + 1` on `u8` is proved. In the guide the condition
is split over two lines only so that the cap can be toggled; in the exercise write it on one line.
Placeholders: `c: u8`, counting zero bytes up to 255.

| Experiment | Verifier |
|---|---|
| off R5 `&& c < 255` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 256` |

### The boundary between pushed and pending

**R6 · a boundary invariant** changes the **goal list**. It links the entry pushed last to a
pending value that is pushed later: `w.len() > 0 ==> w[w.len() - 1] != cur`. When `cur` is pushed,
the "adjacent entries differ" invariant needs exactly this fact about the new adjacent pair, and
the loop forgets it unless the invariant keeps it. Placeholders: `w: Vec<u8>` built by pushing the
pending value `cur`, which then flips between 0 and 1.

| Experiment | Verifier |
|---|---|
| off R6 `w.len() > 0 ==> w[w.len() - 1] != cur,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < w.len() - 1 ==> #[trigger] w[k] != w[k + 1]` |

The `#[trigger] w[k]` is needed there because the body reads `w` at `k` and at `k + 1`; Verus
does not pick one by itself.

### Worked combinations

**W1 · R1 + R3 on an exec `Vec`:** push one count onto `w` and unfold `unary` on the longer
sequence. The assert names `w@` before the push; afterwards `w@` is already the longer sequence.

| Experiment | Verifier |
|---|---|
| off W1 `assert(w@.push(c).drop_last() =~= w@);` | ✗ postcondition `unary(final(w)@) == unary(old(w)@) + Seq::new(c as nat, \|_k: int\| 1u8).push(0u8)` |

**W2 · R2 + W1 in a loop:** decode a unary code (bytes 0 and 1 only, fewer than 256). The count in
progress, `c`, is not yet in `w`. Invariant: the closed counts, then `c` pending bytes 1, spell the
scanned part. Top of the body, once for both branches: the scanned part grows by `v[i]`,
`assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));`. Body: a 1
extends `c` (the pending side is R2); a 0 closes it (W1's step, then push) and starts `c` at 0.
After the loop the scanned part is `v@` with no step: the probe verifies.

| Experiment | Verifier |
|---|---|
| off W2 `unary(w@) + Seq::new(c as nat, \|_k: int\| 1u8) == v@.subrange(0, i as int),` | ✗ postcondition `unary(r.0@) + Seq::new(r.1 as nat, \|_k: int\| 1u8) == v@` |
| off W2 `assert(w@.push(c).drop_last() =~= w@);` | ✗ invariant maintained `unary(w@) + Seq::new(c as nat, \|_k: int\| 1u8) == v@.subrange(0, i as int)` |
| off W2 `assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));` | ✗ invariant maintained `unary(w@) + Seq::new(c as nat, \|_k: int\| 1u8) == v@.subrange(0, i as int)` |
| probe `assert(unary(w@) + Seq::new(c as nat, \|_k: int\| 1u8) == v@);` | ✓ known |

Which branch needs the subrange step depends on what else the context holds, so it is stated once
for both. In W2 it is the closing branch that fails without it. In the exercise it is the
extending branch (`cnt = cnt + 1`): with only `1 <= cnt` and the `rle_decode` invariant, dropping
the step gives "invariant not satisfied at end of loop body" on the `rle_decode` invariant; with
all five invariants the loop verifies without it, but only because the boundary invariant (R6)
happens to supply the facts. Do not rely on that. The exercise is W2 with pairs in place of
counts, plus the cap of R5, the empty case of R4 and the boundary invariant of R6.

## Traps

- **`cnt + 1` overflows `u8` on a run of 256 equal bytes.** Cap the run in the branch condition
  (R5): `v[i] == cur && cnt < 255`. A full run is closed like a run whose byte changed, and the
  third postcondition allows exactly that (`r[k].0 == 255`).
- **The open run is not in `r` yet.** Push it once more after the loop, or the last run is lost
  and `rle_decode(r@) == v@` fails.
- **`rle_decode` does not unfold by itself** on `r@.push((cnt, cur))` (R3). Assert the
  `drop_last` fact before each push; without it the main invariant is "not satisfied at end of
  loop body" (or the first postcondition fails after the loop), even though it is true.
- **The maximal-runs clause needs the boundary invariant** (R6). Without it Verus reports the
  maximal-runs postcondition and invariant as not proved.
- **Extending the open run needs the subrange step too** (W2). `cnt + 1` looks free, but the
  scanned prefix `v@.subrange(0, i + 1)` must be linked to `v@.subrange(0, i as int)`. Without the
  step the `rle_decode` invariant fails at end of loop body as soon as you build it alone; the full
  solution happens to pass without it only because of the boundary invariant.
- **`v[0]` needs `v.len() > 0`.** Return the empty `r` first (R4).
- **`1 <= cnt` is an invariant too.** Every closed count is the old `cnt`, so the loop must keep
  `cnt >= 1`, or the counts postcondition fails.
- **Do not add a `subrange(0, v.len())` step at the end.** `rle_decode(r@) == v@` is an `==` in
  an `ensures`, compared element by element, so the invariant at `i = v.len()` suffices.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an empty Vec of pairs, then a pair | `let mut r: Vec<(u8, u8)> = Vec::new(); r.push((cnt, cur));` | R1 |
| the halves of entry k in spec code | `r[k].0`, `r[k].1` | R1 |
| n copies of x | `Seq::new(n as nat, \|_k: int\| x)` | R2 |
| one copy more | nothing: `==` on sequences is element by element | R2 |
| the scanned prefix grows by `v[i]` | `assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));` at the top of the body | W2 |
| unfold a last-element spec fn on a push | `assert(s.push(c).drop_last() =~= s);` (on `r@`, before `r.push`) | R3, W1 |
| read `v[0]` and loop from 1 | `if v.len() == 0 { return r; }` first | R4 |
| a `u8` counter that cannot overflow | `if … && cnt < 255 { cnt = cnt + 1; }` | R5 |
| link the last pushed entry to the pending one | `invariant r.len() > 0 ==> …r[r.len() - 1]… cur…` | R6 |
| closed part, then pending part, is the scanned prefix | `invariant dec(w@) + Seq::new(c as nat, …) == v@.subrange(0, i as int)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
