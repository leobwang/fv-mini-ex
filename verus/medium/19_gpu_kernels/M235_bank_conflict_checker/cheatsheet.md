# M235 · Bank-conflict checker with broadcast: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (a loop does not see the function's `requires`: restate them, M037 R3), `Vec` and its
view `v@`, `spec fn`; `vec![x; n]` (length `n`, every entry `x`) and `v.set(i, x)` (entry `i`
becomes `x`, every other entry and the length stay); `exists` (E014). **New here:** a `bool`
result specified with `<==>`, where `return false` needs a counterexample (R1); a lookup table
filled in a loop and its "every element scanned so far is recorded" invariant (R2); an `exists`
inside a loop invariant, which later supplies a witness (R3); and the shared-memory model this
topic uses: a warp of 32 lanes, 32 banks of 4-byte words, `bank(w) = w % 32` for a word
address `w`, and broadcast: lanes that access the same word never conflict.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M235` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `r <==> P`, `at this exit` under a `return false;` | at that return the verifier cannot show `!P`: it has no counterexample | an invariant that names one, such as R3's `exists` |
| postcondition not satisfied on `r <==> P`, `at the end of the function body` under `true` | after the loop the invariant does not give `P` | the invariant that carries `P` for the scanned part (R1, R2) |
| invariant not satisfied at end of loop body | the invariant holds before a pass, but the body does not keep it | a stronger invariant (often the table's length or the other table invariant) |
| precondition not satisfied (on `v[i]`, `seen.set(..)`, `used[b]`) | the index may be out of range: the loop does not know the length | restate the length in the invariant (`words.len() == 32`, `seen.len() == 8`) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only. For `r <==> P` the marks on the two directions are not reliable at a particular return |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`/`exists`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the quantifier silences it |

In the trees Verus writes every parameter as `old(x)`, also for a by-value or `&` parameter:
`old(v).view().index(k)` is just `v[k]`. `tmp%%` names come from chained comparisons such as
`0 <= k < v.len()`.

---

## Part 1 · `is_conflict_free`

Statement: one warp of 32 lanes issues a shared-memory request, lane `l` accessing the word at
word address `words[l]`. Shared memory has 32 banks of 4-byte words, and word `w` lies in bank
`bank(w) = w % 32`. Two lanes in one bank are served together only when they access the same
word (the hardware broadcasts it); otherwise the request is split, a bank conflict.
`conflict_free(words)` says: every two lanes in the same bank access the same word. Return `r` with
`r <==> conflict_free(words@)`. So 32 lanes reading word 0 is conflict-free (one word, broadcast),
32 lanes reading words `33 * l` is conflict-free (32 different banks), and two lanes reading words
0 and 32 conflict (bank 0, two different words).

### A bool result specified with `<==>`

**R1 · `ensures r <==> P`** changes the **goal list**: every `return true` must prove `P`, and
every `return false` must prove `!P`. When `P` is a `forall`, `!P` means one counterexample, and
the verifier must be able to point at it at that return. A loop that returns `false` early as soon
as it sees a counterexample, and `true` after the loop, needs an invariant that carries `P` for
the scanned part (for the `return true`). Placeholders: `v: &Vec<u32>`, the result `ok`,
`P` = "no entry is 0".

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: int\| 0 <= k < i ==> v[k] != 0,` | ✗ postcondition `ok <==> forall\|k: int\| 0 <= k < v.len() ==> v[k] != 0` · ✘ `!(old(v).view().index(k) == 0)` |
| probe `assert(!(forall\|k: int\| 0 <= k < v.len() ==> v[k] != 0));` | ✓ known |

The probe sits in the early-return branch: there the counterexample is the entry `v[i]` the code
just read, so `!P` is known and `return false` needs nothing more. In the exercise the
counterexample is a pair of lanes, and one of them is an earlier lane (R3).

### A table filled in a loop

**R2 · the invariant "every element scanned so far is recorded"**,
`forall|k: int| 0 <= k < i ==> seen[key(v[k])]`, together with the table's length, changes the
**goal list**. `seen.set(key(v[i]), true)` records the new element and leaves every other slot as
it was, so the invariant is kept. The length says that each `set` and each read is in range, and
that the `set` keeps the length. Placeholders: `tile(c) = c / 8`, the tile of pixel column `c`
(`0 <= c < 64`); the table `seen: Vec<bool>` with 8 slots, one per tile.

| Experiment | Verifier |
|---|---|
| off R2 `seen.len() == 8,` | ✗ precondition `seen.set((v[i] / 8) as usize, true);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> seen[tile(v[k] as int)],` · ✗ postcondition `seen.len() == 8` |
| off R2 `forall\|k: int\| 0 <= k < i ==> seen[tile(v[k] as int)],` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> seen[tile(v[k] as int)]` · ✘ `seen.view().index(tile(old(v).view().index(k)))` |

The table can hold more than a `bool` per slot. In the exercise a second table holds, per bank, a
word, and the recorded fact for lane `k` is two facts: its bank is used, and its bank's stored word
is its word.

### An exists inside an invariant

**R3 · `forall|t: int| 0 <= t < 8 && seen[t] ==> exists|k: int| 0 <= k < i && key(v[k]) == t`**
("every marked slot was marked by some element scanned so far") changes the **goal list**: it must
be kept like any invariant. Later it changes the **context**: wherever `seen[t]` is known, the
verifier also knows some element `k` with `key(v[k]) == t`, and can use that `k` (for example as
one half of a counterexample) without being told which one. R2 says the opposite direction
(element ⟹ mark); without R3 a marked slot says nothing about the elements. To keep R3 after
marking slot `key(v[i])`, the witness is `i`, and the code's own read `v[i]` already puts the
trigger term in front of the verifier, so no extra line is needed (the probe). Placeholders: as
R2.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|t: int\| 0 <= t < 8 && seen[t] ==> exists\|k: int\| 0 <= k < i && tile(v[k] as int) == t,` | ✗ postcondition `forall\|t: int\| 0 <= t < 8 && seen[t] ==> exists\|k: int\| 0 <= k < v.len() && tile(v[k] as int) == t` |
| probe `assert(exists\|k: int\| 0 <= k <= i && tile(v[k] as int) == tile(v[i as int] as int));` | ✓ known |

### Worked combinations

**W1 · R2 + R3:** the table says exactly which tiles are touched:
`seen[t] <==> exists|k| 0 <= k < v.len() && tile(v[k]) == t`. "Every element is recorded" (R2)
gives the `<==` direction and "every mark has a witness" (R3) the `==>` direction, so the loop
keeps both.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < i ==> seen[tile(v[k] as int)],` | ✗ postcondition `forall\|t: int\| 0 <= t < 8 ==> (seen[t] <==> exists\|k: int\| 0 <= k < v.len() && tile(v[k] as int) == t)` · ✘ `seen.view().index(t)` |
| off W1 `forall\|t: int\| 0 <= t < 8 && seen[t] ==> exists\|k: int\| 0 <= k < i && tile(v[k] as int) == t,` | ✗ postcondition `forall\|t: int\| 0 <= t < 8 ==> (seen[t] <==> exists\|k: int\| 0 <= k < v.len() && tile(v[k] as int) == t)` |

**W2 · R1 + a representative:** a pairwise spec, "any two pixels of the row are equal"
(`uniform`), checked against one stored pixel `rep = px[0]`. The invariant says every scanned
pixel equals `rep`. Then any two scanned pixels are equal, both being `rep`, which gives the
`return true`. At the early return, pixel `i` differs from `rep`, which is `px[0]`, so the pair
`(0, i)` is the counterexample. `rep` is not changed by the loop, but loop isolation forgets
`rep == px[0]` all the same: restate it.

| Experiment | Verifier |
|---|---|
| off W2 `rep == px[0],` | ✗ postcondition `ok <==> uniform(px@)` · ✘ `uniform(old(px).view())` |
| off W2 `forall\|k: int\| 0 <= k < i ==> px[k] == rep,` | ✗ postcondition `ok <==> uniform(px@)` · ✘ `uniform(old(px).view())` |

The first row fails at `return false;` (no known counterexample), the second at `true`.

The exercise keeps one representative per bank, in a table (W2 per slot, filled as in W1). The
`return true` comes from "every scanned lane is recorded" (R2). The early `return false` sees a
used bank whose stored word differs from lane `i`'s, and the representative's lane is not `0` any
more but whichever lane first hit that bank. The two invariants supply it together: R3's `exists`
names a scanned lane `k` of that bank, and "recorded" (R2) says lane `k`'s word is the bank's
stored word, so lanes `k` and `i` are the counterexample. Drop either one and `return false;`
fails.

## Traps

- **The rule is not "all banks distinct".** Lanes in one bank that access the same word are
  served by one broadcast. An implementation that returns `false` whenever a bank is hit twice
  fails the postcondition (for 32 lanes reading word 0 it answers `false`, but the request is
  conflict-free). "All words distinct" is wrong for the same input.
- **`return false` needs a counterexample** (R1). The stored word of a bank is a value, not a
  lane: without an invariant saying some earlier lane of that bank exists (R3), the verifier does
  not know which lane disagrees with lane `i`, and the error is "postcondition not satisfied"
  `at this exit` under `return false;`. R3 alone is not enough either: "recorded" (R2) is what
  says that lane's word is the stored word.
- **Constrain the stored word only where the bank is used.** Unused slots of `first` hold the
  initial `0`; an invariant about every slot is false.
- **Loop isolation** forgets `words.len() == 32` and the table lengths inside the loop; without
  them every `words[i]`, `used[b]` and `set` is "precondition not satisfied".
- **`b` is an exec `usize`; the spec index is `bank(words[k] as int)`.** `words[i] % 32` by the
  literal 32 is known to be `bank(words[i] as int)` and below 32 without help.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `bool` that is true exactly when `P` | `ensures r <==> P`; `return false` where a counterexample is known | R1 |
| a table, one slot per key | `let mut seen: Vec<bool> = vec![false; n];` … `seen.set(key, true);` | R2 |
| "every scanned element is recorded" | `invariant seen.len() == n, forall\|k: int\| 0 <= k < i ==> seen[key(v[k])]` | R2 |
| "every mark has a scanned witness" | `invariant forall\|t: int\| 0 <= t < n && seen[t] ==> exists\|k: int\| 0 <= k < i && key(v[k]) == t` | R3 |
| table marked exactly at the keys present | both invariants above | W1 |
| a pairwise `forall` from one representative | `invariant rep == px[0], forall\|k: int\| 0 <= k < i ==> px[k] == rep` | W2 |
| bank of a word address | `bank(w) = w % 32`; exec `(words[i] % 32) as usize` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
