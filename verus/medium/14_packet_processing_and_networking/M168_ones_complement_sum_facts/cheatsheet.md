# M168 · Why the checksum verifies: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, recursive spec fns
with `decreases`, `Seq` with `s[i]`, `s.len()`, `s.last()`, `s.drop_last()` and `s.update(k, v)`,
`=~=` (M037), and the one's-complement addition `oc_add` (E120, M167). **New here:** a proof by
induction on a sequence (a proof fn that calls itself on `s.drop_last()`), facts about `%` by a
literal, moving a `forall` from `s.drop_last()` to `s` with `assert forall`, `update` against
`drop_last`, calling lemmas on the right sequences, and naming a witness to refute "every entry
is 0".

**Terms.** A *word* is a 16-bit value (`u16`). `oc_add(a, b)` is *one's-complement addition*: when
`a + b` exceeds `0xFFFF`, the carry out of bit 15 is added back in at bit 0, which is
`a + b - 0xFFFF`. `ocsum(s)` folds `oc_add` over the words of `s` from the left, starting at `0`,
and `sum(s)` is the same fold with plain `+`. The *remainder mod 0xFFFF* of `x` is `x % 0xFFFF`;
the end-around carry subtracts `0xFFFF`, so it never changes that remainder. In one's complement
both `0` ("+0") and `0xFFFF` ("-0") stand for zero, and the RFC 1071 receiver accepts a header
whose words add up to `0xFFFF`. `t` and `u` in Part 3 are the header with word 5 set to `0`
(what the sender adds up) and to the checksum `c` (what is sent). *IHL* (Internet Header
Length) is the IPv4 header's length in 32-bit words; `5` means 20 bytes, that is 10 words, with no
options.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M168` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end of the lemma does not imply that clause | the recursive call (R1), a `=~=` link (R4, R6), a lemma call (R5) or a witness (R7) |
| assertion failed, pointing at the `implies …` part of an `assert forall` | for an arbitrary `i`, the block does not prove the goal after `implies` | inside the block, the fact that links the goal to what is known (R3) |
| precondition not satisfied, pointing at a call | the callee's `requires` is not known at that call | establish it first, for the call's argument (W1) |
| could not prove termination | a recursive call whose argument is not smaller by the `decreases` measure | call the lemma on `s.drop_last()`, not on `s` (R1) |
| recursive function must have a decreases clause | a proof fn calls itself and has no `decreases`; Verus stops before verifying | `decreases s.len(),` between the signature and `{` |
| note: function body check: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stopped listing failures in that lemma | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `s` as `old(s)`, and hex literals in decimal (`0xFFFF` is
`65535`). A chained comparison `0 <= f(s) <= n` becomes `let`s of temporaries, printed
`tmp%% <= tmp%%`.

---

## Part 1 · `lemma_ocsum_facts`

Statement: for every word sequence `s`, `ocsum(s)` lies in `0 ..= 0xFFFF`, it leaves the same
remainder mod `0xFFFF` as `sum(s)`, and it is `0` exactly when every word of `s` is `0`.

### Induction on a sequence

**R1 · a proof fn that calls itself on `s.drop_last()`** changes the **context**: the lemma's own
`ensures` for the shorter sequence (the induction hypothesis) become known, and the verifier unfolds
the spec fn one level by itself, from `s` to `s.drop_last()`, to connect the two. The proof fn needs
`decreases s.len()` and the guard `if s.len() > 0`. Without the call the verifier sees the spec fn
one level deep only, and a range of it takes every level. Placeholders: the guide's `nz(s)` (how many
entries of `s: Seq<u8>` are nonzero).

| Experiment | Verifier |
|---|---|
| off R1 `r1_nz_range(s.drop_last());` | ✗ postcondition `0 <= nz(s) <= s.len()` · ✘ `tmp%% <= tmp%%` |
| probe `assert(0 <= nz(s.drop_last()));` | ✗ unknown |
| probe `r1_nz_range(s);` | ✗ termination `r1_nz_range(s);` |

### Remainders by a literal

**R2 · `%` by a literal** changes the **context**: for every `x` the verifier knows
`x == 9 * (x / 9) + x % 9` and `0 <= x % 9 < 9`. So remainder facts combine by linear arithmetic,
with no lemma: in the exercise the range and the remainder clause follow from the induction
hypothesis with no extra line. A remainder alone does not fix a value. A remainder plus a range
leaves a few candidates, and nothing tells them apart: `y % 9 == 0` with `0 <= y <= 9` gives
`y == 0 || y == 9`. Placeholders: `a, b, y: int`, modulus `9`.

| Experiment | Verifier |
|---|---|
| off R2 `a % 9 == b % 9,` | ✗ postcondition `y == 0 \|\| y == 9` |
| off R2 `0 <= y <= 9,` | ✗ postcondition `y == 0 \|\| y == 9` |
| probe `assert((b + 9 - a) % 9 == 0);` | ✓ known |
| probe `assert(y == 9);` | ✗ unknown |

With a variable modulus `d` none of this is automatic (ANNOTATION_EFFECTS, "`/` and `%` by a literal
vs by a variable"); the exercise's modulus is the literal `0xFFFF`.

### From `s.drop_last()` to `s`

**R3 · `assert forall|i: int| R(i) implies Q(i) by { … }`** changes the **context**: it proves
`Q(i)` for an arbitrary `i` with `R(i)`, and afterwards the `forall` is known. A known `forall` about
`s.drop_last()` fires only on terms `s.drop_last()[i]`, while the goal mentions `s[i]`. Inside the
block, assert the link `s.drop_last()[i] == s[i]`; it holds only for `i < s.len() - 1`, so guard it,
and the last index is covered by the fact about `s.last()`. Placeholders: `s: Seq<u8>`, non-empty,
with `s.last() < 10` and every entry of `s.drop_last()` below `10`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.drop_last()[i] == s[i]);` | ✗ assertion `implies s[i] < 10` |
| probe `assert(s.drop_last()[i] == s[i]);` | ✗ unknown |

The probe sits above the `if`: without the guard the link is false at the last index. The guard
`i < s.len() - 1` is where the link is true; the verifier may already know a few of those indices
by itself (in the exercise, unfolding `ocsum(s.drop_last())` one level mentions index
`s.len() - 2`, so a tighter guard happens to pass too), but the guard to write is the one that says
where the link holds.

### Worked combination

**W1 · R1 + R3, with a `requires`:** if `nz(s) == s.len()`, every entry is nonzero. The shape differs
from the exercise: the condition is a `requires`, so the recursive call has a precondition to meet
(`nz(s.drop_last())` is full too), and that needs R1's range lemma on `s.drop_last()`: its count is
at most its length, so both parts of `nz(s)` are full. Then R3 moves the induction hypothesis from
`s.drop_last()` to `s`.

| Experiment | Verifier |
|---|---|
| off W1 `r1_nz_range(s.drop_last());` | ✗ precondition `w1_nz_full(s.drop_last());` · ✗ assertion `implies s[i] != 0` |
| off W1 `w1_nz_full(s.drop_last());` | ✗ assertion `implies s[i] != 0` |
| off W1 `assert(s.drop_last()[i] == s[i]);` | ✗ assertion `implies s[i] != 0` |

The exercise's lemma states its zero clause as an `<==>` in the `ensures`, with the range and the
remainder alongside, so there is no precondition to meet: its recursive call needs no help, and the
`forall` is proved only in the branch where `ocsum(s) == 0`. There, without the recursive call,
Verus reports "postcondition not satisfied" on the range clause, "assertion failed" on the assert
forall, and the note "function body check: not all errors may have been reported; rerun with a
higher value for --multiple-errors".

## Part 2 · `lemma_sum_update`

Statement: writing `v` at word `k` changes the plain sum by `v - s[k]`.

### `update` against `drop_last`

**R4 · `assert(a.update(0, x).drop_last() =~= a.drop_last().update(0, x));`** changes the
**context**. The verifier knows single entries of `a.update(0, x)` by itself (its `last()` is
`a.last()` when `a` has at least 2 entries), but not that the two sequences are equal: as arguments
of a spec fn they are different terms. `=~=` compares them entry by entry, and afterwards the spec
fn of one is the spec fn of the other. The same holds at any position `j < a.len() - 1`. When the
written position is the last one, the shorter sequence is a different one: work out which.
Placeholders: `a: Seq<u8>` with at least 2 entries, `x: u8`, position `0`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.update(0, x).last() == a.last());` | ✓ known |
| off R4 `assert(a.update(0, x).drop_last() =~= a.drop_last().update(0, x));` | ✗ postcondition `nz(a.update(0, x)) == nz(a.drop_last().update(0, x))` |

### Worked combination

**W2 · R1 + R4, on `+` instead of `update`:** `nz(a + b) == nz(a) + nz(b)`, by induction on `b`, the
sequence whose last entry is peeled off. `(a + b).drop_last()` and `a + b.drop_last()` have the same
entries but are different terms: link them with `=~=` (the move of R4), then call the lemma on
`b.drop_last()`. The empty case needs nothing. The exercise splits differently: on where `k` sits,
with a different shorter sequence in each case, and the recursive call in only one of them.

| Experiment | Verifier |
|---|---|
| off W2 `assert((a + b).drop_last() =~= a + b.drop_last());` | ✗ postcondition `nz(a + b) == nz(a) + nz(b)` |
| off W2 `w2_nz_concat(a, b.drop_last());` | ✗ postcondition `nz(a + b) == nz(a) + nz(b)` |

## Part 3 · `lemma_header_verifies`

Statement: for a 10-word header `s`, if `c` is `0xFFFF` minus `ocsum` of `s` with word 5 set to `0`,
then `ocsum` of `s` with word 5 set to `c` is `0xFFFF`. The length `10` is there only so that word 5
exists; no step of the proof uses it otherwise.

### Calling lemmas

**R5 · a lemma call `l(x);`** changes the **context**: `l`'s `ensures`, with its parameter replaced
by the argument `x`, are known from that line on. It says nothing about other values, so call the
lemma once for each sequence you need facts about. Placeholders: two sequences `s, t: Seq<u8>`, and
R1's lemma.

| Experiment | Verifier |
|---|---|
| off R5 `r1_nz_range(s);` | ✗ postcondition `nz(s) + nz(t) <= s.len() + t.len()` |
| off R5 `r1_nz_range(t);` | ✗ postcondition `nz(s) + nz(t) <= s.len() + t.len()` |

### Writing an entry twice

**R6 · `assert(a.update(j, x).update(j, y) =~= a.update(j, y));`** changes the **context**. The
second write wins entry by entry, which the verifier knows, but the two spellings are different
terms until `=~=` makes them equal. Then a spec fn, or a lemma's fact, about one of them is about
the other. Placeholders: `a: Seq<u8>`, `x, y: u8`, `0 <= j < a.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.update(j, x).update(j, y)[j] == y);` | ✓ known |
| off R6 `assert(a.update(j, x).update(j, y) =~= a.update(j, y));` | ✗ postcondition `nz(a.update(j, x).update(j, y)) == nz(a.update(j, y))` |

### Naming a witness

**R7 · `assert(b[j] != 0);` (or any assert that mentions `b[j]`)** changes the **context**. A known
`F <==> (forall|i| … ==> b[i] == 0)` gives `!F` only when the verifier sees an index where `b` is
not `0`, and it does not search for one. Once the term `b[j]` appears, the `forall` is refuted at
`j`. The assert need not claim the entry is nonzero: any assert that mentions the term puts it in
front of the verifier, and the verifier then does the case split on its value by itself.
Placeholders: `a: Seq<u8>`, `x != 0` written at `j`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(a.update(j, x)[j] != 0);` | ✗ postcondition `nz(a.update(j, x)) != 0` |

The exercise puts R5–R7 together with R2. The theorem needs three groups of facts: the range and
remainder of `ocsum(t)`, the plain sum of `u` in terms of that of `t`, and the range, remainder and
zero clause of `ocsum(u)`. With them, the remainder of `ocsum(u)` is `0`, its range leaves `0` or
`0xFFFF`, and one word of `u` decides between the two.

## Traps

- **The valid sum is `0xFFFF`, not `0`.** The remainder mod `0xFFFF` cannot tell "+0" from "-0"
  (R2). Only the zero clause of `lemma_ocsum_facts`, with a word of `u` that the verifier sees
  (R7), rules out `0`.
- **`decreases` is yours to add.** The frozen region ends after the `ensures`; put
  `decreases s.len(),` between `// END SPEC` and `{`. Without it: "recursive function must have a
  decreases clause".
- **The recursive call is on `s.drop_last()`, under `if s.len() > 0`.** A call on `s` is "could not
  prove termination" (R1); `drop_last` of an empty sequence is meaningless.
- **`s.drop_last()[i] == s[i]` only for `i < s.len() - 1`.** Asserted at the last index it fails
  (the R3 probe). Guard it with an `if` inside the assert forall.
- **Write `implies`, not `==>`, in `assert forall`.** With `==>` the left side is not known inside
  the block (Verus warns).
- **An `update` followed by `drop_last` is not the `drop_last` followed by the `update` to the
  verifier** until `=~=` (R4), even though every entry agrees. The same holds for a sequence written
  twice at one position and the one written once (R6).
- **A lemma call proves facts about its argument only.** Facts about `s.update(5, 0)` say nothing
  about `s.update(5, c)` (R5).
- **The remainder needs no lemma.** `%` by the literal `0xFFFF` is linear arithmetic for the
  verifier (R2); `vstd::arithmetic::div_mod` is for a variable modulus.
- **Do not look for a use of `s.len() == 10`.** It only makes word 5 exist.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence | `decreases a.len(),` then, under `if a.len() > 0`, the lemma on `a.drop_last()` | R1 |
| a remainder or range by a literal | nothing: `x % K` with a literal `K` is linear arithmetic | R2 |
| a `forall` over `a` from one over `a.drop_last()` | `assert forall\|i: int\| 0 <= i < a.len() implies P(a[i]) by { … }`, linking `a.drop_last()[i]` and `a[i]` where they agree | R3 |
| a recursive call that has a `requires` | establish it for `a.drop_last()` first (often with another lemma) | W1 |
| unfold a fold over a built sequence | `=~=` between its `drop_last()` and the same construction on shorter pieces | R4, W2 |
| a lemma's facts about a value | `lemma(x);` once per value | R5 |
| a write that overwrites a write | `assert(a.update(j, x).update(j, y) =~= a.update(j, y));` | R6 |
| refute "every entry is 0" | mention one entry in an assert: `assert(b[j] != 0);` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
