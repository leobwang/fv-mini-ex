# H093 · NAT rewrite with incremental checksum: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn` and `spec fn` with `requires`/`ensures`, `Seq` with
`s.len()`, `s[i]`, `s.drop_last()` and `s.update(k, v)`, recursive spec fns with `decreases`, lemma
calls, `%` by a literal, `u16`/`u32` and widening casts. From this topic: `oc_add` and the u32 carry
fold (E120), `ocsum`, `sum` and M168's two lemmas, which this problem gives you proved. **New here:**
exec functions whose data is `Ghost` (the code cannot read it), `choose` from an `exists`, supplying
the witness of an `exists` goal, residues carried across two `update`s, `=~=` between two
spellings of a doubly updated sequence, and chaining exec calls through a ghost intermediate state.

**Terms.** *One's-complement addition* `oc_add(a, b)` adds two 16-bit values and, when the sum
needs a 17th bit, drops it and adds 1 back in: `a + b - 0xFFFF`. So `oc_add(a, b)` and `a + b` leave
the same remainder mod `0xFFFF`. A word sequence is *valid* when its one's-complement sum `ocsum` is
`0xFFFF`. In one's complement there are two zeros, `0` ("+0") and `0xFFFF` ("-0"), with the same
remainder; an all-zero sequence sums to `+0`, so a valid sequence needs one nonzero word. *RFC 1624
eqn 3* updates a checksum `HC` when one word changes from `m` to `m'`, without the other words:
`HC' = ~(~HC + ~m + m')`, with `~x == 0xFFFF - x` and `+` one's-complement addition. A *source NAT*
(RFC 3022) rewrites the IPv4 source address; the TCP checksum covers it too, through the RFC 793
*pseudo-header* (source and destination addresses, protocol, TCP length) placed before the segment.
The *IHL* (Internet Header Length) is the IPv4 header length in 32-bit units, 5 when there are no
options; it shares the high byte of word 0 with the version. *NAPT* (Network Address and Port
Translation) would also rewrite the ports; this problem does not.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H093` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call or `assert` that supplies the missing fact |
| precondition not satisfied, at a call of an exec fn or lemma, pointing at one of its `requires` | the callee's `requires`, with each `Ghost(e)` argument put in for its parameter, is not known at the call | prove that clause before the call; for an `exists` clause, assert the witness (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| bitvector assertion not satisfied | the bit-vector solver could not prove the `by (bit_vector)` fact: here, it is false at that width (R4) | state it at the operand's own width |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type: `(!hc) + (!m)` in `u16` does | widen to `u32` first |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast `x as u16` whose value may not fit; printed beside the failure that uses it | fold the carry first, so `x <= 0xFFFF` is known |
| `verification results:: N verified, M errors` | the summary counts **functions**: M functions have at least one error. One function can report several errors (the next line, `aborting due to K previous errors`, counts the messages) | read every `error:` line above the summary |
| cannot call function `vstd::seq::Seq::len` with mode spec | exec code used a ghost value (a `Ghost` parameter); Verus stops before verifying | move the use into `requires`/`ensures`, an `assert` or a `proof { }` block |

In the trees Verus writes `s[i]` as `s.index(i)` and a parameter `x` as `old(x)` (for every
parameter, not only `&mut` ones). `tmp%` is an operand computed earlier: a chained comparison
`0 <= j < s.len()` prints as `let tmp%% = 0 in let tmp%% = j in … tmp%% <= tmp%% && tmp%% < tmp%%`.
`A != B` prints as `!(A == B)`, and hex literals print in decimal (`0xFFFF` is `65535`).

---

## Part 1 · `incr_update`

Statement: word `k` of a valid sequence `s` changes from `m` to `m2`, and word `c` is the checksum
`hc`. Return eqn 3's `r = 0xFFFF - oc_add(oc_add(0xFFFF - hc, 0xFFFF - m), m2)`, and show that the
new sequence, with `m2` at `k` and `r` at `c`, is valid. `s` is ghost: the code sees only `hc`, `m`
and `m2`. The milestones `lemma_valid_iff` and `lemma_one_word` come first.

### Ghost data

**R1 · `Ghost(s): Ghost<Seq<u8>>` parameters** change the **context**. The spec can talk about `s`,
the code cannot read it. A `requires` such as `s[k] == x` is the only bridge between the value the
code computes from `x` and what the `ensures` says about `s`. A caller passes `Ghost(e)` and must
prove the `requires` with `s := e`. The argument `e` may compute with ghost values (`Ghost(k + 1)`
for a ghost `k`), since the whole argument is ghost. An exec value matches a spec fn in the
`requires` with no bridging assert when it is computed by the same operations (`/` and `%` for
`hi16`/`lo16`, not `>> 16`). Placeholders: one byte `x` of a ghost byte sequence `s`.

| Experiment | Verifier |
|---|---|
| off R1 `s[k] == x,` | ✗ postcondition `r == s[k] + 1` |
| probe `let n = s.len();` | ✗ Verus stops before verifying: "cannot call function `vstd::seq::Seq::len` with mode spec" |

In the exercise the bridges are `s[c] == hc` and `s[k] == m`: they let `lemma_one_word`, which is
about `s`, speak about the values the code complemented.

### A witness from the `requires`

**R2 · `let j = choose|j: int| P(j);`** changes the **context**: when `exists|j: int| P(j)` is
known, `P(j)` is known for this `j`, and nothing else about it. The verifier also turns a known
"some entry is nonzero" into "not every entry is zero" and back by itself, so a lemma stated with
`forall` (here `tot_zero`) closes a goal about one entry. But the lemma's `forall` fires only on a
term that mentions the entry of the right sequence: assert it. Placeholders: the byte total `tot`,
`tot_zero` (it is 0 exactly when every byte is), an update at `c != j`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[j] != 0 && j != c);` | ✓ known |
| off R2 `assert(s.update(c, v)[j] != 0);` | ✗ postcondition `tot(s.update(c, v)) > 0` |

### `!` on a machine integer

**R4 · `assert(!a == 0xFFu8 - a) by (bit_vector);`** changes the **context**. Exec `!a` (bitwise not)
has no arithmetic meaning by itself; this assert gives it one. The identity holds only at the width
of `a`'s type: for `u16` it is `!a == 0xFFFFu16 - a`, and on a `u32` operand it is false.
Placeholders: `a: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(!a == 0xFFu8 - a);` | ✗ assertion `assert(!a == 0xFFu8 - a);` |
| probe `assert(!(a as u32) == 0xFFu32 - (a as u32)) by (bit_vector);` | ✗ assertion `assert(!(a as u32) == 0xFFu32 - (a as u32)) by (bit_vector);` |
| off R4 `assert(!a == 0xFFu8 - a) by (bit_vector);` | ✗ postcondition `r == 255 - a` |

The second probe is "bitvector assertion not satisfied": `!` of a widened byte sets the 24 high
bits too. In the exercise, without one of the three bit_vector asserts the `r == …` postcondition
fails **and** the `lemma_one_word` call reports "precondition not satisfied" on its `r == …`
clause: two errors, where this row shows one.

### Residues across two updates

**R5 · one lemma call per `update`** changes the **context**. A recursive spec fn of a sequence does
not see through `update`: `tot(s.update(k, v))` is a new term. `tot_update(s, k, v)` states how the
total changes; a second call on `s.update(k, v)` at `c` covers the second write. After that,
remainders by the literal 7 combine by linear arithmetic with no lemma about `%`. Placeholders:
`tot`, `tot_update` (writing `x` at `i` changes `tot` by `x - t[i]`), residues mod 7.

| Experiment | Verifier |
|---|---|
| probe `assert(tot(s.update(k, v)) == tot(s) - s[k] + v);` | ✗ assertion `assert(tot(s.update(k, v)) == tot(s) - s[k] + v);` |
| off R5 `tot_update(s, k, v);` | ✗ postcondition `tot(s.update(k, v).update(c, r)) % 7 == 0` |
| off R5 `tot_update(s.update(k, v), c, r);` | ✗ postcondition `tot(s.update(k, v).update(c, r)) % 7 == 0` |

In the exercise the given `lemma_sum_update` plays `tot_update`'s part, and the modulus is
`0xFFFF`: `oc_add(a, b)` is `a + b` or `a + b - 0xFFFF`, so the verifier gets
`sum(u) % 0xFFFF == sum(s) % 0xFFFF` by itself once both calls are made.

### Worked combination

**W1 · R2 + R5:** write `v` at byte `k` and a fix-up byte `r` at `c`, keeping the total 0 mod 7
(two `tot_update` calls) and keeping a nonzero byte other than `c` (the witness `j` from the
`requires`, `tot_zero` on the result, and one assert at `j`). This is `lemma_one_word`'s proof with
a total mod 7 instead of `ocsum`; there, `lemma_valid_iff` on the result does what `tot_zero` and
the residue do here.

| Experiment | Verifier |
|---|---|
| off W1 `tot_update(s, k, v);` | ✗ postcondition `tot(s.update(k, v).update(c, r)) % 7 == 0` · ✘ `tot(old(s).update(old(k), old(v)).update(old(c), old(r))) % 7 == 0` |
| off W1 `tot_update(s.update(k, v), c, r);` | ✗ postcondition `tot(s.update(k, v).update(c, r)) % 7 == 0` |
| off W1 `tot_zero(s.update(k, v).update(c, r));` | ✗ postcondition `tot(s.update(k, v).update(c, r)) > 0` |
| off W1 `assert(s.update(k, v).update(c, r)[j] != 0);` | ✗ postcondition `tot(s.update(k, v).update(c, r)) > 0` |

## Part 2 · `snat`

Statement: the IPv4 header (10 words, version 4 and IHL 5 in word 0, checksum word 5, source
address words 6-7) and the pseudo-header plus TCP segment (at least 16 words: source address words
0-1, protocol word 4, checksum word 14) are both valid and both hold `old_src`. Return the two
checksums that make them valid again with `new_src` written in. The milestone `incr_update_pair`
(a 32-bit field in two adjacent words) comes first.

### A witness for a callee's `exists`

**R3 · `assert(P(w));` before a call whose `requires` is `exists|j| P(j)`** changes the **goal**: the
verifier does not search for a witness, and proves the `exists` only when a term for one is already
in the context. The witness must be stated on the sequence the callee receives (`s.update(i, 9)`),
not on `s`: `s[w] != 0` is known and still not enough. Placeholders: a ghost byte sequence `s`, a
nonzero byte `w`, an update at `i != w`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[w] != 0);` | ✓ known |
| off R3 `assert(s.update(i, 9)[w] != 0);` | ✗ precondition `exists\|j: int\| 0 <= j < t.len() && t[j] != 0` |

### Two spellings of one sequence

**R6 · `assert(s.update(i, a).update(c, x).update(j, b).update(c, y) =~= s.update(i, a).update(j, b).update(c, y));`**
changes the **context**. Writing `c` twice keeps the second value, and writes at other indices do
not interfere, so the two sequences have the same entries; but as arguments of a spec fn they are
different terms. `=~=` compares them entry by entry, and afterwards a fact about one is a fact
about the other. Placeholders: bytes `a`, `b`, `x`, `y` at indices `i`, `j`, `c`, and `tot`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.update(i, a).update(c, x).update(j, b).update(c, y) =~= s.update(i, a).update(j, b).update(c, y));` | ✗ postcondition `tot(s.update(i, a).update(j, b).update(c, y)) == 100` |

### Worked combination

**W2 · R1 + R3 + R6:** an exec step `w2_step` on ghost bytes (its proof block calls W1 with the
value it returns, as `incr_update` calls `lemma_one_word`), then `w2_two_steps`, which calls it twice
to rewrite bytes 0 and 1 with the fix-up byte at 3. The first call's `ensures` about the
intermediate sequence, named with `let ghost s1`, is what the second call requires. Before each
call, a witness assert on the sequence that call sees (R3); after the second, one `=~=` (R6).

| Experiment | Verifier |
|---|---|
| off W2 `w1_fixup(s, c, k, v, r);` | ✗ postcondition `tot(s.update(k, v).update(c, r)) % 7 == 0` · ✗ postcondition `tot(s.update(k, v).update(c, r)) > 0` |
| off W2 `assert(s.update(0, v1)[w] != 0);` | ✗ precondition `exists\|j: int\| 0 <= j < s.len() && j != c && s.update(k, v)[j] != 0` |
| off W2 `assert(s1.update(1, v2)[w] != 0);` | ✗ precondition `exists\|j: int\| 0 <= j < s.len() && j != c && s.update(k, v)[j] != 0` |
| off W2 `assert(s1.update(1, v2).update(3, r2) =~= s.update(0, v1).update(1, v2).update(3, r2));` | ✗ postcondition `tot(s.update(0, v1).update(1, v2).update(3, r)) % 7 == 0` |

`incr_update_pair` is `w2_two_steps` with words, `incr_update` in place of `w2_step`, and a
witness word `w` passed in. `snat` then calls it once per checksum, with witness word 0 for the
header (`0x45` in its high byte makes it nonzero; the verifier gets `iph[0] != 0` from the
`requires` without an assert) and word 4 for the segment (protocol 6).

## Traps

- **The words are ghost** (R1). The code cannot add them up again; it can only update the old
  checksum from the old and new values of the changed words.
- **`!` needs `by (bit_vector)`**, at `u16` width (R4). On a `u32` the identity is false.
- **Accumulate in `u32`.** `(!hc) + (!m)` in `u16` reports "possible arithmetic
  underflow/overflow".
- **The carry fold is `> 0xFFFF` and subtracts `0xFFFF`.** With `>=`, with `- 0x10000`, or with the
  second fold missing, the `r == …` postcondition fails (a missing fold also prints "recommendation
  not met: value may be out of range of the target type" at the cast).
- **+0 and -0.** A remainder of 0 mod `0xFFFF` and the range `0 ..= 0xFFFF` leave two values. Only a
  nonzero word rules out `0`, which is why `incr_update` requires one besides `c`, and why `snat`
  requires `word 0 / 0x100 == 0x45` (version 4, IHL 5) and protocol 6.
- **An `exists` needs a term at its witness** (R3), on the exact sequence the callee sees; a fact
  about `s` itself does not fire.
- **`choose` gives `P(j)` and nothing more** (R2). Facts about other sequences at `j` need their own
  assert.
- **Every spelling of an updated sequence is its own term** (R6). After two chained calls, one
  `=~=` turns the sequence you have into the one the `ensures` names.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a parameter the spec sees and the code does not | `Ghost(s): Ghost<Seq<u16>>`; call with `f(.., Ghost(e))` | R1 |
| tie an exec argument to the ghost data | `requires s[c] == hc, s[k] == m` | R1 |
| a witness out of an `exists` you know | `let j = choose\|j: int\| P(j);` | R2 |
| prove an `exists` (a callee's `requires`) | `assert(P(w));` on the callee's sequence, before the call | R3 |
| complement a `u16` | `assert(!a == 0xFFFFu16 - a) by (bit_vector); !a` | R4 |
| one's-complement add in exec code | `let mut x: u32 = a as u32 + b as u32; x = if x > 0xFFFF { x - 0xFFFF } else { x };` | E120 |
| the plain sum after two writes | one `lemma_sum_update` call per write, the second on the once-updated sequence | R5 |
| valid from "remainder 0 and a nonzero word" | `lemma_ocsum_facts(u)` (or the milestone `lemma_valid_iff(u)`) after `assert(u[j] != 0);` | R2, W1 |
| prove an exec fn's `ensures` from a lemma | `proof { lemma(s, c, k, m2, r); } r` | W2 |
| name an intermediate ghost state | `let ghost s1 = s.update(k, v).update(c, r1);` | W2 |
| two spellings of the same sequence | `assert(s.update(i, a).update(c, x).update(j, b).update(c, y) =~= s.update(i, a).update(j, b).update(c, y));` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
