# H097 · IPv4 fragmentation and reassembly: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants,
`decreases` and loop isolation (M037 R3), `u8`/`u16`/`usize`, `Vec`, `push` and `v@`, `Seq`,
`take` and `subrange`, `spec fn`, `proof fn`, `Option` and `match`, structs, `=~=`. From H094: the
start step `assert(v@.subrange(0, n as int) =~= v@);`, the suffix step with `drop_first`, the
decoder invariant "decoded so far, then the decoding of the rest" (a `match` on an `Option`), and
the view of a `Vec` of structs that hold a `Vec` through `map_values`.
**New here:** `Seq::flatten` (joining a list of sequences) and the library lemma
`lemma_flatten_push`, copying a sub-slice with `extend_from_slice`, a counter in 8-byte units tied
to a byte position by a linear invariant, `=~=` where a sequence equality sits inside a spec fn
argument, `assert forall` over prefixes, and an induction over a suffix that starts at a running
length instead of 0.

**Terms.** *IPv4 fragmentation* (RFC 791 §2.3, §3.2): when a datagram is larger than the next
link's *MTU* (maximum transmission unit), a router cuts its payload into *fragments*, each sent with
its own copy of the header. The header field *Fragment Offset* (13 bits) says where a fragment's
data starts in the payload, in units of 8 bytes, and the *MF* (More Fragments) flag is set on every
fragment but the last. So every fragment but the last carries a multiple of 8 bytes. The
destination *reassembles*: it joins the data back in offset order. Here the fragments come in
order and complete, so reassembly is a check plus a join.

| Value | Meaning |
|---|---|
| `Frag { off, mf, data }` | one fragment: offset in 8-byte units (`u16`, must be `< 8192`), the MF flag, its data |
| `k` | the fragment size in 8-byte units: a full fragment has `8 * k` bytes |
| `datas(f)` | `f.map_values(\|x: Frag\| x.data@)`: the fragments' data, one `Seq<u8>` per fragment |
| `s.flatten()` | the entries of `s: Seq<Seq<u8>>` joined in order: `s[0] + s[1] + …` |
| `len_before(f, i)` | `datas(f).take(i).flatten().len()`: the data bytes in fragments `0 .. i - 1` |
| `frag_ok(p, k, f)` | `f` nonempty, its data joined is `p`, every fragment `1 ..= 8k` bytes, `off < 8192`, `off * 8 == len_before(f, i)`, all but the last full with MF set, the last with MF clear |
| `reasm_from(f, pos)` | from the front, with `pos` the length so far: check the offset against `pos`, MF and the multiple of 8, then join; `None` at the first failed check or for no fragments. The multiple-of-8 check follows RFC 791 but never decides the result: a wrong length fails the next fragment's offset check |
| `reasm(f)` | `reasm_from(f, 0)` |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H097` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied … failed this postcondition | at that return the context does not give the `ensures`. Here: a lemma call is missing (`lemma_push_frag`, `lemma_flatten_push`, the recursive call), or a sequence equality inside `frag_ok`/`reasm_from` is not known | the call, or the `=~=` (R3, R4) |
| invariant not satisfied before loop | the invariant is false at the start: here, the suffix at 0 is not known to be the whole sequence | the start `=~=` of W2 |
| invariant not satisfied at end of loop body | one pass does not give the invariant again: a lemma call before the push is missing, a suffix is not connected to the next one, or a restated fact is missing | the call, the suffix `=~=` (W2), the restated fact |
| possible arithmetic underflow/overflow | `n - pos` with `pos < n` unknown, or `off + k` with `pos == 8 * off` unknown | the R7 invariants |
| decreases not satisfied at end of loop | the measure `n - pos` did not go down: `size` may be 0 when `k >= 1` is not restated | restate `1 <= k` |
| precondition not satisfied | a sub-slice `&p[a..b]` or a read `f[i]` is not known to be in range | restate `n == p.len()` / `n == f.len()` |
| assertion failed | an `assert(… =~= …)` whose lengths are not known to agree, or the block of an `assert forall` does not prove its body | the restated length, or the step inside the block (R5) |
| note: while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stopped listing failures after a loop failure | fix the listed ones and rerun |
| note: recommendation not met | beside a real error: an index in a spec expression (`f@.subrange(i, n)`) is not known to be in range | fix the real error |
| `datatype is opaque here` under a `✘` line of a tree | Verus cannot open that clause further; the clause itself is what is missing | the step for that clause (here the final `=~=`, R1, R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a parameter `w` as `old(w)`, `v@` as `v.view()`, `v[k]` as
`v.view().index(k)`, `a + b` on sequences as `a.add(b)`, the payload of an `Option` as `.0`, and
`e is Some` as `!(e is None)`. `tmp%%` is an operand computed earlier (the two sides of
`1 <= len <= 8 * k`).

---

## Part 1 · `fragment`

Statement: for `k >= 1` and `1 <= p.len() <= 8 * 8191`, return fragments with
`frag_ok(p@, k, r@)`. The bound on `p.len()` keeps every offset below 8191, so it fits 13 bits. The
milestone `lemma_push_frag(r, x)` says what pushing one fragment does to the joined data and to
`len_before`.

### Copying a part of the payload

**R1 · `d.extend_from_slice(&s[a..b]);`** changes the **context**: afterwards `d@` is the old `d@`
followed by `s@.subrange(a, b)`. From a new `Vec` that is `Seq::empty() + s@.subrange(a, b)`, which
is not the same term as `s@.subrange(a, b)`: a later `=~=` that has to reach `d@` must name `d@`
itself (in the exercise, the fragment's data `x.data@`), not a fresh `p@.subrange(…)`. The sub-slice `&s[a..b]` first adds the goal `a <= b <= s.len()`
(on a `Vec` it is "precondition not satisfied"). `x.data.as_slice()` gives the whole of a `Vec`.
In the exercise a new fragment's data is `p[pos .. pos + size]` or `p[pos .. n]`, and
`reassemble` appends each fragment's data to `out`. Placeholders: `s: &Vec<u8>` of length 4.

| Experiment | Verifier |
|---|---|
| off R1 `d.extend_from_slice(&s[1..3]);` | ✗ postcondition `d@ == s@.subrange(1, 3) + s@.subrange(0, 1),` |
| probe `d.extend_from_slice(&s[3..5]);` | ✗ precondition `d.extend_from_slice(&s[3..5]);` · ✗ postcondition `d@ == s@.subrange(1, 3) + s@.subrange(0, 1),` |

### A counter tied to a position

**R7 · the invariants `pos < n` and `pos == 4 * c`** change the **goal list** of a loop that walks
`pos` in steps of 4 and counts the steps in a small type: `pos < n` makes the guard `n - pos > 4`
safe (no underflow), and `pos == 4 * c` carries `pos`'s bound over to `c`, so `c + 1` cannot
overflow. Both are linear (a variable times a literal), so no `nonlinear_arith` is needed. In the
exercise the step is `size == 8 * k` bytes and the counter is `off: u16` with `pos == 8 * off`.
`pos < n <= 8 * 8191` gives `off < 8192`. The bound for `off + k` also needs the loop guard
`n - pos > size`: it gives `8 * (off + k) == pos + size < n`, so `off + k < 8191` (with `k` up to
65535, `off < 8192` alone does not bound `off + k`). Placeholders: `n: usize` with
`1 <= n <= 1000`, `c: u8`.

| Experiment | Verifier |
|---|---|
| off R7 `pos < n,` | ✗ overflow `while n - pos > 4` · ✗ postcondition `4 * c < n,` · ✘ `0 <= n - pos` |
| off R7 `pos == 4 * c,` | ✗ overflow `c = c + 1;` · ✗ postcondition `4 * c < n,` · ✘ `c + 1 < 256` |

In the exercise dropping `pos == 8 * off` gives one error more than the guide: "invariant not
satisfied at end of loop body" on `off < 8192`, besides the overflow on `off + k` and the
postcondition.

### Joining a list of sequences

**R2 · `xs.lemma_flatten_push(x);`** changes the **context**: afterwards
`xs.push(x).flatten() == xs.flatten() + x` is known. `flatten` peels off the **first** entry
(`xs.flatten() == xs[0] + xs.drop_first().flatten()`), so a push at the end is out of its reach
by unfolding; the library lemma, called as a method on `xs`, supplies it. In the exercise it is the
step of both milestones that change a data list at its end: `lemma_push_frag` (the fragments
pushed so far) and `lemma_len_before_step` (`take(j + 1)` against `take(j)`). Placeholders:
`xs: Seq<Seq<int>>`, `x: Seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert(xs.push(x).flatten() =~= xs.flatten() + x);` | ✗ unknown |
| off R2 `xs.lemma_flatten_push(x);` | ✗ postcondition `xs.push(x).flatten().len() == xs.flatten().len() + x.len(),` |

The probe is above the step: before the call the verifier does not know the equality.

**R3 · `assert(t =~= u);` before a spec fn of `t`** changes the **context**: `t == u` becomes
known, so a spec fn applied to `t` and to `u` gives the same value. An `==` between sequences
written directly in an `assert` or `ensures` is compared element by element (the probe), but one
inside a spec fn argument is not: `total(t)` and `total(u)` stay unrelated terms. In the exercise
`frag_ok(p@, k, r@)` holds `datas(f).flatten() == p` inside a spec fn: after the last push the
loop knows the joined data are `p@.take(pos) + x.data@`, and one `=~=` with `p@` finishes it,
written with `x.data@` exactly (R1: `p@.subrange(pos, n)` there leaves "postcondition not
satisfied" on frag_ok, with "datatype is opaque here" under the data clause). The
same step appears in `lemma_push_frag` (the first `r.len()` entries of the pushed list) and in
`lemma_len_before_step`. Placeholders: the guide's `total(s)` (the sum of `s`), `s: Seq<int>`,
`0 <= k <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.take(k) + s.subrange(k, s.len() as int) == s);` | ✓ known |
| off R3 `assert(s.take(k) + s.subrange(k, s.len() as int) =~= s);` | ✗ postcondition `total(s.take(k) + s.subrange(k, s.len() as int)) == total(s),` |

### Every prefix of a longer list

**R5 · `assert forall|i| R(i) implies P(i) by { … }`** changes the **context**: it proves `P(i)`
for an arbitrary `i` with `R(i)`, using the block, and afterwards `∀ i. R(i) ⟹ P(i)` is known. When
`P(i)` is about a spec fn of a prefix, the block is one `=~=`: a prefix of `s.push(x)` that stops
before `x` is a prefix of `s`. In the exercise `lemma_push_frag` proves that the lengths in front
of the earlier fragments do not change: `len_before(r.push(x), i) == len_before(r, i)` for
`i < r.len()`, with the `=~=` between the two lists' `take(i)`. Placeholders: `total`,
`s: Seq<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.push(x).take(i) =~= s.take(i));` | ✗ assertion `implies #[trigger] total(s.push(x).take(i)) == total(` |

### Worked combination

**W1 · R2 + R3:** pushing a record makes the joined bodies grow by its body. The body list of
`s.push(x)` is first rewritten as the body list of `s` with `x.body@` pushed (`=~=`: a
`map_values` of a push against a push of a `map_values`, inside `flatten`'s argument), then the
library lemma applies. Placeholders: `Rec { tag: u32, body: Vec<u8> }`,
`bodies(s) = s.map_values(|x: Rec| x.body@)`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(bodies(s.push(x)) =~= bodies(s).push(x.body@));` | ✗ postcondition `bodies(s.push(x)).flatten() == bodies(s).flatten() + x.body@,` |
| off W1 `bodies(s).lemma_flatten_push(x.body@);` | ✗ postcondition `bodies(s.push(x)).flatten() == bodies(s).flatten() + x.body@,` |

W1 is the first clause of `lemma_push_frag`. The loop of `fragment` calls that milestone in a proof
block **before** `r.push(x)`, on `r@` and `x`; after the push `r@` is the old `r@.push(x)`, so the
lemma's `ensures` are about the new `r@`. Without the call the exercise shows two failing
invariants (the joined data and `off * 8 == len_before`), with the note "while loop: not all
errors may have been reported".

## Part 2 · `reassemble`

Statement: return `None` exactly when `reasm(f@)` is `None`, and otherwise `Some(v)` with
`v@ == reasm(f@)->0`. There is no milestone; the loop follows `reasm_from`'s cases.

### Decoded so far, then the rest

**W2 · R1 + R3:** a loop over records that joins their bodies while it checks each tag. `glue(s, t)`
joins the bodies when the tags count up from `t` and is `None` at a wrong tag. The invariant is
H094's decoder invariant: `glue` of everything is "the output so far, then `glue` of the rest",
`match glue(s@.subrange(i, n), i) { Some(u) => Some(out@ + u), None => None }`. One `=~=` before
the loop starts it (the rest at 0 is all of `s@`), and one in the body moves the rest on by one
record (the suffix at `i` without its first record is the suffix at `i + 1`). In the exercise the
running value is the output length `out@.len()` instead of the tag `i`, and there are three checks
instead of one. Placeholders: `Rec`, `glue`.

| Experiment | Verifier |
|---|---|
| off W2 `assert(s@.subrange(0, n as int) =~= s@);` | ✗ invariant on entry `glue(s@, 0) == match glue(s@.subrange(i as int, n as int), i as int) {` |
| off W2 `assert(s@.subrange(i as int, n as int).drop_first() =~= s@.subrange(i + 1, n as int));` | ✗ invariant maintained `glue(s@, 0) == match glue(s@.subrange(i as int, n as int), i as int) {` |

`(a + b) + c == a + (b + c)` is known with no step, so appending a fragment's data to `out` keeps
the invariant. The `% 8` test on a middle fragment can be left out and `reassemble` still
verifies: `pos` is a multiple of 8 whenever an offset is checked against it, so a fragment of the
wrong length makes the next offset test return `None` anyway. It is kept to follow RFC 791. Dropping the restated `n == f.len()` in the exercise gives two errors: the read
`f[i]` ("precondition not satisfied") and "assertion failed" on the suffix `=~=`.

## Part 3 · `lemma_reasm_frag`

Statement: `frag_ok(p, k, f)` gives `reasm(f) == Some(p)`. The milestones are
`lemma_len_before_step(f, j)` (fragment `j` adds its length to the length in front of it) and
`lemma_suffix(p, k, f, j)`, the round trip from fragment `j` on, started at `len_before(f, j)`.
`reasm` starts at 0, but an induction needs the statement for every start, so `lemma_suffix`
generalizes it.

### The last entry of a list

**R4 · `assert(xs.drop_first().flatten() =~= Seq::<int>::empty());`** changes the **context**. A
recursive spec fn unfolds one level where it is mentioned: `xs.flatten()` becomes
`xs[0] + xs.drop_first().flatten()`, and that second `flatten` stays folded. For a one-element `xs`
the step names it and says it is empty. In the exercise it is the base case of `lemma_suffix`,
where the suffix `s` has one fragment and `datas(s).flatten()` must be that fragment's data.
Placeholders: `xs: Seq<Seq<int>>` with one entry.

| Experiment | Verifier |
|---|---|
| off R4 `assert(xs.drop_first().flatten() =~= Seq::<int>::empty());` | ✗ postcondition `xs.flatten() == xs[0],` |

### Induction over a suffix

**R6 · a recursive call on `j + 1` with `decreases s.len() - j`** changes the **context**: it is the
induction hypothesis for the suffix that starts one later. A spec fn that recurses on the front
unfolds once at the suffix from `j`, which produces the same fn of that suffix without its first
entry; a `=~=` says that this is the suffix from `j + 1`, where the hypothesis applies. The probe
shows that a call on `j` itself is not smaller. In the exercise `lemma_suffix` has both steps and
two more: `lemma_len_before_step(f, j)` makes the start of the hypothesis,
`len_before(f, j + 1)`, the running length `reasm_from` reaches after fragment `j`, and a second
`=~=` does the same as the first for the data lists. Placeholders: `total`, `s: Seq<int>` with no
negative entry.

| Experiment | Verifier |
|---|---|
| off R6 `r6_suffix(s, j + 1);` | ✗ postcondition `total(s.subrange(j, s.len() as int)) >= 0,` |
| off R6 `assert(s.subrange(j, s.len() as int).drop_first() =~= s.subrange(j + 1, s.len() as int));` | ✗ postcondition `total(s.subrange(j, s.len() as int)) >= 0,` |
| probe `r6_suffix(s, j);` | ✗ termination `r6_suffix(s, j);` |

In `lemma_suffix` the checks of `reasm_from` come from `frag_ok`'s forall at `j` with no step: the
offset (`off * 8 == len_before(f, j)`), MF, and the multiple of 8 (a full fragment's `8 * k` bytes,
by a literal modulus). `lemma_reasm_frag` is `lemma_suffix` at 0 plus W2's start step on `f`.

## Traps

- **Send the last fragment after the loop.** The guard is "more than `size` bytes remain", so the
  loop sends only full fragments with MF set, and the last one (1 to `size` bytes, MF clear) is
  never empty.
- **`n - pos > size` needs `pos < n` in the invariant** (R7), or the subtraction may underflow.
- **The offset is in 8-byte units.** `off` grows by `k`, `pos` by `8 * k`; `pos == 8 * off` ties
  them and gives the `u16` bound for `off + k` (R7). In `reassemble`, compute `off * 8` in
  `usize` (`(x.off as usize) * 8`) to compare it with `out.len()`; in `u16` it overflows unless
  the `off >= 8192` test comes first.
- **Restate `1 <= k`.** Without it `size` may be 0, the loop may not move, and Verus reports
  "decreases not satisfied at end of loop".
- **Call `lemma_push_frag` before the push**, on the old `r@` and the new fragment. Its `ensures`
  are about `r@.push(x)`, which is the new `r@`.
- **`flatten` peels off the first entry.** A push at the end needs `lemma_flatten_push` (R2), and the
  last fragment alone needs the R4 step.
- **`frag_ok` and `reasm_from` hide sequence equalities inside spec fns.** Without the `=~=` a true
  equality does not help (R3).
- **Write the final `=~=` with the fragment's data, `x.data@`.** The same equality with
  `p@.subrange(pos as int, n as int)` in place of `x.data@` is proved, but it says nothing about
  `x.data@`, which is `Seq::empty() + p@.subrange(…)` after the copy into a new `Vec` (R1); frag_ok
  still fails.
- **One forall per clause in the loop invariant.** One forall with four conjuncts is true as well,
  but the solver may then fail on it for reasons that have nothing to do with the proof (an
  unrelated change elsewhere in the file can make it fail).
- **`reasm` starts at 0; the induction needs every start.** Prove the round trip for the suffix
  from `j` started at `len_before(f, j)`, then use it at 0.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| copy a part of a Vec into another | `d.extend_from_slice(&p[a..b]);` (needs `a <= b <= p.len()`) | R1 |
| append a whole Vec | `out.extend_from_slice(x.data.as_slice());` | R1 |
| a counter tied to a position | `invariant pos < n, pos == 8 * off,` | R7 |
| a push at the end of a joined list | `xs.lemma_flatten_push(x);` | R2 |
| an equality inside a spec fn argument | `assert(t =~= u);` first | R3 |
| a fact for every prefix | `assert forall\|i: int\| 0 <= i < r.len() implies P(i) by { assert(… .take(i) =~= … .take(i)); }` | R5 |
| the join of a one-element list | `assert(xs.drop_first().flatten() =~= Seq::<T>::empty());` | R4 |
| induction over a suffix | `decreases s.len() - j`, the call on `j + 1`, and `assert(s.subrange(j, n).drop_first() =~= s.subrange(j + 1, n));` | R6 |
| push a struct and join the field | `assert(bodies(s.push(x)) =~= bodies(s).push(x.body@));` then R2 | W1 |
| "decoded so far, then the rest" | `invariant g(v@) == match g(v@.subrange(i as int, n as int), out@.len() as int) { Some(t) => Some(out@ + t), None => None }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
