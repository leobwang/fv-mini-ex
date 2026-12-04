# H105 · DER SEQUENCE children stay inside their parent: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u8`/`usize`, slices `&[u8]` and `s@`, `Vec` and `v@`, tuples, `Seq` with `subrange`,
`push`, `+` and `drop_first`, `spec fn`, `proof fn`, `match` on an `Option`. From M185: room tests
by subtraction, `&&` as an index guard, refuting a sequence equality by naming one entry, and
`assert forall … implies … by { }` for a None postcondition. **New here:** a window end inside
the buffer, `=~=` where an equality sits inside a spec fn, prefix-freeness as a one-line lemma,
`=~=` on cons and concat inside spec fn arguments, a lemma call inside an `assert forall`, choosing
a trigger with `#![trigger …]`, and a loop invariant in two directions (back for Some, forward for
None).

**Words.** *ASN.1* (Abstract Syntax Notation One) is the type language of X.509 certificates and
many protocols. *DER* (Distinguished Encoding Rules, ITU-T standard X.690) is its canonical byte
encoding: every value is a *TLV*, a tag byte, a length, then that many value bytes. A *SEQUENCE* (tag `0x30`) is a value whose bytes are
its *children*, TLVs back to back. The caller has already read the SEQUENCE's own header, so its
value is the *window* `buf[start .. end)`, and `end <= buf.len()`: more bytes may follow (the
SEQUENCE's siblings, or the rest of a certificate). The length is M185's `der_len(n)`, `n < 65536`
in minimal form: `[n]` for `n < 128`, `[0x81, n]` for `128 <= n < 256`, `[0x82, hi, lo]` for
`256 <= n`, where `hi = n / 256` and `lo = n % 256` are the length's high and low bytes. Tags
are single bytes: a tag whose low 5 bits are all set (`tag & 31 == 31`) would start a multi-byte
tag, which this subset rejects. Every other tag byte is accepted, even `0x00` with length `0`:
that is X.690's end-of-contents marker, which belongs to the indefinite-length form and never
appears in real DER. The exercise checks where children are, not which tags are legal.

**The spec.** A child is a triple `c = (tag, vs, ve)`: its tag at `buf[s]`, its length header
`der_len(ve - vs)` filling `buf[s + 1 .. vs)`, its value `buf[vs .. ve)`. `child_at(buf, s, e, c)`
says such a child starts at `s` and ends inside the window `[s, e)`, so `ve <= e`.
`decomp(buf, s, e, cs)` says `[s, e)` is exactly the children `cs`, back to back: empty when
`s == e`, otherwise `cs[0]` is a child at `s` and the rest decomposes `[cs[0].2, e)`. Some must be
a decomposition, and None must be right too: no `cs` decomposes the window.

**The bug class.** A child whose length points past `end` but still inside `buf` is accepted by a
parser that compares with `buf.len()`. Its "value" is then the parent's sibling, or the start of
the next object: the nested-length confusion behind several ASN.1 parser bugs. `child_at`'s
`ve <= e` is what rules it out.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H105` checks that.

## Reading the verifier output

Run `./check -v verus H105` (or the "Watch Verus" task) to see every error. Plain
`./check verus H105` prints only the last 25 lines, and in a failing run of this problem those are
filled by "automatically chose triggers" notes: the `error:` line and its ✔/✘ tree are cut off.

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `r matches Some(c) ==> child_at(…)`, at a `return Some(…)` (tree `buf.subrange(…) == der_len(…) ✘`) | the header bytes were not compared with `der_len(n)`: the `==` sits inside the spec fn `child_at`, where it is not checked entry by entry | `assert(buf@.subrange(pos + 1, vs) =~= der_len(n as nat));` before that return (R2) |
| the same, with `tmp%% <= tmp%%` (the `vs <= ve <= e` line) `✘` | the child may end past `end`: the window test is missing or compares with `buf.len()` | `n <= end - vs` as a subtraction from `end` (R1) |
| possible arithmetic underflow/overflow on `pos + 2 + n` (tree `clip(usize, pos + 2) + n < 18446744073709551616 ✘`) | no bound on `n` was tested before the addition | the window test first (R1) |
| postcondition not satisfied on `n == m` in the uniqueness lemma | the verifier never compared the two encodings with the buffer | one assert naming `der_len(n)[0]` as `buf[p]` (R3) |
| assertion failed on the back `assert forall` (`… parsed@.push(c) + rest`) | the old invariant was not used for `seq![c] + rest`, or the two sequences were not identified | the two `=~=` of R4 in the block |
| assertion failed on the fwd `assert forall` (tree `decomp(…, cs.subrange(… + 1, …)) ✘`) | the tail's first child is not known to be `c`, or the shorter tail is not known to be the tail's `drop_first()` | the `lemma_child_unique` call (R5), then the `drop_first` `=~=` (R4) |
| postcondition not satisfied on `r matches Some(cs) ==> decomp(…)`, at the final `Some` | the back invariant was not applied: its trigger term never appeared | `#![trigger decomp(…, parsed@ + rest)]` (R6) and `parsed@ + empty =~= parsed@` after the loop |
| invariant not satisfied before loop, on fwd | at `pos == start` the tail is `cs.subrange(0, cs.len())`, not known to be `cs` | an `assert forall` before the loop with `cs.subrange(0, cs.len() as int) =~= cs` |
| `s =~= t` followed by `datatype is opaque here` in a tree | a failed `==` between sequences; the tree cannot split it further. The real cause is a missing `=~=` (R2, R4), a missing lemma call (R5), or a wrong value | the step named in the rows above |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … | information about a `forall`, not an error. Read it when a `forall` you proved is never used: the trigger it names may be a term that never appears | `#![trigger …]` or `#[trigger]` on the term that does appear (R6) |

In the trees, `seq![x] + rest` is printed as `empty().push(x).add(rest)`, `old(x)` is the argument
`x` as passed in, `clip(usize, e)` is `e as usize`, and `tmp%%` is an operand already computed.

---

## Part 1 · `parse_children`

Statement: given `buf` and a window `start <= end <= buf.len()`, return `Some(cs)` with
`decomp(buf@, start, end, cs@)`, or `None` when no `cs` decomposes the window. The three
milestones split the work: `lemma_der_len_unique` (DER lengths are prefix-free),
`lemma_child_unique` (at most one child starts at a position) and `parse_child` (one child inside
the window, or None when none fits).

### One child inside the window

**R1 · a window end `e <= s.len()`** changes the **goal**: "inside the window" means every bound
is tested against `e`, not `s.len()`. The length is attacker data, so the test `n <= e - p - 1`
(a subtraction, safe once `p < e` is known) is what keeps the item inside `[p, e)`, and it also
bounds `n` for the addition that follows. Testing against `s.len()` lets an item run past `e`
into whatever follows. Placeholders: the guide's items, a one-byte length `s[p]` and the body
`s[p + 1 .. p + 1 + s[p])`; `item_at(s, p, e, it)`.

| Experiment | Verifier |
|---|---|
| probe `assert(p + 1 + n <= e);` | ✗ unknown |
| off R1 `if n > e - p - 1 { return None; }` | ✗ overflow `Some((p + 1, p + 1 + n))` · ✗ postcondition `r matches Some(it) ==> item_at(s@, p as int, e as int, it),` · ✘ `clip(usize, p + 1) + n < 18446744073709551616` |

In the exercise the same test is `n <= end - pos - 1 - k` for a header of `k` length bytes.

**R2 · `assert(s@.subrange(a, b) =~= t);` where the equality sits inside a spec fn** changes the
**context**. An `==` between sequences written directly in an `ensures` or `assert` is compared
entry by entry for you (M185's R3). An `==` inside a spec fn's body (`lc_at` here, `child_at` in
the exercise) is not: after unfolding, it is a plain equality of two `Seq` values. The `=~=` at
the return does the comparison. Placeholders: the toy code `lc(n)` (`[n]` for `n < 0xF0`, else
`[0xF0, n]`) and `lc_at(s, p, n)`.

| Experiment | Verifier |
|---|---|
| probe `assert(lc_at(s@, p as int, n as nat));` | ✗ unknown |
| off R2 `assert(s@.subrange(p as int, p + 1) =~= lc(n as nat));` | ✗ postcondition `r matches Some(n) ==> n < 256 && lc_at(s@, p as int, n as nat),` · ✘ `old(s).view().subrange(old(p), old(p) + lc(n).len()) == lc(n)` |

In the exercise: one `=~=` per accepted length form, with the header bytes `buf@.subrange(pos + 1,
vs)` and `der_len(n as nat)`.

### Uniqueness

**R3 · naming one entry of an encoding** changes the **context**: it makes the verifier compare two
encodings that both start at `p`. A *prefix-free* code (no codeword is a proper prefix of another)
has at most one value at `p`, and DER lengths are one, but the verifier looks inside the two
subrange equalities only at entries some line names. Naming `lc(n)[0]` as `s[p]` is enough: the
verifier then splits `lc`'s two cases for both values and compares the second byte itself. The
same single line proves `lemma_der_len_unique` with `der_len`'s three cases. Placeholders:
`s: Seq<u8>`, `p: int`, values `n, m < 256`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(lc(n)[0] == s[p]);` | ✗ postcondition `n == m` |

`lemma_child_unique` then needs one call: the two lengths `ve - vs` agree by `lemma_der_len_unique`
at `s + 1`, and with them `vs` and `ve`; the tag is `buf[s]` in both.

### Moving one child from the tail to the prefix

**R4 · `=~=` on cons and concat** changes the **context**. Unfolding `items` one step on
`seq![it] + rest` needs "`(seq![it] + rest).drop_first()` is `rest`". Moving the item from the
tail to the prefix needs "`xs + (seq![it] + rest)` is `xs.push(it) + rest`". Both are true but
not known where the sequences are arguments of a spec fn: `=~=` compares the two sides entry by
entry, and afterwards `items` of one is `items` of the other. Placeholders: `xs`, `rest` sequences
of items, one item `it` with `item_at(s, it.0 - 1, e, it)`.

| Experiment | Verifier |
|---|---|
| off R4 `assert((seq![it] + rest).drop_first() =~= rest);` | ✗ postcondition `items(s, it.0 - 1, e, seq![it] + rest),` · ✘ `items(old(s), empty().push(old(it)).add(old(rest)).index(0).1, old(e), empty().push(old(it)).add(old(rest)).drop_first())` |
| off R4 `assert(xs + (seq![it] + rest) =~= xs.push(it) + rest);` | ✗ postcondition `items(s, a, e, xs + (seq![it] + rest)) ==> items(s, a, e, xs.push(it) + rest),` · ✘ `items(old(s), old(a), old(e), old(xs).push(old(it)).add(old(rest)))` |

In the exercise the fwd step needs the third shape: the tail without its first child is the
shorter tail, `tail.drop_first() =~= cs.subrange(k + 1, cs.len())` (W1 has it).

**R5 · a lemma call inside `assert forall … implies … by { … }`** changes the **context** for one
arbitrary value: the call's `ensures` holds for that value, and the `assert forall` turns it into a
`forall`. This is how a uniqueness lemma about two values says "every value at `p` is this one".
In the exercise the value is the tail's first child `tail[0]`, and the lemma says it is the `c`
that `parse_child` returned. Placeholders: `n` with `lc_at(s, p, n)`, an arbitrary `m`.

| Experiment | Verifier |
|---|---|
| off R5 `r3_unique(s, p, n, m);` | ✗ assertion `assert forall\|m: nat\| m < 256 && #[trigger] lc_at(s, p, m) implies m == n by {` |

### Choosing a trigger

**R6 · `#![trigger t]` on a `forall`** changes the **context**: the `forall` is used only for
values whose term `t` appears in the proof. With no trigger written, Verus picks one, and for
"every decomposition of `[p, e)` extends `xs`" it picks the left side, `items(s, p, e, rest)`.
Where that `forall` is used, after the loop and in the back step, the terms at hand are on the
right side, `items(s, a, e, xs + rest)`, so the automatic trigger never fires. `#![trigger …]`
goes right after the binder `|rest: …|`. Placeholders: a prefix `xs` that ends at `p == e`.

| Experiment | Verifier |
|---|---|
| off R6 `#![trigger items(s, a, e, xs + rest)]` | ✗ postcondition `items(s, a, e, xs),` · ✘ `item_at(old(s), old(a), old(e), old(xs).index(0))` |

### Worked combination

**W1 · R1 + R4 + R6:** split the window `[a, e)` into the guide's items, or None. The loop keeps two
invariants beside `a <= p <= e <= s.len()`:

- **back** (for Some): every split `rest` of `[p, e)` extends `done` to a split of `[a, e)`,
  `forall|rest| items(s@, p, e, rest) ==> items(s@, a, e, done@ + rest)`, triggered on its right
  side (R6). After the loop `p == e`, and the empty `rest` gives the Some ensures, once
  `done@ + empty =~= done@`.
- **fwd** (for None): every split `its` of `[a, e)` has at least `done.len()` items, and its
  tail after them splits `[p, e)`. Before the loop the tail is the whole split; when no item fits
  at `p`, no tail splits `[p, e)`, so no split of `[a, e)` exists. The None branch needs no proof.

In the body both are re-proved for the next `p` with an `assert forall` each, before `done.push`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(its.subrange(0, its.len() as int) =~= its);` | ✗ assertion `implies items(s@, a as int, e as int, its.subrange(0, its.len() as int)) by {` |
| probe `assert(forall\|its: Seq<(usize, usize)>\| !items(s@, a as int, e as int, its));` | ✓ known |
| off W1 `r4_cons(s@, a as int, e as int, done@, it, rest);` | ✗ assertion `implies #[trigger] items(s@, a as int, e as int, done@.push(it) + rest) by {` |
| off W1 `assert(tail.drop_first() =~= its.subrange(done@.len() + 1 as int, its.len() as int));` | ✗ assertion `&& items(s@, it.1 as int, e as int, its.subrange(done@.len() + 1 as int, its.len() as int)) by {` · ✘ `items(s.view(), it.1, e, its.subrange(done.view().len() + 1, its.len()))` |
| off W1 `assert(done@ + Seq::<(usize, usize)>::empty() =~= done@);` | ✗ postcondition `r matches Some(its) ==> items(s@, a as int, e as int, its@),` · ✘ `items(old(s).view(), old(a), old(e), its.view())` |

The exercise's loop is W1 with `decomp` for `items` and `parse_child` for `r1_window`. One step
is new: an item is fixed by its length byte, but a child is fixed only through uniqueness, so the
fwd block first calls `lemma_child_unique(buf@, pos as int, end as int, tail[0], c)` (R5).

## Traps

- **The bound is `end`, not `buf.len()`** (R1). A child that ends inside `buf` but past `end`
  passes every room test written against `buf.len()`, and fails `child_at`'s `ve <= e`.
- **Room tests subtract.** `pos` is not attacker-chosen here, but `n` is: `pos + 2 + n` can only
  be computed after `n <= end - pos - 2` is known.
- **`tag & 31 != 31` needs no `bit_vector`.** The exec test and the spec are the same term, so the
  verifier matches them without knowing what `&` means. The exec test `tag % 32 != 31`, which
  means the same, fails the `Some` ensures of `parse_child` and its None `assert forall`.
- **An `==` inside a spec fn is not extensional** (R2). Each accepted length form needs its own
  `=~=`; M185's `Some` branches did not, because there the `==` was written in the `ensures`.
- **The back invariant needs its trigger** (R6). Without it the invariant is still accepted,
  but the back step and the final `Some` fail: the invariant is true and never used.
- **Re-prove both invariants before `parsed.push(c)` and `pos = c.2`.** Inside the `assert forall`
  blocks, `parsed@` and `pos` must still be the old values that the invariants talk about.
- **`parse_child`'s None needs no arithmetic lemma.** One line,
  `assert forall|c| child_at(buf@, pos as int, end as int, c) implies false by { assert(buf@[pos + 1] == der_len((c.2 - c.1) as nat)[0]); }`,
  also rules out a `0x81` form with `n < 128` and a `0x82` form with `hi * 256 + lo < 256`: the
  verifier relates `n / 256` and `n % 256` to `hi * 256 + lo` by itself. With the body empty:
  ✗ assertion on that `assert forall`.
- **The None branch of the loop is free.** fwd plus `parse_child`'s None ensures rule out every
  `cs`; adding a proof there changes nothing.
- **`decomp` takes `int` positions but the triple holds `usize`.** Write `c.2 as int`,
  `cs.subrange(k as int, cs.len() as int)` and `parsed@.len() + 1 as int` where an `int` is needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the child ends inside the parent | `if n <= end - pos - 1 - k { … }` | R1 |
| a header equals its spec encoding (inside a spec fn) | `assert(buf@.subrange(pos + 1, vs) =~= der_len(n as nat));` | R2 |
| two encodings at one place are equal | `assert(der_len(n)[0] == buf[p]);` | R3 |
| unfold a first-element spec fn on `seq![c] + rest` | `assert((seq![c] + rest).drop_first() =~= rest);` | R4 |
| move `c` from the tail to the prefix | `assert(xs + (seq![c] + rest) =~= xs.push(c) + rest);` | R4 |
| the tail after one more child | `assert(tail.drop_first() =~= cs.subrange(k + 1, cs.len() as int));` | R4, W1 |
| a uniqueness lemma for every value | `assert forall\|x\| P(x) implies x == c by { lemma(…, x, c); }` | R5 |
| pick the trigger of a `forall` | `forall\|rest\| #![trigger f(xs + rest)] g(rest) ==> f(xs + rest)` | R6 |
| Some from the back invariant | `assert(xs + Seq::<T>::empty() =~= xs);` after the loop | W1 |
| the fwd invariant at the start | `assert forall\|cs\| … implies D(cs.subrange(0, cs.len() as int)) by { assert(cs.subrange(0, cs.len() as int) =~= cs); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
