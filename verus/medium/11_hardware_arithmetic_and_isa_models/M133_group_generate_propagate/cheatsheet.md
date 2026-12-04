# M133 · Group generate and propagate: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `Seq` with `s[i]`,
`s.len()` and `s.drop_first()`, `if`/`else` in proofs. Also, from M132: induction by a `proof fn`
that calls itself, pairs (tuples) in spec code, and `=~=` to unfold a spec fn on `seq![x] + s`. M132 also has the induction whose recursive
call takes a new argument (its call passes the new carry); R1 recalls it on the guide's objects.
**New here:** `struct` values in spec code, unfolding on a concatenation `s1 + s2`, and lemmas
called at arguments you choose.

**The model (this topic's convention).** A word of any width is a `Seq<bool>`, **least significant
bit first**. `full_add(a, b, c)` is one full adder (sum bit `a ^ b ^ c`, where `^` on `bool` is xor,
and the carry, true when at least two of `a, b, c` are). `ripple(a, b, cin)` chains `a.len()` of them
from bit 0 up, and `ripple_cout(a, b, cin)` is its carry out. A carry-lookahead adder does not wait
for that chain. It summarizes each **block** of bit positions by a pair `GP { g, p }`: **generate**
`g`, the block sends out a carry even when its carry-in is false, and **propagate** `p`, its carry
out equals its carry-in, whichever that is (a block that generates does not propagate: here `g` and
`p` are never both true). One position has `g = a[i] && b[i]` and `p = a[i] ^ b[i]`. `comb(hi, lo)` is the
pair of block `lo` with block `hi` just above it: it generates if `hi` does, or if `hi` propagates
what `lo` generates, and it propagates if both do. `group(a, b)` is the pair of all positions. The
three lemmas are the lookahead algebra. (1) says a block's carry out is `g || (p && cin)`. (2) says
the pair of two adjacent blocks is `comb` of their pairs. (3) puts the two together: carries chain
across blocks.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M133` checks that.
To try a step of the exercise, work on a copy of `problem.rs` and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | what the verifier knows at the end does not imply that clause | the missing fact: an induction call at the right argument (R1), R3's equality, a lemma call (R4) |
| a ✔/✘ tree that splits a struct equality into `.g` and `.p` (or `.any` and `.all`) | `x == y` on structs is checked field by field; `✘` marks the fields not proved | look for what is missing about the struct-valued spec fn, usually its unfolding (R3) or a hypothesis (R1) |
| assertion failed on a probe `assert(F);` | `F` is not known at that point | the step after the probe, or a lemma call that gives `F` |
| could not prove termination | the recursive call's argument is not shown to be shorter | call it on `s.drop_first()` inside the branch where `s.len() > 0` |

In the trees Verus writes `s1 + s2` as `s1.add(s2)`, `s[i]` as `s.index(i)`, and `old(a)` for the
parameter `a` (a proof fn's parameters never change, so `old(a)` is just `a`). A tree for a boolean
goal often lists a case split, such as `false ✘` or `!(s.index(0)) ✘`: the solver's attempt to
decide each case.

---

## Part 1 · `cout_lookahead`

Statement: for `a`, `b` of the same length, the carry out of rippling `a`, `b` with carry-in `cin` is
`group(a, b).g || (group(a, b).p && cin)`.

### Induction where the recursion changes an argument

**R1 · a recursive call at a new argument** changes the **context**. The guide's `scan(s, acc)`
recurses on the tail with a new accumulator, `acc ^ s[0]`. The induction hypothesis that helps is
the lemma for the tail **at that new accumulator**, so the call is `r1_scan(s.drop_first(),
acc ^ s[0]);`: afterwards its `ensures` at those arguments is known. The lemma's `ensures` holds for
every `acc`, so any spec expression may go there. Placeholders: the guide's `parity(s)`, true when
an odd number of bits are true, and `scan(s, acc)`, the same computed by a running accumulator.
In the exercise, `ripple` passes a new carry to the tails.

| Experiment | Verifier |
|---|---|
| probe `assert(scan(s.drop_first(), acc ^ s[0]) == (acc ^ s[0] ^ parity(s.drop_first())));` | ✗ unknown |
| off R1 `r1_scan(s.drop_first(), acc ^ s[0]);` | ✗ postcondition `scan(s, acc) == (acc ^ parity(s))` · ✘ `old(acc) ^ parity(old(s))` |

The probe sits before the call: there the hypothesis is not known yet. A call at the old
accumulator, `r1_scan(s.drop_first(), acc)`, gives a fact about the wrong value and does not help.

### Structs in spec code

**R2 · struct values** change nothing by themselves: they are entries of probes only, to show what
the verifier already knows. `Tally { any: e1, all: e2 }` builds a value, `x.any` reads a field, and
`x == y` on structs means "every field equal". The verifier proves a struct equality from the
fields, and uses the fields of an equal struct, with no step. Laws of a join built from `&&` and
`||` on the fields (an identity element, associativity) are known the same way; a false law still
fails. Placeholders: the guide's `Tally { any, all }` (whether any bit of a run is true, whether all
are) and `join(x, y)`, the tally of run `x` followed by run `y`.

| Experiment | Verifier |
|---|---|
| probe `assert(Tally { any: x.any, all: x.all } == x);` | ✓ known |
| probe `assert(join(x, Tally { any: false, all: true }) == x);` | ✓ known |
| probe `assert(join(join(x, y), z) == join(x, join(y, z)));` | ✓ known |
| probe `assert(join(x, y) == x);` | ✗ unknown |

The exercise's boolean algebra on `comb` (the base case, the step's rewriting, the regrouping of
three blocks) needs nothing, for the same reason.

## Part 2 · `group_concat`

Statement: for `a1`, `b1` of the same length and `a2`, `b2` of the same length, the pair of the block
`a1 + a2` (with `a2`'s bits above `a1`'s) is `comb(group(a2, b2), group(a1, b1))`.

### Unfolding on a concatenation

**R3 · `assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);`** changes the **context**.
`s1 + s2` is `s1` followed by `s2`. To unfold a first-element spec fn (`parity`, or the exercise's
`group`) on it, the verifier needs "drop the first element of `s1 + s2` and you get `s1`'s tail
followed by `s2`", true when `s1` is not empty. It does not see that by itself: state the equality
in an `assert`. `=~=` (equal element by element) is the idiomatic form; plain `==` between the two
sequences works as well (the probe below). Afterwards the unfolding reaches
`parity(s1.drop_first() + s2)`. The first element, `(s1 + s2)[0] == s1[0]`, is known without help. Placeholders: `s1 s2: Seq<bool>`,
`s1.len() > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert((s1 + s2)[0] == s1[0]);` | ✓ known |
| probe `assert((s1 + s2).drop_first() == s1.drop_first() + s2);` | ✓ known |
| off R3 `assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);` | ✗ postcondition `parity(s1 + s2) == (s1[0] ^ parity(s1.drop_first() + s2))` |

### Worked combination

**W1 · R1 + R2 + R3:** `tally(s1 + s2) == join(tally(s1), tally(s2))`, by induction on `s1` with
`s2` fixed. Base, `s1` empty: `s1 + s2` is `s2`, and joining the empty tally changes nothing, so
there is nothing to add. Step: the hypothesis for `s1`'s tail with the same `s2` (R1), and what
`s1 + s2` drops to (R3). The struct equality and the regrouping of `join` are automatic (R2).

| Experiment | Verifier |
|---|---|
| probe `assert(tally(s1 + s2) == tally(s2));` | ✓ known |
| off W1 `w1_tally_concat(s1.drop_first(), s2);` | ✗ postcondition `tally(s1 + s2) == join(tally(s1), tally(s2))` · ✘ `tally(old(s1).add(old(s2))).any == join(tally(old(s1)), tally(old(s2))).any` · ✘ `tally(old(s1).add(old(s2))).all == join(tally(old(s1)), tally(old(s2))).all` |
| off W1 `assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);` | ✗ postcondition `tally(s1 + s2) == join(tally(s1), tally(s2))` · ✘ `tally(old(s1).add(old(s2))).any == join(tally(old(s1)), tally(old(s2))).any` · ✘ `tally(old(s1).add(old(s2))).all == join(tally(old(s1)), tally(old(s2))).all` |

The probe is in the base case: the empty front needs no `=~=`. The exercise has two sequences on
each side, so its step needs the R3 fact twice, once for each concatenation.

## Part 3 · `cout_concat`

Statement: for the same lengths as Part 2, the carry out of rippling the block `a1 + a2` is the
carry out of rippling `a2` with, as carry-in, the carry out of rippling `a1`.

### Lemmas as tools

**R4 · a lemma call at arguments you choose** changes the **context** by one instance of the
lemma's `ensures`. `r1_scan(s, e);` gives `scan(s, e) == (e ^ parity(s))` for whatever `e` is, even
a spec value such as `e = scan(s, acc)`. A proof that needs the fact at two points calls the lemma
twice, once at each. Placeholders: the guide's `scan`, `parity` and R1's lemma.

| Experiment | Verifier |
|---|---|
| off R4 `r1_scan(s, acc);` | ✗ postcondition `scan(s, scan(s, acc)) == acc` |
| probe `assert(scan(s, scan(s, acc)) == (scan(s, acc) ^ parity(s)));` | ✗ unknown |
| off R4 `r1_scan(s, scan(s, acc));` | ✗ postcondition `scan(s, scan(s, acc)) == acc` |

The probe sits between the two calls: the fact at the inner value is not known until the second
call.

### Worked combination

**W2 · R4 + W1:** `tally(s1 + s2 + s3) == join(tally(s1), join(tally(s2), tally(s3)))`, with no
induction. `s1 + s2 + s3` is `(s1 + s2) + s3`, so W1 at `s1 + s2` and `s3` splits off `s3`, and W1 at
`s1` and `s2` splits the rest. R2's regrouping finishes.

| Experiment | Verifier |
|---|---|
| off W2 `w1_tally_concat(s1 + s2, s3);` | ✗ postcondition `tally(s1 + s2 + s3) == join(tally(s1), join(tally(s2), tally(s3)))` |
| off W2 `w1_tally_concat(s1, s2);` | ✗ postcondition `tally(s1 + s2 + s3) == join(tally(s1), join(tally(s2), tally(s3)))` |

The exercise has three carry outs in its `ensures` and one pair of a concatenation, so it needs
four calls: one per carry out, at that carry out's own arguments, and one of Part 2's lemma.

## Traps

- **The induction call takes the new carry**, as in M132. `ripple` hands bit 0's carry,
  `full_add(a[0], b[0], cin).1`, to the tails. Called with `cin` there, the hypothesis is about the
  wrong carry-in, and the ensures fails.
- **`group` does not unfold on `a1 + a2` by itself** (R3). The step needs the `=~=` fact for
  `a1 + a2` **and** for `b1 + b2`; with either one missing, both fields of the struct equality fail.
- **The base case of Part 2 is free.** With `a1` and `b1` empty, the verifier knows `a1 + a2` is
  `a2` and that `comb` with the empty block's pair `GP { g: false, p: true }` changes nothing.
- **Associativity of `comb` is free** (R2), but the step of Part 2 does need it: the hypothesis
  gives `comb(comb(x, y), z)`, and the goal wants `comb(x, comb(y, z))`.
- **Part 3 needs no induction.** Each `ripple_cout` in
  its `ensures` needs its own call of Part 1, including the one whose carry-in is
  `ripple_cout(a1, b1, cin)`.
- **Propagate is xor here.** `p = a[i] ^ b[i]` (some books use `a[i] || b[i]`, under which a
  block can both generate and propagate; both give the same carries). Nothing in the proofs
  depends on the choice.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction where the recursion changes an argument | `lemma(s.drop_first(), new_acc);`, with `new_acc` the value the spec fn passes | R1 |
| build, read and compare struct values | `Tally { any: e1, all: e2 }`, `x.any`, `x == y` (field by field, automatic) | R2 |
| laws of a join of `&&`/`\|\|` on fields | nothing: identity and associativity are known | R2 |
| unfold a first-element spec fn on `s1 + s2` | `assert((s1 + s2).drop_first() =~= s1.drop_first() + s2);` (`==` works too) | R3 |
| concatenation with an empty front | nothing: `s1 + s2` is `s2` when `s1.len() == 0` | W1 |
| a lemma's fact at a chosen point, also a spec value | `lemma(s, e);` for each `e` the goal mentions | R4 |
| a fact about three pieces from a two-piece lemma | call it at `(s1 + s2, s3)` and at `(s1, s2)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
