# H031 · Composable binary codecs: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). The guide's trait **Glyph** stands for `Codec`, **bool**
for `u8`/`u16`, and the blanket impl for **`Twin<G>`** for `Pair<A, B>`. Entry **Rn** is the free fn
**rn_…**, except **R3**, which is **Twin's law_width**; **W1** is **Twin's law_first** and **W2** is
**Twin's read**. Toggle a step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, `Seq` with `+`
and `subrange`, `spec fn`, `proof fn`, `match` on an `Option`; and M061/M062: a trait with
`spec fn` members and method contracts, `impl Trait for S`, a generic fn over `T: Trait`,
`old`/`final` of a `&mut` parameter. **New here:** a static trait spec fn (no `self`); laws as
`proof fn` members of a trait, called as lemmas; a blanket impl `impl<A: Trait, B: Trait> Trait
for Pair<A, B>` whose proofs are built from its parameters' laws; `=~=` to make an unknown spec fn
see two equal byte sequences as equal; a `match` in a proof fn; chained calls on a `&mut Vec`
out-parameter; a law in a `proof { }` block to pin down a position cast.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H031` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at an `ensures` in the **trait**, `at the end of the function body` of an impl's fn | that impl's body does not establish the trait's ensures for its type | the missing law call or `=~=` (R4, R5, R6, R10); the impl does not restate the contract |
| postcondition not satisfied on a `T::dec(…) == …` clause, with a tree such as `dec(…).0 =~= old(x)` ✘ | the verifier knows nothing about `T::dec` at that argument | call the law that speaks of it (R4), or join the law's argument to this one with `=~=` (R5, R6, R10) |
| assertion failed on an `=~=` | the two sequences are not known to have the same length and elements | the fact it needs, often a length from a law (W1's `law_width`) |
| precondition not satisfied at `T::decode(buf, p)` (`T::read(v, j)` in the guide), pointing at `pos <= buf.len()` in the trait | the position returned by the previous call is only a cast `(pos + n) as usize`, not known to be `<= buf.len()` | `dec_len` in a `proof { }` block before the first call (R9) |
| possible arithmetic underflow/overflow on `pos + 2` | exec `+` on `usize`; `pos <= buf.len()` does not bound `pos + 2` | test `buf.len() - pos >= 2` (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met: value may be out of range of the target type | the `(pos + n) as usize` cast in decode's ensures, printed beside a real failure | not an error; fix the failure next to it |

In the trees, `x.enc() + rest` is written `x.enc().add(rest)`, `%return` is the result, `clip(usize,
e)` is `e as usize`, and `old(x)` is the parameter `x`.

---

## Part 1 · `u8`'s and `u16`'s `encode` and `decode`

Statement: `u8` is encoded as its one byte; `u16` as two bytes, low byte `x % 256` first, then
`x / 256`. `encode` pushes those bytes onto `out`; `decode(buf, pos)` returns the value read from
`buf` at `pos` and the position after it, or `None` when too few bytes are left.

### A static spec fn, concrete and generic

**R1 · a static spec fn of a trait** (no `self`, written `G::first(s)`, or `T::dec(s)` in the
exercise) changes the **context** only where the type is known. Inside `impl Glyph for bool`, and
anywhere `bool` is named, its body is known, so the verifier unfolds it, and bool's laws verify with
empty bodies (as `u8`'s and `u16`'s do). In code generic over `G` it is only a name: nothing about
`G::first` is known except what `G`'s laws say once they are called (R4). Placeholders: `G: Glyph`.

| Experiment | Verifier |
|---|---|
| probe `assert(<bool as Glyph>::first(seq![1u8, 7u8]) == Some(true));` | ✓ known |
| probe `assert(G::first(Seq::<u8>::empty()) is None);` | ✗ unknown |

### Room for two bytes

**R2 · a room test on a position** changes the **goal list**: `i + 2 <= v.len()` is exec
arithmetic, so `i + 2` gets an overflow goal, and `i <= v.len()` does not rule out
`i + 2 > usize::MAX`. `v.len() - i >= 2` asks the same question and cannot underflow. Placeholders:
`v: &Vec<u8>`, `i: usize` with `i <= v.len()`.

| Experiment | Verifier |
|---|---|
| probe `let bad = i + 2 <= v.len();` | ✗ overflow `let bad = i + 2 <= v.len();` · ✘ `i + 2 < 4294967296` · ✘ `i + 2 < 18446744073709551616` |

The two `✘` lines are Verus checking both possible sizes of `usize` (32 and 64 bits).

## Part 2 · `Pair`'s `roundtrip`, and the milestone `lemma_dec_first`

Statement: `Pair<A, B>` encodes `a`'s bytes then `b`'s. Its `dec` reads an `A` from the front, then
a `B` from the bytes after the `n` that `A` used, and returns both with `n + m`. Prove `roundtrip`
for every `A` and `B`: decoding `x.enc() + rest` gives back `x` and `x.enc().len()`.

### A blanket impl

**R3 · `impl<G: Glyph> Glyph for Twin<G>`** changes the **goal list**: each law of `Twin` is proved
once, for every `G`. Inside it `G` is unknown, as in R1's generic fn. `Twin`'s own spec fn bodies
are known there, but they are built from `G`'s, so each proof calls `G`'s laws (R4) on `Twin`'s
parts. Placeholders: `Twin<G> { l, r }`, two glyphs side by side; `width() == 2 * G::width()`.

| Experiment | Verifier |
|---|---|
| off R3 `G::law_width(x.l);` | ✗ postcondition `x.ink().len() == Self::width(),` |
| off R3 `G::law_width(x.r);` | ✗ postcondition `x.ink().len() == Self::width(),` |

The failure points at the law's `ensures` **in the trait**: an impl's proof fn restates no contract.

### Calling a law

**R4 · `G::law_first(x, t);`** (a trait's `proof fn`, called as a lemma) changes the **context**:
its `ensures` becomes known for those arguments, and only for them. In generic code it is the only
source of facts about `G`'s spec fns. A law with no `self` is called on the type, `A::roundtrip(…)`,
`T::dec_len(…)`; with a reference `x: &T` in exec code, pass `*x`. Placeholders: `G: Glyph`, `x: G`,
`t: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| off R4 `G::law_first(x, t);` | ✗ postcondition `G::first(x.ink() + t) == Some(x),` · ✘ `first(old(x).ink().add(old(t))).0 =~= old(x)` |
| off R4 `G::law_width(x);` | ✗ postcondition `x.ink().len() == G::width(),` · ✘ `old(x).ink().len() == width()` |

### Two ways to write the same bytes

**R5 · `assert(a + b + c =~= a + (b + c));`** changes the **context**. A law about
`G::first(x.ink() + t)` says nothing about `G::first` of a sequence written another way, even an
equal one: the verifier compares the arguments of an unknown spec fn as terms, not element by
element. After the `=~=` the two arguments are known equal, so `G::first` gives the same result on
both. `+` on `Seq`s groups to the left: `x.ink() + y + t` is `(x.ink() + y) + t`. One rewrite
needs no `=~=`: vstd's default lemma `Seq::add_empty_right` says `s + Seq::empty() == s`, so a law
about `G::first(x.ink() + Seq::empty())` already speaks of `G::first(x.ink())`. Placeholders:
`x: G`, `y t: Seq<u8>`.

| Experiment | Verifier |
|---|---|
| probe `assert(G::first(x.ink() + y + t) == G::first(x.ink() + (y + t)));` | ✗ unknown |
| probe `assert(G::first(x.ink() + Seq::empty()) == G::first(x.ink()));` | ✓ known |
| off R5 `assert(x.ink() + y + t =~= x.ink() + (y + t));` | ✗ postcondition `G::first(x.ink() + y + t) == Some(x),` |

The first probe fails: equal arguments are not found by themselves inside `G::first`. This is the
milestone `lemma_dec_first` on other objects. The second passes only because of
`Seq::add_empty_right`; that is why `write_then_read` needs no `=~=` between `x.enc() +
Seq::empty()` and `x.enc()`.

**R6 · `assert((p + q).subrange(p.len() as int, (p + q).len() as int) =~= q);`** changes the
**context**: the bytes after a prefix `p` are what followed it. As in R5, it is needed when that
subrange sits inside an unknown spec fn. Pair's `dec` reads `B` from such a subrange, and so does
`write_then_read`'s decode. Placeholders: `p t: Seq<u8>`, `x: G`.

| Experiment | Verifier |
|---|---|
| off R6 `assert((p + x.ink() + t).subrange(p.len() as int, (p + x.ink() + t).len() as int) =~= x.ink() + t);` | ✗ postcondition `G::first((p + x.ink() + t).subrange(p.len() as int, (p + x.ink() + t).len() as int)) == Some(` |

### Worked combination

**W1 · R5 + R4 + R6:** `Twin`'s `law_first`. Regroup the bytes so `G`'s law applies to `l`
(R5, R4); `law_width` gives `l`'s ink length, which is where `Twin`'s `first` starts reading `r`
(R4); the bytes from there are `r`'s ink + `t` (R6); then `G`'s law on `r`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(x.l.ink() + x.r.ink() + t =~= x.l.ink() + (x.r.ink() + t));` | ✗ postcondition `Self::first(x.ink() + t) == Some(x),` · ✘ `first(old(x).ink().add(old(t))).0.l =~= old(x).l` |
| off W1 `G::law_first(x.l, x.r.ink() + t);` | ✗ postcondition `Self::first(x.ink() + t) == Some(x),` · ✘ `first(old(x).ink().add(old(t))).0.l =~= old(x).l` |
| off W1 `G::law_width(x.l);` | ✗ assertion `assert(s.subrange(G::width() as int, s.len() as int) =~= x.r.ink() + t);` |
| off W1 `assert(s.subrange(G::width() as int, s.len() as int) =~= x.r.ink() + t);` | ✗ postcondition `Self::first(x.ink() + t) == Some(x),` · ✘ `first(old(x).ink().add(old(t))).0.r =~= old(x).r` |
| off W1 `G::law_first(x.r, t);` | ✗ postcondition `Self::first(x.ink() + t) == Some(x),` · ✘ `first(old(x).ink().add(old(t))).0.r =~= old(x).r` |

The `✘` line tells which half is missing: `.l` for the first glyph, `.r` for the second. In the
exercise there is no `law_width` step: `Pair`'s `dec` starts `B` at the `n` that `A::dec` returned,
and `roundtrip` already says that `n` is `x.a.enc().len()`.

## Part 3 · `Pair`'s `dec_len`

Statement: whatever `Pair`'s `dec` returns uses at most `s.len()` bytes.

**R7 · `match e { None => {}, Some(g) => { … } }` in a proof fn** changes the **context** in each
arm: in the `Some` arm `e == Some(g)` is known and `g` has a name, so a law can be called on it, or
on something built from it. The `ensures` form `e matches Some(g) ==> P(g)` is the same case split,
written in spec code. In the exercise the name you need is `n`, from `Some((_, n))`. Placeholders:
`s: Seq<u8>`, `G: Glyph`.

| Experiment | Verifier |
|---|---|
| off R7 `G::law_width(g);` | ✗ postcondition `G::first(s) matches Some(g) ==> g.ink().len() == G::width(),` · ✘ `g.ink().len() == width()` |

## Part 4 · `Pair`'s `encode`

Statement: append `a`'s bytes, then `b`'s, to `out`.

**R8 · `x.draw(out);` on a `&mut Vec` out-parameter** changes the **context**: afterwards `out@`
is what `draw`'s `ensures` says, in terms of `out@` before the call, so two calls chain. The
`ensures` groups the bytes the other way from what the calls give, and still verifies: an `==`
between two `Seq`s written in an `ensures` or `assert` is proved element by element (contrast R5,
where the equal sequences sit inside an unknown spec fn). `let ghost o = out@;` names `out@` at
entry for asserts in the body. Placeholders: `x y: &G`, `out: &mut Vec<u8>`.

| Experiment | Verifier |
|---|---|
| probe `assert(out@ == o + x.ink());` | ✓ known |
| off R8 `y.draw(out);` | ✗ postcondition `final(out)@ == old(out)@ + (x.ink() + y.ink()),` |
| probe `assert(out@ == o + (x.ink() + y.ink()));` | ✓ known |

## Part 5 · `Pair`'s `decode`, and the milestones `lemma_dec_in_bounds` and `lemma_dec_shift`

Statement: run `Pair`'s `dec` on `buf` from `pos` in exec code: call `A::decode`, then
`B::decode` at the position it returned, and return the pair with the final position.

### The position after the first call

**R9 · a law in a `proof { }` block of an exec fn** changes the **context** for the exec code after
it. `read`'s `ensures` gives the next position `j` only as `(i + G::width()) as usize`: a cast, equal
to `i + G::width()` only when that fits. `law_short` on the bytes from `i` says it does (a glyph
there needs `G::width() <= v.len() - i`), so `j <= v.len()`, the `requires` of the next `read`. In
the exercise the law is `dec_len`, and the milestone `lemma_dec_in_bounds` states it at an offset.
Placeholders: `v: &Vec<u8>`, `i: usize`.

| Experiment | Verifier |
|---|---|
| off R9 `proof { G::law_short(v@.subrange(i as int, v.len() as int)); }` | ✗ precondition `G::read(v, j)` |
| probe `assert(j == i + G::width());` | ✓ known |

### A subrange of a subrange

**R10 · `assert(s.subrange(i, j).subrange(k, j - i) =~= s.subrange(i + k, j));`** changes the
**context**: a subrange of a subrange is one subrange of `s`, at the summed offset. The lengths
agree by themselves; the `=~=` makes the verifier compare the elements. As in R5, it matters only
under an unknown spec fn. This is the milestone `lemma_dec_shift` on other objects. Placeholders:
`s: Seq<u8>`, `0 <= i <= j <= s.len()`, `0 <= k <= j - i`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(i, j).subrange(k, j - i).len() == s.subrange(i + k, j).len());` | ✓ known |
| off R10 `assert(s.subrange(i, j).subrange(k, j - i) =~= s.subrange(i + k, j));` | ✗ postcondition `G::first(s.subrange(i, j).subrange(k, j - i)) == G::first(s.subrange(i + k, j)),` |

### Worked combination

**W2 · R9 + R10:** `Twin`'s `read`. `law_short` first, so the position `j` that the first `read`
returns is `i + G::width()` and a valid start (R9). Then the bytes from `j` are the bytes from `i`
with `G::width()` skipped (R10), which is where `Twin`'s `first` reads `r`.

| Experiment | Verifier |
|---|---|
| off W2 `proof { G::law_short(s); }` | ✗ assertion `assert(s.subrange(G::width() as int, s.len() as int) =~= v@.subrange(j as int, v.len() as int));` · ✗ precondition `G::read(v, j)` |
| off W2 `assert(s.subrange(G::width() as int, s.len() as int) =~= v@.subrange(j as int, v.len() as int));` | ✗ postcondition `Some(g) => r == Some((g, (i + Self::width()) as usize)),` · ✘ `%return.0.0.r =~= g.r` |

## Part 6 · `write_then_read`

Statement: for any codec `T`, encode `x` at the end of `buf` and decode it back from the old end.
The result is `x` itself, ending at the new end of `buf`. No new entries: the encode call is R8's,
the law call R4's (on `*x`, with `rest` the empty sequence), and the step that says which bytes
`decode` sees is R6's `=~=`, with `old(buf)@` as the prefix. The law speaks of
`T::dec(x.enc() + Seq::empty())` and needs no second `=~=` to reach `T::dec(x.enc())`: that is the
`+ Seq::empty()` exception in R5.

## Traps

- **Inside `Pair`'s impl, `A::dec` and `B::dec` are unknown** (R1, R3). `u8`'s and `u16`'s laws
  prove themselves, `Pair`'s do not: every fact about `A::dec` comes from an `A::…` law call (R4).
- **Equal sequences inside `T::dec` are not seen as equal** (R5). A law about
  `T::dec(x.enc() + t)` does not apply to `T::dec(e)` for an `e` that is equal but written another
  way: regrouped (R5), a subrange of a concatenation (R6), a subrange of a subrange (R10). One
  `=~=` per mismatch joins them. The exception is `s + Seq::empty()`, which vstd's default lemma
  `Seq::add_empty_right` already equates with `s` (R5's second probe).
- **decode's position is a cast** (R9). `(pos + n) as usize` equals `pos + n` only if it fits. Call
  `dec_len` (or `lemma_dec_in_bounds`) before the first `decode`, or the second call's `requires`
  and the final position are unknown.
- **`pos + 2 <= buf.len()` can overflow** (R2). Write `buf.len() - pos >= 2`.
- **`x` is a reference in `write_then_read`.** A law takes a value: `T::roundtrip(*x, …)`.
- **An impl restates no contract.** A `requires` on an impl fn is rejected: "trait method
  implementation cannot declare requires clauses".
- **`subrange` takes `int`.** Write `buf@.subrange(pos as int, buf.len() as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about an unknown `T`'s spec fn | call its law: `A::roundtrip(x.a, t);`, `T::dec_len(s);` | R4 |
| a law on a reference in exec code | `proof { T::roundtrip(*x, Seq::empty()); }` | R4 |
| room for two bytes at `pos` | `if buf.len() - pos >= 2 { … }` | R2 |
| regroup a concatenation | `assert(x.enc() + y + rest =~= x.enc() + (y + rest));` | R5 |
| the bytes after a prefix | `assert((p + q).subrange(p.len() as int, (p + q).len() as int) =~= q);` | R6 |
| a subrange of a subrange | `assert(s.subrange(p, s.len() as int).subrange(n, s.len() - p) =~= s.subrange(p + n, s.len() as int));` | R10 |
| name the length inside an `Option<(T, nat)>` | `match A::dec(s) { None => {}, Some((_, n)) => { … } }` | R7 |
| append two encodings | `self.a.encode(out); self.b.encode(out);` | R8 |
| the position after a decode is exact | `proof { lemma_dec_in_bounds::<A>(buf@, pos as int); }` before the call | R9 |
| a generic helper at a given type | `lemma_dec_shift::<B>(buf@, pos as int, p - pos);` | R9, R10 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
