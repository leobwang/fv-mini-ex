# M156 · Frame reference counts: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `Vec` and its view `v@`,
`spec fn`, `proof fn`, a recursive `proof fn` with `decreases`; the allocator pattern of E115: a
`&mut self` method with `old(self)`/`final(self)`, a `Ghost` field updated in `proof { }`, a
`wf()` predicate, a result specified with `match`. **New here:** an overflow test that is also the
`Err` arm, unfolding a last-entry spec fn over a `push` with one `=~=` assert, an induction lemma
about an operation in the middle of a sequence (`update` in the guide, `remove` in the exercise),
using and proving `s.contains(x)` (an exists) with `choose` and a witness, lifting a lemma to every
value with `assert forall … by { … }`, and a `Ghost<int>` parameter that names which
reference to drop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M156` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()`, ✘ on `cnt.view().index(f) == count(…maps, f)` | for some frame the count is not known to match the new `maps` | after a push: the `=~=` assert (R2); after a remove: the lemma lifted to every frame (R5), not only to `f` |
| postcondition not satisfied on a lemma's `ensures` | the induction step is missing a fact | the recursive call, or the `=~=` assert that commutes the operation with `drop_last` (R3), or a witness (R4) |
| postcondition not satisfied on `last <==> !final(self).maps@.contains(f as nat)` | the verifier cannot link "count is 0" to "f is absent" | the count-zero lemma at the new `maps` (R4 inside an induction) |
| postcondition not satisfied on the `match r` clause | the arm for the value returned is not proved; the tree marks the part with ✘ | `Err`: return it only when `c == u32::MAX` (R1); `Ok`: the ghost update |
| possible arithmetic underflow/overflow | an exec `+ 1` may pass `u32::MAX`, or `- 1` may go below 0 | `+ 1`: the early `Err` test (R1); `- 1`: the lifted lemma at `f`, which says the count is at least 1 (R5) |
| assertion failed (on an `assert forall … by { }`) | the block does not prove the body for an arbitrary value | call the lemma inside the block (R5) |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` as
`mut_ref_current(old(self))`, `v[k]` as `v.view().index(k)`, and a ghost field `self.maps@` as
`self.maps`. A parameter `f` in an `ensures` appears as `old(f)`.

---

## Part 1 · `get`

Statement: frames are numbered `0 .. N - 1` with `N = cnt.len()`, and `cnt[f]` is frame `f`'s
reference count. The ghost sequence `maps` lists the frame of every live reference, one entry each,
and `count(s, f)` is the number of entries of `s` equal to `f` (it peels off the last entry).
`wf()` says every entry of `maps` is `< N` and `cnt[f] == count(maps, f)` for every `f < N`.
`get(f)`, for a frame with at least one reference, returns `Err(())` exactly when
`cnt[f] == u32::MAX`, changing nothing; otherwise `Ok(())` with `f` appended to `maps`. It keeps
`wf()` and `N`.

### The overflow test

**R1 · `if c == u32::MAX { return Err(()); }`** changes the **context** of the code after it: there
`c != u32::MAX` is known, so `c + 1` fits in `u32` and its overflow goal is proved. The same test is
the whole proof of the `Err` arm. Placeholders: a counter `c: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `if c == u32::MAX { return Err(()); }` | ✗ overflow `Ok(c + 1)` · ✘ `c + 1 < 4294967296` |

### Unfolding over a push

**R2 · `assert(s.push(x).drop_last() =~= s);`** changes the **context**. Placeholders: `weight(s)`,
the sum of the entries of `s: Seq<nat>`, defined (like `count`) from `weight(s.drop_last())`; a new
entry `x: nat`. The verifier unfolds `weight(s.push(x))` one level by itself, to
`weight(s.push(x).drop_last()) + x`, but it does not see that `s.push(x).drop_last()` is `s`. `=~=`
compares the two element by element, and afterwards the unfolded term is `weight(s)`. In the
exercise the same assert, made once, serves every frame `g`: each `count(maps', g)` the verifier
meets unfolds onto the old `maps`.

| Experiment | Verifier |
|---|---|
| probe `assert(weight(s.push(x)) == weight(s.push(x).drop_last()) + x);` | ✓ known |
| off R2 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `weight(s.push(x)) == weight(s) + x` |

### Worked combination

**W1 · R1-style test + R2 + E115's ghost update:** a `Stock` keeps the total weight `left: u32` of the
items whose weights are the ghost list `items`, with `ok()`: `left == weight(items@)`. `add(x)` fails
when the total would pass `u32::MAX` (the test is `x > u32::MAX - self.left`, since `x` may be
large), changing nothing. Otherwise it adds `x` to `left`, appends `x` to `items` in a proof block,
and uses R2's assert so that `ok()` unfolds to the old total plus `x`.

| Experiment | Verifier |
|---|---|
| off W1 `if x > u32::MAX - self.left { return Err(()); }` | ✗ overflow `self.left = self.left + x;` · ✘ `(mut_ref_current(self)).left + x < 4294967296` |
| off W1 `assert(self.items@.drop_last() =~= t);` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

`get` is W1 with a per-frame count in a `Vec` (read it, test it, `set` it) in place of one total.

## Part 2 · `put`

Statement: `put(f, i)` drops the reference `maps[i] == f`. `i` is a ghost index: the caller names
which entry of `maps` goes, and the index costs nothing at run time (exec code cannot read it, only
`proof { }` code can). `maps` loses entry `i` (`s.remove(i)` shifts the later entries down by one),
and the result is `true` exactly when no entry of `maps` equals `f` any more. It keeps `wf()` and
`N`. Because `put` needs an existing entry, a count can never be decremented below 0: there is no
double free.

### Induction over an operation in the middle

**R3 · a recursive `proof fn` with `decreases s.len()`** is an induction, and it changes the
**context**: the recursive call at `s.drop_last()` is the induction hypothesis. For an operation in
the middle of `s` (here `s.update(i, x)`, entry `i` replaced by `x`) the hypothesis is about
`s.drop_last().update(i, x)`, while the unfolded `weight(s.update(i, x))` talks about
`s.update(i, x).drop_last()`. One `=~=` assert says they are the same sequence. When `i` is the last
index there is nothing to recurse on, and a second `=~=` assert says what is left once entry `i` is
dropped. Placeholders: `s: Seq<nat>`, an index `i: int` with `0 <= i < s.len()`, a value `x: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_weight_update(s.drop_last(), i, x);` | ✗ postcondition `weight(s.update(i, x)) + s[i] == weight(s) + x` |
| off R3 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `weight(s.update(i, x)) + s[i] == weight(s) + x` |
| off R3 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `weight(s.update(i, x)) + s[i] == weight(s) + x` |

For `s.remove(i)` the commuting assert has the same shape. The last-index case needs nothing there:
the verifier already knows that removing the last entry is `drop_last`.

### Contains is an exists

**R4 · `let k = choose|k: int| 0 <= k < s.len() && s[k] == x;` then `assert(t[j] == x);`** changes the
**context**. `s.contains(x)` means "some index `k` has `s[k] == x`". A known `contains` is used by
naming that index with `choose`. A goal `t.contains(x)` is proved only when a term `t[j]` with
`t[j] == x` is already in the context, so the assert supplies the witness `j` (here `k - 1`, since
`t = s.subrange(1, s.len())` starts one entry later). Placeholders: `s: Seq<nat>` that contains `x`
but not at index 0.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(1, s.len() as int).contains(x));` | ✗ unknown |
| off R4 `assert(s.subrange(1, s.len() as int)[k - 1] == x);` | ✗ postcondition `s.subrange(1, s.len() as int).contains(x),` |

In the exercise the witness step sits inside an induction: when `s` contains `f` but its last entry
is not `f`, the index `k` is also an index of `s.drop_last()`. The other direction (count above 0
gives `contains`) needs no help once the induction hypothesis is there.

### A lemma for every value at once

**R5 · `assert forall|x: nat| #[trigger] P(x) by { lemma(.., x); }`** changes the **context**: it
proves `P` for an arbitrary `x` with the lemma call inside the block, and afterwards
`forall x. P(x)` is known. The `#[trigger]` term says where it will be used: at every term of that
shape that appears later. In the exercise, `wf()` after the remove must hold for every frame `g`,
so the remove lemma is needed at every `g`, not only at `f`. Placeholders: as in R3.

| Experiment | Verifier |
|---|---|
| off R5 `r3_weight_update(s, i, x);` | ✗ assertion `assert forall\|x: nat\| #[trigger] weight(s.update(i, x)) + s[i] == weight(s) + x by {` |

The exercise puts the guide's pieces together itself: no W entry has `put`'s shape. It needs two
lemmas about `count` (R3 with `remove`, and R4 inside an induction), R5 to lift the first one, and
then the subtraction, the `set`, the ghost remove, and the second lemma for the result.

## Traps

- **`wf()` is about every frame.** After the remove, the counts of frames other than `f` must still
  match the new `maps`. Calling the remove lemma only at `f` leaves them unproved: lift it (R5).
- **The subtraction needs the lemma too.** `cnt[f] - 1` is safe only because `cnt[f] == count(s, f)`
  and the lemma at `f` says `count(s, f) >= 1` when `s[i] == f`. Put the lifted lemma before the
  subtraction.
- **`count` peels the last entry**, so an induction about `remove(i)` must commute `remove` with
  `drop_last` (R3). The case `i == s.len() - 1` needs nothing.
- **`contains` is an exists.** To prove it, assert the entry at a concrete index; to use it, name the
  index with `choose` (R4).
- **The result must be tied to `contains`.** Returning `c == 0` is right, but the verifier needs the
  count-zero lemma at the new `maps` to see that.
- **`i` is a ghost.** Use it only in `proof { }` blocks and in asserts; exec code cannot read it.
- **The ghost update comes after the lemma's facts about `s`.** Name the old `maps` first
  (`let ghost s = self.maps@;`, or `let s = self.maps@;` inside a proof block) so the facts still
  refer to the old sequence after the update.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `+ 1` on a counter that may be full | `if c == u32::MAX { return Err(()); }` before `c + 1` | R1 |
| unfold a last-entry spec fn over a push | `assert(s.push(x).drop_last() =~= s);` | R2 |
| induction on a sequence | `decreases s.len()`, recursive call at `s.drop_last()` | R3 |
| commute an operation with `drop_last` | `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | R3 |
| use a known `s.contains(x)` | `let k = choose\|k: int\| 0 <= k < s.len() && s[k] == x;` | R4 |
| prove `t.contains(x)` | `assert(t[j] == x);` for a concrete `j` | R4 |
| a lemma at every value | `assert forall\|x: nat\| #[trigger] P(x) by { lemma(.., x); }` | R5 |
| write one entry of a `Vec` | `v.set(j, x);` (then `v@ == old v@.update(j, x)`) | |
| change a ghost field | `proof { self.g@ = self.g@.push(x); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
