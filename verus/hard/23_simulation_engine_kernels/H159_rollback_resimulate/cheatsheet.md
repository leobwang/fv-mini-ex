# H159 · Rollback netcode: a late input gives the state as if it had been known: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the guide item marked **Rn** there:
the spec fn `ok` of `Station` for R3, function **rn_…** for the others. Toggle its step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and
`v@`, `Seq`, `spec fn`, `proof fn`, `proof { }` blocks, `&mut self` with `old(self)`/`final(self)`,
`forall`, a well-formedness predicate that every method requires and gives back, unfolding a
recursive spec fn on sequences (M037). **New here:** a ring in an array `[T; N]`, a ghost history, an
invariant over a window of the history, triggers on `g % N` and how a wrong trigger exhausts the
verifier, equal prefixes of different sequences, a loop that repairs a struct in place.

Words used below. A **frame** is one step of the simulation; frame `k` turns the world before it into
the world after it. A **snapshot** is a saved world. A **ring** is an array of `N` slots where item
number `g` lives in slot `g % N`, so item `g + N` overwrites item `g`. The **window** is the set of
item numbers that are still in the ring: the last `N`. A **prefix** `s.take(g)` is the first `g`
elements of `s`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H159` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Resource limit (rlimit) exceeded, on a whole function | the solver gave up. Here the usual cause is a `forall` without `#[trigger]` | mark the slot number `(g % (C as int))` as the trigger (R4) |
| postcondition not satisfied, on `final(self).wf()` | some conjunct of the invariant is not known at the end | look at the ✘ lines below `wf()`. If all of them carry ✘, check the ring writes first (R1), then the prefixes (R6, R7) |
| invariant not satisfied before loop | the invariant is not known at `k = f` | a missing fact about the old snapshots (R6, R7), or a missing write before the loop |
| invariant not satisfied at end of loop body | one pass does not give the invariant for `k + 1` | the unfolding step (R5, W2), or a write to the wrong slot |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known there | often a missing conjunct in the invariant |
| precondition not met: index in bounds for this access | an array index is not known to be `< N` | index with `… % N` (R1) |
| mismatched types (E0308), on `g % C` in spec code | `g` is an `int` and `C` a `usize` | `g % (C as int)` |
| trigger must be a function call, a field access, or arithmetic operator | `#[trigger] g % n` marks only `g` | parentheses: `#[trigger] (g % n)` |
| cannot call function `vstd::seq::Seq::len` with mode spec | exec code used the ghost history: `let n = self.hist@.len();` | compute from the exec fields, or move the line into `proof { }` (R2) |
| mismatched types (E0308), expected `nat`, or non-primitive cast (E0605), `nat` as `usize` | the same mistake inside a larger exec expression, such as `(self.hist@.len() % C as u64) as usize` | the frame count of compiled code is `self.frame` (R2) |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))`, `old(self)` as
`mut_ref_current(old(self))`, `s.take(g)` as `s.subrange(0, g)` (that is its definition), an array
read `a[i]` as `a.view().index(i)`, and the constant `C` as a call, `C()`. The `@` of a `Ghost` field
disappears.

---

## Part 1 · `wf`

Statement: write the invariant of `Session` (stub: `false`). `new` must establish it, `advance` and
`correct` require it and give it back, and it must say enough about the two arrays for `correct` to
do its work: compiled code has nothing else.

### A ring in an array

**R1 · `a[i] = x`** on an array `[T; N]` changes the **goal list** (`i < N`), then the **context**:
slot `i` holds `x` and the other slots are unchanged. With `i = n % 4` the index goal is free. The
length is part of the type, so no `requires` or invariant mentions it, and the array cannot grow.
Placeholders: `a: &mut [i16; 4]`, the item number `n: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(i == n as int % 4);` | ✓ known |
| probe `a[n as usize] = x;` | ✗ precondition `a[n as usize] = x;` · ✗ postcondition `forall\|k: int\| 0 <= k < 4 && k != n as int % 4 ==> final(a)@[k] == old(a)@[k]` |
| off R1 `a[i] = x;` | ✗ postcondition `final(a)@[n as int % 4] == x` · ✘ `(mut_ref_future(old(a))).view().index(old(n) % 4) == old(x)` |

The exec index of a `u64` frame number is `(n % 4) as usize`. With a `usize` constant `C` it is
`(n % C as u64) as usize`.

### The ghost history

**R2 · `proof { self.all@ = e; }`** on a `Ghost<T>` field changes the **context**: `self.all@ == e`
is known from there on. Until then the field keeps its old value, whatever the exec fields do.
Compiled code cannot read it. Placeholders: `Station::all: Ghost<Seq<i16>>`, every temperature since
the start.

| Experiment | Verifier |
|---|---|
| probe `assert(self.all@ == old(self).all@);` | ✓ known |
| off R2 `proof { self.all@ = self.all@.push(x); }` | ✗ postcondition `final(self).all@ == old(self).all@.push(x)` · ✘ `(mut_ref_future(old(self))).all == (mut_ref_current(old(self))).all.push(old(x))` |

`self.hist = Ghost(e);` in exec code does the same.

### An invariant over a window

**R3 · `forall|g| (g in the window) ==> ring[g % N] == record[g]`** changes the **goal list** of every
method: give it back at the end. It speaks about item numbers `g`, not about slots, so it says which
item a slot holds. The lower end of the window is what makes it provable: writing item `n` destroys
item `n - N`, which leaves the window at the same moment. Placeholders: `Station::ok`, with 4 slots.

| Experiment | Verifier |
|---|---|
| off R3 `&& self.n - 4 <= g` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).last.view().index(g % 4) == (mut_ref_future(old(self))).all.index(g)` |

The failure is in `w1_record`, the method that writes. `r3_new` still verifies: with `n == 0` the
window is empty, so the zeros in the array are never described. In the exercise the inputs form such
a ring. The snapshots do too, but a snapshot is not an element of the history. It is the result of a
fold over a prefix of it (R6).

### Where a forall is used: its trigger

**R4 · `#[trigger]`** decides where the verifier uses a `forall` fact, which changes the **context**: the
body becomes known at every `g` for which a term of the trigger's shape appears, and nowhere else.
`ok()` has the trigger `g % 4`. Item `n - 4` needs the term `(n - 4) % 4`, but the code computes
`n % 4`: the same number, another term. Placeholders: `s: &Station` with `s.ok()`.

| Experiment | Verifier |
|---|---|
| off R4 `assert((s.n - 4) % 4 == s.n % 4);` | ✗ postcondition `x == s.all@[s.n - 4]` |

Without a mark, Verus picks the trigger, and it avoids arithmetic such as `g % 8`. In `r4_mark` it
picks `s@[g]`, which is a chain reaction: the fact at `g` mentions `fill(l0, s.take(g))`, whose
unfolding reads the last cup, `s[g - 1]`. So the fact is used at `g - 1`, and so on through the window.
Placeholders: `p: &[u32; 8]`, the ghost record `s`.

| Experiment | Verifier |
|---|---|
| off R4 `#[trigger]` | ✗ out of resource `fn r4_mark(` |

The exercise's `wf` has the same shape and gives the same error in `restore`, `advance` and
`correct`. Mark the slot number, `#[trigger] (g % (C as int))`, and not one of the reads: with
`#[trigger] self.snaps[…]`, the half about `ins` is used only where `snaps` is read.

## Part 2 · `new`

Statement: a session at frame 0, with `cur` and the ghost start both `w0` and an empty history.

A struct literal sets every field, also the ghost ones: `Ghost(e)` (R2). `[x; C]` is an array of `C`
copies of `x`, which needs `x` to be `Copy`; `World` is. The window is empty (R3), so any array
contents will do. `run(w0, empty) == w0` is known by one unfolding.

## Part 3 · `advance`

Statement: simulate one frame. `hist` grows by `inp`, `cur` is the run over the longer history.

**W1 · R1 + R2 + R3:** `Station::w1_record` stores the next measurement: write the slot, count,
extend the record. `ok()` comes back by itself: for the old `g` in the window, slot `g % 4` is not
the slot just written.

| Experiment | Verifier |
|---|---|
| off W1 `self.last[i] = x;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).last.view().index(g % 4) == (mut_ref_future(old(self))).all.index(g)` |
| off W1 `self.n = self.n + 1;` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).all.len() == (mut_ref_future(old(self))).n` |
| off W1 `proof { self.all@ = self.all@.push(x); }` | ✗ postcondition `final(self).all@ == old(self).all@.push(x)` |

`advance` adds one thing: the snapshots are not elements of the history but runs over its prefixes,
and the history has changed. That is what R6 and R7 are for.

### Runs over prefixes

**R5 · `assert(s.push(c).drop_last() =~= s);`** changes the **context**. `fill(l0, s.push(c))`
unfolds to a call on `s.push(c).drop_last()`. That this is `s` has to be said, with `=~=` (compare
element by element). Placeholders: `s: Seq<u8>`, `c: u8`, `add` one step, `fill` the fold.

| Experiment | Verifier |
|---|---|
| probe `assert(fill(l0, s.push(c)) == add(fill(l0, s.push(c).drop_last()), c));` | ✓ known |
| off R5 `assert(s.push(c).drop_last() =~= s);` | ✗ postcondition `fill(l0, s.push(c)) == add(fill(l0, s), c)` |

**R6 · `assert(t.take(g) =~= s.take(g));`** changes the **context**: two different sequences can have
the same first `g` elements, and then every function of the two prefixes agrees. No induction on
`fill` is needed. Placeholders: `t = s.push(c)`, `0 <= g <= s.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.push(c).take(g) =~= s.take(g));` | ✗ postcondition `fill(l0, s.push(c).take(g)) == fill(l0, s.take(g))` |

`s.take(g)` holds the elements `0 .. g - 1`. So the run over `hist.take(g)` is the world **before**
frame `g`, and it does not depend on input `g`. `s.update(f, a)` is `s` with element `f` replaced:
think about which prefixes contain element `f`.

**R7 · `assert forall|g: int| R(g) implies Q(g) by { lemma(g); }`** changes the **context**: the
lemma's result becomes known for every `g` at once. It needs a trigger too: a term that appears
where the fact will be used. Placeholders: a table `levels` of fills over the prefixes of `s`, which
is also right for the prefixes of `s.push(c)`.

| Experiment | Verifier |
|---|---|
| off R7 `assert forall\|g: int\| 0 <= g < s.len() implies #[trigger] levels[g] == fill(l0, s.push(c).take(g)) by { r6_same_prefix(l0, s, c, g); }` | ✗ postcondition `forall\|g: int\| 0 <= g < s.len() ==> #[trigger] levels[g] == fill(l0, s.push(c).take(g))` |

In the exercise a good trigger is the prefix of the **old** history, `#[trigger] h.take(g)`: the old
`wf` mentions exactly that term for every `g` in the window.

The given `lemma_slots_differ(k)` says that a frame `g` with `k - C < g < k` is not in slot `k % C`.
Call it in `advance`, where slot `k % C` is written. With everything else solved the verifier finds
this fact alone, but while a milestone or `new` still fails it may miss it, and then `advance` fails
on `final(self).wf()` although its code is right. In `correct` the call is optional.

## Part 4 · `correct`

Statement: input `f` of the history was really `inp`. Afterwards `cur` is the run over the corrected
history, and `wf` holds for it, so the snapshots after `f` have to be corrected as well. The
milestone `restore` reads the snapshot of frame `f`.

### A loop that repairs a struct

**R8 · a loop forgets only what its body assigns**, one field at a time, which changes the
**context**. `r8_clear` assigns `self.last` in its loop, so the invariant must describe `self.last`.
The other fields keep their known values **after** the loop without an invariant. **Inside** the body,
the function's `requires` and earlier facts are not known, also about those fields: restate what the
body needs. Placeholders: `Station` with `requires old(self).n == 9`.

| Experiment | Verifier |
|---|---|
| off R8 `forall\|j: int\| 0 <= j < k ==> self.last[j] == 0,` | ✗ postcondition `final(self).last@ =~= seq![0i16, 0, 0, 0]` · ✘ `(mut_ref_future(old(self))).last.view() =~= [0, 0, 0, 0].view()` |
| probe `assert(self.n == 9 && k < 4);` | ✗ unknown |
| probe `assert(self.n == 9);` | ✓ known |

The first probe is inside the body, the second one after the loop.

**W2 · R5 + R6:** `w2_resume` carries on a fold from the middle. It gets `l`, the level after the first
`f` cups, and pours the others. The invariant names the prefix that is in the tank before pass `k`.
In the body, the prefix of `k + 1` cups is the prefix of `k` cups and one more.

| Experiment | Verifier |
|---|---|
| off W2 `r == fill(l0@, v@.take(k as int)),` | ✗ postcondition `r == fill(l0@, v@)` |
| off W2 `proof { r5_one_more(l0@, v@.take(k as int), v[k as int]); }` | ✗ invariant maintained `r == fill(l0@, v@.take(k as int)),` |
| off W2 `assert(v@.take(k + 1) =~= v@.take(k as int).push(v[k as int]));` | ✗ invariant maintained `r == fill(l0@, v@.take(k as int)),` |
| probe `assert(r == fill(l0@, v@));` | ✗ unknown |
| off W2 `assert(v@.take(v.len() as int) =~= v@);` | ✗ postcondition `r == fill(l0@, v@)` |

`correct` is this loop over the corrected history, plus a ring to repair: every pass also replaces
one snapshot, and the invariant has to say which snapshots are right already.

## Traps

- **`wf` is `false` in the stub, so `advance` and `correct` pass.** Nothing can satisfy their
  `requires`. Only `new` shows that `wf` is wrong. Write `wf` first.
- **Before or after?** A snapshot of the world after frame `g` cannot undo frame `g`. A correction of
  the oldest frame of the window would need the snapshot of the frame before it, and that one is gone.
- **Do not store the world after frame `frame - 1`** in slot `frame % C`. That slot belongs to frame
  `frame - C`, which is still in the window. The next `advance` writes it, when that frame leaves.
- **Correcting `cur` is not enough.** If the snapshots after `f` keep the old run, the next correction
  starts from a wrong world. `final(self).wf()` rejects this.
- **`hist` is ghost.** Exec code cannot read an input from it, and cannot simulate from `w0`.
- **A `forall` without `#[trigger]`** over `run(…, hist.take(g))` and `hist[g]` exhausts the verifier
  (R4). The error names a whole function and no clause.
- **`#[trigger]` needs parentheses** around an arithmetic term: `#[trigger] (g % (C as int))`.
- **`frame - C` in spec code is an `int`** and may be negative: keep `0 <= g` in the window. In exec
  code `self.frame - 8` on a `u64` would be an overflow goal; no step here needs it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the slot of item `n`, in exec code | `let i = (n % C as u64) as usize; a[i] = x;` | R1 |
| the slot of item `g`, in spec code | `a[g % (C as int)]` | R1 |
| extend the ghost history | `proof { self.all@ = self.all@.push(x); }` | R2 |
| "the ring holds the last N items" | `forall\|g: int\| 0 <= g < n && n - N <= g ==> a[#[trigger] (g % N)] == …` | R3, R4 |
| use a `forall` at another term for the same slot | `assert((n - 4) % 4 == n % 4);` | R4 |
| one more element, one more step | `assert(s.push(c).drop_last() =~= s);` | R5 |
| a prefix that did not change | `assert(t.take(g) =~= s.take(g));` | R6 |
| a lemma for every `g` | `assert forall\|g: int\| R(g) implies Q(g) by { lemma(g); }` | R7 |
| a loop that changes one field of `self` | an invariant about that field, and the facts the body needs | R8 |
| the first `k + 1` elements | `assert(s.take(k + 1) =~= s.take(k as int).push(s[k as int]));` | W2 |
| the whole sequence as a prefix | `assert(s.take(s.len() as int) =~= s);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
