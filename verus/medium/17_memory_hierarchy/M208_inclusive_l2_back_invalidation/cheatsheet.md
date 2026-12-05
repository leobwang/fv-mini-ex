# M208 · Inclusive L2 with back-invalidation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and
its view `v@`, `spec fn`, `Option`, a struct method with `&mut self` and `old(self)`/`final(self)`
in its `ensures`. E135 (*Spend a send credit*) met `&mut self`. **New here:** narrowing casts
after a literal modulus, exec `==` on `Option<u64>`, `Vec::set` on a field of `self`, what a loop
forgets (the `requires`, an `if let` fact), the two frame invariants of an in-place loop, and a
cross-structure invariant (inclusion) kept by dropping copies.

Symbols: a **line** is a 64-byte block of memory, named here by its line number `y: u64`. A
**direct-mapped** cache has one slot per set; line `y` can only sit in set `y % (number of sets)`.
**Inclusion**: every line in an L1 is also in the L2. **Back-invalidation**: when an inclusive L2
evicts a line, it removes that line from every L1 too, or inclusion breaks. In the exercise
`slot(c, y) = 8 * c + y % 8` is core `c`'s L1 slot for line `y`, `l2_victim(x)` is the line that L2
set `x % 32` must evict to make room for `x` (or `None`), and `invalidate(o, b)` is the slot `o`
after line `b` is back-invalidated.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M208` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not give that clause: often a slot that was not set, or a loop whose invariant says too little | the missing `set` (R3), a stronger invariant (R6), the dropped copy (R7) |
| postcondition not satisfied on `final(self).well_formed()`, tree `inclusive() ✘` | some L1 slot still holds a line that the L2 no longer has | back-invalidate it before the L2 fill (R7) |
| precondition not satisfied, at `self.f[i]` or `self.f.set(i, …)` | `i < self.f.len()` is not known there: inside or after a loop the length was forgotten | restate `self.f.len() == n` in the invariant (R4) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for the next pass | the companion "not reached yet" invariant (R6), or a fact the loop forgot (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| function body check: Resource limit (rlimit) exceeded | the proof of the whole function asked the solver for too much | the plain scan of all 32 slots of the SKELETON, not a strided one (Traps) |
| note: automatically chose triggers for this expression … | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `old(self)` as `mut_ref_current(old(self))`, `final(self)` as
`mut_ref_future(old(self))`, `v[k]` as `v.view().index(k)` and `o->0` as `o.0`; a parameter `x`
is `old(x)`.

---

## Part 1 · `access`

Statement: core `c < 4` reads line `x`. If L2 set `x % 32` holds another line `v`, the L2 evicts
`v`, and every L1 copy of `v` (in any core) becomes `None`. Then `x` fills L2 set `x % 32` and core
`c`'s slot `slot(c, x)`. All other slots of the L1s become `invalidate(old slot, l2_victim(x))`,
the other L2 sets are unchanged, the result is `l2_victim(x)`, and `well_formed` holds again.

### Indexes and options

**R1 · `(a % 16) as usize`** changes the **goal**: reduce first, then cast. A cast from `u64` to
`usize` is narrowing (`usize` may have 32 bits), so `a as usize` is a truncated value the verifier
knows nothing about, and `a as usize % 16` is not known to be `a % 16`. The read stays in bounds
either way (`% 16` keeps it below 16), so only the postcondition fails. `%` by a **literal** needs
no lemma: from `a % 16` the verifier gets `a % 4` by itself, because 4 divides 16. The same reasoning
gives `(8 * c + x % 8) % 8 == x % 8` for the slot that `access` fills, so `well_formed` needs no
help there. Placeholders: `v: &Vec<u8>` of length 16, `a: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(a as usize % 16 == a % 16);` | ✗ unknown |
| probe `assert(a % 16 % 4 == a % 4);` | ✓ known |
| probe `return v[a as usize % 16];` | ✗ postcondition `r == v@[(a % 16) as int],` |

**R2 · `o == Some(k)` and `match o { Some(y) => …, None => … }`** on an `Option<u64>` change the
**context**. Exec `==` on `Option<u64>` returns the spec equality, so `v[2] == Some(k)` is a `bool`
equal to the spec `v@[2] == Some(k)`. In the arm `Some(y) =>`, `o == Some(y)` is known, and `y`
is the payload. `if let Some(y) = o { … }` is the one-arm form. Placeholders: `v: &Vec<Option<u64>>`
of length 4, `k: u64`.

| Experiment | Verifier |
|---|---|
| probe `return v[2] == Some(k);` | ✓ known |
| probe `assert(v@[2] == Some(y));` | ✓ known |

### Writing a field of `self`

**R3 · `self.f.set(i, x)`** in a `&mut self` method changes the **context**: afterwards
`self.f@ == old(self).f@.update(i, x)` (same length, every other index unchanged), and every other
field of `self` is unchanged. Placeholders: `Client` (8 key slots `keys`, one client copy
`mine`), `s < 8`, `k: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `self.keys.set(s, Some(k));` | ✗ postcondition `final(self).keys@ == old(self).keys@.update(s as int, Some(k)),` · ✘ `(mut_ref_future(old(self))).keys.view() =~= (mut_ref_current(old(self))).keys.view().update(old(s), Some(old(k)))` |
| probe `assert(self.keys@[s as int] == Some(k));` | ✓ known |

### What a loop forgets

**R4 · `self.f.len() == n` in the invariant** changes the **goal list**. A loop inside a
`&mut self` method is like any loop: the function's `requires` (here `old(self).copies.len() == 16`)
is not known inside it. Without the length in the invariant, every read and `set` in the body fails
its bound, and so does the code after the loop. Placeholders: `Desk` (8 key slots `keys`, 16 desk
copies `copies`).

| Experiment | Verifier |
|---|---|
| off R4 `self.copies.len() == 16,` | ✗ precondition `self.copies.set(i, None);` · ✗ postcondition `final(self).copies.len() == 16,` |

**R5 · loop isolation forgets an `if let`** and changes the **context** inside the loop: what the
`if let Some(k) = o` (or a `match`) found, `o == Some(k)`, is not known there either. Restate it in
the invariant, or write `Some(k)` instead of `o` in the other invariants. After the loop, back in
the `if let` body, it is known again. Placeholders: `o: Option<u64>` with `o is Some`, the built
`w: Vec<Option<u64>>`.

| Experiment | Verifier |
|---|---|
| off R5 `o == Some(k),` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> w@[j] == o,` |

### Frame invariants of an in-place loop

**R6 · two invariants for an in-place loop** change the **goal list**. The part done so far is the
new value, written with `old(self)`, which in a loop invariant is `self` at the start of the
**function**, not of the loop. The part not reached yet is still `old(self)`'s. Each pass moves one
index from the second part to the first. Without the second invariant the verifier does not know
what the next index holds, and the first is not kept. Placeholders: `Desk`, a key `k`,
`revoke(o, k)` = `None` if `o == Some(k)`, else `o`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|j: int\| 0 <= j < i ==> self.copies@[j] == revoke(old(self).copies@[j], k),` | ✗ postcondition `forall\|j: int\| 0 <= j < 16 ==> final(self).copies@[j] == revoke(old(self).copies@[j], k),` · ✘ `revoke((mut_ref_current(old(self))).copies.view().index(j), old(k)) is None` |
| off R6 `forall\|j: int\| i <= j < 16 ==> self.copies@[j] == old(self).copies@[j],` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> self.copies@[j] == revoke(old(self).copies@[j], k),` |

### Keeping a cross-structure invariant

**R7 · a cross-structure invariant** ("every copy is a current key", or "every L1 line is in the
L2") changes the **goal list** of every method that edits either side. Replacing the key in slot
`k % 8` breaks `fresh` for a client copy of the old key, so that copy must be dropped first. You
do not prove the new `fresh` by hand. The verifier proves it from the old one plus what changed,
and the step that makes it true is the drop. Placeholders: `Client`,
`fresh` = `mine is Some ==> keys[mine % 8] == mine`.

| Experiment | Verifier |
|---|---|
| off R7 `if self.mine == self.keys[s] { self.mine = None; }` | ✗ postcondition `final(self).fresh(),` · ✘ `(mut_ref_future(old(self))).fresh()` |

### Worked combination

**W1 · R2 + R3 + R7:** install the key `n` in slot `n % 8` and return the key it replaces. The
old key is read **before** the `set`, taken apart with `if let` (R2), and the client's copy of it
is dropped (R7) before the `set` (R3). The probe shows that after the `if let` the client holds no
copy of the replaced key.

| Experiment | Verifier |
|---|---|
| off W1 `self.mine = None;` | ✗ postcondition `final(self).fresh(),` · ✘ `(mut_ref_future(old(self))).fresh()` |
| off W1 `self.keys.set(s, Some(n));` | ✗ postcondition `final(self).keys@[(n % 8) as int] == Some(n),` · ✘ `(mut_ref_future(old(self))).keys.view().index(old(n) % 8) =~= Some(old(n))` |
| probe `assert(gone is Some ==> self.mine != gone);` | ✓ known |

The exercise puts R5 and R6 between the read and the `set`: the victim comes from a `match` on the
L2 with the extra test `v != x` (R2), there are 32 copies instead of one, so the drop is the
in-place loop of R6 run inside the `if let` (R4, R5), and the requesting core's slot is filled
after the loop together with the L2.

## Traps

- **Back-invalidate before the L2 fill.** The victim `v` is read from `l2[x % 32]` before that
  slot is overwritten. Fill both `l2[t]` and core `c`'s slot **after** the snoop loop, so the loop's
  invariants can compare with `old(self)` (R6).
- **The victim can sit in another core's L1**, in its slot for set `x % 8`. Core `c`'s own slot is
  overwritten by `x` anyway; the other three cores are the reason the loop exists.
- **Scan all 32 slots.** The victim `v` can sit only in set `x % 8` of each core, so a strided
  scan of the four slots `8 * k + x % 8` is enough in principle. Its proof is unstable, though:
  measured copies of such a solution that differed only in their file name verified, or reported
  "Resource limit (rlimit) exceeded" even at the learner limit. The plain scan of all 32 slots,
  with the two invariants of R6, verified at a fifth of the strict limit on every copy measured.
- **Inside the loop, `back == Some(v)` is forgotten** (R5). Write `Some(v)` in the invariants.
- **The length of `self.l1` is forgotten too** (R4). Restate `self.l1.len() == 32`.
- **Reduce before the cast** (R1). `(x % 32) as usize`, never `x as usize % 32`: the latter stays in
  bounds and fails only a postcondition, which is hard to trace back.
- **`old(self)` in a loop invariant is `self` at the start of `access`**, not of the loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `usize` index from a `u64` address | `(x % 32) as usize` (reduce, then cast) | R1 |
| `(8 * c + x % 8) % 8 == x % 8` (literal moduli) | nothing: the verifier works it out | R1 |
| test a slot | `self.l1[j] == Some(v)` (exec `==` on `Option<u64>`) | R2 |
| take an `Option` apart | `match self.l2[t] { Some(v) => …, None => … }`, or `if let Some(v) = back { … }` | R2 |
| write one slot of a field | `self.l1.set(j, None);` | R3 |
| the length inside a loop | `invariant self.l1.len() == 32,` | R4 |
| an `if let` fact inside a loop | write `Some(v)` in the invariants, or restate `back == Some(v)` | R5 |
| an in-place loop | `forall\|j: int\| 0 <= j < i ==> self.f@[j] == new(old(self).f@[j])` and `forall\|j: int\| i <= j < n ==> self.f@[j] == old(self).f@[j]` | R6 |
| keep "every copy is in the owner" | read what the owner evicts, drop its copies, then the owner's write | R7, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
