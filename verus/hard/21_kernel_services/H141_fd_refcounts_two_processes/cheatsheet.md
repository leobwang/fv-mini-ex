# H141 · Descriptor tables with shared open-file refcounts: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and entry
**W1** is `w1_rack_step` with `w1_restock`. Toggle its step, save, and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `spec fn`, `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `Vec` and its view `v@`, `Option` and `match`, structs with a well-formedness
predicate, `&mut self` methods with `old(self)`/`final(self)`, `Result` with the topic's `Errno`
enum (E144). From M253: a lowest-free search loop with the invariant "every slot scanned so far is
in use", errors returned early in a frozen order, a loop whose body may write what it scans, and a
value read before a loop restated in its invariant. **New here:** an induction over `Seq::update`,
a `broadcast proof fn` and `broadcast use`, firing a broadcast lemma by mentioning its trigger
term, a bound lemma by induction before an exec `+`, `set` on a row of a `Vec<Vec<_>>`, and a lemma
about two states called with `old(self)` and `self`.

**Domain words.** A *file descriptor* is a small integer a process uses to name an *open file*
(Linux's `struct file`: the result of one `open`, with its offset and mode). Each process has its
own *descriptor table* (`files_struct`). Linux allocates each open file on its own and counts them
against a system-wide limit (`fs.file-max`, the source of `ENFILE`); the model stores them in one
fixed array of slots instead.
Several descriptors can point at one open file: `dup2(oldfd, newfd)` makes `newfd` point where
`oldfd` does, and a process can pass a descriptor to another one over a Unix socket (a message with
`SCM_RIGHTS`), which installs a new descriptor for the same open file in the receiver. Each open
file keeps a *reference count* (`f_count`), the number of descriptors pointing at it. `close`
drops one reference, and the file is freed at 0. The bug class this rules out is a *dangling*
descriptor: one that still points at a freed file (a use-after-free).

**The model** (frozen in the spec):

| Name | Meaning |
|---|---|
| `NOFILE`, `NFILE` | 8 descriptor slots per process, 8 open-file slots in the system |
| `fds[p][i]` | `Some(f)`: descriptor `i` of process `p` (0 or 1) refers to open file `f`. `None`: free |
| `tab(p)` | `fds[p]@`, process `p`'s table as a `Seq<Option<u32>>` |
| `refc[f]` | open file `f`'s reference count; `0` means file slot `f` is unused |
| `count(s, f)` | how many slots of `s` hold `Some(f)`; it peels the last slot |
| `well_formed()` | 2 tables of 8 slots, 8 counts, every file named is `< NFILE`, and `refc[f] == count(tab(0), f) + count(tab(1), f)` for every `f` |
| `full(s)`, `lowest_free(s, i)` | every slot in use; slot `i` free with every slot below it in use |
| `open_err`, `send_err` | the error to report, or `None`: `EMFILE` (24) then `ENFILE` (23) for open; `EBADF` (9) then `EMFILE` for send |
| `pid`, `from`, `to` | process numbers from the kernel (`< 2`); `fd`, `oldfd`, `newfd` come from the user: any `usize` |

Every operation changes one slot, from what it held to a new value, and then one or two counts.
Since `well_formed()` fixes every count from the tables, the contracts only say how the tables
change.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H141` checks that.
To try a step of the exercise, edit a copy of `problem.rs` and run `tools/check-file <copy>` (the
same as `./check --scratch <copy>`). Add `-v`, as in `./check -v --scratch <copy>`, to see every
error: without it a long output is cut to its last lines, and the first errors can be lost.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on an induction lemma's `ensures` | one case of the induction does not follow from what is known there | the recursive call (the hypothesis), or an `=~=` assert that names the shorter sequence (R1, R3) |
| postcondition not satisfied, on `final(self).well_formed()` (tree: the `refc` clause) | the counts after the writes are not known to match the new tables | the two-state lemma with `old(self)` and `self` (R5), and the count lemma in scope (R2) |
| postcondition not satisfied, on the `match r` clause, `at this exit` | at that return the result's arm does not follow: often a fact found before a loop was lost in it | restate it in the invariant (M253) |
| assertion failed | the asserted fact is not known there | the step that would supply it, such as a missing `broadcast use` (R2) |
| possible arithmetic underflow/overflow, at `c - 1` or `c + 1` | the verifier does not know the count is at least 1, or at most a bound | the safety lemma before `c - 1` (W1), the bound lemma before `c + 1` (R3) |
| precondition not satisfied, pointing into `std_specs/vec.rs` (at `v[p]`) or `pervasive.rs` (at `v[p].set(i, x)`) | the outer index `p < v.len()`, or the inner `i < v[p].len()`, is not known | `well_formed()` (or the fact) in the loop invariant (R4) |
| precondition not satisfied, at a lemma call, with `failed precondition` under one `requires` | that `requires` is not known at the call | the fact, or the right argument (`old(self)`, not `self`; R5) |
| note: while loop (or function body check): not all errors may have been reported | Verus stopped listing failures for that function | fix the listed ones and rerun |
| note: recommendation not met | an index inside a spec expression is not known to be in range. Printed only beside a real error | nothing: fix the real error |

In the trees Verus writes `old(self)` as `mut_ref_current(old(self))`, `final(self)` as
`mut_ref_future(old(self))`, `v[k]` as `v.view().index(k)`, a named constant as `NOFILE()`, a
machine-integer expression as `clip(u32, …)`, and every by-value parameter as `old(…)`.

---

## Part 1 · `lemma_no_dangling`, with `lemma_count_update` and `lemma_count_bound`

Statement: in a well-formed state, a slot `i` of process `p` that holds `Some(f)` has
`refc[f] > 0`. The two milestones are the count facts every operation needs: what one slot update
does to a count, and a count's upper bound.

### Induction over `update`

**R1 · an induction lemma about `s.update(i, x)`** changes the **goal** of each case. A spec fn that
peels the last element (`total` in the guide, `count` in the exercise) is proved about by the same
recursion: `decreases s.len()`, and the recursive call at `s.drop_last()` is the induction
hypothesis. If `i` is the last index, `s.update(i, x).drop_last()` is `s.drop_last()`; otherwise
update and `drop_last` commute: `s.update(i, x).drop_last()` is `s.drop_last().update(i, x)`. The
verifier sees neither without an assert of the sequence equality (`=~=`, or `==` in an assert). State the lemma without subtraction (`new + old
entry == old total + x`), so nothing has to be shown non-negative. Placeholders: `s: Seq<u8>`,
`i: int`, `x: u8`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `total(s.update(i, x)) + s[i] == total(s) + x` |
| off R1 `r1_total_update(s.drop_last(), i, x);` | ✗ postcondition `total(s.update(i, x)) + s[i] == total(s) + x` |
| probe `assert(s.update(i, x).drop_last() == s.drop_last().update(i, x));` | ✓ known |
| off R1 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `total(s.update(i, x)) + s[i] == total(s) + x` |

The probe shows that `==` written directly in an `assert` is proved element by element too; `=~=`
says so explicitly, and works in every position.

### Broadcast lemmas

**R2 · `broadcast proof fn` and `broadcast use l;`** change the **context**. A lemma declared
`broadcast proof fn`, with a `#[trigger]` term in its `ensures`, can be put in scope by
`broadcast use l;` at the start of a body. From there on its `ensures` holds for every argument
whose trigger term appears, with no call. A term counts even when it is only mentioned: the guide's
`assert(total(s.update(i, 0)) >= 0);` is always true (a `nat` is `>= 0`), but it brings
`total(s.update(i, 0))` into play, and the lemma's fact about it, `total(s.update(i, 0)) + s[i] ==
total(s)`, follows. This is not the "trivially true assert" of ANNOTATION_EFFECTS.md: that one is
`f(c) == f(c)`, which the solver simplifies to `true` before matching, so it mentions nothing. A
`>= 0` assert is true only because of the type, so the term stays. One consequence for the
exercise's checkpoints: a mention-only assert still holds without the `broadcast use`, so the
error then lands on the `ensures` ("postcondition not satisfied"). An assert that states the
lemma's fact fails on itself ("assertion failed"). A direct call still works as for any lemma. Placeholders: `s: Seq<u8>` with
`s[i] == 200`.

| Experiment | Verifier |
|---|---|
| off R2 `broadcast use r1_total_update;` | ✗ postcondition `total(s) >= 200,` |
| probe `assert(total(s) >= 200);` | ✗ unknown |
| off R2 `assert(total(s.update(i, 0)) >= 0);` | ✗ postcondition `total(s) >= 200,` |

The probe sits before the mention, so the term is not there yet. In the exercise, lemma_no_dangling
mentions `count(s.update(i, None), f)`, and lemma_wf_step needs only the `broadcast use`: its
`requires` already contain the term.

### A bound lemma

**R3 · a bound lemma proved by induction, called before an exec `+`,** changes the **context**. The
verifier knows nothing about how large `total(s)` (or a count) is, so `t + 1` on a `u32` equal to it
may overflow. The lemma's proof is the recursive call; after the call the bound is a fact.
Placeholders: `v: &Vec<u8>` of 4 weights, `t == total(v@)`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_total_bound(s.drop_last());` | ✗ postcondition `total(s) <= 255 * s.len(),` |
| off R3 `r3_total_bound(v@);` | ✗ overflow `t + 1` · ✘ `t + 1 < 4294967296` |

## Part 2 · `sys_open`, with `lemma_wf_step` and `find_free`

Statement: the lowest free descriptor of `pid` (else `EMFILE`) now points at the lowest unused file
(else `ENFILE`), and `refc` keeps matching. `find_free` is M253's search loop; the file search is
the same loop, inside a `&mut self` method.

### One row of a `Vec<Vec<_>>`

**R4 · `r[p].set(i, x)` on a `Vec<Vec<T>>`** changes the **context**: afterwards row `p`'s view is
the old one updated at `i`, and the number of rows and every other row are unchanged. It adds two
goals: `p < r.len()` (the outer index) and `i < r[p].len()` (the `set`). In the exercise both come
from `well_formed()`, which must therefore be in the loop invariant of `sys_open`. Placeholders:
`r: &mut Vec<Vec<u8>>` with 2 rows.

| Experiment | Verifier |
|---|---|
| off R4 `i < old(r)[p as int].len(),` | ✗ precondition `r[p].set(i, x);` |
| probe `assert(r[1 - p as int] == old(r)[1 - p as int]);` | ✓ known |

### A lemma about two states

**R5 · a lemma `l(a, b, …)` called as `l(old(self), self, …)` after the writes** changes the
**context**: `old(self)` is the struct at entry and `self` the struct now, so the lemma's `ensures`
(here "the new state is ok") becomes known about `self`. The lemma's `requires` say how `b` differs
from `a`. The exec code then needs no proof of its own about counts. Placeholders: a `Scale` of 4
weights `w` and their `sum`; bin `i` was empty and gets weight `x`.

| Experiment | Verifier |
|---|---|
| off R5 `proof { r5_fill_ok(old(self), self, i as int, x); }` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).sum == total((mut_ref_future(old(self))).w.view())` |
| probe `proof { r5_fill_ok(self, self, i as int, x); }` | ✗ precondition `a.w@[i] == 0,` · ✘ `tmp%.w.view().index(i) == 0` · ✘ `tmp%.w.view() == tmp%.w.view().update(i, x)` |

With `self` as both states the call fails two `requires`: `a.w@[i] == 0` (the bin is no longer
empty, unless `x` was 0) and `b.w@ == a.w@.update(i, x)` (true, since bin `i` already holds `x`,
but a sequence equality the verifier does not see without an `=~=` assert, as in R1). `old(self)`
is the only name for the state at entry; no `let ghost` copy is needed.

In `sys_open` the lemma is `lemma_wf_step`. It is called inside the file loop, where `*self ==
*old(self)` (an invariant) says that `old(self)` is also the state at the top of this pass.

## Part 3 · `sys_close`

Statement: `EBADF` unless `fd` is an open descriptor of `pid`; else its slot becomes `None` and its
file's count drops by one.

### Worked combination: change one entry and its counter

**W1 · R2 + R3 + R4 + R5:** put weight `x` into bin `i` of shelf `p` of a rack (two shelves of 4
bins and their total `load`), keeping `ok()`. One bin changes, from `w` to `x`, and the load
changes by `- w + x`. The lemma `w1_rack_step` (like `lemma_wf_step`) needs only R1 in scope. In
the body: the bounds on both shelves (R3) so `+ x` cannot overflow; R1 called at `x = 0`, which says
the shelf's total, and so the load, is at least `w`, so `- w` cannot underflow (in the exercise
lemma_no_dangling plays this part before `c - 1`); the nested `set` (R4); then the lemma with
`old(self)` and `self` (R5).

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use r1_total_update;` | ✗ postcondition `b.ok(),` · ✘ `old(b).load == clip(nat, total(old(b).shelves.view().index(0).view()) + total(old(b).shelves.view().index(1).view()))` |
| off W1 `r3_total_bound(self.shelves[0]@);` | ✗ overflow `self.load = self.load - w as u32 + x as u32;` · ✘ `clip(u32, (mut_ref_current(self)).load - clip(u32, w)) + clip(u32, x) < 4294967296` |
| off W1 `r3_total_bound(self.shelves[1]@);` | ✗ overflow `self.load = self.load - w as u32 + x as u32;` · ✘ `clip(u32, (mut_ref_current(self)).load - clip(u32, w)) + clip(u32, x) < 4294967296` |
| off W1 `r1_total_update(self.shelves[p as int]@, i as int, 0);` | ✗ overflow `self.load = self.load - w as u32 + x as u32;` · ✘ `0 <= (mut_ref_current(self)).load - clip(u32, w)` |
| off W1 `proof { w1_rack_step(old(self), self, p as int, i as int, x); }` | ✗ postcondition `final(self).ok(),` · ✘ `(mut_ref_future(old(self))).ok()` |

`sys_close` is W1 with counts for weights: the slot goes from `Some(g)` to `None`, and `refc[g]`
drops by one. Only the underflow needs a lemma (`lemma_no_dangling`); there is no `+`.

## Part 4 · `sys_dup2`

Statement: `EBADF` unless `oldfd` is open and `newfd < NOFILE`; else `newfd` points at `oldfd`'s
file `f`, the file `g` that `newfd` held (if any) loses a reference, `f` gains one, and the result
is `newfd`. No new entry: this is W1 with two counts. Slot `newfd` changes once, from what it held
to `Some(f)`, so one `lemma_wf_step` call covers the close and the install. Read `f` before
anything changes, and read `refc[f]` after `refc[g]` is lowered, because `g` and `f` can be the same
file (when `newfd` already pointed at it, or when `oldfd == newfd`).

## Part 5 · `send_fd`

Statement: `EBADF` unless `fd` is open in `from`; else `EMFILE` when `to` is full; else the lowest
free descriptor of `to` points at `fd`'s file. No new entry: `find_free` on `to`'s table (M253), the
bound lemma before `+ 1` (R3), one `set` (R4), and `lemma_wf_step` at process `to` (R5). Since
`from != to` and both are below 2, `from` is `1 - to`, the process the lemma says is unchanged.

## Traps

- **`count` does not unfold through `update`** (R1). Without `lemma_count_update` nothing is
  known about `count(s.update(i, x), f)`, so no operation can keep `well_formed()`.
- **A broadcast lemma fires only on a term that appears** (R2). In lemma_no_dangling the goal says
  nothing about an update; mention `count(s.update(i, None), f)` in an assert, or call the lemma
  directly. And `broadcast use` of a lemma at module level, in the same file as that lemma, is
  rejected ("found a cyclic self-reference in a definition"): put it inside each body.
- **A u32 count can overflow as far as the verifier knows** (R3). `refc[f] + 1` needs
  `lemma_count_bound` on both tables, giving `refc[f] <= 16`; `refc[g] - 1` needs
  `lemma_no_dangling`, giving `refc[g] >= 1`.
- **`sys_open`'s file loop writes `self` before it returns**, so `self` is loop-modified: restate
  `well_formed()` (for `self.refc[f]` and `self.fds[pid]`), `*self == *old(self)`, `pid < 2` and the
  lowest-free fact about `fd` (M253).
- **EMFILE before ENFILE.** `open_err` checks the descriptor table first, as Linux allocates the
  descriptor before the file. A process with a full table gets `EMFILE` even if no file is free.
- **dup2 with `oldfd == newfd`, or with both already on one file.** A close-then-install that reads
  `oldfd`'s slot after clearing `newfd` finds `None` when they are equal, and a count read before
  the close is one too high when the two files are the same. Read the file first and the count
  after.
- **`*final(self) == *old(self)` on an error.** Return the error before any write; every Err case
  of every contract demands an unchanged kernel.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `f(s.update(i, x))` for a last-element spec fn | induction: `decreases s.len()`, the call at `s.drop_last()`, `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | R1 |
| the last-index case of that induction | `assert(s.update(i, x).drop_last() =~= s.drop_last());` | R1 |
| a lemma that applies itself | `pub broadcast proof fn l(..) ensures #[trigger] f(..) …` | R2 |
| put it in scope | `broadcast use l;` at the start of the body | R2 |
| fire it on a term the goal does not mention | an assert that names the term, e.g. `assert(total(s.update(i, 0)) >= 0);` | R2 |
| an upper bound for an exec `+` | a bound lemma (`decreases`, recursive call), then `proof { bound(s); }` before the `+` | R3 |
| change one slot of one table | `self.fds[p].set(i, x);` (needs `p < fds.len()`, `i < fds[p].len()`) | R4 |
| keep `well_formed()` after the writes | `proof { lemma_wf_step(old(self), self, p as int, i as int, x); }` | R5 |
| a count that may be lowered | `proof { lemma_no_dangling(self, p as int, i as int); }` before `c - 1` | W1 |
| a count that may be raised | `proof { lemma_count_bound(self.tab(0), f); lemma_count_bound(self.tab(1), f); }` before `c + 1` | R3 W1 |
| lowest free slot, or "full" | M253's loop: `invariant forall\|j: int\| 0 <= j < i ==> t@[j] is Some` | (M253) |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
