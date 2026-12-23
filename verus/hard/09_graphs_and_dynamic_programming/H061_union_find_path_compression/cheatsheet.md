# H061 · Union-find with path compression: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R6's step
is a clause in `r4_raise`'s ensures; its error shows in `r6_raise_twice`). Toggle its step, save,
and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters (and `&mut self`)
with `old`/`final`, structs with `Ghost<T>` fields (`s.g@`), `Vec` and its view `v@` (`push`,
`set`), `for` loops with invariants, `spec fn`, `proof fn`, `proof { }` blocks in exec code,
`assert forall … implies … by { }`. M113 (*Quick-find union*): the `same`/`joined` spec of a
union.
**New here:** a struct invariant you write yourself, as one forall triggered on `self.parent[x]`;
firing that forall at a term you name; re-proving it after `Vec::set`; a recursive `&mut self`
method whose `decreases` reads Ghost fields; new values for Ghost fields (`Seq::update`,
`Seq::new`); what a caller still knows after a `&mut self` call.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H061` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()`, with the NOTE "Verus failed to prove an assertion even though all of its sub-assertions succeeded … flaky" | after a write to `parent`, the solver did not connect the new `wf()` to the old one at every entry | name the old entry before the write and every entry after it (R2) |
| postcondition not satisfied on `final(self).wf()` and on `final(self).ranked()` in `link`, tree `….rank.index(x) < … ✘` or `… <= ….max_rank ✘` | a Ghost field was not given its new value, or the new value breaks a rank fact | update `rank` and `max_rank` together (R4) |
| postcondition not satisfied on `final(self).ranked()` in `find` | your `wf()` does not imply `ranked()`: the part marked ✘ in the tree is missing from it | add that fact to `wf()`, or write `self.ranked()` as one of its parts |
| postcondition not satisfied on `final(self).wf()` in both `compress` and `link`, tree only `tmp%% <= tmp%% ✘` and `tmp%% < tmp%% ✘` (rep's range) | rep's range stands before `parent[x] < n` in `wf()`'s forall, or `parent[x] < n` is only in `self.ranked()` | make `(#[trigger] self.parent[x]) < n` the first conjunct of `wf()`'s own forall (Part 1) |
| assertion failed at compress's `assert forall … (#[trigger] self.parent[y]) < …` | the entry `y == x` now holds `r`, and `r < n` is not known: `wf()` was not fired at `x` before the write, or `wf()` lacks `rep[x] < n` | `assert(self.parent[x as int] < …);` before the `set` (R2); the range part of `wf()` |
| postcondition not satisfied on `lemma_step_up`'s ensures (tree `tmp%% <= tmp%%` or `tmp%% < tmp%%`) | `wf()` was not fired at `parent[x]`, or it lacks a rank fact | name `self.parent[self.parent[x] as int]` (R1) |
| could not prove termination (at the recursive call) | the `decreases` value is not known to shrink and stay `>= 0` there | call the lemma that compares the two ranks first (R3) |
| recursive function must have a decreases clause | `find` calls itself and has no `decreases`. Verus stops before verifying | add `decreases …` after `// END SPEC` (R3) |
| precondition not satisfied at `self.link(ra, rb)`, tree `….parent.view().index(tmp%) == tmp% ✘` | after `find(b)` only `find`'s ensures are known: `parent[ra] == ra` is not among them | `wf()` must give it back from `rep[ra] == ra` (R6) |
| precondition not satisfied at `self.link(ra, rb)`, tree `!(tmp% == tmp%) ✘` | `ra != rb` is not known | call `link` only when the roots differ |
| precondition not satisfied at `self.compress(x, r)`, and postcondition not satisfied on `r == old(self).rep@[x as int]` | `r == rep[p]` is known, but not `rep[p] == rep[x]` | `wf()`: a node and its parent have the same rep |
| note: recommendation not met | a spec index outside its range in a clause next to a real error. Not an error by itself | look at the error above it |

The ✔/✘ trees print these names:

| The tree shows | It means |
|---|---|
| `mut_ref_current(old(self))`, `mut_ref_future(old(self))` | `old(self)` and `final(self)` |
| `old(x)`, `old(h)` for a by-value parameter | `x`, `h` as passed in |
| `tmp%`, `tmp%%` | a value already computed for the call or comparison (an argument, `self` at the call) |
| `spec_vec_len(v)`, `v.view().index(j)` | `v.len()`, `v@[j]` |
| `s.rank.index(x)` | `s.rank@[x]` (a Ghost field's `@` is not printed) |
| `clip(nat, e)` | `e as nat` |

---

## Part 1 · `wf`

Statement: the invariant that ties `parent`, `rank`, `max_rank` and `rep` together. It is in every
`requires` and `ensures`, and it is all the other functions know about the fields at entry. You
choose the formulas; the SKELETON gives the roles of five parts. The frozen `ranked()` (rank has
`n` entries, every parent is an element, a non-root's rank is below its parent's, `max_rank`
bounds every rank) is ensured beside `wf()` by `new`, `find`, `link` and `union`. So `wf()` must
imply it, and then `ranked()` needs no step of its own. Two ways, both verify:

- write its four facts out in `wf()`;
- write `self.ranked()` as a part of `wf()`, in place of rank's length, the parent-rank fact and
  the `max_rank` bound. Keep `(#[trigger] self.parent[x]) < n` in `wf()`'s own forall, although
  `ranked()` says it too.

**Order matters here:** make `(#[trigger] self.parent[x]) < n` the first conjunct of the forall's
block. Measured on the solution, with every fact present each time:

| `wf()`'s forall | Verus |
|---|---|
| `parent[x] < n` first, the rest in any order tried, facts written out or `self.ranked()` used | verifies |
| rep's range first, `parent[x] < n` second or last | ✗ `final(self).wf()` in `compress` and in `link` |
| `self.ranked()` used, `parent[x] < n` left out, rep's range first | the same two errors |

The tree marks only rep's range (`tmp%% <= tmp%% ✘`, `tmp%% < tmp%% ✘`). The formulas are
logically equivalent; only the solver's search differs.

### One forall, and how to use it

**R1 · `assert(self.boss[e] < self.boss.len());`** changes the **context**. A forall in the
context is used only where a term matching its trigger appears. `ok()`'s trigger is
`self.boss[x]`, so writing the term `self.boss[self.boss[x]]` makes `ok()` give its facts about
the person `boss[x]`: here that `boss[x]`'s level is at most `top`. In the exercise the same move
gives `wf()`'s facts at `parent[x]` (milestone `lemma_step_up`). Placeholders: `Chain`, with
`boss: Vec<usize>`, ghost `level` and `top`; `x` with `0 <= x < boss.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.level@[self.boss[x] as int] <= self.top@);` | ✗ unknown |
| off R1 `assert(self.boss[self.boss[x] as int] < self.boss.len());` | ✗ postcondition `self.level@[self.boss[x] as int] <= self.top@` |

The probe sits before the step: there nothing names `self.boss[self.boss[x]]` yet.

## Part 2 · `new`

Statement (the ensures): `wf()`, `ranked()`, `parent.len() == n` and `rep[x] == x` for every `x`, so `n`
one-element classes. `parent[x] == x` is not in the ensures: it is what your own `wf()` (part 4)
asks for once `rep[x] == x`. A `for` loop pushes `parent` (as in M037), and the struct literal
builds `rank` and `rep` with `Ghost(Seq::new(n as nat, |x: int| …))` (R5 below), `max_rank` with
`Ghost(0)`. No new entry.

## Part 3 · `find`, with `lemma_step_up` and `compress`

Statement: return `rep[x]`, keep `rep`, keep the ranks ordered (`ranked()`), and leave `parent[x]` pointing at that root (only `x`'s
entry is checked; the recursion points the rest of the path at the root too). The two
milestones split the work: `lemma_step_up` (one step up raises the rank) and `compress` (the
write `parent[x] = r`).

### Writing one entry

**R2 · `v.set(i, e)` under an invariant triggered on `v[y]`** changes the **goal**: `ok()` must be
re-proved for the new `Vec`, whose view is the old view with entry `i` replaced. The old `ok()`
is used only where an old entry is named. So name entry `x` **before** the write (afterwards
nothing names its old value), and after the write name every entry with
`assert forall|y: int| 0 <= y < self.seat.len() implies (#[trigger] self.seat[y]) < self.seat.len() by {}`:
each unchanged entry then meets the old `ok()`. Without the two steps the solver sometimes finds
these instances by itself, depending on the rest of the file. `#[verifier::spinoff_prover]` on
`r2_move` checks it in a fresh solver, so the experiment shows what happens when nothing helps.
Placeholders: `Desk`, with `seat: Vec<usize>`, ghost `owner` and `age`, whose `ok()` has the same
shape as the exercise's `wf()`: a ghost sequence indexed by a ghost value (`age[owner[x]]`).

| Experiment | Verifier |
|---|---|
| off R2 `assert(self.seat[x as int] < self.seat.len());` | ✗ postcondition `final(self).ok()` |
| probe `assert(self.seat[x as int] == t);` | ✓ known |
| off R2 `assert forall\|y: int\| 0 <= y < self.seat.len() implies (#[trigger] self.seat[y]) < self.seat.len() by {}` | ✗ postcondition `final(self).ok()` |

The probe shows that the new entry itself is known after `set`: what is missing is the old
invariant at the entries.

### Termination by a ghost measure

**R3 · `decreases e` on a recursive fn** changes the **goal list**: every recursive call must
make `e` smaller and keep it `>= 0`. `e` may read Ghost fields: `top - level[x]` shrinks as `x`
climbs, because `level` grows toward the chief and never passes `top`. Both facts come from
`ok()` at `x` and at `boss[x]`; R1's lemma names the second. In the exercise the measure is
`max_rank - rank[x]` and the lemma is `lemma_step_up`. Placeholders: `Chain`, `x < boss.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `self.r1_fire(x as int);` | ✗ termination `self.r3_chief(b)` |

Deleting the `decreases` line itself is no experiment: Verus then stops before verifying, with
"recursive function must have a decreases clause".

### What a caller knows after a `&mut self` call

**R6 · a call `self.m(…)` on a `&mut self` method** changes the **context**: afterwards the caller
knows about `self` only `m`'s `ensures` (its `final(self)` clauses). Anything the next line needs
must be in them. In the guide the second `r4_raise(h)` needs `boss[h] == h` again, which only the
first call's ensures can provide. In the exercise: after `self.find(p)` you know `wf()`, `ranked()`,
`rep` unchanged and `r == rep[p]`; after `find(b)` in `union` you no longer know `parent[ra] == ra`.
Placeholders: `Chain`, `h` a chief.

| Experiment | Verifier |
|---|---|
| off R6 `final(self).boss[h as int] == h,` | ✗ precondition `old(self).boss[h as int] == h` · ✘ `(mut_ref_current(tmp%)).boss.view().index(tmp%) == tmp%` |
| probe `assert(self.level@.len() == self.boss.len());` | ✓ known |

The probe (after the first call) is known because `ok()` is in `r4_raise`'s ensures, and `ok()`
states the length.

### Worked combination

**W1 · R3 + R1 + R6:** point `x` straight at its chief `h`, recursively, and return `h`. The
`decreases` is measured on `old(self)` (R3), and R1's lemma shows it shrinks. After the recursive
call only its ensures are known (R6): they must say that `level` is unchanged, or `ok()` after
the write cannot compare levels. In this file the write `boss[x] = h` needs no R2 step; the
exercise's `wf()` has Desk's shape, so `compress` does need it.

| Experiment | Verifier |
|---|---|
| off W1 `final(self).level@ == old(self).level@,` | ✗ postcondition `final(self).ok()` · ✘ `(mut_ref_future(old(self))).level.index(x) < (mut_ref_future(old(self))).level.index((mut_ref_future(old(self))).boss.view().index(x))` |
| off W1 `self.r1_fire(x as int);` | ✗ termination `let h = self.w1_flatten(b);` |

## Part 4 · `link`

Statement: join two different roots `ra`, `rb` by writing one `parent` entry, and change `rep`
so that exactly the classes of `ra` and `rb` merge. The rest is ghost: new values for `rank`,
`max_rank` and `rep` that keep `wf()` and `ranked()`.

### New values for Ghost fields

**R4 · `self.f = Ghost(e);`** changes the **context**: afterwards `self.f@ == e`, and the
invariant must hold for the new value. Raising a chief's level can pass `top`, so `top` is
raised too. `let ghost v: nat = …;` names the new value once. Placeholders: `Chain`, `h` a
chief.

| Experiment | Verifier |
|---|---|
| off R4 `self.level = Ghost(self.level@.update(h as int, v));` | ✗ postcondition `final(self).level@[h as int] == old(self).level@[h as int] + 1` · ✘ `(mut_ref_future(old(self))).level.index(old(h)) == clip(nat, (mut_ref_current(old(self))).level.index(old(h)) + 1)` |
| probe `assert(self.ok());` | ✗ unknown |
| off R4 `self.top = Ghost(if v > self.top@ { v } else { self.top@ });` | ✗ postcondition `final(self).ok()` · ✘ `(mut_ref_future(old(self))).level.index(x) <= (mut_ref_future(old(self))).top` |

The probe sits between the two steps: with `level` raised and `top` not yet, `ok()` may be false.

**R5 · `Ghost(Seq::new(len, |y: int| f(y)))`** changes the **context**: a new ghost sequence of
length `len` whose entry `y` is `f(y)`. Here every `x` owned by `a` is handed over to `z`.
Snapshot the old sequence first (`let ghost s = self.owner@;`), since `f` reads it. In the
exercise `rep` is relabelled the same way. Placeholders: `Desk`, `a z: usize`.

| Experiment | Verifier |
|---|---|
| off R5 `self.owner = Ghost(Seq::new(s.len(), \|y: int\| if s[y] == a { z as int } else { s[y] }));` | ✗ postcondition `forall\|y: int\| 0 <= y < old(self).owner@.len() ==> #[trigger] final(self).owner@[y]` |
| probe `self.owner = Ghost(Seq::new(s.len(), \|y: int\| z as int));` | ✗ postcondition `forall\|y: int\| 0 <= y < old(self).owner@.len() ==> #[trigger] final(self).owner@[y]` |

The probe overwrites the relabelling with "everyone goes to `z`": the clause for the entries not
owned by `a` fails.

## Part 5 · `union`

Statement: merge the classes of `a` and `b`. `find` both, and `link` the two roots when they
differ. The step that needs thought is R6 again: after `find(b)`, `parent[ra] == ra` is not in
`find`'s ensures, but `rep[ra] == ra` is (rep is unchanged). So `wf()` must say that an element
that is its own rep is its own parent. No new entry.

## Traps

- **`decreases` goes after `// END SPEC`**, between `find`'s `ensures` and its body. Without it
  Verus stops before verifying ("recursive function must have a decreases clause").
- **Both R2 steps in `compress`, even if one seems unnecessary.** Whether the solver finds the
  instances by itself depends on the rest of the file. In the reference solution both are
  needed, the first because `r < n` follows only from `wf()` at `x`.
- **`(#[trigger] self.parent[x]) < n` comes first in `wf()`'s forall**, also when `wf()` contains
  `self.ranked()`. With rep's range before it, `compress` and `link` fail on `wf()` (Part 1).
- **`wf()` must tie roots both ways** (own parent ⟺ own rep). "Own parent ⟹ own rep" alone
  verifies `find` and `link` but not `union` (R6).
- **Rank on a tie:** if `rank[ra] == rank[rb]`, `rb`'s rank must go up by one, or the rank fact
  fails at `ra`. Raise `max_rank` with it (R4).
- **Ghost max is an if-else** (`if a > b { a } else { b }`); there is no `max` to call.
- **`Seq::new` takes a `nat` length:** `Seq::new(n as nat, |x: int| x)` in `new`; `rp.len()` is
  already a `nat`.
- **Snapshot before you overwrite** a Ghost field whose old value the new one reads
  (`let ghost rp = self.rep@;`), or read it in the same assignment.
- **In a `decreases` of a `&mut self` fn, `self` is its value at entry**; `old(self)` (as in W1)
  means the same.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a struct invariant | `spec fn wf(&self) -> bool { &&& … &&& forall\|x: int\| 0 <= x < n ==> { &&& (#[trigger] self.parent[x]) < n &&& … } }` | R1 |
| facts of the invariant at node `p` | `assert(self.parent[p] < self.parent.len());` (names the trigger) | R1 |
| re-prove the invariant after `v.set(x, r)` | `assert(v[x as int] < …);` before; `assert forall\|y: int\| … implies (#[trigger] v[y]) < … by {}` after | R2 |
| a recursive `&mut self` fn that stops | `decreases self.max_rank@ - self.rank@[x as int]` + a lemma call before the recursive call | R3 |
| a new value for a Ghost field | `self.f = Ghost(e);` (snapshot first with `let ghost s = self.f@;`) | R4 |
| change one entry of a ghost `Seq` | `s.update(i, v)` | R4 |
| relabel a ghost `Seq` | `Ghost(Seq::new(s.len(), \|y: int\| if s[y] == a { b as int } else { s[y] }))` | R5 |
| what is known after `self.m(…)` | only `m`'s `ensures` about `final(self)` | R6 |
| call a proof fn from exec code | `proof { self.lemma(x as int); }` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
