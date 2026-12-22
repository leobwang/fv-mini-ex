# M274 · Multi-robot reservation table: no vertex or swap conflicts: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `Seq`, `spec fn`, `proof fn`, a struct with a `wf` predicate. **New here:** searches whose
result is exactly an `exists` or a `forall`, naming a witness, `choose`, facts that wait for their
trigger, and a condition on every pair of entries of a `Vec<Vec<u32>>` that must survive a `push`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M274` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, at `return true` of a search | the `exists` in the ensures has no known witness | name it with the spec fn: `assert(P(k));` (R1) |
| postcondition not satisfied, at the final `false` of a search | "none at all" is not known | the invariant "none so far" (R2) |
| invariant not satisfied at end of loop body, on "none so far" | the exec test lets through a case that the spec fn counts | compare the test with the spec fn's body, alternative by alternative |
| precondition not satisfied, at a call or an index inside a loop | the loop forgot a `requires` or an earlier test | restate it in the invariant (R4) |
| postcondition not satisfied, on `final(self).wf()`, with ✘ on `!(conflict(…))` | some new pair of plans is not known to be free of conflicts | supply the new pairs before the push (R5, R6) |
| assertion failed, on a fact that follows from a known `forall` | the known `forall` is not used, because its trigger was not written down, or the values are in another order | name the fact one level up first (R7); check the order of the arguments |
| note: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that function or loop | fix the listed ones and rerun |

In the trees, `mut_ref_current(old(self))` is `old(self)`, `mut_ref_future(old(self))` is
`final(self)`, `v.view().index(i)` is `v[i]`, `H()` is the constant `H`, `old(x)` is a parameter as
passed in, `clip(u8, e)` is the cast `e as u8`, and `tmp%` and `tmp%%` are unnamed values (a chain
`a <= b < c` splits into `let`s of them).

---

## Part 1 · `try_reserve`

Statement: a plan lists one cell id (the number of a map cell) per tick. `self` is a table of plans
with `wf`: every plan has `H = 64` entries, and `conflict(plans[i], plans[j])` is false for all
`i < j`. Return `true` and append `p` exactly when `p`
has `H` entries and `conflict(p, plans[j])` is false for every `j`. Otherwise return `false` and leave
the table as it was. In both cases `wf` holds afterwards.

The guide's objects: a temperature log `s: Seq<u8>`. `hot(s, k)` says that reading `k` is above 90, or
that readings `k` and `k + 1` are both above 70. `overheats(s)` says that `hot(s, k)` holds for some
`k`.

### Searching for a tick

**R1 · `assert(P(k));` for a goal `exists|k| P(k)`** changes the **context**: it puts the term `P(k)`
there, and the goal is proved with that `k`. The verifier does not try values by itself. When `P` has
two alternatives, like `hot`, the spec fn call is the trigger: a fact about `s[k]` does not count as
naming `k`. Placeholders: `s: Seq<u8>` and a minute `k` with readings 80 and then 75.

| Experiment | Verifier |
|---|---|
| probe `assert(overheats(s));` | ✗ unknown |
| off R1 `assert(hot(s, k));` | ✗ postcondition `overheats(s),` |

**R2 · a search loop with result `r == exists …`** changes the **goal list**: each return is its own
goal. `true` needs a witness (R1). `false` needs "no `k` at all", and the invariant collects that:
`forall|k: int| 0 <= k < i ==> !P(k)`. The failed exec test extends it by one, as long as the test is
exactly the body of `P`. Placeholders: `v: &Vec<u8>` and `hot(v@, k)`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|k: int\| 0 <= k < i ==> !hot(v@, k),` | ✗ postcondition `r == overheats(v@),` · ✘ `overheats(old(v).view())` |
| probe `assert(!hot(v@, i as int));` | ✓ known |

### From one `exists` to another

**R3 · `let k = choose|k: int| P(k);`** changes the **context**: when `exists|k| P(k)` is known, `k` is
some value with `P(k)`. Nothing else is known about it. Use it as the witness of the next `exists`
(R1). Inside `if overheats(s) { … }` the hypothesis is known, and the block proves the implication
`overheats(s) ==> …`. Placeholders: a log `s` and one more reading `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= k < s.len() && hot(s, k));` | ✓ known |
| probe `assert(hot(s, 0));` | ✗ unknown |
| off R3 `assert(hot(s.push(x), k));` | ✗ postcondition `overheats(s) ==> overheats(s.push(x)),` |

### The loop over the table

**R4 · restating facts in an invariant** changes the **context** inside a loop. The function's
`requires`, and what an earlier `if … { return …; }` has established, are not known there. Repeat each
one that the body needs. `&w.rooms[i]` borrows one inner `Vec` of a `Vec<Vec<u8>>`. Placeholders:
`w.ready()` says that every room has a reading, and `from < 60` comes from an early return.

| Experiment | Verifier |
|---|---|
| off R4 `w.ready(),` | ✗ precondition `let first = room[0];` |
| off R4 `from < 60,` | ✗ overflow `let minute = from as u8 + 1;` · ✘ `clip(u8, from) + 1 < 256` |

### Before and after the push

**R5 · `assert forall|i| R(i) implies Q(i) by { l(i); }`** changes the **context**: a lemma call is
about one value, and the block makes it for an arbitrary `i`. Afterwards `Q(i)` is known for every `i`
with `R(i)`. A lemma `A ==> B` also works backwards: where `B` is known to be false, so is `A`.
Placeholders: logs `rooms: Seq<Seq<u8>>`, the lemma `r3_choose`, and the knowledge that no log
overheats even with one more reading `x`.

| Experiment | Verifier |
|---|---|
| off R5 `r3_choose(rooms[i], x);` | ✗ assertion `assert forall\|i: int\| 0 <= i < rooms.len() implies !#[trigger] overheats(rooms[i]) by {` |

**R6 · a condition on every pair `i < j`, after `push(x)`** changes the **goal list**. The old pairs
are still fine, with no step. The new pairs are `(k, last)` for every old `k`, and only these must be
supplied. The new entry is always the later one of the pair. Placeholders: `rising(v@)`, which says
`v[i] < v[j]` for all `i < j`. A check against the last entry is enough for a rising `Vec`.

| Experiment | Verifier |
|---|---|
| off R6 `if n > 0 && v[n - 1] >= x { return false; }` | ✗ postcondition `rising(final(v)@),` |
| probe `assert forall\|i: int, j: int\| 0 <= i < j < n implies v[i] < v[j] by {}` | ✓ known |
| probe `assert(forall\|k: int\| 0 <= k < n ==> v[k] < v[n as int]);` | ✓ known |

### Worked combination

**W1 · R2 + R4:** search over all rooms of a wing with `r2_search` as the test for one room. The
invariant is about whole rooms: no room before `i` overheats. The early return needs no assert, since
`r2_search`'s ensures already mentions `overheats` for the room it found.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < i ==> !#[trigger] overheats(w.rooms[k]@),` | ✗ postcondition `ok <==> forall\|i: int\| 0 <= i < w.rooms.len() ==> !#[trigger] overheats(w.rooms[i]@),` · ✘ `!(overheats(old(w).rooms.view().index(i).view()))` |
| probe `assert(!overheats(w.rooms[i as int]@));` | ✓ known |

The guide does not combine R3, R5 and R6. That is the main step of `try_reserve`: the pairs that the
push creates against the pairs that the loop has checked.

---

## Part 2 · `no_collisions`

Statement: in a table with `wf`, for two different robots `i` and `j` and a tick `t < H`, the cells
`plans[i][t]` and `plans[j][t]` differ, and the robots do not trade cells between `t` and `t + 1`.

**R7 · mention the trigger of a known `forall`** changes the **context**. `!overheats(s)` means "for
every `k`, not `hot(s, k)`". That fact is used only at the values of `k` for which `hot(s, k)` is
written down, and a goal about `s[k]` does not write it. When one `forall` leads to another predicate
that hides a second one, each level needs its own assert, the outer one first. Placeholders: a log
`s` that does not overheat, and a minute `k`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[k] <= 90);` | ✗ unknown |
| off R7 `assert(!hot(s, k));` | ✗ postcondition `s[k] <= 90,` |

## Traps

- **The order of the two plans matters to the verifier.** `conflict(p, q)` and `conflict(q, p)` are
  equivalent, but Verus does not know that until your proof fn says so. `wf` names the earlier plan
  first; the `ok <==> …` clause names `p` first. Calling helper 1 with the arguments exchanged does not
  avoid the proof fn: then the `ok <==> …` clause fails, at the refusal too.
- **One alternative is not a trigger.** `p[t] == q[t]` does not name the tick `t` for `conflict`, not
  even when it is the alternative that holds. Name it with `bad(…)` (R1).
- **Exec code cannot call `bad`.** Verus rejects `if bad(p@, q@, t as int)`: "The Verus types 'nat' and
  'int' can only be used in ghost code". Write the test out.
- **Test `t + 1 < H` before you read `p[t + 1]`.** Without it: "precondition not satisfied" at both
  reads of entry `t + 1`.
- **A loop over ticks inside the loop over the table** works too, but its refusal must name two facts:
  `bad` for the tick, then `conflict` for the plan. With only the first: "postcondition not satisfied"
  on the `ok <==> …` clause.
- **`let q = self.plans[j];` moves the inner `Vec` out:** rustc error E0507. Write `&self.plans[j]`.
- **`t` is a `usize`, `bad` takes an `int`:** write `bad(p@, q@, t as int)`, or rustc reports E0308.
- **After the push, `self.plans.len()` counts `p` too.** An `assert forall` over all its indices is then
  "assertion failed", because nothing says that `p` is free of conflicts with itself (it is not). State
  it before the push.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|k\| P(k)` | `assert(P(k0));` | R1 |
| a search that returns exactly `exists\|k\| P(k)` | `invariant forall\|k: int\| 0 <= k < i ==> !P(k)`, and R1 before `return true` | R2 |
| get a value out of a known `exists` | `let k = choose\|k: int\| P(k);` | R3 |
| prove `A ==> B` in a `proof fn` | `if A { … }` | R3 |
| a `requires` or an earlier test inside a loop | restate it in the invariant | R4 |
| pass one inner `Vec` to a helper | `&w.rooms[i]` | R4 |
| a lemma for every index | `assert forall\|i: int\| … implies Q(i) by { l(i); }` | R5 |
| a condition on all pairs survives `push` | supply it for `(k, new)`, the old entry first | R6 |
| use a known `forall` or a known `!exists` at one value | `assert` its predicate at that value | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
