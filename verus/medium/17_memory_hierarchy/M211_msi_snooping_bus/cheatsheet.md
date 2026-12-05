# M211 · MSI snooping on a shared bus: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: structs and `impl` blocks, `&mut self` methods with `old(self)` and
`final(self)` in the contract, `Vec` and its view `v@`, `Vec::set`, `for` loops with invariants,
`spec fn`, `forall`, `Ghost<T>` and `x@`. **New here:** a frozen struct invariant
(`well_formed`) that every method must give back, a search loop with a sentinel, loop
isolation for a `&mut self` loop, a Ghost field assigned in exec code, and the assert a forall
on the **left** of `==>` needs: a named witness.

**Terms.** MSI is the simplest snooping coherence protocol: each core's copy of a cache line is
**I** (invalid), **S** (shared, read-only; several cores may hold it) or **M** (modified; the one
core allowed to write, and its copy may be newer than memory). On a snooping bus every core sees
every transaction, so a write invalidates all other copies, and a read miss makes an M owner
write its copy back to memory (a **write-back**) and drop to S. **SWMR** (single writer, multiple
readers) is the safety property: an M copy excludes every other copy. The ghost `last` (the most
recent write) states the data-value property: every readable copy equals `last`, and memory does
too when no core is M.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M211` checks that.
To try a SKELETON checkpoint, copy `solution.rs`'s method into a copy of `problem.rs` (or your own
attempt), delete that step, and run `tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).well_formed()` | at that return one invariant clause fails; the ✔/✘ tree marks it with `✘` | the step that clause needs: a write-back (R4) or a witness (R7) |
| postcondition not satisfied, on another `ensures` clause | what the verifier knows at the end does not imply that clause | a loop invariant (R2, R5) or the missing assignment |
| precondition not satisfied, at `self.state[k]` or a `set` call | the index is not known to be below the length | the length invariant `n == self.state.len()` (R3, R5) |
| invariant not satisfied at end of loop body | invariant + guard, then the body, do not give the invariant again | often a missing length invariant (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `(mut_ref_future(old(self))).well_formed() ✘` in the tree | `final(self).well_formed()`; `mut_ref_current(old(self))` is `old(self)` | look at the `✘` clause under it |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`, and a
Ghost field `self.last@` as plain `self.last`.

---

## Part 1 · `read`

Statement: on a hit, return the core's copy. On a miss, an M owner (if any) writes back and drops
to S, then core `c` gets the line in S from memory. The result is `last`, `c` ends in S (or stays M),
every other core keeps its state except that an M owner becomes S, and `well_formed` holds again.

### The hit

**R1 · an early `return e;` in a `&mut self` fn** changes the **goal list**: the `ensures` is a goal
at that return. Nothing has been written yet, so `final(self)` is `old(self)` and every frame and
invariant clause holds as it was. In the branch the condition is known, so the invariant's forall
applies at that index. Placeholders: the guide's `Row` of lamps, lamp `i`, ensures
`r == old(self).dial@`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.glow[i as int] == self.dial@);` | ✓ known |
| off R1 `return self.glow[i];` | ✗ postcondition `r == old(self).dial@` · ✘ `r == (mut_ref_current(old(self))).dial` |

### Finding the owner

**R2 · a search loop with a sentinel** changes the **goal list**. Start with `at = n`, meaning
"nothing found yet", and set `at = k` on a hit. Three invariants, one role each: `at <= n` (a
sentinel or a real index); `at < n ==> hit(at)` (found); `at == n ==> forall|j| 0 <= j < k ==>
!hit(j)` (not found yet). After the loop, at `k = n`, the last one is "no hit anywhere": exactly
the antecedent of a clause like `dark() ==> …`. Placeholders: `at: usize`, `hit(j)` is `self.lit[j]`.

| Experiment | Verifier |
|---|---|
| off R2 `at <= n,` | ✗ postcondition `r <= self.lit.len()` |
| off R2 `at < n ==> self.lit[at as int],` | ✗ postcondition `r < self.lit.len() ==> self.lit[r as int]` |
| off R2 `at == n ==> forall\|j: int\| 0 <= j < k ==> !self.lit[j],` | ✗ postcondition `r == self.lit.len() ==> self.dark()` |

**R3 · loop isolation** changes the **context** inside a loop: facts from before it, even
`n == self.lit.len()` from the `let` just above, are not known in the body. Restate the length as
an invariant, or every `self.lit[k]` read fails its bounds check. After the loop they are known
again for anything the loop does not modify. Placeholders: `n`, the count `c`.

| Experiment | Verifier |
|---|---|
| off R3 `n == self.lit.len(),` | ✗ precondition `self.lit[k]` |

### Writing back

**R4 · `self.f = e;` and `self.v.set(i, x)`** change the **context**: afterwards that field (or that
one entry) has its new value, and every other field keeps its old one. When the step that is
about to happen makes an antecedent like `dark()` (exercise: `no_owner()`) true, the value it
guards must be put right first: the write-back. Placeholders: lamp `i` is the only lamp on; the
dimmer's `spare` takes `glow[i]` before `i` switches off.

| Experiment | Verifier |
|---|---|
| off R4 `self.spare = self.glow[i];` | ✗ postcondition `final(self).ok()` · ✘ `(mut_ref_future(old(self))).spare == (mut_ref_future(old(self))).dial` |
| off R4 `self.lit.set(i, false);` | ✗ postcondition `final(self).dark()` |
| probe `assert(self.glow@ == old(self).glow@);` | ✓ known |

### Worked combination

**W1 · R2 + R3 + R4:** at most one lamp is on. Find it with a sentinel search; if there is one,
the dimmer remembers its brightness and it switches off. If there is none, the not-found
invariant at `k = n` is `dark()` for the old row, so `spare` was right already: no assert.

| Experiment | Verifier |
|---|---|
| off W1 `at < n ==> self.lit[at as int],` | ✗ postcondition `final(self).ok()` · ✗ postcondition `final(self).dark()` |
| off W1 `at == n ==> forall\|j: int\| 0 <= j < k ==> !self.lit[j],` | ✗ postcondition `final(self).dark()` |
| off W1 `self.spare = self.glow[at];` | ✗ postcondition `final(self).ok()` · ✘ `(mut_ref_future(old(self))).spare == (mut_ref_future(old(self))).dial` |

`read` is W1's shape with S instead of off: the owner drops to S, not I, and then `c` is filled
from memory with two more `set` calls (R4). The owner and `c` are different cores, since one is M
and the other I.

## Part 2 · `write`

Statement: invalidate every core other than `c`, then `c` holds `v` in M and `last` becomes `v`.
`vec!` and the Vec methods that rebuild or resize a Vec are banned (the card's BANNED line), so
the invalidation is a loop of `set` calls.

### The invalidation loop

**R5 · a loop that writes a Vec field** changes the **goal list**: the loop modifies `self.lit`, so
inside and after it only the invariants describe `self.lit`, even its length. Keep the length and
"every visited entry is done": `forall|j| 0 <= j < k ==> done(j)`. The exercise skips core `c`,
so its version reads `0 <= j < k && j != c`. Placeholders: switch every lamp off.

| Experiment | Verifier |
|---|---|
| off R5 `n == self.lit.len(),` | ✗ precondition `self.lit.set(k, false);` · ✗ invariant maintained `forall\|j: int\| 0 <= j < k ==> !self.lit[j]` · ✗ postcondition `final(self).lit.len() == old(self).lit.len()` · ✗ postcondition `final(self).dark()` |
| off R5 `forall\|j: int\| 0 <= j < k ==> !self.lit[j],` | ✗ postcondition `final(self).dark()` · ✘ `(mut_ref_future(old(self))).dark()` |

### The ghost write

**R6 · `self.g = Ghost(e);`** changes the **context**: the Ghost field gets a new spec value, and
afterwards `self.g@ == e`. It is erased from the compiled code, so exec code may assign it this way
but never read it. Placeholders: the dial `self.dial`, brightness `b`.

| Experiment | Verifier |
|---|---|
| off R6 `self.dial = Ghost(b);` | ✗ postcondition `final(self).dial@ == b` · ✗ postcondition `final(self).ok()` |

### A forall on the left of `==>`

**R7 · a named witness** changes the **goal**. A clause `dark() ==> P`, where `dark()` is a
forall, holds when `P` holds or when `dark()` is false. Refuting a forall means finding one entry
where its body fails, and the verifier does not search: it tries only entries some line mentions.
After `self.lit.set(i, true)` it knows the whole new sequence, but no line mentions entry `i` of it.
An assert that mentions it supplies the witness. In the exercise, after `write` core `c` is M, so
`no_owner()` is false, and mem need not equal the new `last`.

| Experiment | Verifier |
|---|---|
| probe `assert(!self.dark());` | ✗ unknown |
| off R7 `assert(self.lit[i as int]);` | ✗ postcondition `final(self).ok()` · ✘ `(mut_ref_future(old(self))).spare == (mut_ref_future(old(self))).dial` |

The probe sits above the step: `!dark()` is exactly what R7 makes known, and it is not known before.

## Traps

- **The invariant's last clause is the hard one.** Every `✘ mem == last` in the tree is about
  `no_owner() ==> mem == last`: after a step that makes `no_owner()` true, mem must have been
  written back (R4); after a step that leaves some core M, that core must be named (R7).
- **The write-back is `self.mem = self.copy[owner]`.** Without it, mem is stale once nobody is M:
  the tree shows `✘` on mem == last and on the copy clause (core `c` is then filled from a stale
  mem), and `r == old(self).last@` fails too.
- **The owner drops to S, not I.** `read`'s last ensures clause fixes every core other than `c`:
  an M core becomes S and the rest keep their state. Dropping the owner to 0 fails that clause, and
  so does handing a copy to a core that did not ask for one.
- **Loop isolation hides the length** (R3), even for `self` fields the loop does not change; and a
  loop that changes `self.state` forgets it too (R5).
- **The write loop skips `c`.** Its invariant needs `j != c`; `c` keeps its state through the loop
  and is set to M after it.
- **Rebuilding `state` is banned in this problem.** `vec!`, and Vec methods such as `clear`,
  `resize`, `truncate`, `push` or `extend_from_slice`, would skip the invalidation loop the exercise
  is about; `./check` reports any name on the BANNED line.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| leave at once when nothing changes | `if cond { return e; }` | R1 |
| find one index, or know there is none | `let mut at = n;` and invariants `at <= n`, `at < n ==> hit(at)`, `at == n ==> forall\|j\| 0 <= j < k ==> !hit(j)` | R2 |
| index `self.v[k]` inside a loop | invariant `n == self.v.len()` | R3 |
| change one field or one entry | `self.f = e;` / `self.v.set(i, x);` | R4 |
| a loop that rewrites a Vec field | invariants `n == self.v.len()`, `forall\|j\| 0 <= j < k ==> done(j)` | R5 |
| assign a Ghost field | `self.g = Ghost(e);` | R6 |
| refute a forall on the left of `==>` | `assert(entry_that_breaks_it);` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
