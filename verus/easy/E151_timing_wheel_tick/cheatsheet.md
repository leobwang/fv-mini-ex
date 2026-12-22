# E151 · Calendar queue: tick pops exactly the due events: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `forall`, `u64`/`usize`,
`Vec` and its view `v@`. E135 (*Spend a send credit*): `&mut self` methods, where `old(self)` is the
struct on entry and `final(self)` the struct on return. E057 (*Swap two Vecs*): `std::mem::swap`.
**New here:** changing one inner `Vec` of a `Vec<Vec<_>>`, moving an inner `Vec` out by a swap, and
the one-lap window that makes a slot hold a single time.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E151` checks that.
To try a variant of the exercise, edit a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, under `final(self).wf()` | the wheel you leave behind breaks the invariant; the ✘ in the tree is on the part that fails | an event in the wrong slot (R1), or a due event left in its slot when the clock moves (R3, R4) |
| postcondition not satisfied, under `due@ == …` or a `forall` about the slots | the wrong slot was changed, or the right one was not changed as stated | the slot index (R1), then the push (R2) or the swap (R3) |
| precondition not satisfied, pointing at `v[i]` or `rack[k]` | the index is not known to be below the length | reduce the index modulo the length (R1) |
| error[E0507]: cannot move out of index of … | `let x = rack[k];` moves a `Vec` out of a `Vec`, a compile error | swap an empty `Vec` in (R3) |
| `core::mem::take` is not supported | the std function has no Verus spec at this version; `core::mem::replace` gives the same message | `std::mem::swap` with a local (R3) |
| error[E0277]: … cannot be indexed by `u64` | an exec index must be a `usize` | cast it: `(x % 8) as usize` (R1) |

In the ✔/✘ tree, `mut_ref_current(old(v))` is `old(v)`, `mut_ref_future(old(v))` is `final(v)`,
`v.view().index(k)` is `v[k]`, and `spec_vec_len(v)` is `v.len()`.

---

## Part 1 · `schedule`

Statement: the wheel has `W = 64` slots and a clock `now`. `wf()` says that every event in slot `s`
has `t % W == s` and is due in the window `now <= t < now + W`. Given an event `e` due in that window,
append it to slot `e.t % W`. The other slots and the clock stay as they are, and `wf()` still holds.

**R1 · `(x % 8) as usize`** changes the **context**: a remainder by 8 is below 8 and fits in `usize`,
so the cast is exact and the result is a legal index into 8 entries. A literal modulus, or a `const`
with a literal value such as the exercise's `W`, needs no lemma. Placeholders: `x: u64`,
`v: &Vec<u8>` with `v.len() == 8`.

| Experiment | Verifier |
|---|---|
| probe `let bad = v[x as usize];` | ✗ precondition `let bad = v[x as usize];` |
| off R1 `i = (x % 8) as usize;` | ✗ postcondition `b == v[(x % 8) as int],` |
| probe `assert(i < v.len());` | ✓ known |

**R2 · `rack[k].push(b)`** on a `Vec` of `Vec`s changes the **goal list**, then the **context**.
First, `k < rack.len()` is a goal. Afterwards `rack[k]@` is the old `rack[k]@` with `b` appended, the
rack has the same length, and every other tray is as before. No assert is needed for the untouched
trays. Placeholders: `rack: &mut Vec<Vec<u8>>`, `k: usize`, `b: u8`.

| Experiment | Verifier |
|---|---|
| off R2 `k < old(rack).len(),` | ✗ precondition `rack[k].push(b);` |
| off R2 `rack[k].push(b);` | ✗ postcondition `final(rack)[k as int]@ == old(rack)[k as int]@.push(b),` |

## Part 2 · `tick`

Statement: return the events due at the old `now`, which are the content of slot `now % W` in the
order they were scheduled. Leave that slot empty and the others unchanged, and advance the clock by
one. `wf()` must hold at the new time, so no event that stays behind is late.

**R3 · `std::mem::swap(&mut tmp, &mut rack[k]);`** changes the **context**: `tmp` gets the whole tray
`k`, and tray `k` gets what `tmp` held, here an empty `Vec`. The other trays and the length are
unchanged. (`k < rack.len()` is a goal first, as in R2.) This is the supported way to move a `Vec` out
of a `Vec`. A clone returns the right content but leaves the tray full. Placeholders:
`rack: &mut Vec<Vec<u8>>`, `k: usize`, `tmp: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R3 `std::mem::swap(&mut tmp, &mut rack[k]);` | ✗ postcondition `tmp@ == old(rack)[k as int]@,` · ✗ postcondition `final(rack)[k as int].len() == 0,` |
| probe `tmp = rack[k].clone();` | ✗ postcondition `final(rack)[k as int].len() == 0,` |
| probe `assert(rack.len() == old(rack).len());` | ✓ known |

**R4 · a window one lap wide, `lo <= x < lo + 8`,** changes the **context**: 8 consecutive numbers have
8 different remainders mod 8, so the remainder determines `x`. If `x` has the remainder of `lo`, it is
`lo`; otherwise it is later than `lo`. In the exercise `lo` is `now`: the events in slot `now % W` are
due now, and all others are due at `now + 1` or later, which is what `wf()` asks at the new time. The
verifier does this step by itself. Placeholders: `x lo: int`.

| Experiment | Verifier |
|---|---|
| off R4 `lo <= x < lo + 8,` | ✗ postcondition `x % 8 == lo % 8 ==> x == lo,` · ✗ postcondition `x % 8 != lo % 8 ==> lo + 1 <= x,` |
| probe `assert((lo + 8) % 8 == lo % 8);` | ✓ known |
| probe `assert(x % 8 == lo % 8);` | ✗ unknown |

The first probe is why the window excludes `lo + 8`: an event one full lap ahead lands in the slot
that is due now.

## Traps

- **`let due = self.slots[s];` does not compile** (E0507), and `std::mem::take` and
  `std::mem::replace` are not supported by Verus at this version. Swap with an empty local (R3).
- **`self.slots.remove(s)` takes the whole slot out of the wheel.** The wheel then has 63 slots, and
  `wf()` fails on `self.slots.len() == W`.
- **Empty the slot of the old `now`.** `tick` runs step `now` and then advances. Compute the index
  from `self.now` before the clock moves.
- **`wf()` is an ordinary predicate, not a type invariant.** It is assumed because `requires` says so
  and proved because `ensures` says so. In between, the fields may break it.
- **An event a lap or more ahead does not belong in the wheel** (R4). Real calendar queues let it in and
  compare its time when its bucket comes up. Here `requires` rules it out.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the slot index of a time `x` | `(x % W) as usize` | R1 |
| append to one inner `Vec` | `rack[k].push(b);` | R2 |
| move an inner `Vec` out, leaving it empty | `let mut tmp = Vec::new(); std::mem::swap(&mut tmp, &mut rack[k]);` | R3 |
| "this slot holds one time only" | a window one lap wide: `lo <= x < lo + W` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
