# M215 · Round-robin refresh meets tREFW: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `forall`,
`spec fn`; structs with `pub` fields and `impl` blocks; `&mut self` with `old(self)`/`final(self)`;
`Ghost<T>` fields read with `@`; `Seq` indexing. **New here:** building a ghost `Seq` with
`Seq::new`, updating a ghost field in exec code, `%` by a literal for round-robin indices, how an
explicit `#[trigger]` decides when a `forall` is used, `assert forall … implies … by`, and choosing a
witness.

**Domain terms.** A DRAM cell leaks its charge, so each row must be refreshed again within the
**refresh window tREFW**. The controller sends one **REF** command at most every **tREFI** cycles;
each REF refreshes one **bin** (a fixed group of rows). With 8 bins taken round-robin and tREFI = 64,
every bin is refreshed at least once per tREFW = 8 · 64 = 512 cycles. These numbers are scaled
down: a real DDR4 part issues 8192 REFs per tREFW = 64 ms, one every tREFI ≈ 7.8 µs. The exercise
proves the bound from an invariant over the ghost timestamps `last[b]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M215` checks that.
Checkpoints from a SKELETON can be tried on a copy of `problem.rs` with `tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the step that supplies the missing fact; for a `forall` clause, an `assert forall` (R5) |
| assertion failed, pointing at the part after `implies` in an `assert forall` | the block did not prove the body for an arbitrary `k` (or `b`) | a step inside the block, usually an assert that puts a trigger term in place (R4) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| Could not automatically infer triggers for this quantifier | every candidate trigger contains arithmetic (`(p + k) % 8` inside an index), which Verus does not allow in a trigger | name the arithmetic with a spec fn (`bin_after`, `at5`) and use the call as the trigger |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `self.last@` as `self.last`, `s[i]` as `s.index(i)`, `old(self)` as
`mut_ref_current(old(self))` and `final(self)` as `mut_ref_future(old(self))`.

---

## Part 1 · `new`

Statement: a controller at power-up, at cycle `now`. Every bin counts as refreshed at `now`;
`ptr == 0` and `last_ref == now`; and the result is `well_formed`.

### A ghost Seq as a field's first value

**R1 · `Ghost(Seq::new(n, |i: int| e))` in a struct literal** changes the **context**: the ghost
field gets its first value, written in spec code inside exec code. The verifier then knows the
length `n` and every entry `s[i] == e` for `0 <= i < n`, and nothing about indices outside `0..n-1`.
In the exercise the closure ignores the index and returns `now as int`. Placeholders: the guide's
`Table` with seats `0..4`, `wait = Seq::new(5, |i: int| i)`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.wait@[3] == 3);` | ✓ known |
| probe `assert(t.wait@[5] == 5);` | ✗ unknown |
| probe `let t = Table { host: 0, wait: Ghost(Seq::empty()) };` | ✗ postcondition `t.patient()` · ✘ `t.wait.len() == 5` |

The guide's `patient()` then holds with no proof, as `well_formed` does in `new`: at `host == 0`,
`at5(0, k)` is just `k`.

## Part 2 · `refresh`

Statement: one REF command at `now`, no later than `tREFI` after the previous one. Bin `ptr` is
refreshed at `now`, `ptr` advances round-robin, `last_ref` becomes `now`, and `well_formed` holds
again.

### Updating a ghost field

**R2 · `self.wait = Ghost(self.wait@.update(i, v));`** changes the **context**: the ghost field now
holds the old Seq with entry `i` replaced by `v`. The verifier knows the new entry `i`, that every
other entry kept its old value, and that the length did not change. A `usize` index and a `u64`
value go in as `i as int` and `v as int`. `old(self)` still names the state at the start of the
function, so after the update `old(self).wait@` is the Seq before it. Placeholders: `i: usize`
with `i < 5`, the value `0`.

| Experiment | Verifier |
|---|---|
| off R2 `self.wait = Ghost(self.wait@.update(i as int, 0));` | ✗ postcondition `final(self).wait@[i as int] == 0` · ✘ `(mut_ref_future(old(self))).wait.index(old(i)) == 0` |
| probe `assert(self.wait@.len() == old(self).wait@.len());` | ✓ known |

The update reads `self.ptr` (in the exercise), so it must come **before** `ptr` advances.

### Round-robin indices

**R3 · `%` by a literal** changes the **goal** only when asked: an equation between
`(p + k) % 5` terms, for `p` and `k` in known ranges, is linear arithmetic, and the verifier proves
it when you state it (open spec fns such as `at5` and `bin_after` unfold). It derives nothing about
`at5` that nobody asks for. Exec `(p + 4) % 5` on a `usize` cannot overflow once `p < 5` is known.
Verus's `%` on `int` is Euclidean: `(-1) % 5 == 4`, never negative. Placeholders: `p, k, b` in `0..4`.

| Experiment | Verifier |
|---|---|
| probe `assert(at5((p + 4) % 5, k) == at5(p, k - 1));` | ✓ known |
| probe `assert(at5(p, (b + 6 - p) % 5) == at5(b, 1));` | ✓ known |
| probe `assert(at5(p, k) == p + k);` | ✗ unknown |

The first is a re-indexing: the place `k` after the seat BEFORE `p` is the place `k - 1` after `p`.
`refresh` needs the same kind of equation for a pointer that moves forward; work out the offset
yourself. The second solves `at5(p, k) == at5(b, 1)` for `k` (a witness, R6). The third is false
when `p + k >= 5`.

### When a forall is used

**R4 · `#[trigger] at5(self.host as int, k)`** decides when a `forall` in the **context** is used:
only at terms that match it, here "`at5(host, something)`". The fact `wait[at5(host, 0)] <= 0` is in
`patient()`, but a goal about `t.wait@[t.host as int]` does not mention `at5(t.host, 0)`, so nothing
fires. An assert that mentions the term puts it in place, and R3 proves the equation itself. In the
exercise `well_formed`'s forall fires only on `bin_after(<that state's ptr> as int, <some k>)`.
Placeholders: `t: &Table` with `t.patient()`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.wait@[t.host as int] <= 0);` | ✗ unknown |
| off R4 `assert(at5(t.host as int, 0) == t.host);` | ✗ postcondition `t.wait@[t.host as int] <= 0` |

### Proving a forall one k at a time

**R5 · `assert forall|k: int| R(k) implies Q(k) by { … }`** changes the **context**: inside the
block `k` is one arbitrary number with `R(k)` known, and the block proves `Q(k)`. Afterwards
`forall k. R(k) ==> Q(k)` is known, which is how a `forall` postcondition (here `well_formed`'s
third clause, with `self` the new state) gets proved. The block is where the per-`k` step goes: an
equation that turns "`k` after the previous seat `q`" into "`k - 1` after the host", so `patient()`
fires at `k - 1` (R3, R4). In the guide `q` is a parameter because a trigger may not contain
arithmetic such as `(host + 4) % 5`. Placeholders: `q == (t.host + 4) % 5`, `k` in `1..4`.

| Experiment | Verifier |
|---|---|
| probe `assert(1 <= k < 5);` | ✓ known |
| probe `assert(t.wait@[at5(q, k)] <= k - 1);` | ✗ unknown |
| off R5 `assert(at5(q, k) == at5(t.host as int, k - 1));` | ✗ assertion `t.wait@[at5(q, k)] <= k - 1` |

In `refresh`, once the right instance of the old invariant fires, the rest is linear arithmetic:
the old `last_ref` is at least `now - 64` (the `refresh` requires), so a bound against the old
`last_ref` becomes a bound against `now` that is one tREFI weaker. The bin just refreshed (R2) needs
no instance: its entry is `now`.

## Part 3 · `fresh`

Statement: in a `well_formed` state, at any `now` no later than `tREFI` after the last REF, every
bin was refreshed within the window: `now - last[b] <= tREFW`. It is a `proof fn`: `now` is a `u64`,
but `now - self.last@[b]` is spec arithmetic on `int`.

### A witness for each bin

**R6 · a witness** changes the **context** inside an `assert forall` over seats `b`. To use a
forall over places `k` for a goal about one seat, name the `k` whose trigger term reaches that seat.
The guide's goal is about the seat after `b`, `at5(b, 1)`: solve `at5(host, k) == at5(b, 1)` for a
`k` in `0..4`, `let k = (b + 6 - host) % 5;` (the `+ 5` inside keeps it non-negative when
`b + 1 < host`). Then make the trigger term `at5(host, k)` appear with an assert (R4; R3 proves the
equation). A `let` alone puts no term in place: Verus replaces `k` by its definition. With
`k = b + 1 - host` the equation still holds (Euclidean `%`), but `k` is negative for some `b`,
outside the forall's `0 <= k`, so the forall never fires there. Placeholders: `t: &Table`, `b` in
`0..4`; the bound 4 is the largest `k`.

| Experiment | Verifier |
|---|---|
| probe `let k = b + 1 - t.host;` | ✗ unknown |
| off R6 `assert(at5(t.host as int, k) == at5(b, 1));` | ✗ assertion `t.wait@[at5(b, 1)] <= 4` |
| probe `assert(t.wait@[at5(b, 1)] <= k);` | ✓ known |

The probe `let k = …;` shadows the good witness; its failure is the same `assert forall` body.
In `fresh`, the goal is about bin `b` itself, the instance gives a bound on `last[b]` against
`last_ref` for that `k`, and `k <= 7` with `now <= last_ref + 64` gives the `512`.

### Worked combinations

**W1 · R2 + R3 + R5 + R4:** the teapot passes BACK one seat, `host = (host + 4) % 5`, and the new
host is served, `wait[host] = 0`; `patient()` must hold again. Order: move `host` first, because
the seat served is the new host, then update the ghost entry (R2). Then one `assert forall` over `k`
(R5) with one assert inside: seat `k` after the new host is seat `k - 1` after the old one (R3),
which fires the old `patient()` (R4). At `k == 0` that seat is the new host, just served, and the
same assert is true and harmless.

| Experiment | Verifier |
|---|---|
| off W1 `self.wait = Ghost(self.wait@.update(self.host as int, 0));` | ✗ assertion `self.wait@[at5(self.host as int, k)] <= k` |
| off W1 `assert(at5(self.host as int, k) == at5(old(self).host as int, k - 1));` | ✗ assertion `self.wait@[at5(self.host as int, k)] <= k` |

`refresh` has the same three parts with every choice mirrored: the pointer moves forward, the bin
refreshed is the OLD pointer (so the ghost update comes first), and the bin with no old instance is
the last place, not place 0.

## Traps

- **Update the ghost entry before advancing `ptr`** (R2). Advanced first, the update lands on the
  next bin: "postcondition not satisfied" on `final(self).last@ == …`, and the invariant fails too.
- **The forall in `well_formed` is used only at `bin_after(ptr, k)` terms** (R4). A goal about
  `self.last@[b]` or about the new `ptr` does not fire the old invariant. Assert an equation
  between two `bin_after` terms to put the needed one in place.
- **In `refresh`, `self` in the `assert forall` is the new state and `old(self)` the old one.** The
  term to put in place mentions `old(self).ptr`, at the place that names the same bin.
- **A trigger cannot contain arithmetic.** A `forall` you write yourself with `(p + k) % 8` inside an
  index gets "Could not automatically infer triggers"; use `bin_after(p, k)` instead.
- **The witness must stay in range.** A `k` that is negative for some `b` satisfies the equation
  (Euclidean `%`) but not the forall's `0 <= k < 8`, so the invariant never fires there (R6 probe).
- **A `let` is not a term.** `let k = …;` alone does not fire anything: the assert that mentions
  `bin_after(self.ptr as int, k)` does.
- **Casts in ghost code:** `self.ptr as int` and `now as int` inside `update`; `Seq::new`'s closure
  takes `|b: int|` and returns `int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a ghost Seq field's first value | `last: Ghost(Seq::new(8, \|b: int\| now as int))` | R1 |
| change one entry of a ghost Seq field | `self.last = Ghost(self.last@.update(self.ptr as int, now as int));` | R2 |
| advance a round-robin pointer | `self.ptr = (self.ptr + 1) % 8;` (needs `ptr < 8` known) | R3 |
| an equation between round-robin indices | `assert(bin_after(<new ptr>, k) == bin_after(<old ptr>, <k shifted>));` (proved by itself) | R3 |
| make a forall in the context fire | assert a fact that mentions its trigger term | R4 |
| prove a forall goal | `assert forall\|k: int\| 0 <= k < 8 implies Q(k) by { … }` | R5 |
| use a forall over places for one bin `b` | `let k = <the place of b after ptr, in 0..7>; assert(bin_after(ptr as int, k) == b);` | R6 |
| a ghost update, a pointer move and an invariant re-proof together | see W1 (mirrored) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
