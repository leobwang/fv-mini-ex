# M242 · A/B feed arbitration with immediate gap declaration: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1–R3 are
methods: `widen`, `visit`, `mark_range`). Toggle its step, save, and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` and early `return`, `u64`,
`Vec` and its view `v@`, `struct` and `enum`, `spec fn`, `proof fn`, `proof { }` blocks, and `&mut`
parameters with `old(x)`/`final(x)` (E142). **New here:** a `&mut self` method that keeps a frozen
`wf`, `Ghost<Set<int>>` fields, `set_int_range` and `union`, why `s.contains(x)` needs a witness
index, `choose`, `assert forall … implies … by`.

**The channel model (frozen).** Feeds A and B carry the same packets, numbered `seq = 0, 1, 2, …`.
Each feed delivers in increasing `seq` order and may drop any packet; the two interleave in any
order. So `on_packet` accepts any `seq`, and the spec covers every interleaving. Both copies of a
`seq` carry the same payload, so the arbiter looks only at `seq`. Immediate gap declaration means the
arbiter never waits for the other feed: a jump past `next` declares the skipped seqs lost at once,
and a copy that arrives later is a `Dup` (H135 adds a reorder window that waits).

| Field | What it is |
|---|---|
| `next: u64` | every `seq < next` is resolved: emitted or lost |
| `out: Vec<u64>` | the seqs passed downstream, in order |
| `recv: Ghost<Set<int>>` | spec only: every `seq` that arrived, duplicates included |
| `lost: Ghost<Set<int>>` | spec only: every `seq` declared lost |

The frozen `new()` is the start state: `next = 0` and `out`, `recv`, `lost` all empty. It is given
with its body and verifies as it stands, so `wf` holds before the first packet; with `on_packet`
keeping `wf`, every state the arbiter reaches satisfies it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M242` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()`, ✘ `(mut_ref_future(old(self))).wf()` | at that return, one of wf's clauses is not known for the new state; the tree goes on to the clause | find that clause in the tree, then supply its missing fact |
| postcondition not satisfied, ✘ `….lost.to_iset().contains(k) == !(….out.view().contains(clip(u64, k)))` | wf's "in out or in lost" clause: some `k` is not known to be in `out` | a witness index for it: R4 for the new entry, W1 for the old ones |
| postcondition not satisfied, ✘ `….recv == ….recv.insert(old(seq))` | on that path the ghost field was not assigned, so it kept its old value | assign it a new `Ghost` value on every path (R2) |
| assertion failed on `assert(s.contains(x));` | no index of `s` holding `x` is in sight | `assert(s[i] == x);` for the right `i` (R4) |
| assertion failed on the line `assert forall\|x\| P(x) implies Q(x) by {` | the block does not prove `Q(x)` for an arbitrary `x` | the per-`x` step inside the block (R5, R6) |
| warning: using ==> in `assert forall` does not currently assume the antecedent | inside that block `P(x)` is not known, so the `choose` has no witness | write `implies` |
| The Verus types 'nat' and 'int' can only be used in ghost code | exec code read a ghost field (`if self.f@.contains(x as int)`) | test exec fields only; ghost fields go in specs and `proof { }` |
| note: automatically chose triggers for this expression … | information about a `forall` in wf, not an error | nothing |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

How the trees print this problem's terms: `mut_ref_current(old(self))` is `old(self)` and
`mut_ref_future(old(self))` is `final(self)`; `old(seq)` is `seq` as passed. A ghost field `f` is
printed `f` in an equality (`….recv == ….recv.insert(old(seq))` is `final(self).recv@ ==
old(self).recv@.insert(seq as int)`) and `f.to_iset()` under `contains`
(`….lost.to_iset().contains(k)` is `final(self).lost@.contains(k)`). `out.view()` is `out@`,
`clip(u64, k)` is `k as u64`, and a `<==>` prints as `==`. Under a failed `<==>` both directions
are marked `✘`, even the one that holds, so read only which clause failed.

---

## Part 1 · `on_packet`

Statement: `on_packet(seq)` keeps `wf` and records `seq` in `recv`. Then, by case: `seq < next` is a
`Dup` and nothing else changes; `seq == next` is an `Emit`: `out` gains `seq` and `next` becomes
`seq + 1`; `seq > next` is a `Gap { lo: next, hi: seq }`: `lost` gains `[next, seq)` (none of those
seqs was received), then `seq` is emitted as before. `wf`: `out` strictly increasing, its seqs
received and below `next`; every received seq below `next`; every seq in `[0, next)` in exactly one
of `out` and `lost`; `lost` within `[0, next)`.

### The method and its state

**R1 · a `&mut self` method with a `wf` predicate** changes the **context** and the **goal list**.
`requires old(self).wf()` puts `wf`'s body into the context at the start (a spec fn that is not
recursive unfolds by itself), and `ensures final(self).wf()` is a goal at every return. In the body
`self` is the current value. A field the body does not assign keeps its old value. Placeholders:
`struct Span { lo, hi }` with `wf` = `lo <= hi`, and the method `widen(d)`.

| Experiment | Verifier |
|---|---|
| off R1 `old(self).wf(),` | ✗ postcondition `final(self).wf(),` · ✘ `(mut_ref_future(old(self))).wf()` |
| probe `assert(self.lo <= self.hi);` | ✓ known |
| probe `assert(self.lo == old(self).lo);` | ✓ known |

The first probe sits at the top of the body: there `self` is still `old(self)`, and `wf` is known.

**R2 · `self.f = Ghost(self.f@.insert(x as int));`** changes the **context**: afterwards `self.f@`
is the old set with `x` added. A `Ghost<Set<int>>` field holds spec-only state inside an exec
struct: `self.f@` reads the set in spec code, and the only way to change it is to assign a new
`Ghost(…)`. An unassigned ghost field keeps its old value, like any field. Placeholders:
`struct Visits { count, seen: Ghost<Set<int>> }` and the method `visit(page)`.

| Experiment | Verifier |
|---|---|
| off R2 `self.seen = Ghost(self.seen@.insert(page as int));` | ✗ postcondition `final(self).seen@ == old(self).seen@.insert(page as int),` · ✘ `(mut_ref_future(old(self))).seen == (mut_ref_current(old(self))).seen.insert(old(page))` |
| probe `assert(self.seen@.contains(page as int));` | ✓ known |

**R3 · `vstd::set_lib::set_int_range(lo, hi)` and `a.union(b)`** change the **context**:
`set_int_range(lo, hi)` is the set of ints `k` with `lo <= k < hi` (`hi` excluded; empty when
`lo >= hi`), `a.union(b)` holds what `a` or `b` holds, and membership in both is known by default:
`a.union(set_int_range(lo, hi)).contains(k) <==> a.contains(k) || lo <= k < hi`. The problem imports
only the prelude, so write the full path. Placeholders: `struct Marks { done: Ghost<Set<int>> }`
and the method `mark_range(a, b)`.

| Experiment | Verifier |
|---|---|
| off R3 `self.done = Ghost(self.done@.union(vstd::set_lib::set_int_range(a as int, b as int)));` | ✗ postcondition `forall\|k: int\| a <= k < b ==> final(self).done@.contains(k),` · ✘ `(mut_ref_future(old(self))).done.to_iset().contains(k)` |
| probe `assert(vstd::set_lib::set_int_range(a as int, b as int).contains(b as int));` | ✗ unknown |

The probe fails because `b` itself is not in the range: the upper end is excluded.

### Showing that a value is in a sequence

**R4 · `assert(s[i] == x);` as a witness for `s.contains(x)`** changes the **goal**.
`s.contains(x)` means `exists|i: int| 0 <= i < s.len() && s[i] == x`. To prove an `exists` the
verifier tries only indices that already appear in terms it has, so name one: after
`assert(s[i] == x);` the term `s[i]` is in sight and the goal is proved. The other direction is
free: `!s.contains(x)` follows from a known `forall` over the entries with nothing to write.
Placeholders: `s: Seq<u64>`, `x: u64` above every entry of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(!s.contains(x));` | ✓ known |
| off R4 `assert(s.push(x)[s.len() as int] == x);` | ✗ postcondition `s.push(x).contains(x),` · ✘ `old(s).push(old(x)).contains(old(x))` |

**R5 · `let i = choose|i: int| P(i);`** changes the **context**. When `exists|i| P(i)` is known
(here from `s.contains(x)`), `P(i)` is known for the chosen `i`, and that `i` is a witness for a
related `contains` goal (R4). Placeholders: `s t: Seq<u64>` with `s.contains(x)`; the goal is
`(s + t).contains(x)`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= i < s.len() && s[i] == x);` | ✓ known |
| probe `assert((s + t).contains(x));` | ✗ unknown |
| off R5 `assert((s + t)[i] == x);` | ✗ postcondition `(s + t).contains(x),` |

**R6 · `assert forall|x: T| P(x) implies Q(x) by { … }`** changes the **context**: it proves `Q(x)`
for an arbitrary `x`, knowing `P(x)` inside the block, and afterwards
`forall|x| P(x) ==> Q(x)` is known. The block holds what one `x` needs: here a call of R5's lemma.
Placeholders: `s t: Seq<u64>`, the fact "everything `s` contains, `s + t` contains".

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(x));` | ✓ known |
| off R6 `r5_choose(s, t, x);` | ✗ assertion `assert forall\|x: u64\| s.contains(x) implies (s + t).contains(x) by {` |

### Worked combination

**W1 · R5 + R6:** after `v.insert(0, y)` (a prepend), every value the old vector contains, the
new one contains. For each `x`, choose its old index `i` (R5). The prepend shifts every old entry up
by one, so the new vector holds `x` at `i + 1`, and `assert(v@[i + 1] == x);` names that witness.
The two lines are the body of an `assert forall` (R6) inside a `proof { }` block, with `old(v)@` for
the vector as passed. Placeholders: `v: &mut Vec<u64>`, `y: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(v@.contains(y));` | ✗ unknown |
| probe `assert(v@[i] == x);` | ✗ unknown |
| off W1 `assert(v@[i + 1] == x);` | ✗ assertion `assert forall\|x: u64\| old(v)@.contains(x) implies v@.contains(x) by {` |

The first probe is the part W1 leaves out: the inserted value itself needs its own witness, its
index (R4). The second shows that the witness depends on the operation: after a prepend, `x` is no
longer at its old index.

The exercise is W1 for `out` across a push: the old vector is `old(self).out@`, the new one
`self.out@`, and the witness index is wherever `push` leaves an old entry (it is not `i + 1`). Add
R4's witness for the pushed `seq`, after the three branches built from R1–R3. Those two facts are
all `wf` needs: the rest of it, and every "not in `out`", the verifier proves alone.

## Traps

- **An unassigned field keeps its old value**, a ghost field too. The `Dup` branch must still
  assign `recv`; without it `final(self).recv@ == old(self).recv@.insert(seq as int)` fails at
  `return Action::Dup`.
- **The boundary is part of the spec.** `set_int_range(lo, hi)` excludes `hi`, so `seq` itself is
  emitted, not lost. With `set_int_range(lo as int, seq as int + 1)` both `final(self).wf()` (`seq`
  in `out` and in `lost`) and the `Gap` clause fail.
- **"Always Dup" or "declare everything lost" fails the pinned ensures.** Each case pins `next`,
  `out` and `lost` exactly, so the stub `Action::Dup` fails, and so does any shortcut.
- **`contains` is an exists.** "x is in s" needs an index (R4); "x is not in s" does not. After the
  push both the new `seq` and every old entry need theirs.
- **Write `implies`, not `==>`, in `assert forall`.** With `==>` Verus only warns, the left side is
  not known in the block, and the `choose` inside finds no witness: "assertion failed".
- **Ghost fields cannot be read in exec code.** Branch on `seq` and `self.next`; `self.recv@` in an
  `if` is "The Verus types 'nat' and 'int' can only be used in ghost code".
- **No `if` is needed for the lost update.** `set_int_range(lo, lo)` is empty, so uniting with it
  when `seq == lo` leaves `lost` equal to the old set, and the `Emit` clause still proves.
- **vstd's contains lemmas are banned.** `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;`
  (or `group_seq_properties`) proves step 4 in one line, which is why the card bans `broadcast`
  and the contains-after-push lemmas: `./check` prints `FAIL` with "banned for this problem:
  broadcast" even though the verifier passes. Write the witness proof by hand.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| keep a struct's wf through a method | `requires old(self).wf(), … ensures final(self).wf(), …` | R1 |
| add one element to a ghost set field | `self.f = Ghost(self.f@.insert(x as int));` | R2 |
| add a range `[lo, hi)` to a ghost set field | `self.f = Ghost(self.f@.union(vstd::set_lib::set_int_range(lo as int, hi as int)));` | R3 |
| prove `s.contains(x)` | `assert(s[i] == x);` for an index `i` that holds `x` | R4 |
| the index behind a known `s.contains(x)` | `let i = choose\|i: int\| 0 <= i < s.len() && s[i] == x;` | R5 |
| a fact for every `x` | `assert forall\|x: u64\| P(x) implies Q(x) by { … }` | R6 |
| an update keeps every old value | `assert forall\|x: u64\| old(v)@.contains(x) implies v@.contains(x) by { let i = choose\|i: int\| 0 <= i < old(v).len() && old(v)@[i] == x; assert(v@[j] == x); }` with `j` where the update leaves entry `i` (`i + 1` after a prepend) | W1 |
| a new value is in the vector | `assert(v@[j] == y);` with `j` where it was put | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
