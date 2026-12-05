# M209 · MSHR file merges misses: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` loops with
`invariant` and `decreases`, `Vec` and its view `v@`, `spec fn`, `&mut` parameters with
`old(v)`/`final(v)`, enum results tested with `r is V`; M055's `Map` view built with
`Map::new(s.to_set(), f)` and `choose`. **New here:** witnesses for `to_set` membership after a
push or a remove, `assert forall … implies … by { }` over an index, `no_duplicates` as what pins a
`choose`, `Vec::remove` and the index shift it causes, and a `let ghost` snapshot taken before a
`Vec` changes.

Symbols: an MSHR (miss-status holding register) file records the cache lines whose miss is still
outstanding at memory, with the number of requests waiting on each. `s.to_set()` is the set of
entries of the sequence `s`. `s.no_duplicates()` says no value occurs twice in `s`. For a `Map`
`mp`: `mp.contains_key(k)` (k is a key), `mp[k]` (its value), `mp.insert(k, v)` (k now maps to v),
`mp.remove(k)` (k is no longer a key).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M209` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not give that clause: in `find`, an invariant missing (R1); on a view clause, a key of the new `to_set` with no witness (R3, R5) | the invariant, or the witness assert |
| assertion failed, on an `assert forall` | the block did not prove its right side for an arbitrary index: a witness is missing inside | the witness assert naming the entry's new index (R4, R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `✘` on a `… to_iset().contains(…)` line, followed by `function is uninterpreted` | the tree cannot unfold `to_set` membership; in `find` it is the `!contains_key` clause with the "no line before i" invariant missing | the invariant (R1) |
| `… =~= …` followed by `datatype is opaque here` | a failed `==` between two maps (the view clauses), compared key by key; the tree cannot split it further | the key set: a missing witness |
| precondition not satisfied, pointing into `std_specs/vec.rs` | an index `v[i]` or a `v.remove(i)`/`v.set(i, x)` with `i < v.len()` not known | test `p < self.lines.len()` first; `fill`'s `requires` gives it through `find`'s last `ensures` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `mp.contains_key(k)` as `mp.dom().to_iset().contains(k)`, `mp[k]` as
`mp.index(k)`, `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. `old(self)` and
`final(self)` of a `&mut self` method appear as `mut_ref_current(old(self))` and
`mut_ref_future(old(self))`. In a `&self` method such as `find`, `self` appears as `old(self)`
(`spec_vec_len(old(self).lines)`, `old(self).view()`), with no `mut_ref_` wrapper. A parameter
`line` appears as `old(line)`.

---

## Part 1 · `find`

Statement: `MshrFile` holds `lines: Vec<u64>` and `counts: Vec<u32>`; `counts[i]` requests wait on
line `lines[i]`. The frozen `well_formed` says the lengths are equal, there are at most 8 entries,
no line occurs twice, and every count is between 1 and 16. The frozen view is
`Map::new(lines@.to_set(), |l| counts@[idx_of(lines@, l)] as nat)`. `find(line)` returns the index
of `line`, or `lines.len()` when `line` is not a key of the view.

### The scan

**R1 · a scan with an early `return`** changes the **goal list**. On the path that returns inside
the loop, the `ensures` are proved from the invariant and the test that fired; no invariant goal
arises there. After the loop they are proved from the invariant and the negated loop condition.
Two invariants carry what the scan learned: `i <= v.len()`, so the exit gives `i == v.len()`, and
"no entry before `i` is `x`". That `x` is then not in `v@.to_set()` the verifier sees by itself:
membership needs an index holding `x`, and the invariant says there is none. Placeholders:
`v: &Vec<u32>`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `i <= v.len(),` | ✗ postcondition `p <= v.len(),` · ✘ `p <= spec_vec_len(old(v))` |
| off R1 `forall\|j: int\| 0 <= j < i ==> v[j] != x,` | ✗ postcondition `p == v.len() ==> forall\|j: int\| 0 <= j < v.len() ==> v[j] != x,` · ✘ `!(old(v).view().index(j) == old(x))` |
| probe `assert(!v@.to_set().contains(x));` | ✓ known |

The probe is `find`'s third `ensures` in disguise: `contains_key` on the view is `contains` on
`lines@.to_set()`.

## Part 2 · `miss`

Statement: a miss to `line` returns `Merged` when `line` is a key of the view with a count below
16 (the count goes up by one), `Allocated` when `line` is not a key and fewer than 8 entries
exist (a new entry with count 1), and `Stall` otherwise, with the view unchanged. The two `<==>`
clauses fix which case each result belongs to, so a full entry stalls even when slots are free.

### The chosen index

**R2 · `s.no_duplicates()` pins `choose`.** It changes the **context**: `choose` gives *some*
index holding the value, and nothing more, so `spot(s, s[p])` need not be `p` when a value repeats.
With no duplicates, `s[a] == s[b]` forces `a == b`, so the chosen index of `s[p]` is `p`. Then the
view's value at `cs[p]` is `vs[p]`, and a write `vs.update(p, n)` changes exactly the value of
`cs[p]` (the second probe). That is why the exercise's `Merged` case (`counts.set(p, c + 1)`) and
every value after a push or a remove need no proof: `well_formed`'s distinctness does the work.
Placeholders: `cs: Seq<u32>`, `vs: Seq<u16>` of equal length, `spot` and `tally` as in the
guide (the exercise's `idx_of` and view).

| Experiment | Verifier |
|---|---|
| off R2 `cs.no_duplicates(),` | ✗ postcondition `tally(cs, vs)[cs[p]] == vs[p],` |
| probe `assert(cs[spot(cs, cs[p])] == cs[p]);` | ✓ known |
| probe `assert(tally(cs, vs.update(p, 7)) == tally(cs, vs).insert(cs[p], 7));` | ✓ known |

The first probe holds even without distinctness: the chosen index does hold `cs[p]`. It just need
not be `p`.

### A new key

**R3 · a witness assert** changes the **context**. `t.to_set().contains(y)` is an "exists an
index of `t` holding `y`" **goal**, and the verifier does not search for the index: it finds it
only when a term `t[k]` equal to `y` is already around. After `s.push(x)` the new entry sits at
index `s.len()`, a term nobody wrote. `assert(s.push(x)[s.len() as int] == x);` writes it (it is
true by the push), and the membership follows. Absence is the easy direction: when no index holds
`x`, `!s.to_set().contains(x)` is known by itself. Placeholders: `s: Seq<u32>`, `x: u32` not in
`s`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).to_set().contains(x));` | ✗ unknown |
| probe `assert(!s.to_set().contains(x));` | ✓ known |
| off R3 `assert(s.push(x)[s.len() as int] == x);` | ✗ postcondition `s.push(x).to_set().contains(x),` |

The first probe sits before the step: there the membership is not known yet.

### Every old key at once

**R4 · `assert forall|j: int| A(j) implies B(j) by { … }`** changes the **context**: inside the
block `j` is arbitrary and `A(j)` is known, and you prove `B(j)` there, usually with a witness
(R3). Afterwards `forall j. A(j) ==> B(j)` is known. Quantify over the **index** `j`, not over the
element, and mark `s[j]` as the trigger (`#[trigger] s[j]`): a fact about some value in
`s.to_set()` then fires at the index that holds it. Write `implies`, not `==>`, or `A(j)` is not
known inside. Placeholders: `s: Seq<u32>`, `t = s.insert(0, x)` (every old entry one index
higher).

| Experiment | Verifier |
|---|---|
| probe `assert forall\|j: int\| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by { }` | ✗ unknown |
| off R4 `assert(t[j + 1] == s[j]);` | ✗ assertion `assert forall\|j: int\| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by {` |

With an empty block the `assert forall` itself fails: the block has to supply the witness. In the
exercise, after a push, `ks[j]` did not move: the witness is `self.lines[j] == ks[j]`.

### Worked combination

**W1 · R3 + R4 + R2:** a new candidate `c` put at the **front** of a vote tally. The key set gains
`c` (a witness at index 0) and keeps every old candidate (an `assert forall`, each one index
higher). The values need nothing: the new sequence still has no duplicates, because `c` was not in
`cs`, so each chosen index is pinned (R2). The map `==` in the `ensures` is compared key by key
with no `=~=` written.

| Experiment | Verifier |
|---|---|
| off W1 `assert(t[0] == c);` | ✗ postcondition `tally(cs.insert(0, c), vs.insert(0, n)) == tally(cs, vs).insert(c, n as nat),` |
| off W1 `assert(t[j + 1] == cs[j]);` | ✗ assertion `assert forall\|j: int\| 0 <= j < cs.len() implies t.to_set().contains(#[trigger] cs[j]) by {` |

The exercise appends instead: `line` lands at index `ks.len()` and the old lines keep their
indices. Take the snapshot `let ghost ks = self.lines@;` before the push (W2 shows why).

## Part 3 · `fill`

Statement: for a line that is a key of the view, return its count and remove it from the view.
`find` gives its index `p`; `p < lines.len()` because `find`'s last `ensures` rules out
`p == lines.len()` for a key.

### Taking an entry out

**R5 · `s.remove(p)`** in spec code is what `Vec::remove(p)` does to the view: afterwards
`v@ == old v@.remove(p)`, and `v.remove(p)` returns the entry it took out. Entries before `p` keep
their index; every entry after `p` moves down by one. Indexing into `s.remove(p)` is known by
itself, but the new index of `s[j]`, `j - 1` for `j > p`, is a term nobody wrote: the witness
writes it. Placeholders: `s: Seq<u32>`, `0 <= p < j < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.remove(p).len() == s.len() - 1);` | ✓ known |
| off R5 `assert(s.remove(p)[j - 1] == s[j]);` | ✗ postcondition `s.remove(p).to_set().contains(s[j]),` |

### Worked combination

**W2 · R5 + R4 in exec code:** `Vec::remove(0)` on a `&mut Vec`, keeping the entry it returns.
`let ghost s = v@;` names `v` before the change, so the `assert forall` after it can talk about
the old entries `s[j]` while `v@` is the new sequence. Every entry after index 0 moved down by
one: one witness inside the block.

| Experiment | Verifier |
|---|---|
| probe `assert(v@ == s.remove(0));` | ✓ known |
| off W2 `assert(v[j - 1] == s[j]);` | ✗ assertion `assert forall\|j: int\| 1 <= j < s.len() implies v@.to_set().contains(#[trigger] s[j]) by {` |

The exercise removes at any `p`, from two Vecs. The `assert forall` then ranges over the old
indices with `j != p`, and splits at `p`: `j < p` stayed at `j`, `j > p` moved to `j - 1`. One
witness per branch. That `line` itself is gone (distinctness: no other index held it), and that
no new key appeared, the verifier sees by itself; that no other key was lost is what the
`assert forall` proves.

## Traps

- **Witnesses name the new index, not the value.** `self.lines@.to_set().contains(ks[j])` needs a
  term `self.lines[k]` equal to `ks[j]`. After a push `k = j`; after a remove at `p`, `k = j` below
  `p` and `k = j - 1` above it (R3, R5).
- **The new line after a push needs its own witness** at index `ks.len()`; the `assert forall`
  over the old lines does not cover it (R3, W1).
- **Snapshot before you change the Vec.** `let ghost ks = self.lines@;` must come before
  `push`/`remove`; after the change `self.lines@` is already the new sequence (W2).
- **Merged, Stall and every value need no proof.** Distinctness pins `idx_of` (R2), and
  `c + 1` cannot overflow because `well_formed` bounds each count by 16. Do not try to prove
  them by hand.
- **The result is fixed by the two `<==>` clauses.** A full entry (count 16) returns `Stall`
  even when fewer than 8 entries exist; returning `Allocated` there fails the `r is Allocated <==>`
  clause and the `r is Allocated ==>` view clause.
- **`assert forall` with `==>` instead of `implies`** does not assume the left side inside the
  block. Write `implies`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the index of `x`, or `len` when absent | `while i < v.len() invariant i <= v.len(), forall\|j: int\| 0 <= j < i ==> v[j] != x, decreases v.len() - i { if v[i] == x { return i; } i = i + 1; }` | R1 |
| `x` not in `v@.to_set()` after the scan | nothing: known from the invariant | R1 |
| the view's value at `lines[p]`, or after `counts.set(p, …)` | nothing: `no_duplicates` pins `idx_of` | R2 |
| the pushed value is in `t.to_set()` | `assert(t[ks.len() as int] == x);` | R3 |
| every old entry is still in `t.to_set()` | `assert forall\|j: int\| 0 <= j < ks.len() implies t.to_set().contains(#[trigger] ks[j]) by { assert(t[k] == ks[j]); }` | R4 |
| the new index of `ks[j]` after `remove(p)` | `j` when `j < p`, `j - 1` when `j > p` | R5 |
| the old Vec in proof code after a change | `let ghost ks = self.lines@;` before the change | W2 |
| the entry `Vec::remove` takes out | `let n = self.counts.remove(p);` | R5, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
