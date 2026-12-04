# M193 · Rolling-buffer KV cache: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entry **W1** is `w1_stock`. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u32`/`u64`/`usize`,
`Vec` and its view `v@`, `spec fn`, `struct` and `impl`, `if`/`else`. That for a divisor `d >= 1`
the verifier knows `0 <= x % d < d` by itself. `attends` from E127. **New here:** a `Ghost<Seq<_>>`
history field updated through `&mut self`, `old(self)`/`final(self)` with a `well_formed`
predicate, `Vec::set` on a field, `%` by a variable as an index, `assert forall … implies … by`
with a lemma call under an `if`, `lemma_fundamental_div_mod`, `by (nonlinear_arith) requires`.

**Domain words.** A *KV cache* holds the attention keys and values of the tokens a sequence has
seen, one entry per token *position* (0, 1, 2, …). Under *sliding-window attention* (Mistral) the
query at position `q` looks only at key positions `k` with `attends(q, k, W)`: `k <= q` and
`q - k < W`, the last `W` positions. So the cache keeps only `W` entries. Mistral's *rolling
buffer cache* is a buffer of `W` *slots*: position `p` goes into slot `p % W`, overwriting
position `p - W`, which no future query attends. Here a slot holds one `u32` standing for those
keys and values, and the ghost `seen` is the full history (`seen[p]` is what position `p` stored),
which the real cache cannot keep.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M193` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the step that supplies it: the ghost push (R4), the `set` (R5), the lemma calls (R2) or the nonlinear assert (R3), the assert forall (R6, W1) |
| postcondition not satisfied, on `final(self).well_formed()` | the predicate fails for the state at the return; the tree shows which conjunct | re-prove that conjunct for the new state, usually with one `assert forall` (R6) |
| assertion failed, on an `assert forall … implies Q by { … }` | the block does not prove `Q` for every `x` | a lemma call inside the block, for the `x` that need it (R6) |
| precondition not satisfied, on a lemma call | the lemma's `requires` fails at these arguments; the error also points at the failing `requires` line of the lemma | call it only where the `requires` holds: under an `if` (R6) |
| precondition not satisfied, on `v[i]` | the index is not known to be `< v.len()` | index with `(x % m) as usize` where `m == v.len()` (R1) |
| requires not satisfied, on an `assert … by (nonlinear_arith) requires A` | one of the assert's own `A` is not known at that point | supply it first (the lemma calls of R2), or move the assert into the branch where it holds |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | `final(self)` is printed `mut_ref_future(old(self))`, `old(self)` is `mut_ref_current(old(self))`, `v[k]` is `v.view().index(k)` |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function | fix the listed one and save again |

---

## Part 1 · `get`

Statement: when the cache is well formed and the newest query (position `n - 1`) attends `p`,
return `seen[p]`, the entry position `p` stored.

### Reading through `%` by a variable

**R1 · a `forall` in the `requires`, read at `(x % m) as usize`** changes the **context**: the
forall is known, but it is used only at terms that match its trigger. In `forall|k| … ==>
bays[k % m] == cars[k]` the trigger is `cars[k]`, because a term with arithmetic inside
(`bays[k % m]`) cannot be one; so a goal that mentions `cars[g]` fires it at `g`. Exec `g % m` on
unsigned integers is the spec `g % m`, and it is `< m`, so with `m == v.len() as u64` the cast
`(g % m) as usize` is exact and the index is in range. Casting first is not exact: `g as usize`
of a `u64` is unknown when `usize` has 32 bits, which Verus allows. Placeholders: a car park with
bays `bays: &Vec<u32>`, a ghost list of cars `cars`, arrival `g` parks in bay `g % bays.len()`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: int\| 0 <= k < cars@.len() ==> bays[k % (bays.len() as int)] == cars@[k],` | ✗ postcondition `r == cars@[g as int],` |
| probe `assert(bays[(g as usize % bays.len()) as int] == cars@[g as int]);` | ✗ unknown |

`get` is R1 with the buffer for the bays and `seen` for the cars. `well_formed`'s forall has the
trigger `seen[p]`, and the `requires` `attends(n - 1, p, W)` is its test at `p`.

## Part 2 · `window_slots_differ`

Statement: for a window `w >= 1` and two positions `0 <= q < p` with `p - q < w`,
`p % w != q % w`. Two positions less than one window apart never share a slot, so a write to the
newest position never overwrites a position still in the window.

### Quotient and remainder

**R2 · `lemma_fundamental_div_mod(x, d)`** (from `vstd::arithmetic::div_mod`) changes the
**context**: afterwards `x == d * (x / d) + x % d` is known. With a variable `d` the verifier knows
bounds on `x / d` and `x % d`, but not this link between them. Call it once per number.
Placeholders: a timetable with period `d >= 1`; time `x` is cycle `x / d`, minute `x % d`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * (x / d) + x % d);` | ✗ unknown |
| off R2 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `x == y,` |
| off R2 `lemma_fundamental_div_mod(y, d);` | ✗ postcondition `x == y,` |

### A nonlinear step with its own facts

**R3 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved with
nonlinear reasoning (products of variables, `/` and `%` by a variable) from `A` alone, and
afterwards `F` is known. The function's `requires`, earlier asserts and the branch condition are
**not** visible inside: restate in `A` what `F` needs. Each `A` is first a goal at that point
("requires not satisfied" when it is not known there). `F` and `A` may mix `int` terms with exec
variables (`p: u64`) and sequence entries (`s[i]`): inside, each counts as a plain number in its
type's range. Placeholders: a multiple `d * c` of the period `d >= 1` with `0 <= d * c < d`.

| Experiment | Verifier |
|---|---|
| probe `assert(c == 0);` | ✗ unknown |
| probe `assert(c == 0) by (nonlinear_arith);` | ✗ unknown |
| off R3 `assert(c == 0) by (nonlinear_arith) requires d >= 1, 0 <= d * c < d;` | ✗ postcondition `c == 0,` |

The second probe fails because `nonlinear_arith` does not see the function's `requires`.

`window_slots_differ` is R2 on `p` and on `q`, then, under `if p % w == q % w`, one R3 assert on
the difference `p - q`: written with the two quotients it is a difference of two multiples of
`w`, and it lies strictly between `0` and `w`. Its `requires` are those two facts, which hold only
in that branch.

Another route, with no `nonlinear_arith`: vstd's `lemma_mod_equivalence(p, q, w)` gives
`p % w == q % w <==> (p - q) % w == 0`, and `lemma_small_mod((p - q) as nat, w as nat)` gives
`(p - q) % w == p - q` (it requires `p - q < w`). Called one after the other (full path
`vstd::arithmetic::div_mod::…`, or a `use` line each) they prove the lemma too. That is a valid
proof; R2 and R3 are the general tools, and the route this guide teaches.

## Part 3 · `append`

Statement: when the cache is well formed and `n < u64::MAX`, write `tok` as position `n`. The
result is well formed, has the same `W`, `n + 1` positions and the history `seen.push(tok)`.

### Ghost history

**R4 · a `Ghost<T>` field assigned through `&mut self`, `self.g = Ghost(e);`** changes the
**context**: afterwards `self.g@ == e`. It is spec state: it costs nothing at run time and only such
an assignment changes it. A field the body does not assign keeps its value. In the `ensures`,
`old(self)` is the state at the start and `final(self)` the state at the return; a predicate such
as `final(self).ok()` is a goal on the final state. Placeholders: a till with a ticket count
`sold: u64` and a ghost log of prices `log: Ghost<Seq<u32>>`, `ok()` meaning `log@.len() == sold`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.log@ == old(self).log@);` | ✓ known |
| off R4 `self.log = Ghost(self.log@.push(price));` | ✗ postcondition `final(self).ok(),` · ✗ postcondition `final(self).log@ == old(self).log@.push(price),` |

### One entry overwritten

**R5 · `self.v.set(i, x)` on a Vec field** changes the **context**: afterwards
`self.v@ == old(self).v@.update(i, x)`, so entry `i` is `x`, every other entry is unchanged and the
length is unchanged. Its own `requires` is `i < self.v.len()`. Placeholders: shelves
`bins: Vec<u32>`, restock bin `i` with `x`.

| Experiment | Verifier |
|---|---|
| off R5 `self.bins.set(i, x);` | ✗ postcondition `final(self).bins[i as int] == x,` |
| probe `assert(self.bins@ == old(self).bins@.update(i as int, x));` | ✓ known |

### A forall, one case at a time

**R6 · a lemma call inside `assert forall|x| R(x) implies Q(x) by { … }`** changes the
**context**: the block proves `Q(x)` for one arbitrary `x` with `R(x)` known, and afterwards the
whole `forall` is known. A lemma whose `requires` hold for only some `x` goes under an `if` inside
the block; the other `x` must hold without it. Placeholders: `bin(k, s) = k * s`, a stride `s >= 1`;
the lemma `bins_differ(k, n, s)` (requires `s >= 1` and `0 <= k < n`) says
`bin(k, s) != bin(n, s)`.

| Experiment | Verifier |
|---|---|
| probe `bins_differ(k, n, s);` | ✗ precondition `bins_differ(k, n, s);` · ✗ precondition `0 <= k < n,` |
| off R6 `bins_differ(k, n, s);` | ✗ assertion `assert forall\|k: int\| 0 <= k <= n && bin(k, s) == bin(n, s) implies k == n by {` |

### Worked combination

**W1 · R5 + R6 + a ghost push:** stock the next item, number `n` (`n` is `items@.len()` in the
guide), in bin `bin(n, s)` and keep "every stocked item `k` is in `bin(k, s)`" for the list
`items.push(x)`. After the `set`, R5 says only
`bin(n, s)` changed. One assert forall over `k` re-proves the property: for an old item (`k < n`)
the lemma says its bin is not the one written, and for the new item (`k == n`) the bin just
written holds `x == items.push(x)[n]`.

| Experiment | Verifier |
|---|---|
| off W1 `bins_differ(k, items@.len() as int, s@);` | ✗ assertion `assert forall\|k: int\| 0 <= k <= items@.len() implies bins[bin(k, s@)] == items@.push(x)[k] by {` |

`append` is W1 on the buffer: `set` the slot of the new position (the old `n`, R1's `%` index),
advance `n` and push `tok` onto `seen` (R4), then one assert forall whose text is
`well_formed`'s third line for the new state. For a `p` before the old `n`, call
`window_slots_differ` (it needs `q < p`, so under an `if`); the new position needs no call.

## Traps

- **Use the old `n` for the slot.** The new position is `old(self).n`. Computing
  `self.n % w` after `self.n = self.n + 1` writes the wrong slot, and the assert forall fails.
- **The lemma call goes under an `if`** (R6). `window_slots_differ(old(self).n, p, W)` needs its
  second argument below its first. At the new position the forall's `p` equals `old(self).n`, so
  that fails, and an unguarded call is "precondition not satisfied".
- **`nonlinear_arith` sees only its own `requires`** (R3). The difference equation
  `p - q == w * (p / w) - w * (q / w)` holds only in the branch `p % w == q % w`, after both
  lemma calls (R2); outside that branch, or without a call, it is "requires not satisfied".
- **Keep `0 < p - q` in the assert's `requires`.** With only `p - q < w` it is "assertion failed":
  `p - q == -w` also satisfies the rest, and there the quotients differ.
- **`%` first, then the cast** (R1). `(p % w) as usize` is exact; `p as usize` is not known to
  equal `p`, since `usize` may have 32 bits.
- **`well_formed` names `self`.** In the assert forall, `self` is already the new state, so the
  `well_formed` line copies over unchanged; `old(self)` is the state before the call.
- **A literal window would make the lemma free.** With `W = 4096` (Mistral 7B) written as a
  literal, `%` by it is linear arithmetic and `window_slots_differ` verifies with no proof text. The
  runtime `W` (the buffer's length) is why it needs R2 and R3.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| index by `x % m`, `m` a Vec length | `let m = v.len() as u64; v[(x % m) as usize]` | R1 |
| link `/` and `%` by a variable | `lemma_fundamental_div_mod(x, d);` gives `x == d * (x / d) + x % d` | R2 |
| a fact about products or `/` by a variable | `assert(F) by (nonlinear_arith) requires A1, A2;` | R3 |
| no multiple of `d` strictly between `0` and `d` | `assert(c == 0) by (nonlinear_arith) requires d >= 1, 0 <= d * c < d;` | R3 |
| update a ghost history | `self.g = Ghost(self.g@.push(x));` | R4 |
| overwrite one Vec entry | `self.v.set(i, x);` gives `self.v@ == old(self).v@.update(i, x)` | R5 |
| re-prove a forall after one write | `assert forall\|k\| R(k) implies Q(k) by { if k < n { lemma(k, n); } }` | R6, W1 |
| the state at the start / at the return | `old(self)` / `final(self)` in `ensures`; `self` in the body is the current state | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
