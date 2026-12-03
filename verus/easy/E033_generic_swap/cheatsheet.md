# E033 · Generic swap: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`. E024/E025:
`&mut` parameters, `old(v)` (the value on entry) and `final(v)` (the value on return) in
`ensures`. **New here:** a generic `fn f<T: Copy>`, reading an element by copying it out
(`let a = v[i];`), and `v.set(k, x)` with its spec form `s.update(k, x)` (the sequence `s` with
position `k` replaced by `x`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E033` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the end of the function the Vec does not equal the `ensures`' chain of `.update`s | the missing `set` (R2), or a read that came after a write instead of before (W1) |
| precondition not satisfied (at `v[k]` or `v.set(k, x)`) | the verifier does not know `k < v.len()` there | a `requires` that bounds `k` (R1, R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| error[E0507]: cannot move out of index of `std::vec::Vec<T>` | a Rust error, not a Verus one: `let a = v[i];` without `T: Copy` would move the element out | the `T: Copy` bound (the exercise's signature has it) |

In the trees Verus writes `final(v)` as `mut_ref_future(old(v))`, `old(v)` as
`mut_ref_current(old(v))`, `v@` as `v.view()`, and `v[k]` as `v.view().index(k)`. The `ensures`'
`==` between two sequences is printed `=~=` (extensional equality: same length and the same entry
at every position, which for sequences is the same as `==`). A plain (non-`&mut`) parameter such as
`i` is printed `old(i)`: its value on entry, which is just `i`, since the function cannot change it.

---

## Part 1 · `swap_elems`

Statement: for any element type `T` that can be copied, exchange the entries at positions `i` and
`j` of `v` (both in bounds). The `ensures` says it as two updates of the entry value:
position `i` gets the old `v[j]`, then position `j` gets the old `v[i]`.

### Reading an element

**R1 · a generic `fn f<T: Copy>` and `let x = q[k];`** change the **goal** and the **context**. A
generic fn is verified once, for every `T` at the same time, so the verifier knows nothing about a
`T` value except what the spec says. `T: Copy` is what lets `let x = q[k];` copy the element out of
the Vec (without it Rust rejects the move). The read adds the goal `k < q.len()` (its
precondition), and afterwards `x == q[k]` is in the context. Placeholders: the queue
`q: &Vec<T>`, its front `q[0]`.

| Experiment | Verifier |
|---|---|
| off R1 `q.len() > 0,` | ✗ precondition `let x = q[0];` |
| probe `let bad = q[q.len()];` | ✗ precondition `let bad = q[q.len()];` |
| probe `assert(x == q@[0]);` | ✓ known |

`q[0]` and `q@[0]` are the same entry: in spec code the first is short for the second.

### Writing an element

**R2 · `q.set(k, x)`** changes the **context**: afterwards `q@` is the `q@` from before the line
with entry `k` replaced by `x`, which spec code writes `q@.update(k as int, x)`. The length and every
other entry are unchanged. It also adds a **goal**: `k < q.len()`. It works the same for any `T`.
Placeholders: `q: &mut Vec<T>` with at least one entry, the new front `x: T`.

| Experiment | Verifier |
|---|---|
| probe `assert(q@ == old(q)@.update(0, x));` | ✗ unknown |
| off R2 `q.set(0, x);` | ✗ postcondition `final(q)@ == old(q)@.update(0, x),` |
| probe `assert(q[0] == x);` | ✓ known |
| probe `q.set(q.len(), x);` | ✗ precondition `q.set(q.len(), x);` |

The first probe sits above the step: before the `set`, `q` is still `old(q)`. Two `set` calls in a
row give two `.update`s in the same order.

### Worked combinations

**W1 · R1 + R2:** move the front of a three-entry queue to the back, `[a, b, c]` becomes
`[b, c, a]`. The front is copied into `first` before any write overwrites `q[0]`. A copy keeps its
value when the Vec changes later: after `q[0]` is overwritten, `first` is no longer `q[0]` but is
still `old(q)[0]`, so the last `set` puts the old front at the back.

| Experiment | Verifier |
|---|---|
| probe `assert(first == q[0]);` | ✗ unknown |
| probe `assert(first == old(q)[0]);` | ✓ known |
| off W1 `q.set(2, first);` | ✗ postcondition `final(q)@ == seq![old(q)[1], old(q)[2], old(q)[0]],` |

The exercise needs the same care with two positions: copy both entries, then write both.

## Traps

- **Read both entries before writing either.** After `v.set(i, b)`, `v[i]` is the new value; a read
  of it then gives `b` again, and the postcondition fails (W1's first probe shows the change).
- **The order of the two writes does not matter.** When `i != j` the two `set` calls touch different
  positions; when `i == j` both write the same value. Either order verifies.
- **`T` is any type.** Write the code for an arbitrary `T`: no arithmetic, no comparison, only
  copies (R1).
- **Positions in spec code are `int`.** `v.set(i, b)` takes the `usize` `i`; its spec form is
  `v@.update(i as int, b)`, and an index into `v@` is written `v[i as int]` in spec code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function for any copyable element type | `fn f<T: Copy>(v: &mut Vec<T>, …)` | R1 |
| copy an element out of a Vec | `let a = v[i];` (needs `i < v.len()`) | R1 |
| overwrite one entry | `v.set(i, b);` (needs `i < v.len()`) | R2 |
| what is known after `v.set(i, b)` | `v@` is the `v@` from just before the line, `.update(i as int, b)` | R2 |
| keep a value that a later write overwrites | copy it into a local first | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
