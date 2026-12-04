# M113 · Quick-find union: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`usize`, `Vec` and its view `v@`, `spec fn`; loop isolation (a loop does not see the
function's `requires`; M037); `&mut` parameters with `old(v)`/`final(v)` (E024, M035); writing an
entry with `v.set(i, x)` and an in-place pass whose invariant is split at `i` against `old(v)`
(E025). R1–R3 below recap these on the guide's objects. **New here:** a value saved before a loop
that overwrites its source (R4); a postcondition quantified over pairs `forall|x, y|`, which needs
no step of its own (W1).

**Quick-find** is the simplest disjoint-set (union-find) representation: every element `x` carries
a label `id[x]`, and two elements are in the same set exactly when their labels are equal. Finding
whether `x` and `y` are together is one comparison; `union(a, b)` relabels every element of `b`'s
set with `a`'s label, one pass over `id`. (The hard problem H061 uses a parent forest instead.)

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M113` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that supplies the missing fact (R2, R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a stronger invariant: often the "rest untouched" half (R3) |
| precondition not satisfied, at `t[i]` or `t.set(i, ..)` | the index is not known to be below `t.len()`: inside the loop the length is known only from the invariant | `t.len() == n` in the invariant (R2) |
| precondition not satisfied, at `t[p]` inside the loop | `p < t.len()` came from `requires`, which the loop does not see | read `t[p]` once before the loop (R4) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term you mean silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.
`old(t)` and `final(t)` of a `&mut` parameter are `mut_ref_current(old(t))` and
`mut_ref_future(old(t))`, and every by-value parameter `p` appears as `old(p)`.

---

## Part 1 · `union`

Statement: `id: &mut Vec<usize>` holds the labels of the elements `0..n-1`, `n = id.len()`, and
`same(id@, x, y)` (`id[x] == id[y]`) says `x` and `y` are in the same set. Given `a, b < n`,
`union` keeps the length and makes the pair relation exactly "together before, or one with `a` and
the other with `b`". The `<==>` pins it both ways: no other sets are merged (the `==>` direction),
and no set is split, while `a`'s and `b`'s sets do become one (the `<==` direction). The labels
themselves are not specified; relabelling `a`'s set with `b`'s label passes too.

### Writing one entry

*R1–R3 recap E024, E025 and M035.*

**R1 · `t.set(i, x)`** on `t: &mut Vec<u32>` changes the **context**: afterwards `t@` is the old
`t@` with entry `i` replaced by `x` (`old(t)@.update(i, x)`): the same length, every other entry
unchanged. It needs `i < t.len()`. In the `ensures`, `old(t)` is `t` at the start of the function
and `final(t)` is `t` at the end. Placeholders: the pixel row `t`, the index `i`.

| Experiment | Verifier |
|---|---|
| off R1 `t.set(i, 0);` | ✗ postcondition `final(t)[i as int] == 0` · ✘ `(mut_ref_future(old(t))).view().index(old(i)) == 0` |
| probe `assert(t@ == old(t)@.update(i as int, 0));` | ✓ known |

### The relabelling loop

**R2 · `t.len() == n` in the invariant** of a loop that writes `t` changes the **goal list**. Inside
and after the loop, a variable the loop modifies is described only by the invariant, even its
length: `set` keeps the length, but at the loop head the verifier forgets it. Without the
invariant the index goal of `t.set(i, ..)` and every length postcondition fail. Placeholders: `t`,
`n = t.len()` read before the loop.

| Experiment | Verifier |
|---|---|
| off R2 `t.len() == n,` | ✗ precondition `t.set(i, 0);` · ✗ postcondition `final(t).len() == old(t).len()` |

**R3 · `old(t)` inside a loop invariant** means `t` at the start of the **function**, not of the
loop. An in-place pass keeps two invariants, split at `i`, and both change the **goal list**:
the scanned part `0 <= k < i` has its new value, written as a function of `old(t)[k]`; the rest
`i <= k < n` still has its old value. The second is what the body reads at `t[i]`; the first
becomes the postcondition at `i = n`. Placeholders: `t`, the cap `c`, `capped(x, c)` = `x` lowered
to at most `c`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|k: int\| 0 <= k < i ==> #[trigger] t[k] == capped(old(t)[k], c),` | ✗ postcondition `forall\|k: int\| 0 <= k < old(t).len() ==> #[trigger] final(t)[k] == capped(old(t)[k], c)` · ✘ `(mut_ref_future(old(t))).view().index(k) == capped((mut_ref_current(old(t))).view().index(k), old(c))` |
| off R3 `forall\|k: int\| i <= k < n ==> #[trigger] t[k] == old(t)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> #[trigger] t[k] == capped(old(t)[k], c)` |

Without the second invariant the body's `t[i]` is an unknown value, so the first invariant cannot
be extended to `i + 1`.

### Values saved before the loop

**R4 · `let c = t[p];` before the loop** changes the **context**. `c` is a plain local that the loop
never writes, while `t[p]` itself may be overwritten by the loop. Inside the loop nothing ties
`t[p]` to `c`, nor `c` to `old(t)[p]`, and even reading `t[p]` fails: `p < t.len()` came from
`requires`, which the loop does not see (loop isolation). After the loop, facts from before it about
variables it does not modify are known again, so `c == old(t)[p]` holds there with no invariant.
Placeholders: `t`, the pixel `p`, its saved colour `c`.

| Experiment | Verifier |
|---|---|
| probe `assert(t[p as int] == c);` | ✗ unknown |
| probe `assert(c == old(t)[p as int]);` | ✗ unknown |
| probe `let d = t[p];` | ✗ precondition `let d = t[p];` |
| probe `assert(old(t)[p as int] == c);` | ✓ known |

The first three probes are in the loop body. The first is not just unproved: once the loop has
passed `p`, `t[p]` really is 0. The third reads `t[p]` in the body: its index goal `p < t.len()`
came from `requires`, which the loop does not see. The last probe is after the loop.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** erase the bright pixels. Every pixel at least as bright as pixel `p`
was becomes 0, the others keep theirs. `p`'s colour `c` is saved first (R4): `t[p]` itself is
erased, so a loop that compared against `t[p]` would, once past `p`, compare against 0 and erase
everything. The loop keeps the length (R2) and the two halves (R3). The two `ensures` clauses over
pairs `forall|x: int, y: int|`, with `alike(s, x, y)` = "pixels `x` and `y` have the same colour in
`s`", need no step of their own. One says two bright pixels now share a colour (`==>`); the other
says two dark pixels are alike now exactly when they were before (`<==>`, both directions). For an
arbitrary pair the verifier unfolds `alike(final(t)@, x, y)` into `final(t)[x] == final(t)[y]` and
uses the per-pixel fact at `x` and at `y`.

| Experiment | Verifier |
|---|---|
| off W1 `t.len() == n,` | ✗ precondition `if t[i] >= c {` · ✗ precondition `t.set(i, 0);` · ✗ postcondition `final(t).len() == old(t).len()` |
| off W1 `forall\|k: int\| 0 <= k < i ==> #[trigger] t[k] == if old(t)[k] >= c { 0 } else { old(t)[k] },` | ✗ postcondition `forall\|k: int\| 0 <= k < old(t).len() ==> #[trigger] final(t)[k] == if old(t)[k] >= old(t)[p as int] { 0 } else { old(t)[k] }` · ✗ postcondition `&& old(t)[x] >= old(t)[p as int] && old(t)[y] >= old(t)[p as int] ==> #[trigger] alike(final(t)@, x, y)` |
| off W1 `forall\|k: int\| i <= k < n ==> #[trigger] t[k] == old(t)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> #[trigger] t[k] == if old(t)[k] >= c { 0 } else { old(t)[k] }` |
| probe `if t[i] >= t[p] { t.set(i, 0); }` | ✗ precondition `if t[i] >= t[p] { t.set(i, 0); }` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> #[trigger] t[k] == if old(t)[k] >= c { 0 } else { old(t)[k] }` |

The probe is the broken alternative to R4: it compares against `t[p]` read inside the loop. It has
both of the errors the union trap below has: the index goal of `t[p]` is not known in the loop, and
once past `p` the comparison is against 0, so the scanned-part invariant is not maintained.

## Traps

- **Reading `id[b]` inside the loop.** The loop overwrites `id[b]` when it reaches `b`, and after
  that it would compare against `a`'s label and miss the rest of `b`'s set: with `id = [0, 1, 1]`,
  `a = 0`, `b = 1`, element 2 stays apart. The verifier reports two errors together: "invariant
  not satisfied at end of loop body" on the scanned-part invariant, and "precondition not
  satisfied" at `id[b]` (loop isolation: `b < id.len()` is not known in the loop). With
  `a < n, b < n` restated as invariants only the first remains, and here it is a real bug (the
  example above). Read `b`'s label once, before the loop (R4).
- **Reading `id[a]` inside the loop is not a bug.** The loop never changes `id[a]`'s value: it
  writes `ra` only where the label is `rb`, and if `id[a] == rb` then `ra == rb`. The verifier still
  rejects `id.set(i, id[a])` against the invariant written with `ra`: "invariant not satisfied at
  end of loop body" together with "precondition not satisfied" at `id[a]` (loop isolation). With
  `a < n` restated only the invariant error remains: inside the loop nothing ties `ra` to
  `old(id)[a]` (R4). Writing the invariant with `old(id)[a as int]` instead of `ra` then verifies.
  Saving `ra` before the loop is simpler.
- **`old(id)` in an invariant is `id` at the start of `union`**, not at the start of the current
  pass (R3). That is what makes "the scanned part is relabelled" expressible at all.
- **The length is forgotten in the loop** (R2). Without `id.len() == n`, `id[i]` and
  `id.set(i, ra)` have "precondition not satisfied".
- **The untouched half is needed** (R3). Without `forall|k| i <= k < n ==> id[k] == old(id)[k]` the
  body's `id[i]` is unknown, and the relabelled-half invariant is "not satisfied at end of loop
  body".
- **`ra == rb` needs no special case.** Relabelling `rb` to itself changes nothing, and the
  postcondition holds because `a` and `b` were already together.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| write entry `i` of a `&mut Vec` | `t.set(i, x);` (needs `i < t.len()`; afterwards `t@ == old(t)@.update(i, x)`) | R1 |
| the Vec's value at the start / at the end, in `ensures` | `old(t)` / `final(t)` | R1 |
| keep the length across a loop that writes `t` | `invariant t.len() == n` | R2 |
| the scanned part of an in-place pass | `invariant forall\|k: int\| 0 <= k < i ==> #[trigger] t[k] == F(old(t)[k])` | R3 |
| the rest of an in-place pass | `invariant forall\|k: int\| i <= k < n ==> #[trigger] t[k] == old(t)[k]` | R3 |
| a value the loop will overwrite | `let c = t[p];` before the loop, then use `c` | R4 |
| a postcondition over pairs `forall\|x, y\|` | nothing extra: the per-entry fact is used at `x` and at `y` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
