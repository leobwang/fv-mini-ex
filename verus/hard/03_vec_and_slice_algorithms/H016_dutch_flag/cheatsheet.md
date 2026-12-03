# H016 · Dutch national flag: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `usize`/`i64`, `Vec` and its view `v@`, `spec fn`, `proof fn`. **New here:** `v.set`
on a `&mut Vec`, `old(v)`/`final(v)` and what a caller learns from a `&mut` call, `to_multiset` and
its library facts (`broadcast use`), lemma calls in `proof { }` blocks inside exec code, invariants
over a Vec the loop changes, two indices that close in, tuple results.

`s.to_multiset()` is the **multiset** (bag) of the elements of a sequence `s`: each value together
with how often it occurs, order forgotten. "Same multiset" is how a spec says "a rearrangement of
the input".

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H016` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call or an `assert` that supplies the missing fact |
| precondition not satisfied (on `v[i]`, `v.set(i, …)` or a call) | the caller does not know the callee's `requires`, often `i < v.len()` | keep the length (R5) and the index bounds (R6) in the invariant |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant (W1's untouched region), or a callee's ensures that says more (R2) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at the start |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range; `hi - 1` on a `usize` with `hi == 0` | a guard such as `lo < hi` that gives `hi > 0` (R6) |
| to dereference a mutable reference parameter in a postcondition, disambiguate by wrapping it in either `old` or `final` | a bare `v` in the `ensures` of a fn with `v: &mut …` | write `old(v)` (the start) or `final(v)` (the end) (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: … not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus stopped after the first errors in that function or loop; more failures may be hidden | do not read the list as complete; to see every error, run `.toolchain/verus/verus --crate-type=lib --rlimit 10 --expand-errors --multiple-errors 20 <file>` from the repo root |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a
`&mut` parameter `v`, `final(v)` appears as `mut_ref_future(old(v))` and `old(v)` as
`mut_ref_current(old(v))`. `a =~= b` is **extensional equality**: two sequences (or multisets) are
equal when they agree element by element (for multisets: every value has the same count). Verus
proves an `==` between sequences or multisets as `=~=`, so the trees print it as `=~=`.

---

## Part 1 · `dutch_flag`

Statement: rearrange `v` in place so that, for a pivot `p`, the elements `< p` come first, then the
elements `== p`, then the elements `> p`; return the two boundaries `(r.0, r.1)`. The length and the
multiset of `v` are unchanged. The milestones `lemma_swap_multiset` and `swap` give the one move
the loop makes.

### Changing a Vec in place

**R1 · `w.set(i, x)`** changes the **context**: afterwards `w@` is the old `w@` with position `i`
replaced by `x`, that is `old(w)@.update(i, x)`. The length and every other position are
unchanged. `set` requires `i < w.len()`, a **precondition** goal at the call. A swap of two
positions reads both values first, then writes both. Placeholders: `w: &mut Vec<i64>` of length 3.

| Experiment | Verifier |
|---|---|
| off R1 `w.set(1, 7);` | ✗ postcondition `final(w)@ == old(w)@.update(1, 7)` |
| probe `assert(w[1] == 7 && w[0] == old(w)[0]);` | ✓ known |
| probe `w.set(3, 0);` | ✗ precondition `w.set(3, 0);` |

**R2 · `old(w)` and `final(w)`, and a call on a `&mut` argument.** In the `ensures` of a fn with a
parameter `w: &mut Vec`, `old(w)` is `w` at the start and `final(w)` is `w` at the end; a bare `w`
is rejected there. A call `put(w, i, x)` changes the caller's **context**: it learns `put`'s
ensures, with `old(w)` read as `w` before the call and `final(w)` as `w` after. Nothing else about
`w` survives the call, not even its length. In the guide the step is `put`'s own ensures line, and
the errors appear in its caller `r2_call`. Placeholders: `put(w, i, x)` overwrites one position;
`w` of length 2.

| Experiment | Verifier |
|---|---|
| off R2 `final(w)@ == old(w)@.update(i as int, x),` | ✗ precondition `put(w, 1, 2);` · ✗ postcondition `final(w)[0] == 1` |
| probe `assert(w.len() == 2);` | ✓ known |

The length after the first call is known only through `put`'s ensures (an update keeps the length).
Without that line the second call's `i < w.len()` is lost.

### Multisets

**R3 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: the
library's facts about `s.to_multiset()` after `push`, `update`, `drop_last`, … become known in the
block (for example `s.push(a).to_multiset() == s.to_multiset().insert(a)`). Without them the
verifier knows nothing about `to_multiset`. Placeholders: `s: Seq<i64>`, `a b: i64`.

| Experiment | Verifier |
|---|---|
| off R3 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.push(a).push(b).to_multiset() == s.push(b).push(a).to_multiset()` |
| probe `assert(s.push(a).to_multiset() == s.to_multiset().insert(a));` | ✓ known |

**R4 · `proof { l(w@, …); }` in exec code** changes the **context**: the lemma's ensures about
`w@` **as it is at the call** become known. Call it **before** changing `w`. Afterwards `old(w)@`
still names that value, so the fact connects the start to the end. Called after the change, the
lemma talks about the new `w@` and connects nothing. Placeholders: `w: &mut Vec<i64>`, `a b: i64`,
the lemma `r3_multiset` from R3.

| Experiment | Verifier |
|---|---|
| off R4 `proof { r3_multiset(w@, a, b); }` | ✗ postcondition `final(w)@.to_multiset() == old(w)@.push(b).push(a).to_multiset()` |
| probe `assert(w@.to_multiset() == old(w)@.push(b).push(a).to_multiset());` | ✓ known |

### The loop

**R5 · a loop that changes a Vec forgets it.** Loop isolation changes the **context** inside the
loop: everything about a variable the loop changes is forgotten unless the invariant says it, and
for a Vec that includes its **length**. So the invariant carries `w.len() == n`, with `n` the length
saved before the loop. Without it, `w.set(i, …)` and every `w[i]` lose their bounds, and the
length postcondition is lost too. Placeholders: `w: &mut Vec<i64>`, filled with `x`.

| Experiment | Verifier |
|---|---|
| off R5 `w.len() == n,` | ✗ precondition `w.set(i, x);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == x` · ✗ postcondition `final(w).len() == old(w).len()` · ✗ postcondition `forall\|k: int\| 0 <= k < final(w).len() ==> final(w)[k] == x` |

**R6 · two indices that close in.** The invariant `lo <= hi <= w.len()` changes the **goal list**
(it must hold at the start and be kept), and in exchange every `w[lo]`, `w[hi - 1]` in the loop is
in bounds and `lo <= hi` holds at the end. Each pass moves `lo` up **or** `hi` down, so
`decreases hi - lo` shrinks either way. In the pass that runs `hi -= 1`, the guard `lo < hi` gives
`hi > 0`, so the `usize` subtraction cannot underflow. The result is a tuple:
`-> (r: (usize, usize))`, `r.0` and `r.1` in the ensures, `(lo, hi)` to return. Placeholders:
`w: &Vec<u8>`; the loop trims zeros from both ends.

| Experiment | Verifier |
|---|---|
| off R6 `lo <= hi <= w.len(),` | ✗ precondition `w[lo] == 0` · ✗ precondition `w[hi - 1] == 0` |
| probe `assert(hi > 0);` | ✓ known |
| probe `let bad: usize = lo - 1;` | ✗ overflow `let bad: usize = lo - 1;` · ✘ `0 <= lo - 1` |

### Worked combinations

**W1 · R1 + R5:** clamp every entry of `w` to at most `c`, in place. The invariant splits `w` into
regions: `[0, i)`, already handled, where each entry is `<= c` and either unchanged or `c`; and
`[i, n)`, not yet handled, where each entry is still `old(w)[k]`. Each region is one
`forall|k: int| a <= k < b ==> …` over the moving index. The untouched region is what tells the body
that `w[i]` is `old(w)[i]`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < i ==> w[k] <= c,` | ✗ postcondition `forall\|k: int\| 0 <= k < final(w).len() ==> final(w)[k] <= c` · ✘ `(mut_ref_future(old(w))).view().index(k) <= old(c)` |
| off W1 `forall\|k: int\| 0 <= k < i ==> w[k] == old(w)[k] \|\| w[k] == c,` | ✗ postcondition `forall\|k: int\| 0 <= k < final(w).len() ==> final(w)[k] == old(w)[k] \|\| final(w)[k] == c` · ✘ `(mut_ref_future(old(w))).view().index(k) == old(c)` |
| off W1 `forall\|k: int\| i <= k < n ==> w[k] == old(w)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == old(w)[k] \|\| w[k] == c` |

Without the first or second region the verifier still keeps the others, so only the matching
postcondition fails. Without the untouched region it cannot tell what `w[i]` was, so the
"unchanged or `c`" region is not kept.

**W2 · R3 + R4:** move every element of `a` onto `b` (pop, then push), keeping the combined
multiset. `m1.add(m2)` is the **multiset sum**: each value's count in it is its count in `m1` plus
its count in `m2`. `s.last()` is the last element of a nonempty `s`, and `s.drop_last()` is `s`
without it (what `pop` leaves). The invariant is a multiset equation with `old(…)` on its right
side. Each pass keeps it because of one lemma call about the views **before** the pop and the push
(`lemma_move_last`, proved with R3's `broadcast use` and two `=~=` asserts: `s` is
`s.drop_last().push(s.last())`, and the two multiset sums agree count by count).

| Experiment | Verifier |
|---|---|
| off W2 `b@.to_multiset().add(a@.to_multiset()) == old(b)@.to_multiset().add(old(a)@.to_multiset()),` | ✗ postcondition `final(b)@.to_multiset().add(final(a)@.to_multiset())` · ✘ `=~=` |
| off W2 `proof { lemma_move_last(a@, b@); }` | ✗ invariant maintained `b@.to_multiset().add(a@.to_multiset()) == old(b)@.to_multiset().add(old(a)@.to_multiset())` |
| probe `assert(a.len() == 0);` | ✓ known |

In the first row the `✘` part is the whole equation, shown as `=~=` (see "Reading the verifier
output"): with no invariant the loop forgets `a` and `b`, so nothing links the sums at the end.

The exercise combines them: W1's region invariants (three finished regions, at `lo`, `mid` and
`hi`, around one region not yet looked at), W2's multiset invariant (kept by each `swap` call's
ensures), R5's length and R6's two closing indices.

## Traps

- **Three indices, four regions.** `lo <= mid <= hi`: `[0, lo)` holds `< p`, `[lo, mid)` holds
  `== p`, `[mid, hi)` is not looked at yet, `[hi, n)` holds `> p`. Each pass shrinks `[mid, hi)`.
- **Do not advance `mid` after swapping with the back.** The element that `swap(mid, hi)` brings to
  `mid` comes from the unknown region.
- **`hi -= 1` on a `usize`** is an exec subtraction with an underflow check (R6). Decrement inside
  the loop, where `mid < hi` gives `hi > 0`, and before the swap, so `hi` points at the last unknown
  element.
- **The lemma call in `swap` goes before the two `set`s** (R4). Its ensures is about the view at the
  call; after the sets, `old(v)@` is that view.
- **A loop that changes `v` forgets `v.len()`** (R5). Keep `v.len() == n` in the invariant, or
  `v[mid]` and `swap`'s requires fail.
- **`ensures` of a `&mut` parameter need `old(v)` or `final(v)`** (R2); a bare `v` is a compile
  error. Inside the body and in invariants, `v` is the current value and `old(v)` the start.
- **A caller learns only the callee's ensures** (R2). If `swap` only promised the multiset, the
  region invariants could not be kept: they need the exact view after the swap.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| overwrite one position of a Vec | `w.set(i, x);` (needs `i < w.len()`) | R1 |
| the view after a swap of `i` and `j` | `s.update(i, s[j]).update(j, s[i])` | R1 |
| relate start and end of a `&mut` parameter | `ensures final(w)@ == old(w)@.update(i as int, x)` | R2 |
| facts about `to_multiset` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R3 |
| a lemma about a Vec's current view, in exec code | `proof { l(w@, …); }` before changing `w` | R4 |
| a Vec's length inside a loop that changes it | `invariant w.len() == n` | R5 |
| two indices that close in | `invariant lo <= hi <= n` · `decreases hi - lo` · `hi -= 1` under `lo < hi` | R6 |
| return two values | `-> (r: (usize, usize))`, `r.0`/`r.1` in ensures, `(lo, hi)` | R6 |
| "this region already has property P" | `invariant forall\|k: int\| a <= k < b ==> P(w[k])` | W1 |
| "a rearrangement of the input" | `invariant w@.to_multiset() == old(w)@.to_multiset()` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
