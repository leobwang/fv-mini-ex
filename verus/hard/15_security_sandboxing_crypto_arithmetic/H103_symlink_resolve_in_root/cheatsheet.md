# H103 · Symlink resolution that never escapes the root: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `Option` with `r is Some` and
`r->Some_0`, `match`. **New here:** a loop whose work list grows, with a lexicographic
`decreases`; the "finishing from here gives the answer" invariant on `s.skip(i)`; a
`Vec<Vec<u8>>` and its `deep_view()` (entries, `push`, `pop`); a proof that mirrors a recursive
spec fn case by case, with a lexicographic `decreases`; proving a fixed-start claim from a
general lemma.

**Words.** `openat2(dirfd, path, how)` is Linux's file-open call with resolution flags. With
`RESOLVE_IN_ROOT` the directory `dirfd` (here `root`) acts as `/` for the whole lookup: `..` at
`root` stays there (as `/..` is `/`), and a symlink whose target starts with `/` restarts at
`root`, not at the real `/`. A *symlink* (`Link`) is a file whose content is another path; the
resolver replaces the link's name by that path and goes on. `ENOENT` (no such file), `ENOTDIR`
(a file used as a directory) and `ELOOP` (too many symlinks) are the errors that the model
turns into `None`; Linux allows 40 symlink hops, the model 8. A *component* is one name between
slashes; `""` comes from `a//b`. `v.deep_view()` is the spec value of a `Vec<Vec<u8>>`: a
`Seq<Seq<u8>>` with each inner Vec's own sequence (`v@` would be a `Seq<Vec<u8>>`, a sequence of
exec values). `s.skip(i)` is `s` without its first `i` entries; `s.drop_first()` is `s.skip(1)`.
`a.is_prefix_of(b)` says `b` starts with all of `a`. `find(fs, q)` is the node of the last entry
of `fs` whose path is `q`. A `decreases a, b` is *lexicographic*: a step must lower `a`, or keep
`a` and lower `b`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H103` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return the context does not imply the clause. In `resolve_in_root`: on the first two ensures, the work-list invariant or one unfolding fact is missing; on the last two, the milestone lemma was not called at that return. In a lemma: a case without its recursive call | the R2 invariant, the R3/R5/R6 facts; the R9 call; the R8 call for that case |
| invariant not satisfied at end of loop body | invariant + guard, then one pass, do not give the invariant again. Here usually: what is left was not unfolded one component (R3, R5), a literal was not named (R4), or a new deep view was not stated (R6) | the step for that branch |
| invariant not satisfied before loop | the invariant is false, or not known, at the start: `s.skip(0)` is not yet known to be `s` | `assert(s.skip(0) =~= s);` before the loop (R2) |
| decreases not satisfied at end of loop | some pass does not lower the loop's measure; with a growing work list, `rest.len() - i` alone goes UP at a link | a lexicographic `decreases` with the budget first (R1) |
| could not prove termination | a recursive call (in a spec fn or a lemma) does not lower its `decreases` | the spec fn's own lexicographic measure (R8) |
| precondition not satisfied (`failed precondition` under a lemma's `requires`) | the call's `requires` is not known there; inside a loop, the function's `requires` are not known at all | restate them in the invariant (R7) |
| assertion failed | the asserted fact is not known there; on a `w.deep_view() =~= ….push(x@)`, the new entry's deep view is not known to be `x@` | the R5 fact first |
| `… =~= …` ✘ followed by `datatype is opaque here` | a failed `==`/`=~=` between sequences, compared entry by entry; the note only says the tree cannot split it further, and is not a separate error | find the entry that is not known (R5, R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved. `s.skip(i)` prints as `s.subrange(i, s.len())`, `v[k]` as `v.view().index(k)`, `r->Some_0` as `r.0`, and every parameter as `old(…)` | look at the `✘` part only |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

---

## Part 1 · `resolve_in_root`

Statement: resolve `path` from `root` with 8 hops, as the frozen `resolve` does, in one loop
over a work list. Return `None` exactly when `resolve` does; otherwise return its result, which
must start with `root` and be canonical (every component a plain name). Milestones: `splice`
(the work list after a link) and `lemma_never_escapes` (the walk stays under `root` from any
directory under `root`).

### The loop and its measure

**R1 · `decreases a, b` (lexicographic) on a loop** changes the **goal list**: each pass must make
the pair smaller in order, `a` smaller, or `a` equal and `b` smaller. So `b` may jump **up**
whenever `a` goes down, which a single measure cannot allow. In the exercise a link lowers
`hops` and makes the work list longer. Placeholders: `h` (the outer budget), `k` (refilled to 10
each time `h` drops).

| Experiment | Verifier |
|---|---|
| off R1 `h,` | ✗ termination `while h > 0 \|\| k > 0` |

Without `h,` the measure is `k` alone, which goes from 0 to 10 when `h` drops: "decreases not
satisfied at end of loop", at the `while`.

**R2 · the invariant `f(state, what is left) == f(start, everything)`** changes the **goal list**.
It says "finishing the work from here gives the answer for the whole input". One pass does one
step of `f`, so it keeps the invariant; a `return` inside the loop proves the `ensures` from it,
and so does the end, where nothing is left. At the start, `s.skip(0)` must be known to be `s`
(one `=~=`). Placeholders: `ones(acc, rest)` (0 skipped, 1 counted, anything else `None`), the
count `acc`, the position `i`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(v@.skip(0) =~= v@);` | ✗ invariant on entry `ones(acc as int, v@.skip(i as int)) == ones(0, v@),` |
| off R2 `ones(acc as int, v@.skip(i as int)) == ones(0, v@),` | ✗ postcondition `r is None ==> ones(0, v@) is None,` · ✗ postcondition `r is Some ==> ones(0, v@) == Some(r->Some_0 as int),` · ✘ `ones(0, old(v).view()) is None` |

Without the invariant the loop forgets what `acc` means: the first ensures fails at
`return None`, the second at the end.

**R3 · `assert(s.skip(i).drop_first() =~= s.skip(i + 1));`** changes the **context**. `f` unfolds
on what is left, `s.skip(i)`, into a call on `s.skip(i).drop_first()`, while the invariant at
`i + 1` talks about `s.skip(i + 1)`. The verifier does not see that these are the same sequence
until `=~=` makes it compare them entry by entry. The first entry, `s.skip(i)[0] == s[i]`, it knows
by itself for a `Vec<u8>`. Placeholders: as R2.

| Experiment | Verifier |
|---|---|
| probe `assert(v@.skip(i as int)[0] == v[i as int]);` | ✓ known |
| off R3 `assert(v@.skip(i as int).drop_first() =~= v@.skip(i + 1));` | ✗ invariant maintained `ones(acc as int, v@.skip(i as int)) == ones(0, v@),` |

### Components: literals and deep views

**R4 · exec byte tests, then `assert(c@ =~= seq![b'-']);`** change the **context**. After
`c.len() == 1 && c[0] == b'-'` the verifier knows the length and the byte, but not that `c@` **is**
the literal `seq![b'-']`: `=~=` compares the two entry by entry. The other direction (a failed
test means "not that literal") it finds by itself, so the name branch needs nothing. In the
exercise: `"."` and `".."`. Placeholders: the word `c`, `is_minus(c)` (`c` is exactly `"-"`).

| Experiment | Verifier |
|---|---|
| off R4 `assert(c@ =~= seq![b'-']);` | ✗ postcondition `b == is_minus(c@),` · ✘ `is_minus(old(c).view())` |

**R5 · `assert(p.deep_view()[i] == p[i]@);`** changes the **context**. Entry `i` of a deep view is
word `i` of `p` turned into its own `Seq<u8>`, but the verifier connects the two only when the fact
is mentioned. It is needed before a fact about `p[i]@` (a byte test, R4) can reach a spec fn on
`p.deep_view()`, and before `p[i].clone()` is pushed onto another list (R6). In the exercise it is
`rem[0] == rest[i]@` with `rem` the deep view skipped by `i`, and, in `splice`, entry `k`.
Placeholders: the list `p`, `minuses(s)` (the number of `"-"` words), the count `n`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(p.deep_view().skip(i as int)[0] == p[i as int]@);` | ✗ invariant maintained `n + minuses(p.deep_view().skip(i as int)) == minuses(p.deep_view()),` |

**R6 · `let ghost before = w.deep_view();`, then `w.pop()` or `w.push(x)`, then
`assert(w.deep_view() =~= before.drop_last());` (or `before.push(x@)`)** changes the **context**:
it states the new deep view from the old one. Without it the verifier knows the new `w@`, but not
the new deep view as the argument of a spec fn (`minuses(…)` here, `resolve(…)` in the exercise).
A bare `==` between sequences in an `ensures` would be compared entry by entry anyway; inside a
spec fn call it is not. `w.clone()` needs nothing: its deep view is known to be the original's.
Placeholders: `st` (a list with at least one word), `p[k]` (the word that replaces the top).

| Experiment | Verifier |
|---|---|
| probe `assert(w.deep_view() == st.deep_view());` | ✓ known |
| probe `assert(minuses(w.deep_view()) == minuses(before.drop_last()));` | ✗ unknown |
| off R6 `assert(w.deep_view() =~= before.drop_last());` | ✗ postcondition `minuses(w.deep_view()) == minuses(st.deep_view().drop_last().push(p.deep_view()[k as int])),` |
| off R6 `assert(w.deep_view() =~= mid.push(p[k as int]@));` | ✗ postcondition `minuses(w.deep_view()) == minuses(st.deep_view().drop_last().push(p.deep_view()[k as int])),` |

### Facts inside the loop

**R7 · loop isolation** changes the **context** inside a loop: the function's `requires` are
**not** known there, and neither is anything proved before the loop (a lemma called before the
loop does not help at a `return` inside it). A lemma called inside the loop needs its own
`requires` restated in the invariant. After the loop they are known again. Placeholders:
`lim >= 3` (the `requires`), `lemma_big` (needs `lim >= 3`).

| Experiment | Verifier |
|---|---|
| off R7 `lim >= 3,` | ✗ precondition `lemma_big(v[i as int], lim);` · ✘ `lim >= 3` |

### The lemma that keeps the walk in the root

**R8 · a proof fn that mirrors a recursive spec fn** changes the **goal list**: one branch per
case of the spec fn, and in every case that recurses, a call on the same arguments the spec fn
recurses on (that call is the induction hypothesis). Its `decreases` is the spec fn's own; for
`resolve` (and the guide's `tally`) that is lexicographic, budget first, because a link (a macro)
lowers the budget and makes the list **longer**. Placeholders: `tally(acc, rest, fuel)` (like
`ones`, but the token 2 costs one fuel and becomes two 1s in front of the rest).

| Experiment | Verifier |
|---|---|
| off R8 `fuel,` | ✗ termination `r8_tally_ge(acc, seq![1u8, 1u8] + rest.drop_first(), (fuel - 1) as nat);` |
| off R8 `r8_tally_ge(acc, rest.drop_first(), fuel);` | ✗ postcondition `tally(acc, rest, fuel) is Some ==> tally(acc, rest, fuel)->Some_0 >= acc,` |
| off R8 `r8_tally_ge(acc + 1, rest.drop_first(), fuel);` | ✗ postcondition `tally(acc, rest, fuel) is Some ==> tally(acc, rest, fuel)->Some_0 >= acc,` |
| off R8 `r8_tally_ge(acc, seq![1u8, 1u8] + rest.drop_first(), (fuel - 1) as nat);` | ✗ postcondition `tally(acc, rest, fuel) is Some ==> tally(acc, rest, fuel)->Some_0 >= acc,` |

The case where the spec fn returns `None` needs no call: the claim starts with "is Some ==>".

**R9 · a claim about a fixed start, from the general lemma** changes the **goal**: the claim at
`acc == 0` follows from one call of the lemma for every `acc`. Inducting on the fixed claim
itself fails: one token later the start is `acc == 1`, so its recursive call would speak about the
wrong start. In the exercise the exec function's last two ensures are `lemma_never_escapes` at
`cur == root`; one directory later the walk is below `root`, so the lemma has to speak about any
`cur` under `root` (its `requires`). Placeholders: as R8.

| Experiment | Verifier |
|---|---|
| off R9 `r8_tally_ge(0, s, 8);` | ✗ postcondition `tally(0, s, 8) is Some ==> tally(0, s, 8)->Some_0 >= 0,` |

### Worked combination

**W1 · R1 + R2 + R3:** `tally` with a work list `w` that grows. A macro at `w[i]` is rewritten in
place (`w.set(i, 1); w.insert(i, 1);`), so what is left is two 1s, then the rest. The decreases is
`fuel, w.len() - i` (R1), the invariant "finishing from here" (R2), the body unfolds one token
(R3), and after the rewrite one `=~=` says what is left now. The exercise splices a whole link
target in front of the rest instead of two 1s, with the milestone `splice`.

| Experiment | Verifier |
|---|---|
| off W1 `tally(acc as int, w@.skip(i as int), fuel as nat) == tally(0, v@, 8),` | ✗ postcondition `r is None ==> tally(0, v@, 8) is None,` · ✗ postcondition `r is Some ==> tally(0, v@, 8) == Some(r->Some_0 as int),` · ✘ `tally(0, old(v).view(), 8) is None` |
| off W1 `assert(left.drop_first() =~= w@.skip(i + 1));` | ✗ invariant maintained `tally(acc as int, w@.skip(i as int), fuel as nat) == tally(0, v@, 8),` |
| off W1 `assert(w@.skip(i as int) =~= seq![1u8, 1u8] + left.drop_first());` | ✗ invariant maintained `tally(acc as int, w@.skip(i as int), fuel as nat) == tally(0, v@, 8),` |

## Part 2 · `no_links_is_jail`

Statement: when no lookup in `fs` returns a link (`no_links`), every successful `resolve` from
`cur` is `Some(jail(root, cur, rest))`, where `jail` is the plain chroot walk that enters every
name without looking at `fs`. With links, the two differ: a link to `/etc` is followed by
`resolve` but entered as a directory named after the link by `jail`.

This is R8 again, on two spec fns at once: `resolve` and `jail` take the same step for `""`, `"."`,
`".."` and a directory, so one call per case covers both. The `requires` that the resolution is
`Some` rules out `ENOENT` and a `File` before the end; `no_links` rules out the link case. The
`decreases rest.len()` is given in the signature: without links the hop budget never changes.

## Traps

- **The work list grows.** `rest.len() - i` alone is not a measure: a link makes it larger. Put
  `hops` first (R1), as `resolve` does.
- **`requires` and earlier lemma calls are forgotten inside the loop** (R7). The File branch's
  `return Some(q)` is inside the loop, so its lemma call needs `wf_fs`, `canonical(root)` and
  `wf_path(path)` in the invariant. A lemma called once before the loop does not help that
  return inside the loop; it does cover the `Some(cur)` after the loop, where it is known again.
- **Unfold what is left with two facts** (R3, R5): `rem[0] == rest[i]@` and
  `rem.drop_first() =~= rest.deep_view().skip(i + 1)`. Without the first, the component the code
  tests is not the one `resolve` sees.
- **After a link, `i` restarts at 0.** Say `rest.deep_view().skip(0) =~= rest.deep_view()` again,
  as before the loop, or the invariant is not re-established.
- **The target goes in FRONT of the rest**, and a relative link restarts at `cur` (the link's own
  directory), not at `cur` with the link's name pushed.
- **A `File` is an answer only as the last component.** `"file/"` ends in `""`, so it is not last:
  `ENOTDIR`, as in Linux.
- **`lemma_never_escapes` is stated from any `cur`**, not from `root`: after one component the
  walk is below `root`, and the recursive call must still apply (R9). Its `requires` are exactly
  what one step keeps.
- **`..` clamps by length** (`up`): it pops only if `cur` is longer than `root`, which is safe
  because `cur` always starts with `root`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop whose work list can grow | `decreases budget, rest.len() - i,` | R1 |
| "finishing from here gives the answer" | `invariant f(state, s.skip(i)) == f(start, s)`, with `assert(s.skip(0) =~= s);` before | R2 |
| unfold what is left by one entry | `assert(s.skip(i).drop_first() =~= s.skip(i + 1));` | R3 |
| a word is a literal after byte tests | `if c.len() == 1 && c[0] == b'.' { assert(c@ =~= seq![b'.']); … }` | R4 |
| entry `i` of a deep view | `assert(p.deep_view()[i as int] == p[i as int]@);` | R5 |
| the deep view after `pop`/`push` | `let ghost before = w.deep_view(); w.pop(); assert(w.deep_view() =~= before.drop_last());` | R6 |
| a lemma's `requires` inside a loop | restate them in the invariant | R7 |
| induction that mirrors a spec fn | one branch per case, a call where the spec fn recurses, the same `decreases` | R8 |
| a claim at a fixed start | prove it for every start (with the walk's invariant as `requires`), then call it at the start | R9 |
| replace an entry by several, in place | `w.set(i, x); w.insert(i, y);` then `assert(w@.skip(i as int) =~= …);` | W1 |
| look a path up in the frozen tree | `match lookup(fs, &q) { None => …, Some(ENode::Link(t, abs)) => … *abs …, … }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
