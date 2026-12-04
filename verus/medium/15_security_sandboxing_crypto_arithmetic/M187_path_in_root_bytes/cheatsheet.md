# M187 · Resolve a byte path inside the root: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and
its view `v@`, slices `&[u8]`, `spec fn`, `proof fn`, `proof { }` blocks, `old(v)`/`final(v)` on a
`&mut` parameter, and M037's "unfold a last-element spec fn on a prefix" step.
**New here:** a recursive proof fn call as the induction hypothesis, `=~=` against a `seq!`
literal after exec byte tests, `Vec<Vec<u8>>` and its `deep_view()`, a `&mut` helper whose
ensures is all the caller knows, a byte scan with a partial piece in the invariant, "push (or
replace the last entry), then `drop_last`" inside a spec fn argument, `is_prefix_of`.

**Words.** A *directory* is the list of its *components* (names) from the real root, as a
`Seq<Seq<u8>>`; in exec code it is a `Vec<Vec<u8>>`, and `v.deep_view()` is the `Seq<Seq<u8>>` of
its entries' contents (for a `Vec<u8>` entry, its bytes). A *byte path* is what a program passes to
`openat2(2)`: bytes, with `b'/'` between components. `split(s)` cuts `s` at every `b'/'`, so
`"a//b/"` gives `a`, `""`, `b`, `""`: it always has at least one entry, and its last entry is the
component after the last `/`. *RESOLVE_IN_ROOT* (Linux `openat2` flag) resolves a path as if the
sandbox directory `root` were `/`, like a chroot: `""` and `"."` stay, `".."` goes to the parent
but never above `root` (it *clamps*, as `"/.."` is `"/"`), and any other component is entered.
`in_root(root, ps)` does that for the components `ps`, first to last; the spec fn peels the LAST
component, `in_root(root, ps) = step(root, in_root(root, ps.drop_last()), ps.last())`. A
*canonical* directory has only *normal* components: nonempty, not `"."` or `".."`, without `b'/'`
or `0u8`. `p.is_prefix_of(q)` (vstd, open) means `p.len() <= q.len()` and `p` is the first
`p.len()` entries of `q`. No symlinks here (H103 adds them).

**The security point.** `root.deep_view().is_prefix_of(r.deep_view())`: whatever bytes an attacker
puts in `path` (`../../etc/passwd`, `a/../../..`), the result names something inside the sandbox.
The jail is a *virtual root*: `in_root(root, ps) == root + in_root([], ps)` (`virtual_root`), so the
result is root followed by the path normalized from `/`. Normalizing `root + path` as one path
instead lets each `..` remove a component of root (CWE-22 path traversal).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M187` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the missing fact: a recursive call (R1), a `=~=` (R2, R3), a lemma call (R8), or an `ensures` on a helper (R4) |
| invariant not satisfied at end of loop body | the invariant for `i` plus one pass does not give it for `i + 1` | the R5 unfold, or the R6 `=~=` for the branch taken |
| could not prove termination | a recursive call in a proof fn is not shown to have a smaller `decreases` | put the call under `if ps.len() > 0` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `r.deep_view() =~= in_root(…) ✘` followed by `datatype is opaque here` | a failed `==` between two sequences, compared entry by entry; the note only says the tree cannot split it further. It is not about `deep_view` or the spec fns being hidden, and it is not an extra error | find the missing fact: the R5 unfold, an R6 `=~=`, the `=~=` after the loop, or the last `apply` |
| `old(root).deep_view().len() <= r.deep_view().len() ✘` under an `is_prefix_of` clause | the tree unfolds the open `is_prefix_of`; the length part is usually the first one it cannot see | call `virtual_root` (R8) |
| note: recommendation not met (at `s.last()`, `drop_last()`) | information beside a real error: `last()` recommends a nonempty sequence | nothing; fix the real error |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `final(st)` as `mut_ref_future(old(st))` and `old(st)` as
`mut_ref_current(old(st))`, every parameter as `old(x)`, and `path@` as `path.view()`.

---

## Part 1 · `virtual_root`

Statement: for every `root` and component list `ps`,
`in_root(root, ps) == root + in_root(Seq::empty(), ps)`. Resolving in the jail gives root followed
by what `ps` resolves to from `/`. It is a proof fn: you write its body.

**R1 · a recursive proof fn call** changes the **context**: it is the induction hypothesis. For a
fold that peels the last element (`in_root`, the guide's `tagged`), call the lemma on
`ps.drop_last()` under `if ps.len() > 0`. After the call its `ensures` holds for the shorter list,
and Verus unfolds the fold one level by itself, so the `==` between sequences then follows entry
by entry. Without the `if`, the call is not shown to decrease: "could not prove termination".
Placeholders: `pre ws: Seq<Seq<u8>>`, `tagged(pre, ws)` pushes the words of `ws` onto `pre`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_tagged_is_append(pre, ws.drop_last());` | ✗ postcondition `tagged(pre, ws) == pre + ws` |

In the exercise the `".."` case also works with no extra line: when the jailed stack is longer
than root, `root + n` is longer than root exactly when `n` is nonempty, and both sides drop one
entry.

## Part 2 · `resolve_in_root`

Statement: return the RESOLVE_IN_ROOT result of the bytes `path` from the sandbox `root`,
`in_root(root.deep_view(), split(path@))`, with root a prefix of it. One pass over the bytes.

### One step on the stack: the helper

**R2 · `assert(c@ =~= seq![b'.']);`** changes the **context**. Exec tests on bytes (`c.len() == 1`,
`c[0] == b'.'`) tell the verifier the length and each entry, but not that `c@` *is* the literal
sequence. `step` compares `c` with a `seq!` literal inside an `if`, where `==` does not get the
entry-by-entry comparison by itself. `=~=` asks for it; afterwards `c@ == seq![b'.']` is known. The
other direction, that `c` is *not* the literal, is automatic (a length or an entry differs).
Placeholders: the guide's `flag(c)`, 2 for `"--"`, 1 for `"-"`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(c@ =~= seq![b'-', b'-']);` | ✗ postcondition `k == flag(c@)` |
| off R2 `assert(c@ =~= seq![b'-']);` | ✗ postcondition `k == flag(c@)` |

**R3 · `assert(w.deep_view()[w.len() - 1] =~= c@);`** changes the **context**. After `w.push(c)`,
Verus knows `w@`, but the new entry of `w.deep_view()` is a sequence *built* from `c`'s bytes
(vstd defines `deep_view` as a `Seq::new` over the entries), not `c@` itself. One `=~=` on that entry makes them equal, and the
whole `deep_view` then follows. `pop` and `clone` need nothing. `c` was moved into `w`, but ghost
code may still mention `c@`. Placeholders: `w: &mut Vec<Vec<u8>>`, `c: Vec<u8>`.

| Experiment | Verifier |
|---|---|
| probe `let w2 = w.clone(); assert(w2.deep_view() == w.deep_view());` | ✓ known |
| off R3 `assert(w.deep_view()[w.len() - 1] =~= c@);` | ✗ postcondition `final(w).deep_view() == old(w).deep_view().push(c@)` |
| probe `assert(w.deep_view() == old(w).deep_view().drop_last());` | ✓ known |

**R4 · a call `f(&mut w)`** changes the **context**: afterwards the caller knows about `w` only what
`f`'s `ensures` say about `final(w)`. So the one-step helper's `ensures` must be exactly the fact
the caller's invariant needs: the new `deep_view` is `step(…)` of the old one. Placeholders: the
helper `r4_helper(w, c)` and its caller `r4_push_dash(w)`.

| Experiment | Verifier |
|---|---|
| off R4 `final(w).deep_view() == old(w).deep_view().push(c@),` | ✗ postcondition `final(w).deep_view() == old(w).deep_view().push(seq![b'-'])` |

The failure is in the caller: the helper itself still verifies with fewer `ensures`.

### The scan

**R5 · `assert(s.take(k + 1).drop_last() =~= s.take(k));`** changes the **context** (M037's R6,
with `take`). `split(path@.take(i + 1))` unfolds to a formula about
`split(path@.take(i + 1).drop_last())`, and only after this step does the verifier know that is
`split(path@.take(i))`. At the end of the scan, `assert(s.take(s.len() as int) =~= s);` turns the
scanned part into all of `s`. Placeholders: the guide's `lines(s)`, the length of every line of a
text.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.take(k + 1).drop_last() =~= s.take(k));` | ✗ postcondition `lines(s.take(k + 1)).last() == lines(s.take(k)).last() + 1` |

**R6 · `assert(ls.push(x).drop_last() =~= ls);`** changes the **context**. Written directly in an
`assert`, `ls.push(x).drop_last() == ls` is proved entry by entry (the probe). Needed *inside a
spec fn's argument*, as in `in_root(root, split(…).drop_last())`, it is not: say it first with
`=~=`. The same holds for "replace the last entry, then `drop_last`":
`ls.drop_last().push(y).drop_last()` is `ls.drop_last()`. On a `/` the split gains an entry; on any
other byte its last entry grows by one byte. Placeholders: `ls: Seq<nat>`, the guide's
`nonempty(ls)`.

| Experiment | Verifier |
|---|---|
| probe `assert(ls.push(x).drop_last() == ls);` | ✓ known |
| off R6 `assert(ls.push(x).drop_last() =~= ls);` | ✗ postcondition `nonempty(ls.push(x).drop_last()) == nonempty(ls)` |
| off R6 `assert(ls.drop_last().push(y).drop_last() =~= ls.drop_last());` | ✗ postcondition `nonempty(ls.drop_last().push(y).drop_last()) == nonempty(ls.drop_last())` |

**R7 · the partial piece in the invariant**, `cur == lines(s@.take(i as int)).last()`, changes the
**goal list**. A scan that cuts bytes into pieces keeps the piece still being read as the last
entry of the cut-up prefix: 0 (or `""`) just after a separator, one byte longer after any other
byte. The finished pieces are `….drop_last()`. The cut-up prefix always has a last entry, and
Verus sees that from one unfolding, so no length invariant is needed. Placeholders: `cur: usize`,
the length of the current line.

| Experiment | Verifier |
|---|---|
| off R7 `cur == lines(s@.take(i as int)).last(),` | ✗ postcondition `n == lines(s@).last()` |

### The prefix clause

**R8 · a lemma call in `proof { … }`** changes the **context** of an exec fn: the lemma's `ensures`
is known for the rest of the fn. With `r == root + x` known, `root.is_prefix_of(r)` needs nothing
more: `is_prefix_of` is an open spec fn, and Verus checks it entry by entry. Placeholders:
`pre: &Vec<Vec<u8>>`, a ghost `ws`, and R1's lemma.

| Experiment | Verifier |
|---|---|
| probe `assert(pre.deep_view().is_prefix_of(pre.deep_view() + ws));` | ✓ known |
| off R8 `r1_tagged_is_append(pre.deep_view(), ws);` | ✗ postcondition `pre.deep_view().is_prefix_of(tagged(pre.deep_view(), ws))` · ✘ `old(pre).deep_view().len() <= tagged(old(pre).deep_view(), old(ws)).len()` |

### Worked combination

**W1 · R5 + R6 + R7:** count the nonempty lines of a text in one pass. `done` counts the finished
lines that are nonempty, `cur` is the length of the line being read. Invariant: `done` is
`nonempty` of `lines(…).drop_last()`, `cur` is `lines(…).last()`, and `done + cur <= i` bounds both
for the `+ 1`. Body: unfold `lines` one byte, then one `=~=` per branch. After the loop: the
scanned part is all of `s`, and the last line still counts.

| Experiment | Verifier |
|---|---|
| off W1 `done == nonempty(lines(s@.take(i as int)).drop_last()),` | ✗ postcondition `n == nonempty(lines(s@))` |
| off W1 `assert(s@.take(i + 1).drop_last() =~= s@.take(i as int));` | ✗ invariant maintained `done == nonempty(lines(s@.take(i as int)).drop_last())` · ✗ invariant maintained `cur == lines(s@.take(i as int)).last()` |
| off W1 `assert(ls.push(0).drop_last() =~= ls);` | ✗ invariant maintained `done == nonempty(lines(s@.take(i as int)).drop_last())` |
| off W1 `assert(ls.drop_last().push(ls.last() + 1).drop_last() =~= ls.drop_last());` | ✗ invariant maintained `done == nonempty(lines(s@.take(i as int)).drop_last())` |
| off W1 `assert(s@.take(s.len() as int) =~= s@);` | ✗ postcondition `n == nonempty(lines(s@))` |

The exercise is W1 with a stack instead of a count: `done` becomes `st` (a `Vec<Vec<u8>>`
starting as `root.clone()`, changed by the R4 helper), `cur` becomes the bytes of the current
component (a `Vec<u8>`), and `lines`/`nonempty` become `split`/`in_root`.

## Traps

- **The last component comes after the loop.** A path that does not end in `/` leaves its last
  component in `cur`: apply it once more after the loop, or both `ensures` fail.
- **`".."` clamps by length.** Pop only while `st.len() > root.len()`. Popping whenever `st` is
  nonempty is the escape bug, and the helper's `ensures` (`step`) then fails.
- **`c@ == seq![b'.']` does not follow from `c.len() == 1 && c[0] == b'.'`** where `step` needs it
  (R2). Assert it with `=~=` in that branch.
- **`deep_view()` after `push` needs one `=~=` on the new entry** (R3); `pop` and `clone` need none.
- **"Push then `drop_last`" is not simplified inside a spec fn argument** (R6), even though the same
  `==` written directly in an `assert` is.
- **`canonical(root)` is context only.** The proof does not use it; it says the sandbox directory is
  a real directory.
- **`for i in 0..path.len()`:** `i` exists only inside the loop. After it, write
  `path@.take(path.len() as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a fold that peels the last element | `if ps.len() > 0 { lemma(root, ps.drop_last()); }` | R1 |
| exec byte tests mean "c is this literal" | `assert(c@ =~= seq![b'.', b'.']);` | R2 |
| the pushed entry's `deep_view` is its view | `st.push(c); assert(st.deep_view()[st.len() - 1] =~= c@);` | R3 |
| a one-step helper on a `&mut` stack | `fn apply(st: &mut Vec<Vec<u8>>, …) ensures final(st).deep_view() == …` | R4 |
| unfold a byte-level spec fn one byte | `assert(s.take(i + 1).drop_last() =~= s.take(i as int));` | R5 |
| the scanned part is the whole input | `assert(s.take(s.len() as int) =~= s);` | R5 |
| push, then drop_last, inside a spec fn argument | `assert(ps.push(x).drop_last() =~= ps);` | R6 |
| replace the last entry, then drop_last | `assert(ps.drop_last().push(y).drop_last() =~= ps.drop_last());` | R6 |
| the piece being read in a byte scan | `invariant cur@ == split(s.take(i as int)).last()` | R7 |
| a lemma's fact inside an exec fn | `proof { lemma(x, y); }` | R8 |
| `p` is a prefix of `q` | `p.is_prefix_of(q)` (open: `p.len() <= q.len()`, first entries equal) | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
