# M186 · RESOLVE_BENEATH path normalisation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and
its view `v@`, `&mut` parameters with `old`/`final`, `spec fn`, `proof fn`, `Option` with `r is
Some` and `r->Some_0`.
**New here:** a `Vec<Vec<u8>>` and its `deep_view()`, `=~=` against a sequence literal after exec
tests, `push(c.clone())`/`pop` on a stack of byte strings, a left fold on `s.take(i)` as a loop
invariant, `ensures b <==> exists|k| …` from a "no witness so far" invariant.

**Words.** `openat2(dirfd, path, how)` is Linux's file-open call with resolution flags. With
`RESOLVE_BENEATH` it refuses (`EXDEV`) any path that would climb above `dirfd` at any point while
it is resolved, so a sandboxed service cannot reach `../../etc/passwd`. A *component* is one name
between slashes; `""` comes from `a//b`. The model here is *lexical*: no symlinks, no absolute
paths, and every name is assumed to be an existing directory, so `x/..` never fails at `x` (the real
call can also fail with `ENOENT` or `ENOTDIR` there).
`v.deep_view()` is the spec value of a `Vec<Vec<u8>>`: a `Seq<Seq<u8>>` with each inner Vec's own
sequence (`v@` would be a `Seq<Vec<u8>>`, a sequence of exec values). `s.take(k)` is the first `k`
entries of `s` (in the ✔/✘ tree it prints as `s.subrange(0, k)`). `depth(s)` is the sum of
`delta` over `s`: +1 per normal name, −1 per `..`, 0 per skipped component. `is_normal(c)`: `c`
is non-empty, not `.` or `..`, and has no `/` and no 0 byte; `wf_path(s)` says no component of `s`
has a `/` or a 0 byte, so under `wf_path` every component that is neither skipped nor `..` is
normal. `canonical(s)` says every component of `s` is a normal name.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M186` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return the context does not imply the clause. On the `r is None <==> exists …` clause at the `return None`: the prefix `p.take(i + 1)` did not unfold; at the final return: the "every prefix so far" invariant is missing | R4 and R2 in the body; the R5 invariant |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant for `i + 1`. Here usually a fold that did not unfold one component, or a stack whose new deep view is not known | the R4, R2, R1 steps; R3 after a push or pop |
| assertion failed (on `assert(w.deep_view() =~= before.push(c@))`) | the new last entry of the deep view was never mentioned, so the element-by-element comparison cannot finish | mention it first (R3), or R2's entry fact |
| `… .deep_view() =~= … .push(…)` ✘ followed by `datatype is opaque here` | a failed `==`/`=~=` between sequences, compared element by element; the note only says the tree cannot split it further, and is not a separate error | find the entry that is not known (R3) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range, often because a bound from `requires` is not restated in the invariant | restate it (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved. `s.take(k)` prints as `s.subrange(0, k)`, `v[k]` as `v.view().index(k)`, and every parameter as `old(…)` | look at the `✘` part only |
| note: while loop: not all errors may have been reported | by default (`--multiple-errors 2`) Verus lists at most about two failed clauses per function and then stops; other invariants may fail too | fix the listed ones and rerun, or pass `--multiple-errors 20` |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

---

## Part 1 · `resolve_beneath`

Statement: given a path `p` whose components contain no `/` and no 0 byte (`wf_path`), resolve it
from the left on a stack of names. Return `None` exactly when some prefix `p.take(k)` has depth
below 0 (a `..` climbed above the start). Otherwise return the stack: equal to the frozen fold
`beneath(p)`, canonical, and `depth(p)` names long.

### Classifying a component

**R1 · `assert(c@ =~= seq![b'*']);`** changes the **context**. Exec tests on `c.len()` and `c[0]`
give facts about the length and single entries. A spec fn that compares `c@` with a literal
(`is_star`, the exercise's `is_dot`, `is_dotdot`) needs the whole sequence: `=~=` compares element
by element, and afterwards `c@ == seq![b'*']` is known. The other direction needs no step: when a
test fails, `c@` differs from the literal in its length or in that entry. Placeholders:
`c: &Vec<u8>`, the literal `seq![b'*']`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(c@ =~= seq![b'*']);` | ✗ postcondition `b == is_star(c@)` · ✘ `is_star(old(c).view())` |
| probe `assert(!is_star(c@));` | ✓ known |

### Reading entry i of a deep view

**R2 · `assert(v.deep_view()[i as int] == v[i as int]@);`** changes the **context**. Entry `i` of
`v.deep_view()` is `v[i]`'s own deep view, which equals `v[i]@` only element by element. An `==`
written directly in an `assert` is checked that way. Inside a spec fn's argument (`is_star(…)`, a
fold such as `beneath` or `depth`) it is not, so the fold cannot see that its last component is
the `c` the exec code tests. The length is known without the step. Placeholders:
`v: &Vec<Vec<u8>>`, `i < v.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.deep_view()[i as int].len() == v[i as int]@.len());` | ✓ known |
| off R2 `assert(v.deep_view()[i as int] == v[i as int]@);` | ✗ postcondition `is_star(v.deep_view()[i as int]) == is_star(v[i as int]@)` · ✘ `is_star(old(v).deep_view().index(old(i)))` |

### The stack after a push or a pop

**R3 · `assert(w.deep_view() =~= before.push(c@));`**, after `let ghost before = w.deep_view();`
and `w.push(c.clone());` (or `=~= before.drop_last()` after `w.pop();`), changes the **context**:
the new deep view, compared element by element with the old one pushed or popped. It is needed
where the deep view sits inside a spec fn's argument (`unstar(…)` here; `canonical(…)` and
`Some(…)` in the exercise's invariants). After a push the new last entry must be mentioned first,
or the `=~=` itself fails. `c.clone()` is a new `Vec<u8>` with the same view, so the stack owns its
names. Placeholders: `w: &mut Vec<Vec<u8>>`, `c: &Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(w.deep_view()[before.len() as int] == c@);` | ✗ assertion `assert(w.deep_view() =~= before.push(c@));` |
| off R3 `assert(w.deep_view() =~= before.push(c@));` | ✗ postcondition `unstar(final(w).deep_view()) == unstar(old(w).deep_view().push(c@))` |
| off R3 `assert(w.deep_view() =~= before.drop_last());` | ✗ postcondition `unstar(final(w).deep_view()) == unstar(old(w).deep_view().drop_last())` |

In the exercise the entry step comes from R2 instead (`p.deep_view()[i] == c@`, and `c.clone()@ ==
c@`): without R2 there, the push's `=~=` fails the same way.

### Unfolding a fold on a prefix

**R4 · `assert(s.take(k + 1).drop_last() =~= s.take(k));`** changes the **context**. `beneath`,
`depth` and the guide's `unstar` peel off the LAST element. So unfolding them on `s.take(k + 1)`
needs "this prefix without its last element is `s.take(k)`", which the verifier does not see by
itself. With R2 it also knows the last element, and one component unfolds. Placeholders:
`s: Seq<Seq<u8>>`, `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.take(k + 1).drop_last() =~= s.take(k));` | ✗ postcondition `unstar(s.take(k + 1)) == if is_star(s[k])` |

### None exactly when some prefix escapes

**R5 · `invariant forall|k: int| 0 <= k < i ==> !P(k)`** for `ensures b <==> exists|k| P(k)`
changes the **goal list**: "no `k` seen so far is a witness" must hold at the start and be kept by
each pass, and at the return after the loop it is the negated `exists`. At an early return the
verifier needs a witness term: one whose instance of the `exists` body it can check. In the guide
the `if` test mentions `v[i]`; in the exercise the R4 step mentions `p.deep_view().take(i + 1)`,
whose depth is −1 when `..` meets an empty stack. Placeholders: `v: &Vec<u8>`, `P(k)` is
`v[k] > 200`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < i ==> v[k] <= 200,` | ✗ postcondition `b <==> exists\|k: int\| 0 <= k < v.len() && v[k] > 200` |
| probe `assert(!exists\|k: int\| 0 <= k < v.len() && v[k] > 200);` | ✓ known |

### The precondition inside the loop

**R6 · loop isolation** changes the **context** inside a loop: the function's `requires` are not
known there, only the invariant and the loop's own facts. A precondition the body needs is
restated in the invariant, a `forall` over the entries included. In the exercise, `wf_path` is
what makes a pushed component normal (no `/`, no 0 byte). Placeholders: `v: &Vec<Vec<u8>>` with
every word at most 100 bytes long.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| 0 <= k < v.len() ==> v[k].len() <= 100,` | ✗ invariant maintained `n <= i * 100` · ✗ overflow `n = n + v[i].len();` · ✘ `tmp% + tmp% < 18446744073709551616` |

### After the loop

**R7 · `assert(s.take(s.len() as int) =~= s);`** changes the **context**. At the end of the loop
the invariants speak of `s.take(s.len())`, and only `=~=` turns that into `s` inside a spec fn's
argument (`beneath(…)`, `depth(…)`). Placeholders: `s: Seq<Seq<u8>>`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(s.take(s.len() as int) =~= s);` | ✗ postcondition `unstar(s.take(s.len() as int)) == unstar(s)` |

### Worked combinations

**W1 · R4 + R2 + R1 + R7:** drop every `"*"` word, building `w` with `push`. Invariant: `w` is
the fold of the part read. Body: unfold one word, test for `"*"`, push a clone. After the loop: the
whole list. (Here the invariant's `==` is written directly, so the push needs no R3 step.)

| Experiment | Verifier |
|---|---|
| off W1 `w.deep_view() == unstar(v.deep_view().take(i as int)),` | ✗ postcondition `w.deep_view() == unstar(v.deep_view())` |
| off W1 `assert(v.deep_view().take(i + 1).drop_last() =~= v.deep_view().take(i as int));` | ✗ invariant maintained `w.deep_view() == unstar(v.deep_view().take(i as int))` |
| off W1 `assert(v.deep_view()[i as int] == c@);` | ✗ invariant maintained `w.deep_view() == unstar(v.deep_view().take(i as int))` |
| off W1 `assert(c@ =~= seq![b'*']);` | ✗ invariant maintained `w.deep_view() == unstar(v.deep_view().take(i as int))` |
| off W1 `assert(v.deep_view().take(v.len() as int) =~= v.deep_view());` | ✗ postcondition `w.deep_view() == unstar(v.deep_view())` |

**W2 · R6 + R5 + R4:** a nesting limit, as a JSON parser's maximum depth: `true` exactly when
some prefix of the bytes nests deeper than 8. A running `h` tracks `nest` of the part read, and the
restated `v.len() <= 1000` keeps `h - 1` inside `i64`. "Every prefix so far is within the limit"
gives the negated `exists` at the end. At `return true` the witness is `v@.take(i + 1)`, which
the R4 step mentions.

| Experiment | Verifier |
|---|---|
| off W2 `v.len() <= 1000,` | ✗ overflow `h = h - 1;` · ✘ `-9223372036854775808 <= h - 1` |
| off W2 `forall\|k: int\| 0 <= k <= i ==> nest(#[trigger] v@.take(k)) <= 8,` | ✗ postcondition `b <==> exists\|k: int\| 0 <= k <= v.len() && nest(#[trigger] v@.take(k)) > 8` |
| off W2 `assert(v@.take(i + 1).drop_last() =~= v@.take(i as int));` | ✗ postcondition `b <==> exists\|k: int\| 0 <= k <= v.len() && nest(#[trigger] v@.take(k)) > 8` · ✗ invariant maintained `h == nest(v@.take(i as int))` |
| probe `assert(nest(v@.take(i + 1)) > 8);` | ✓ known |

The exercise combines the two: W1's stack-building loop, with `..` popping instead of a word
being dropped, and W2's "every prefix so far" invariant, with `depth >= 0` in place of
`nest <= 8`.

## Traps

- **`deep_view()`, not `@`.** `p@` is a `Seq<Vec<u8>>` of exec values; the spec compares
  `Seq<Seq<u8>>`s, and an entry of the deep view equals `p[i]@` only element by element (R2).
- **The fold peels off the last component.** Without R4 and R2 in the body, the fold, length and
  depth invariants are all "not satisfied at end of loop body", although they are true. At the
  default Verus shows only the fold invariant and the first ensures, then `note: while loop: not
  all errors may have been reported`; `--multiple-errors 20` lists the other two.
- **Compare against the literal.** `c.len() == 2 && c[0] == b'.' && c[1] == b'.'` does not make
  `is_dotdot(c@)` known; `assert(c@ =~= seq![b'.', b'.']);` does (R1).
- **`..` on an empty stack is the escape.** Return `None` there, before `pop`: `pop` on an empty
  Vec returns `None` silently and the stack stays empty, which is the RESOLVE_IN_ROOT clamp, not
  RESOLVE_BENEATH.
- **Both `None` directions matter.** `None` only at an escaping `..` (the `exists` has a witness);
  `Some` only when every prefix stayed at depth `>= 0` (R5's invariant). A checker that tests only
  the final depth accepts `../a`, whose final depth is 0.
- **`wf_path` is forgotten inside the loop** (R6). `is_normal` also asks for no `/` and no 0 byte,
  and only `wf_path` gives that. Without it a pushed component is not known to be normal, and the
  canonical invariant fails.
- **Push a clone.** `st.push(c.clone())`: `c` is borrowed from `p`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `c@` is a literal, after exec tests | `assert(c@ =~= seq![b'.', b'.']);` | R1 |
| entry `i` of a deep view is `p[i]@` | `assert(p.deep_view()[i as int] == c@);` | R2 |
| the stack after a push | `let ghost before = st.deep_view(); st.push(c.clone()); assert(st.deep_view() =~= before.push(c@));` | R3 |
| the stack after a pop | `st.pop(); assert(st.deep_view() =~= before.drop_last());` | R3 |
| unfold a last-element fold on a prefix | `assert(s.take(i + 1).drop_last() =~= s.take(i as int));` | R4 |
| `ensures b <==> exists k …` from a loop | `invariant forall\|k: int\| 0 <= k <= i ==> !P(k)` | R5 |
| a `requires` fact inside the loop | restate it in the invariant | R6 |
| the whole sequence after the loop | `assert(s.take(s.len() as int) =~= s);` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
