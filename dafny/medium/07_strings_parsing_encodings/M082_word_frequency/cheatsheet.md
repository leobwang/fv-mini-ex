# M082 · Word frequency: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices `s[..k]`, maps `map<K, V>` with membership `k in m`, lookup `m[k]` and update `m[k := v]`
(E015). **New here:** what a map update keeps and what it changes, an invariant on a map's key set,
unfolding a recursive count for every key at once, and a companion invariant for the zero case.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M082` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that mirrors it (R2), or the step after the loop that turns `words[..\|words\|]` into `words` (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | the extensionality step in the body (R3), or a stronger invariant such as the zero case (R4) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start value (`map[]`), or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| element might not be in domain | `m[k]` with `k in m` not known there | read `m[k]` only in a branch `if k in m` (R1) |

---

## Part 1 · `Frequencies`

Statement: `Count(s, w)` is the number of times the word `w` occurs in the sequence `s` (it peels
off the last word). Return a map `m` whose keys are exactly the words of `words`, with `m[w]` equal
to `Count(words, w)` for each of them.

### Updating the map

**R1 · `r := m[k := v]`** changes the **context**: afterwards `k in r` and `r[k] == v`, and every
other key keeps both its membership and its value. If `k` was not a key of `m`, it is one now; so
"every key of `r` is a key of `m`" is no longer known. Reading `m[k]` needs `k in m` to be known
there ("element might not be in domain"), so a bump `m[k := m[k] + 1]` belongs in a branch
`if k in m`, and the other branch stores a start value. Placeholders: `m r: map<int, int>`,
`k: int`, the value `5`.

| Experiment | Verifier |
|---|---|
| probe `var bad := m[k];` | ✗ unknown |
| off R1 `r := m[k := 5];` | ✗ postcondition `ensures k in r && r[k] == 5` |
| probe `assert r.Keys == m.Keys + {k};` | ✓ known |
| probe `assert forall j :: j in r ==> j in m;` | ✗ unknown |

### The loop invariants

**R2 · `invariant forall x :: x in t <==> x in s[..i]`** changes the **goal list**: the loop's
three goals are to prove it at `i = 0`, to prove that one pass of the body keeps it (from `i` to
`i + 1`), and to prove the code after the loop from it at `i = |s|`. It tracks the map's **key
set**: the keys are exactly the elements scanned so far. At `i = 0` both sides are empty; adding
`s[i]` as a key turns the elements of `s[..i]` into those of `s[..i + 1]`, and the verifier sees
that by itself, because membership in a slice is by index. At `i = |s|` it is the key-set
postcondition. A second invariant of the form
`forall x :: x in t ==> t[x] == …` keeps the stored values right in the same way (W1).
Placeholders: `s: seq<int>`, `t: map<int, bool>`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall x :: x in t <==> x in s[..i]` | ✗ postcondition `ensures forall x :: x in t <==> x in s` |
| probe `assert forall x :: x in s[..i + 1] <==> x in s[..i] \|\| x == s[i];` | ✓ known |

**R3 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. A recursive function on
sequences (`Occ` in the guide, `Count` in the exercise) peels off the last element, so unfolding
`Occ(s[..k + 1], x)` needs "`s[..k + 1]` without its last element is `s[..k]`". The verifier does
not see that by itself. The assert makes it compare the two sequences element by element
(extensionality); afterwards `Occ(s[..k + 1], x)` unfolds to `Occ(s[..k], x)` plus the last
element's contribution, **for every `x` at once**, which is what a `forall` invariant over all keys
needs. Placeholders: `s: seq<int>`, `k: nat` with `k < |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures forall x :: Occ(s[..k + 1], x) == Occ(s[..k], x) + (if s[k] == x then 1 else 0)` |

**R4 · a companion invariant for the zero case** changes the **goal list**. "`x` does not occur in
`s`, so `Occ(s, x) == 0`" is true, but the verifier knows it only by induction on `s`, and it does
no induction inside a method. Instead of a lemma, carry the fact through the loop: at `i = 0` it is
trivial, and one pass keeps it (R3 unfolds `Occ` one element, and `s[i]` is not `x`). In the
exercise this is the fact a new key needs: it enters the map with count 1, so its count so far must
be known to be 0, and "it is not a key" (R2) alone does not say that. After the loop the invariant
speaks about `s[..|s|]`, and one more extensionality step makes that `s`. Placeholders:
`s: seq<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant x !in s[..i] ==> Occ(s[..i], x) == 0` | ✗ postcondition `ensures x !in s ==> Occ(s, x) == 0` |
| probe `assert x !in s[..\|s\|] ==> Occ(s[..\|s\|], x) == 0;` | ✓ known |
| probe `assert x !in s ==> Occ(s, x) == 0;` | ✗ unknown |
| off R4 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures x !in s ==> Occ(s, x) == 0` |

The two probes after the loop are the point of the last step: the verifier knows the invariant at
`i = |s|`, but `s[..|s|]` and `s` are different text to it until the extensionality step.

### Worked combination

**W1 · R1 + R2:** map each number of `s` to the index of its **first** occurrence. Invariant 1: the
keys are the numbers seen so far (R2). Invariant 2: every stored index is right, which is the
second postcondition with `|s|` replaced by `i`. Body: insert only when `s[i]` is new (R1); an old
key keeps its value, so invariant 2 survives. The insert branch knows `s[i] !in s[..i]` from
invariant 1, which is the "first" part.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall x :: x in f <==> x in s[..i]` | ✗ postcondition `ensures forall x :: x in f <==> x in s` · ✗ invariant maintained `invariant forall x :: x in f ==> f[x] < i && s[f[x]] == x && x !in s[..f[x]]` |
| off W1 `invariant forall x :: x in f ==> f[x] < i && s[f[x]] == x && x !in s[..f[x]]` | ✗ postcondition `ensures forall x :: x in f ==> f[x] < \|s\| && s[f[x]] == x && x !in s[..f[x]]` |
| probe `assert s[i] !in s[..i];` | ✓ known |

The first row shows why invariants come in groups: without the key-set invariant, the insert branch
no longer knows that `s[i]` is new, and the other invariant breaks too. The exercise has the same
shape with counts instead of indices, plus the zero case of R4 for the insert branch.

## Traps

- **A map lookup needs membership.** `m[x]` is an error unless `x in m` is known there. Bump inside
  `if x in m`, and store the start value in the `else` branch.
- **"Not a key" does not give "count 0".** The key-set invariant says a missing word has not been
  seen; turning that into `Count(words[..i], w) == 0` needs induction. Without the zero-case
  invariant (R4) the stored-counts invariant is "not maintained" at the insert, even though it is
  true.
- **The verifier does not unfold `Count(words[..i + 1], w)` by itself** (R3). Without the step, the
  stored-counts and zero-case invariants are "not maintained". The step has a second form that works
  as well: `assert words[..i + 1] == words[..i] + [words[i]];`; one of the two is enough.
- **`words[..|words|]` is not `words` to the verifier** until the extensionality step after the
  loop. Without it the counts postcondition fails, while the key-set postcondition still holds
  (membership in a slice is by index).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| store a value under a key | `m := m[x := v];` (x becomes a key; other keys unchanged) | R1 |
| bump an existing key, or insert a new one | `if x in m { m := m[x := m[x] + 1]; } else { m := m[x := 1]; }` | R1 |
| the keys are exactly the scanned elements | `invariant forall w :: w in m <==> w in s[..i]` | R2 |
| every stored value is right | `invariant forall w :: w in m ==> m[w] == F(s[..i], w)` | R2, W1 |
| unfold a last-element recursive function one step, for all keys | `assert s[..i + 1][..i] == s[..i];`, first in the loop body | R3 |
| a fact that would need induction, for keys not stored yet | a companion invariant `forall w :: w !in m ==> …` | R4 |
| turn `s[..\|s\|]` into `s` after the loop | `assert s[..\|s\|] == s;` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
