# E121 · Adding a rule never removes access: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes, sequences and
concatenation `s + [v]`, sets, `exists`. **New here:** the Landlock model this topic uses (rights,
path-beneath rules, `Granted`, the sequence prefix test `<=`), membership in a set comprehension
with two bound variables, naming a witness with `:|`, the witness term for an index of `s + [v]`,
and proving a set inclusion member by member with a `forall` statement.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E121` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma the context does not give the `ensures`; for `A <= B` over comprehensions, the verifier never proves it by itself | a `forall` statement (R4) that proves it member by member |
| possible violation of postcondition of forall statement | the body of the `forall` statement does not prove its `ensures` for the arbitrary member | a witness for the membership: name the index (R3) and write the term at that index (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` behind a `:\|` is not known: its predicate is not what the membership gives | copy the comprehension's range with the member put in (R3) |
| index out of range | `rules[i]` with `0 <= i < \|rules\|` not known | put the bound first in the `:\|` predicate |

---

## Part 1 · `AddRuleWidens`

Statement: **Landlock** is the Linux sandboxing interface in which a process restricts its own
access to files. This topic models ABI v1, four of its thirteen filesystem rights
(`Execute`, `WriteFile`, `ReadFile`, `ReadDir`: `LANDLOCK_ACCESS_FS_EXECUTE` and so on), and only
`LANDLOCK_RULE_PATH_BENEATH` rules. A **path** is a resolved absolute path as its list of
components: `["usr", "bin", "ls"]` is `/usr/bin/ls` and `[]` is `/` (the kernel has already resolved
`.`, `..` and symlinks). `Rule(parent, access)` grants every right in `access` on the directory
`parent` and on everything beneath it. On sequences, `p <= q` is Dafny's **prefix** test: `q` is
`p` followed by zero or more components, so `["usr"] <= ["usr", "bin"]` and `["usr"] <= ["usr"]`,
but not `["usr"] <= ["var"]`. `Granted(rules, path)` is the set of rights that some rule of the list
grants on `path`:

`set x, i | 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access :: x`

`AddRuleWidens` says that the list `rules + [r]` grants at least what `rules` granted. Inside one
ruleset the rules form an **allow-list**: each adds rights, none removes any. Restriction in
Landlock comes from stacking another ruleset (a layer) with `landlock_restrict_self`, which a later
problem models.

### Membership in a comprehension

**R1 · `set i | R(i) :: F(i)`** changes the **context**: `y in S` is known to mean
`exists i :: R(i) && F(i) == y`, in both directions. A membership in the requires gives the
`exists` (and with it every fact in `R`). To prove a membership, the verifier needs a witness
index whose term is already in the proof; it never invents one. A comprehension with two bound
variables, like `Granted` or the guide's `Visible`, works the same with a witness pair.
Placeholders: `Pos(s)`, the set of the positive numbers in `s`
(`set i | 0 <= i < |s| && s[i] > 0 :: s[i]`); `requires 0 <= k < |s| && s[k] > 0` and
`requires y in Pos(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert exists i :: 0 <= i < \|s\| && s[i] > 0 && s[i] == y;` | ✓ known |
| probe `assert s[k] in Pos(s);` | ✓ known |
| probe `assert s[k] in Pos(s + [7]);` | ✗ unknown |

The last probe is the gap: `k` is still a good index in `s + [7]`, but the term `(s + [7])[k]`
does not occur in the proof, so `k` is not tried.

### An old index of a longer list

**R2 · `assert (s + [v])[k] == s[k];`** changes the **context**. Appending keeps every old
element at its old index, and the verifier knows that rule, but it applies it only to a term
`(s + [v])[k]` that occurs in the proof. The assert writes that term (and is proved by that
rule), so `k` becomes a witness for a membership in a comprehension over `s + [v]`. Placeholders:
`requires 0 <= k < |s| && s[k] > 0`, `ensures s[k] in Pos(s + [v])`.

| Experiment | Verifier |
|---|---|
| off R2 `assert (s + [v])[k] == s[k];` | ✗ postcondition `ensures s[k] in Pos(s + [v])` |

### Naming the witness

**R3 · `var i :| P(i);`** (assign such that) changes the **context**. It first proves the goal
`exists i :: P(i)`; after a membership `y in Pos(s)` that `exists` is known (R1) when `P` is the
comprehension's range with `y` put in. Then `P(i)` is known and nothing else about `i`. With a
name you can write facts at `i` or call a lemma at `i`: the step calls R2's lemma there.
Placeholders: `requires y in Pos(s)`, `ensures y in Pos(s + [v])`.

| Experiment | Verifier |
|---|---|
| probe `assert y in Pos(s + [v]);` | ✗ unknown |
| off R3 `R2_append(s, v, i);` | ✗ postcondition `ensures y in Pos(s + [v])` |

The probe sits after the `:|`: naming the index alone does not prove the membership. The term at
the new list's index is still missing until R2's fact at `i`.

### Inclusion member by member

**R4 · `forall y | y in A ensures y in B { … }`** (a `forall` statement) changes the **goal**: the
inclusion `A <= B` becomes one goal, `y in B`, for an arbitrary `y` with `y in A` known, and the
body proves it. After the statement `forall y :: y in A ==> y in B` is known, which is `A <= B`.
The verifier proves no inclusion between comprehensions like these by itself. Placeholders:
`ensures Pos(s) <= Pos(s + [v])`.

| Experiment | Verifier |
|---|---|
| probe `assert y in Pos(s);` | ✓ known |
| off R4 `R3_witness(s, v, y);` | ✗ forall postcondition `forall y \| y in Pos(s) ensures y in Pos(s + [v]) {` |

Without the body's call the error moves from the lemma's `ensures` to the `forall`'s own
`ensures`: that per-member goal is what the body must prove.

### Worked combinations

**W1 · R4 + R3 + R2:** a `Box` is open or shut and holds a set of numbers; `Visible(bs)` is the
union of the items of the open boxes,
`set x, i | 0 <= i < |bs| && bs[i].open && x in bs[i].items :: x`, a comprehension with two bound
variables like `Granted`. Putting a box **in front** never hides an item:
`Visible(bs) <= Visible([b] + bs)`. Member by member (R4); name the open box `i` that shows `x`
(R3); in `[b] + bs` that box sits one place later, so the witness term is `([b] + bs)[i + 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert ([b] + bs)[i] == bs[i];` | ✗ unknown |
| off W1 `assert ([b] + bs)[i + 1] == bs[i];` | ✗ forall postcondition `forall x \| x in Visible(bs) ensures x in Visible([b] + bs) {` |

The probe fails because it is false: prepending shifts every old index by one. The exercise is W1
with `rules + [r]`, where nothing shifts.

## Traps

- **The verifier never invents a witness.** `x in Granted(rules + [r], path)` holds at the old
  index `i`, but without the term `(rules + [r])[i]` in the proof the `forall` statement's
  `ensures` is not proved (R2). The fact `(rules + [r])[i] == rules[i]` is easy for the verifier;
  writing the term is the step.
- **The `:|` predicate must carry every fact you need.** It gives you only what it says. Leave out
  `rules[i].parent <= path` and the index is no longer known to be a witness: the same "possible
  violation of postcondition of forall statement". Copy the comprehension's range with `x` in
  place of the bound variable.
- **The prefix test reads parent first.** `rules[i].parent <= path` says the path lies beneath the
  rule's directory. Written the other way round in the `:|` predicate, `path <= rules[i].parent`,
  it is no longer implied by the membership: "cannot establish the existence of LHS values that
  satisfy the such-that predicate". With the bound `0 <= i < |rules|` after the indexing instead of
  first: "index out of range".
- **Appending does not shift indices; prepending does.** In `rules + [r]` the old rule `i` is
  still at `i`. In `[r] + rules` it is at `i + 1` (W1).
- **No `{:induction false}` here.** The lemma is not inductive (no recursion), and its empty body
  already fails, so the spec needs no attribute.
- **Rules widen, layers narrow.** Inside one ruleset a new rule can only add rights. A process
  restricts itself by stacking a further ruleset (a layer), never by adding a rule.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here, a missing witness term.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the rights a ruleset grants on a path | `set x, i \| 0 <= i < \|rules\| && rules[i].parent <= path && x in rules[i].access :: x` | |
| `p` is a prefix of `q` (q is p or beneath it) | `p <= q` on sequences | |
| what `y in S` means for a comprehension `S` | `exists i :: R(i) && F(i) == y` (known by itself) | R1 |
| an old index of the appended list | `assert (s + [v])[k] == s[k];` | R2 |
| name the witness of a membership | `var i :\| 0 <= i < \|s\| && …;` (the range with the member put in) | R3 |
| prove `A <= B` | `forall y \| y in A ensures y in B { … }` | R4 |
| an old index after prepending | `assert ([b] + bs)[i + 1] == bs[i];` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
