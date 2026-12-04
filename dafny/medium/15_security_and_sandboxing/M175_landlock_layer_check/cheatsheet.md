# M175 · Landlock layer check: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, sets, datatypes, ghost functions (M020), and membership in a set
comprehension (E121). **New here:** building a set comprehension in a loop with an accumulation
invariant on the scanned part, the sequence prefix test `<=` in code, narrowing a request with
`*` before comparing it, and computing a set comparison in code so that the verifier sees the
spec's own fact.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M175` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant that carries the set built so far through the loop (R1); for the `ok` clause, narrow the request (R3) and compare with `<=` (R4) |
| this invariant could not be proved to be maintained by the loop | one pass of the body does not turn the invariant for `i` into the one for `i + 1` | the body adds a rule the comprehension does not count, or skips one it does: check the prefix test and its direction (R2) |
| assertion might not hold | the asserted fact is not known there | the test or step that would supply it |
| upper bound below lower bound or above length of sequence | a slice `s[..i]` in an invariant where `i <= \|s\|` is not known | use `for i := 0 to \|s\|`, which knows the bound; a `while` loop needs `invariant i <= \|s\|` |
| a call to a ghost function is allowed only in specification contexts | code calls `Granted` (or `LayerAllows`) | build the set in code; the ghost functions go in the invariant |

---

## Part 1 · `CheckLayer`

Statement: **Landlock** is the Linux interface in which a process restricts its own access to
files. This topic models ABI v1, four of its thirteen filesystem rights (`Execute`, `WriteFile`,
`ReadFile`, `ReadDir`: `LANDLOCK_ACCESS_FS_EXECUTE` and so on) and only
`LANDLOCK_RULE_PATH_BENEATH` rules. A **path** is a resolved absolute path as its list of
components: `["usr", "bin", "ls"]` is `/usr/bin/ls` and `[]` is `/`. On sequences `p <= q` is the
**prefix** test. `Rule(parent, access)` grants the rights in `access` on `parent` and on everything
beneath it, and `Granted(rules, path)` is the set of rights some rule grants on `path` (E121):

`set x, i | 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access :: x`

A **layer** is one ruleset, created by `landlock_create_ruleset` with the rights it **handles**
(`handled_access_fs`) and then filled with rules. A right the layer does not handle is not
restricted by it at all; a handled right is allowed on a path only when some rule grants it there.
So the layer allows a request `req` exactly when `req * l.handled <= Granted(l.rules, path)`
(`LayerAllows`), where `A * B` is the intersection and `A <= B` the subset test. `CheckLayer`
returns that verdict as `ok`, and in `denied` the set `req * l.handled - Granted(l.rules, path)`
(`A - B` is the difference): the rights the kernel refuses with `EACCES`. `Granted` and
`LayerAllows` are ghost, so the code builds the granted set itself, in one pass over the rules.

### The loop: building a comprehension

**R1 · an accumulation invariant `invariant t == Pos(s[..i])`** changes the **goal list**: the set
built so far is exactly the comprehension over the part already scanned. A comprehension over
indices does not depend on the order of the elements, so this "done" form is kept by the loop,
unlike the front fold of M172, where it fails. One pass adds index `i`, and the verifier sees
`Pos(s[..i + 1])` as `Pos(s[..i])` plus the contribution of `s[i]` by itself. After the loop
`s[..|s|]` is `s`, also by itself. The "done + remaining" form works too, but needs a union.
Placeholders: `s: seq<int>`, `Pos(s)` = the set of the positive numbers in `s`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant t == Pos(s[..i])` | ✗ postcondition `ensures t == Pos(s)` |
| probe `invariant t + Pos(s[i..]) == Pos(s)` | ✓ known |
| probe `assert Pos(s[..i + 1]) == Pos(s[..i]) + (if s[i] > 0 then {s[i]} else {});` | ✓ known |
| probe `assert s[..\|s\|] == s;` | ✓ known |

### Which rules count

**R2 · a prefix test in code `if p <= q { … }`** changes the **context**. On sequences `<=` is
compiled, so code may test it, and it means "`p` is a prefix of `q`": where the test has passed,
the verifier knows `|p| <= |q|` and `q[..|p|] == p`, and that `p` stays a prefix of any extension
of `q`. In `R2_prefix` the test is a guard that returns early, and past it `k := |p|` meets
`ensures 0 <= k <= |q|` only because of that context: turn the guard off and the same assignment
fails. The direction matters: `q <= p` is a different test, and it does not follow. Placeholders:
`p q: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `if !(p <= q) { return; }` | ✗ postcondition `ensures 0 <= k <= \|q\|` |
| probe `assert q[..k] == p;` | ✓ known |
| probe `assert \|p\| <= \|q\| && q[..\|p\|] == p;` | ✓ known |
| probe `assert p <= q + [7];` | ✓ known |
| probe `assert [] <= q;` | ✓ known |
| probe `assert q <= p;` | ✗ unknown |

The probes sit in `R2_probe`, under `requires p <= q`. In the exercise the rule's directory is the
prefix: `parent <= path` says the path lies beneath it.

### The verdict

**R3 · a narrowed inclusion `want * shelf <= have`** changes the **context**: every `x` that is in
both `want` and `shelf` is in `have`. Nothing is said about an `x` outside `shelf`. That is how
"a right the layer does not handle is always allowed" is written: the request is cut down to the
handled rights before it is compared. Placeholders: `want shelf have: set<Dev>`, where
`Dev = Net | Disk | Gpu`.

| Experiment | Verifier |
|---|---|
| off R3 `requires want * shelf <= have` | ✗ postcondition `ensures x in have` |
| probe `assert want <= have;` | ✗ unknown |
| probe `assert want * shelf - have == {};` | ✓ known |

**R4 · comparing sets in code, `ok := A <= B;` and `d := A - B;`**, changes the **context**: both
are compiled, and each gives the verifier exactly the fact a spec written with the same operator
states. `d == {}` has the same truth value as `A <= B`, but the verifier sees only one direction
by itself: from `A <= B` it gets `d == {}`, while from `d == {}` it learns nothing about a member
`x` until the term `x in d` occurs (the lemma `R4_member`). So decide `ok` with the comparison the
spec makes. Placeholders: `want have: set<Dev>`.

| Experiment | Verifier |
|---|---|
| probe `ok := missing == {};` | ✗ postcondition `ensures ok <==> want <= have` |
| probe `assert want <= have ==> missing == {};` | ✓ known |
| probe `assert missing == {} ==> want <= have;` | ✗ unknown |
| off R4 `assert x !in want - have;` | ✗ postcondition `ensures x in have` |

### Worked combinations

**W1 · R1 + R4:** a `Box` is open or shut and holds a set of devices; `Visible(bs)` is the union
of the items of the open boxes,
`set x, i | 0 <= i < |bs| && bs[i].open && x in bs[i].items :: x`, a comprehension with two bound
variables. Return `ok` exactly when every wanted device is visible, and in `missing` the wanted
devices that are not. One pass collects what the open boxes show into `v`, with the invariant
"`v` holds exactly what the boxes scanned so far show" (R1); a box counts only when it is open;
after the loop, `<=` gives `ok` and `-` gives `missing` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `invariant v == Visible(bs[..i])` | ✗ postcondition `ensures ok <==> want <= Visible(bs)` · ✗ postcondition `ensures missing == want - Visible(bs)` |

The exercise is W1 with the box's open flag replaced by the rule's prefix test (R2), and with the
request narrowed to the handled rights before the comparison (R3).

## Traps

- **The ghost functions stay in the specs.** `ok := req * l.handled <= Granted(l.rules, path);` is
  rejected before verification ("a call to a ghost function is allowed only in specification
  contexts"). Build the granted set in a loop; `Granted` belongs in the invariant.
- **No invariant, no result.** Without an invariant that names the set built so far, the loop
  forgets it, and both postconditions fail with "a postcondition could not be proved on this
  return path".
- **Every rule, or the prefix the wrong way round.** Adding the rights of a rule whose directory is
  not a prefix of the path, or testing `path <= parent` (the path above the rule's directory), adds
  rights the comprehension does not count: "this invariant could not be proved to be maintained by
  the loop".
- **Unhandled means allowed.** Comparing the whole request with the granted set fails on the `ok`
  postcondition as soon as a request may hold an unhandled right: a layer that does not handle
  `Execute` never blocks it, granted or not (R3).
- **`denied == {}` is the right answer, but not a proof.** Deciding `ok` by testing the set of
  denied rights for emptiness gives "a postcondition could not be proved on this return path" on
  the `ok` postcondition (R4): the verifier does not turn `denied == {}` into the inclusion. Compare
  with `<=` as the spec does.
- **A `while` loop needs the bound.** Written as `while i < |l.rules|`, an invariant that slices
  `l.rules[..i]` gives three errors: "upper bound below lower bound or above length of sequence"
  on the slice, and "a postcondition could not be proved on this return path" on both
  postconditions, because after the loop `i == |l.rules|` is not known, so the slice is not the
  whole sequence. All three go away when `invariant i <= |l.rules|` is added (Dafny infers
  `0 <= i` itself). `for i := 0 to |l.rules|` knows the bound by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the rights a ruleset grants on a path | `set x, i \| 0 <= i < \|rules\| && rules[i].parent <= path && x in rules[i].access :: x` | |
| a layer lets a request through | `req * l.handled <= Granted(l.rules, path)` (unhandled rights always pass) | R3 |
| build a comprehension over a sequence in one pass | `invariant t == F(s[..i])`, add item `i`'s contribution in the body | R1 |
| unfold the comprehension one index, or finish at `s[..\|s\|]` | nothing: both are known | R1 |
| `p` is a prefix of `q`, in code | `if p <= q { … }` (the prefix on the left) | R2 |
| rights the layer does not handle never count | intersect first: `req * l.handled` | R3 |
| a verdict the spec states as `A <= B` | `ok := A <= B;`, not `ok := A - B == {};` | R4 |
| use `A - B == {}` at a member `x` | `assert x !in A - B;` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
