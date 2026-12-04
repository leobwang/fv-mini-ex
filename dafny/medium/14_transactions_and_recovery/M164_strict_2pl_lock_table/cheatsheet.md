# M164 · Strict 2PL lock table: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `if` statements and early `return`,
datatypes with destructors, maps `m[x]` and `x in m`, sets and `A - {x}`, `forall`/`exists` in
specifications, ghost predicates (E118 has the lock modes S and X).
**New here:** a map update `m[x := v]` read through an observer function, a forall statement
that proves a ghost predicate about a new map, mentioning the terms a two-variable `forall` fact
needs, a witness for a refuted `forall`, and `var w :| w in A;` to name a member of a non-empty
set.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M164` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `ensures granted <==> CompatibleReq(…)`), at a `return lt, false` | the request is denied, but the verifier does not see which transaction breaks `CompatibleReq` | assert the broken instance at the blocker (R4), or name one with `:\|` first (R5) |
| the same, reported at the method's opening brace | the path that runs to the end of the body (the grant) does not know `CompatibleReq`, or `Valid(lt')` | a forall statement that proves it (R2) |
| Related location: this proposition could not be proved, on the body of `Valid` | the failing goal is `Valid` of the new table, a forall over every pair of transactions and every key | a forall statement (R2) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for the arbitrary `u, w, j` | mention the facts of `lt` at those terms (R3), or the set fact that rules the case out |
| assertion might not hold | the asserted fact is not known there: often an earlier mention is missing (`Valid(lt)` needs `HeldMode(lt, u, j)` too) | the assert about `u` before the one about `w` (R3) |
| element might not be in domain | a map lookup `lt.sh[k]` where `k in lt.sh` is not known | guard it: `if k in lt.sh then lt.sh[k] else {}` (R1) |
| a call to a ghost predicate is allowed only in specification contexts | compiled code calls `Valid` or `CompatibleReq` (rejected before verification) | compute the answer from `lt.ex` and `lt.sh`; the ghost predicates belong in the proof |

One `ensures` is reported on **one failing path at a time**. With every assert and forall
statement removed, `Acquire` shows 2 errors: `Valid(lt')` at the opening brace, and
`granted <==> CompatibleReq` at the SECOND `return lt, false` only, although the first return
fails it too. Without the step-1 and step-2 asserts, only the second return is reported; without
the step-1 assert and the step-3 forall statement, only the opening brace. Fixing one path can
then make the same error appear at another: that is the next missing step, not a new bug.

---

## Part 1 · `Acquire`

The domain. A database runs many transactions at once. Before a transaction reads a key it takes
a shared lock (S) on it, and before it writes, an exclusive lock (X). Many transactions may share
S on a key; X excludes everyone else. A lock that cannot be granted makes the requester wait.
**Two-phase locking** (2PL) is a rule the transactions follow: a transaction never takes a lock
after releasing one. 2PL gives conflict-serializability (H097). **Strict** 2PL also keeps every
lock until the transaction commits or aborts, and then releases them all at once; strictness adds
no dirty reads (M165, where that release is `ReleaseAll`). Both are about the order in which
transactions lock and unlock, so this exercise states neither: it is the lock table those
problems re-declare. Grant or deny one request, and keep the table valid.

Statement: `LockTable(sh, ex)` maps each key `k` to `sh[k]`, the set of S holders, and to
`ex[k]`, the X holder; a key missing from a map has none. `HeldMode(lt, u, k)` is the only way the
spec looks at the table: `Some(X)`, `Some(S)` or `None`. `Valid(lt)`: an X holder is alone on its
key. `CompatibleReq(lt, t, k, m)`: if another transaction holds `k`, every such holder holds S and
`m == S`; with no other holder any request is compatible, so `t` upgrades S to X only as the
sole holder.
`Acquire` returns `granted` exactly when the request is compatible, and the new table differs from
the old one only in what `t` holds on `k`, which becomes `Upgrade(HeldMode(lt, t, k), m)`: X if
`t` held X, else `m`. `Valid` and `CompatibleReq` quantify over every transaction id, so they are
ghost, and the code decides with what it can see: `lt.ex[k]` and `lt.sh[k] - {t}`.

### Building the new table

**R1 · `m[x := v]`** changes the **context**: `x` is in the new map with value `v`, and every
other entry keeps its membership and value. Read through an observer function (`In` in the guide,
`HeldMode` in the exercise), that is an `ensures` "changed at one point, the same everywhere
else", known with no step. Reading `m[x]` adds the goal `x in m`, so growing a set stored in a map
starts from `{}` when the entry is absent. Placeholders: `room: map<nat, set<nat>>` (the people
in each meeting room), `In(room, p, r)`; the exercise updates `lt.ex[k := t]` or
`lt.sh[k := … + {t}]`.

| Experiment | Verifier |
|---|---|
| probe `var bad := room[r] + {p};` | ✗ unknown (element might not be in domain) |
| probe `assert In(room', p, r);` | ✓ known |

### Proving a ghost predicate about the new table

**R2 · `forall x, y | A(x, y) ensures B(x, y) { … }`** (a forall statement) changes the
**context**: the body proves `B` for one arbitrary pair with `A`, and afterwards
`forall x, y :: A(x, y) ==> B(x, y)` is known. The verifier does not prove a ghost predicate
quantified over every id, such as `Valid(lt')` or `CompatibleReq(lt, t, k, m)`, by itself; the
forall statement with the predicate's body as `|` and `ensures` does. In the body, the step is the
fact the old map gives at that pair. Placeholders: `desk: map<nat, nat>` (each person's desk),
`DeskOf(desk, p)`, `Private(desk)` (no two people share a desk), `desk' := desk - {p}`.

| Experiment | Verifier |
|---|---|
| probe `assert Private(desk');` | ✗ unknown |
| off R2 `assert DeskOf(desk, b) != DeskOf(desk, a);` | ✗ forall postcondition `ensures DeskOf(desk', b) != DeskOf(desk', a)` |

The probe sits before the forall statement: there, `Private(desk')` is not known.

**R3 · mentioning the terms a known `forall` needs** changes the **context**. A fact
`forall p, q :: …` (from a `requires` such as `Private(desk)` or `Valid(lt)`) is used only at terms
already in the proof, and it needs both `DeskOf(desk, p)` and `DeskOf(desk, q)`. One assert per
term puts them in; with only one of them the fact is not used. In the exercise the terms are
`HeldMode(lt, u, j)` and `HeldMode(lt, w, j)`: assert u's `Some(X)`, then w's `None`. Placeholders:
`desk`, two different people `p`, `q` with desks.

| Experiment | Verifier |
|---|---|
| off R3 `assert DeskOf(desk, p) == Yes(desk[p]);` | ✗ postcondition `ensures desk[p] != desk[q]` |
| off R3 `assert DeskOf(desk, q) == Yes(desk[q]);` | ✗ postcondition `ensures desk[p] != desk[q]` |

### Denying a request: naming the blocker

**R4 · an assert at a known term (a witness)** changes the **context**. The goal `!Private(desk)`
is "some pair breaks the forall", an `exists` goal, and the verifier never invents the pair: it
tries only terms already in the proof. Asserting the broken instance at `p`, `q` supplies them.
A denial in the exercise has the goal `!CompatibleReq(lt, t, k, m)`; when another transaction
holds X, the blocker is the term `lt.ex[k]`. Placeholders: `desk`, `p != q` at the same desk.

| Experiment | Verifier |
|---|---|
| off R4 `assert DeskOf(desk, q) == DeskOf(desk, p);` | ✗ postcondition `ensures !Private(desk)` |

**R5 · `var w :| w in A;`** (assign such that) changes the **context**: for a set `A` known to be
non-empty it names one member `w`, and afterwards only `w in A` is known about it. That is the
witness when no term names one: the S holders other than `t` are a set, and none of them is a
variable until `:|` picks one. Then assert the broken instance at `w` (R4). Placeholders: `room`,
`OnlyMe(room, r, p)` (everyone in room `r` is `p`), `A = room[r] - {p}`.

| Experiment | Verifier |
|---|---|
| probe `assert exists w :: w in room[r] - {p};` | ✓ known |
| probe `assert w != p;` | ✓ known |
| off R5 `assert In(room, w, r);` | ✗ postcondition `ensures !OnlyMe(room, r, p)` |

The first probe is why `:|` is allowed there: a non-empty set gives the `exists` by itself. The
missing piece is only the term.

### Worked combinations

**W1 · R5 + R2:** compiled code deciding a ghost predicate, `ok <==> OnlyMe(room, r, p)`, the shape
of `granted <==> CompatibleReq(…)`. The code tests a set it can compute, the others in the room.
Answering `false`, name a member (R5). Answering `true`, prove the forall with a forall statement
(R2) whose body says why `q` is `p`: `q` is not among the others.

| Experiment | Verifier |
|---|---|
| off W1 `assert In(room, w, r);` | ✗ postcondition `ensures ok <==> OnlyMe(room, r, p)` |
| off W1 `assert q !in others;` | ✗ forall postcondition `ensures q == p` |

**W2 · R1 + R2 + R3:** `Private` survives seating `p` at a free desk `d`, the shape of
`Valid(lt')` after a grant. The forall statement splits on whether the pair involves the changed
point. Away from it both sit where they sat: the old fact at both of them (R3). At it, the other
person was not at the free desk (the `requires`, at that person). In the exercise the split is on
`j != k`, and on `k` with `m == X` the other transaction is not in `others`.

| Experiment | Verifier |
|---|---|
| off W2 `assert DeskOf(desk, b) != DeskOf(desk, a);` | ✗ forall postcondition `ensures DeskOf(desk', b) != DeskOf(desk', a)` |
| off W2 `assert DeskOf(desk, b) != Yes(d);` | ✗ forall postcondition `ensures DeskOf(desk', b) != DeskOf(desk', a)` |
| off W2 `assert DeskOf(desk, a) != Yes(d);` | ✗ forall postcondition `ensures DeskOf(desk', b) != DeskOf(desk', a)` |

`Acquire` has three exits: denied by an X holder (R4), denied by S holders (W1's first half),
granted (W1's second half, then W2 for `Valid(lt')`).

## Traps

- **`Valid` and `CompatibleReq` are ghost.** `granted := CompatibleReq(lt, t, k, m);` is rejected
  before verification ("a call to a ghost predicate is allowed only in specification contexts"),
  and `granted :| granted == CompatibleReq(lt, t, k, m);` gives "non-ghost variable cannot be
  assigned a value that depends on a ghost". Decide from `lt.ex` and `lt.sh`.
- **A transaction never waits for itself.** Test `lt.sh[k] - {t}`, not `lt.sh[k]`: with the
  whole set, a sole S holder asking for X is denied, and the second `return lt, false` fails
  `ensures granted <==> CompatibleReq`.
- **Guard every map lookup.** `lt.sh[k := lt.sh[k] + {t}]` fails with "element might not be in
  domain" when `k` has no S holders yet; start from `{}` (R1).
- **The verifier never invents a witness.** Each denial needs the blocker as a term: `lt.ex[k]`
  for an X holder (R4), a `:|`-named member of the others for S holders (R5).
- **`Valid(lt)` is used only at both terms.** In the forall body, assert `HeldMode(lt, u, j)` first:
  without it the assert about `w` itself fails ("assertion might not hold").
- **Proof steps are not code.** The forall statements and asserts only help the verifier; with
  all of them removed the code is still correct, and two postcondition errors are reported. That
  is the exercise, not a sign that the code is wrong.
- **A fixed error can reappear at another return.** Dafny reports each `ensures` on one failing
  path at a time, so with several steps missing the first denial shows no error. After you fix
  the second return, the same error moves to the first one: step 1 (R4) is not redundant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change one entry of a map | `lt.ex[k := t]` | R1 |
| grow a set stored in a map | `lt.sh[k := (if k in lt.sh then lt.sh[k] else {}) + {t}]` | R1 |
| prove a ghost forall about a new map | `forall u, w, j \| A(u, w, j) ensures B(u, w, j) { … }` | R2 |
| use a two-variable forall fact | assert the fact's terms at both: `assert HeldMode(lt, u, j) == …;` then `w`'s | R3 |
| refute a forall at a known term | `assert` its broken instance at that term | R4 |
| name a member of a non-empty set | `var w :\| w in A;` then assert at `w` | R5 |
| compiled test == ghost predicate | false: name a witness; true: a forall statement | W1 |
| a data invariant survives an update | forall statement, split on the changed point | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
