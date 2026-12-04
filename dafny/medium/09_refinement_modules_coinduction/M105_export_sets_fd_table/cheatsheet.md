# M105 · Opaque handles with named export sets: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1's step is a
line of `Gauge`'s export set). Toggle its step and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M104 (modules, `export provides`/`reveals`, `import X = A`, calling an exported lemma)
and Dafny basics: datatypes, functions, lemmas, `requires`/`ensures`. **New here:** several **named**
export sets in one module, choosing one with `` import X = A`E ``, a datatype exported opaquely
(`provides T`) or in full (`reveals T`), a hidden predicate passed from lemma to lemma as a token,
and functions that return a pair.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M105` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | in FdTable: a body does not meet a frozen lemma's `ensures`; in Shell: no lemma call supplied that fact | in FdTable: fix the body the related location mentions; in Shell: call the exported lemma (R2) |
| a precondition for this call could not be proved (related location: `requires Valid(t)`) | the call needs the token `Valid` at that argument, and nothing gave it (R3) | call the lemma whose `ensures` gives it first: `InitSpec`, or `OpenSpec` at the table before |
| Related location: this proposition could not be proved | points into the body of `Valid` or `IsOpen` at the part that fails | change that body |
| member 'next' has not been imported in this scope and cannot be accessed here | a field of an opaque type (resolution error, before verification) | in Shell, talk about tables only through `F.IsOpen` and the lemmas |
| name of datatype (Table) is used as a function | `F.Table(…)` through an export set that only provides `Table`: the constructor is not exported | the same: no constructors in Shell |
| no default export set declared in module: FdTable | `import F = FdTable` without a set name, in a module that has only named sets | name the set: `` import F = FdTable`Public `` |
| This export set is not consistent: Debug (with "unresolved identifier: Below") | a revealed body (all five are revealed by `Debug`) calls a name that `Debug` does not export | write the body without helpers |

---

## Part 1 · `Valid`

Statement: `Valid(t)` is the table's invariant. It must be strong enough that the fd `Open` hands
out is not open yet; `Fsck.ValidBoundsOpen` states the property it must give, on the fields: every
open fd is below `t.next`. Export set `Debug` reveals this body to `Fsck`; export set `Public` only
provides it, so `Shell` sees a name and nothing else.

### A named export set that reveals

**R1 · `export Inspect … reveals G, Ok` with `` import I = Gauge`Inspect ``** changes the **context**
of that client. A module can declare several export sets, each with its own name and its own
`provides`/`reveals` lists, and the backtick in the import picks one. In `Inspect` the datatype `G`
is revealed (its constructor and fields can be written: `I.G(2, 5)`, `g.val`) and so is `Ok`'s body.
A name that is only provided (`Val`) keeps its body hidden even here. The step is the line
`reveals Ok` in `Gauge`: without it `Ok` is only provided. Placeholders: `Gauge` with
`G(val: nat, cap: nat)`, `Ok(g) = g.val <= g.cap`, `Val(g) = g.val`.

| Experiment | Verifier |
|---|---|
| off R1 `reveals Ok` | ✗ postcondition `ensures g.val <= g.cap` |
| probe `assert I.Ok(I.G(2, 5));` | ✓ known |
| probe `assert I.Val(g) == g.val;` | ✗ unknown |

In the exercise `Debug` is `Inspect`, but it reveals all five bodies and the datatype. So `Fsck`'s
three lemmas `{}` read the fields and pin the representation: `Valid` gives "every open fd is below
`next`", `IsOpen` is membership in `open`, and `next` is a counter that starts at `3`, is the fd
`Open` hands out, moves up by one per `Open`, and is left alone by `Close`.

### A named export set that hides everything

**R2 · `` import A = Gauge`Api ``, where `Api` provides the datatype `G`** changes the **context**:
`A.G` is an **opaque type**. Values of it can be declared, passed and compared with `==`, but there
is no constructor, no field and no `match`, and every body is hidden. The verifier still knows that a
function gives equal results on equal arguments (`A.Zero(cap)` and `A.Zero(cap + 0)`), but not that
different arguments give different results. Every other fact comes from an exported lemma.
Placeholders: `ZeroOk(cap)` (`Ok(Zero(cap)) && Val(Zero(cap)) == 0`).

| Experiment | Verifier |
|---|---|
| probe `assert A.Val(A.Zero(cap)) == 0;` | ✗ unknown |
| probe `assert A.Zero(cap) == A.Zero(cap + 0);` | ✓ known |
| probe `assert A.Zero(3) != A.Zero(4);` | ✗ unknown |
| off R2 `A.ZeroOk(cap);` | ✗ postcondition `ensures A.Val(A.Zero(cap)) == 0` |

In the exercise `Public` is `Api`: `Shell` sees `F.Table`, `F.Valid`, `F.Open`, … as names with
signatures, plus the three lemmas.

## Part 2 · `IsOpen`

Statement: `IsOpen(t, fd)` tells whether `fd` is open; `Fsck.IsOpenReadsSet` says what that means
on the fields. `Debug` reveals it (R1), so `Fsck` can unfold it; `Shell` cannot (R2). Nothing new to
learn here.

## Part 3 · `Init`

Statement: a new process has `0`, `1` and `2` open (stdin, stdout, stderr), and the next fd to hand
out is `3` (`Fsck.NextIsCounter`). Inside `FdTable` every body is visible, so `InitSpec`'s `{}` is
checked directly against this body; in `Shell`, only `InitSpec`'s `ensures` is known about `Init()`
(R2).

## Part 4 · `Open`

Statement: return the pair (new table, new fd). `OpenSpec` says how the open set changes and
`Fsck.NextIsCounter` which fd is handed out and where `next` goes. Because `next` only grows, a
closed fd is never handed out again. (POSIX `open()` does the opposite: it returns the lowest fd
that is not open, so a closed fd comes back. This model is the simpler, never-reuse variant.)

### Functions that return a pair

**R4 · a pair result and `requires (g1, moved) == A.Tick(g)`** change the **context**. A function
can return a pair `(G, bool)`; its parts are `p.0` and `p.1`. An equation between pairs gives the
equations between their parts, so the verifier knows `g1 == A.Tick(g).0` and
`moved == A.Tick(g).1`, and a lemma whose `ensures` mentions `A.Tick(g).0` speaks about `g1`. The
call must be at `g`, the argument of the `Tick`, not at `g1`. Placeholders: `Tick(g): (G, bool)`,
and `TickOk(g)` (`requires Ok(g)`, `ensures Ok(Tick(g).0)` and
`Val(Tick(g).0) == if Tick(g).1 then Val(g) + 1 else Val(g)`).

| Experiment | Verifier |
|---|---|
| probe `assert g1 == A.Tick(g).0;` | ✓ known |
| probe `assert moved ==> A.Val(g1) == A.Val(g) + 1;` | ✗ unknown |
| off R4 `A.TickOk(g);` | ✗ postcondition `ensures moved ==> A.Val(g1) == A.Val(g) + 1` |

## Part 5 · `Close`

Statement: `fd` leaves the open set (`CloseSpec`); `next` does not change (`Fsck.NextIsCounter`).
Closing an fd that is not open changes nothing (`CloseSpec` has no `requires` about `fd`).

## Part 6 · `TwoFiles` (in `Shell`)

Statement: a shell starts from `F.Init()`, opens a file (table `t1`, fd `a`), opens another (table
`t2`, fd `b`), then closes `a`. Prove: neither fd is stdin, stdout or stderr (`2 < a && 2 < b`), the
two are different, and `b` is still open after `a` is closed. `Shell` imports `Public` (R2), so every
fact comes from `F.InitSpec`, `F.OpenSpec` and `F.CloseSpec`.

### A hidden predicate is a token

**R3 · a provided predicate in a lemma's `requires`** changes the **goal list** of every call: the
caller must prove `A.Ok(g)` at the argument. With `Ok`'s body hidden, the only way is an earlier
lemma whose `ensures` gives it. So `Ok` works like a token, handed from one lemma call to the next:
`ZeroOk` gives `Ok(Zero(3))`, which `TickOk(Zero(3))` needs. Placeholders: `ZeroOk`, `TickOk` as in
R2 and R4.

| Experiment | Verifier |
|---|---|
| off R3 `A.ZeroOk(3);` | ✗ precondition `A.TickOk(A.Zero(3));` |

### Worked combination

**W1 · R2 + R3 + R4:** two `Tick`s from a fresh gauge with cap 5; the `requires` name the two
pairs. The token `Ok` runs `ZeroOk(5)` → `TickOk(A.Zero(5))` → `TickOk(g1)`: each call is at the
gauge the `Tick` started from, and each also says how `Val` moved. Remove one of the first two
calls and the next call's `requires` fails, together with a postcondition.

| Experiment | Verifier |
|---|---|
| off W1 `A.ZeroOk(5);` | ✗ precondition `A.TickOk(A.Zero(5));` · ✗ postcondition `ensures A.Val(g2) <= 2` |
| off W1 `A.TickOk(A.Zero(5));` | ✗ precondition `A.TickOk(g1);` · ✗ postcondition `ensures A.Val(g2) <= 2` |
| off W1 `A.TickOk(g1);` | ✗ postcondition `ensures A.Ok(g2)` · ✗ postcondition `ensures A.Val(g2) <= 2` |

`TwoFiles` has W1's shape on the descriptor table, plus one more step for the `Close` in the goal.
Working out which exported lemma plays which role, and at which table each call goes, is the
exercise. Once the calls are right, the verifier combines their `ensures` by itself: no `assert`
is needed.

## Traps

- **The export lines are frozen, and so are the six lemmas with `{}` bodies** (three in `FdTable`,
  three in `Fsck`). They are the tests of your five bodies: a correct definition makes each `{}`
  verify. If one fails, change the body the related location points into, not the lemma.
- **`Fsck` pins the representation.** The `FdTable` lemmas speak only through `IsOpen` and `Valid`,
  so on their own they would accept a table whose `open` field holds the closed fds, or an `Open`
  that reuses the lowest free fd as POSIX does. `Fsck` reads the fields and rules both out.
- **Revealed bodies must be self-contained.** `Debug` reveals all five bodies, so they may only call
  names `Debug` also exports. A helper predicate inside `Valid` makes the whole file fail to
  resolve: "This export set is not consistent: Debug". Write the `forall` inline.
- **In `Shell` the table is a black box** (R2). `t1.next` ("member 'next' has not been imported"),
  `F.Table({}, 0)` ("name of datatype (Table) is used as a function") and `match t1` are resolution
  errors. `reveal F.Open();` is accepted but changes nothing: `Open` is not an `opaque` function, its
  body is simply not exported.
- **Call each lemma at the table the step started from.** `OpenSpec(t1)` is about `F.Open(t1)`, the
  second open, not about the first. `OpenSpec(t2)` would need `Valid(t2)` and say nothing about
  `t1` (R4).
- **A missing token shows up as a precondition error at the next call** (R3), not at the line you
  forgot. A failed `requires` is then assumed, so fix the first error first.
- **Importing both sets into `Shell` (`` FdTable`{Public, Debug} ``), or adding your own export
  set, is not the exercise.** It verifies, but the point is to prove `TwoFiles` from what `Public`
  gives.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two views of one module | `export Api provides T, F, L` and `export Inspect reveals T, P provides F` | R1, R2 |
| a checking client that reads the fields | `` import D = A`Inspect `` with `reveals T`: `t.field` is allowed there | R1 |
| import one view | `` import X = A`Api `` | R1, R2 |
| an opaque type for clients | `provides T` (the datatype): no constructor, fields or `match` outside | R2 |
| a fully visible type and predicate | `reveals T, P` | R1 |
| a fact about a hidden function | call the exported lemma at the goal's arguments: `X.L(x);` | R2 |
| satisfy `requires X.Ok(g)` with `Ok` hidden | call first the lemma whose `ensures` gives `X.Ok(g)` | R3 |
| return two values from a function | `function F(t: T): (T, nat) { (t', n) }`, parts `F(t).0`, `F(t).1` | R4 |
| name the parts of a pair in a spec | `requires (t1, a) == X.F(t)` | R4 |
| a chain of states through hidden operations | one lemma call per step, each at the state the step started from | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
