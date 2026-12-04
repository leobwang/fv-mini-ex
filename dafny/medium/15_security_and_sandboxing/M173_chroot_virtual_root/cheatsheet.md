# M173 · A chroot jail is a virtual root: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences with `+` and slices, datatypes
and `match`, ghost functions, and left folds with the path model of M172 (`Seg`, `Step`,
`Resolve`). **New here:** a lemma call as the induction hypothesis of a hand-written induction
(`{:induction false}`), generalizing a fixed start into an arbitrary one, and the
sequence-equality assert that lets the verifier use an equality hidden inside a function's
argument.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M173` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma (or of the branch it points to, such as `if \|p\| > 0 {`) does not imply that `ensures` | the lemma call that supplies it (R1, R2), or an assert that lets it use an equality (R3, R4) |
| assertion might not hold | the asserted fact is not known there | the call or step that would supply it |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call whose arguments are not known to be smaller | `decreases \|p\|` on the lemma, and call it on `p[1..]` |

---

## Part 1 · `ChrootIsVirtualRoot`

Statement: for every jail directory `root` and every path `p` (a `seq<Seg>`), resolving `p` inside
the jail from `root` gives `root` followed by what `p` resolves to from the empty start `[]`; and,
as a consequence, `root` is a prefix (`<=`) of the result. All four functions are ghost and you
write only proofs: the lemma's body and any helper lemmas you add outside the spec.

**The path model** (M172): a directory is the list of names from the real root, `[]` being the root.
`Dot` stays, `Name(n)` appends `n`, `Up` drops the last name and at `[]` stays at `[]`.
`Step(cur, s)` does one `Seg`; `Resolve(cur, p)` does all of `p`, first `Seg` first. The jail
(chroot(2)) changes one case: `JailStep(root, cur, s)` is `Step(cur, s)`, except that `Up` at
`cur == root` stays at `root`. `Jail(root, cur, p)` is the same fold with `JailStep`. The lemma
says that, seen from inside, the jail is an ordinary filesystem whose root happens to be mounted at
`root`: a `".."` can climb to the jail root and no further.

### Induction on a fold

**R1 · a recursive lemma call `R1_nonneg(next, s[1..]);`** changes the **context**: it adds the
lemma's own `ensures` for the shorter sequence, the induction hypothesis. For a left fold, the
first argument must be the state **after** one item, because `Walk(x, s)` continues from there
(one unfolding of `Walk` is known by itself, as the first probe shows). `{:induction false}` turns
off Dafny's automatic induction, so the call is the only hypothesis and the step is visible.
`decreases |s|` with the call on `s[1..]` makes the recursion terminate. Placeholders: `x: int`
with `x >= 0`, `s: seq<int>`, `Walk` from M172 (an int fold clamped at 0).

| Experiment | Verifier |
|---|---|
| probe `assert Walk(x, s) == Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..]);` | ✓ known |
| off R1 `R1_nonneg(if x + s[0] < 0 then 0 else x + s[0], s[1..]);` | ✗ postcondition `ensures Walk(x, s) >= 0` |

**R2 · generalizing the start** changes the **goal**. A lemma about a fold from one fixed start
(`Walk(0, s)`) cannot recurse on itself: one item later the fold has moved off that start, so the
same lemma on `s[1..]` speaks about the wrong fold. Prove the claim for **every** start instead
(R1's `x`), then get the fixed one by calling the general lemma at that start. The general lemma
is the one that is proved by induction. Placeholders: `s: seq<int>`, the general lemma
`R1_nonneg`.

| Experiment | Verifier |
|---|---|
| off R2 `R1_nonneg(0, s);` | ✗ postcondition `ensures Walk(0, s) >= 0` |
| probe `assert Walk(0, s) == Walk(0, s[1..]);` | ✗ unknown |
| probe `assert Walk(0, s) == Walk(if s[0] < 0 then 0 else s[0], s[1..]);` | ✓ known |

The two probes are the reason for the generalization: `Walk(0, s)` continues as a fold from
`s[0]` (clamped), not from `0`.

### Sequence equalities

**R3 · a sequence-equality assert `assert Do(base + c, o) == base + Do(c, o);`** changes the
**context**. The verifier treats two sequences built in different ways as equal only after
comparing them element by element (extensionality), and it does that only for an equality it is
asked to prove: an `assert` or an `ensures`. When the equality is needed *inside another
function's argument* (here the first argument of `Replay`), nothing asks, so the outer equality
fails. Assert the inner one on its own. One assert about a whole `Op` covers every constructor at
once. The slice and prefix facts that go into it are known by themselves (the probes).
Placeholders: `base c: seq<int>` with `c` not empty, `o: Op`, `ops: seq<Op>`, `Do`/`Replay` from
M172 (an int stack replaying `Skip | Undo | Push(v)`).

| Experiment | Verifier |
|---|---|
| off R3 `assert Do(base + c, o) == base + Do(c, o);` | ✗ postcondition `ensures Replay(Do(base + c, o), ops) == Replay(base + Do(c, o), ops)` |
| probe `assert (base + c)[..\|base + c\| - 1] == base + c[..\|c\| - 1];` | ✓ known |
| probe `assert base <= base + c;` | ✓ known |

**R4 · `assert base + [] == base;`** changes the **context**. A general lemma about `base + c`,
called at `c = []`, speaks about `base + []`. Inside another function's argument the verifier does
not identify that with `base` until the equality is asserted (R3's rule again). Its length is known.
Placeholders: `base: seq<int>`, `ops: seq<Op>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|base + []\| == \|base\|;` | ✓ known |
| off R4 `assert base + [] == base;` | ✗ postcondition `ensures Replay(base + [], ops) == Replay(base, ops)` |

### Worked combinations

**W1 · R1 + R2:** `Above(b, x, s)` is `Walk` with the floor at `b` instead of `0`. Prove
`Above(b, b, s) == b + Walk(0, s)`: the walk floored at `b` and started at `b` is the walk
floored at `0` shifted up by `b`. Generalize the start (R2): from `b + x`, `Above` is `b` plus
`Walk` from `x`. Prove that by induction (R1), recursing on `s[1..]` with the level after one item.
Then call it at `x = 0`. On integers, `b + 0` is `b` and the one-step fact is arithmetic, so no
assert is needed.

| Experiment | Verifier |
|---|---|
| off W1 `W1_gen(b, if x + s[0] < 0 then 0 else x + s[0], s[1..]);` | ✗ postcondition `ensures Above(b, b + x, s) == b + Walk(x, s)` |
| off W1 `W1_gen(b, 0, s);` | ✗ postcondition `ensures Above(b, b, s) == b + Walk(0, s)` |
| probe `assert b + 0 == b;` | ✓ known |

The exercise is W1 with sequences in place of integers: `root + c` for `b + x`, the floor being
the jail root. That one change brings in R3 (the one-step fact is a sequence equality inside
`Jail`'s argument) and R4 (`root + []` at the start).

## Traps

- **Induction on the frozen lemma itself fails.** A body that calls `ChrootIsVirtualRoot(root,
  p[1..])` gives "a postcondition could not be proved on this return path": after one `Seg` the
  jail is no longer at `root`, so the call is about the wrong start (R2's probes).
- **The helper's recursive call must carry the state after one `Seg`.** Calling it with the old
  start on `p[1..]` gives the same postcondition error, at the helper's `if`.
- **An assert for only one constructor is not enough.** Asserting only the `Up` case's slice
  equation (under `if |c| > 0`, where its slices exist) leaves `Name` (where `(root + c) + [n]` must match `root + (c + [n])`) and the jail
  root case (`c` empty) without their equality: the postcondition error at the helper's `if`.
  Unguarded, the slice assert also fails by itself ("assertion might not hold" and "upper bound
  below lower bound or above length of sequence"), since `c` may be empty. Assert the one-step
  fact for the whole `Seg` (R3).
- **`root + []` is not `root` to the verifier** inside `Jail` or `Resolve`'s argument. Calling the
  helper at the empty start, with nothing else, leaves the frozen `ensures` unproved (R4).
- **A missing `decreases |p|`** on a recursive helper gives "cannot prove termination; try
  supplying a decreases clause" at the recursive call: by default Dafny compares the arguments
  in order, and the start argument can grow.
- **Automatic induction can hide a missing call.** Without `{:induction false}` Dafny tries an
  induction of its own, and on this helper (with `decreases |p|`) it succeeds once the one-step
  assert is there; without `decreases |p|` it does not, and the postcondition error returns. That
  is a valid proof, but write the call: it is the step that a different fold will need.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence in a lemma | `lemma {:induction false} L(x, s) … decreases \|s\| { if \|s\| > 0 { L(next, s[1..]); } }` | R1 |
| the induction hypothesis of a left fold | call the lemma on `s[1..]` with the state after `s[0]` | R1 |
| a fact about a fold from a fixed start | prove it for every start, then call that lemma at the fixed start | R2 |
| an equality of sequences inside another function's argument | assert the inner equality on its own: `assert A == B;` | R3 |
| a general lemma at `c = []` | `assert base + [] == base;` after the call | R4 |
| `base` is a prefix of `base + c` | nothing: `base <= base + c` is known | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
