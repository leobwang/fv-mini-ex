# M249 · Path concatenation and .. at the root: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, sequences, slices `s[1..]` and
concatenation `s + t`, datatypes and `match`, maps (`k in m`, `m[k]`); an induction on a sequence
by a recursive lemma call, as in E140. **New here:** `.` and `..` in the resolver, a `decreases`
clause you add to a lemma, extensionality asserts for an empty prefix and for the slice of a
concatenation, `match` inside a lemma to name a value for the induction hypothesis, and sequence
comprehensions `seq(k, f)`.

**The model.** `type Ino = nat` (an inode number), `type Name = string` (one path component), and
`const ROOT: Ino := 0` (the root directory). `datatype Option<T> = None | Some(v: T)`: Dafny's
standard library is not available here, so the problem defines its own. An inode is
`Dir(entries, parent)`, where `entries: map<Name, Ino>` maps each name in the directory to an
inode number and `parent: Ino` is the directory above, or `File(size)`. The file system is the
inode table `FS = map<Ino, Inode>`. A path is a `seq<Name>`, already split on `/` (so `../usr` is
`["..", "usr"]`). `Lookup(fs, d, n)` is one directory lookup. `Step(fs, d, n)` is one path
component: `"."` stays at `d`, `".."` goes to `fs[d].parent`, any other name is `Lookup`; all
three need `d` to be a directory of `fs`. `Walk(fs, cur, p)` is the whole path, defined by
recursion on the **first** name. `RootOK(fs)` is the root convention: the root is a directory and
its own parent, so `..` at the root stays at the root, as in Unix.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M249` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on the path that ends there (a branch of the `if`, a case of the `match`), the known facts do not give that `ensures` | the missing fact: an extensionality assert (R2, R3, R5) or the induction call (R1) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call does not shrink the default measure (the parameters in order) | `decreases` on the argument that shrinks, on the editable line of the header (R1) |
| destructor 'v' can only be applied to datatype values constructed by 'Some' | `.v` on an `Option` not known to be `Some` | `match` on it first and use the name in the `Some(c)` case (R4) |

---

## Part 1 · `WalkAppend`

Statement: walking `p + q` (the names of `p`, then those of `q`) from `cur` gives the same result
as walking `p` from `cur` and then `q` from the inode `p` ended at. If walking `p` fails, walking
`p + q` fails too. This is what lets a resolver handle a path piece by piece, and what later
problems (`realpath`, `mkdir`) use to split a path. The proof follows `Walk`: an induction on `p`,
peeling its first name. `WalkAppend` carries `{:induction false}`, so the induction hypothesis
exists only where your proof calls `WalkAppend` on the rest of `p`.

### The induction and its measure

**R1 · `decreases s` on a lemma** changes the **goal list**: every recursive call must make `s`
smaller. Without it Dafny's default measure is the parameters in order, compared one after the
other. A call that keeps the earlier parameters and replaces the next one with a value that is not
smaller fails "cannot prove termination", even when a later parameter shrinks. In the guide that
parameter is the first one, a running count `m`, and the call passes `m + s[0]`. In the exercise
`fs` stays the same and the next parameter is the inode `cur`, which the call replaces with the
inode reached after one step: any number. The clause is not part of the frozen header. The header
is split into two spec regions with one editable line between them; the clause goes there, in
place of the comment. Put nothing else on that line: a `requires` or `ensures` there would change
the statement you are asked to prove. The recursive
call itself is the induction hypothesis: with `{:induction false}` the lemma's `ensures` at the
smaller arguments is known only through it. Placeholders: `Miles(m, s)`, a count `m: nat` plus the
trip lengths `s: seq<nat>`, front to back.

| Experiment | Verifier |
|---|---|
| off R1 `decreases s` | ✗ termination `R1_measure(m + s[0], s[1..]);` |

### The base case: an empty prefix

**R2 · `assert s + t == t;`** (for `|s| == 0`) changes the **context**. Knowing `|s| == 0`, or even
`s == []` (the probe), does not make the verifier rewrite `s + t` to `t` inside a function call
such as `Fares(s + t)`. The assert compares the two sequences element by element
(extensionality); afterwards they are equal, and `Fares(s + t)` is `Fares(t)`. In the exercise
this is the base case of both lemmas. Asserting that the empty part is `[]` does not do the job
(the probe shows the verifier knows that already): the sequence that must be rewritten is the
whole concatenation. Placeholders: `Fares(s)`, the total of `s: seq<int>`, peeled from the front.

| Experiment | Verifier |
|---|---|
| probe `assert s == [];` | ✓ known |
| off R2 `assert s + t == t;` | ✗ postcondition `ensures Fares(s + t) == Fares(t)` |

### The step: the slice of a concatenation

**R3 · `assert (s + t)[1..] == s[1..] + t;`** changes the **context**. A front-recursive
function on `s + t` unfolds by itself one element: `Fares(s + t)` is
`(s + t)[0] + Fares((s + t)[1..])`, and `(s + t)[0]` is known to be `s[0]` (the probe). But the
rest, `(s + t)[1..]`, is not known to be `s[1..] + t`, the sequence the induction hypothesis talks
about. That is a fact about two whole sequences, and the assert proves it by extensionality.
In the exercise the walk of `p + q` unfolds the same way, one name, and what is left of the path
must be related to what the induction hypothesis talks about. Placeholders:
`Fares`, `s t: seq<int>` with `|s| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + t)[0] == s[0];` | ✓ known |
| off R3 `assert (s + t)[1..] == s[1..] + t;` | ✗ postcondition `ensures Fares(s + t) == s[0] + Fares(s[1..] + t)` |

### Naming the value after one step

**R4 · `match F(x) { case Blocked => … case Bal(c) => … }` in a lemma** changes the **context**.
In each case the verifier knows `F(x)` is that constructor, with `c` naming the field. `F` is a
function whose body the verifier can unfold, so each case also knows why it happened: `Tap(b, f)`
is `Bal(c)` exactly when `f <= b` and `c == b - f` (the probes). In a proof the `match` is how you
get a name for the value inside, to pass to a lemma call. In the exercise the value is the inode
reached by the first `Step`, and the call is the induction hypothesis from there. Without a
`match` (or an `if … .Some?`), taking `.v` of an `Option` is rejected: "destructor 'v' can only be
applied to datatype values constructed by 'Some'". R4 has no step to toggle, only probes: what
each case knows. Placeholders: `datatype Card = Blocked | Bal(cents: nat)`, the compiled
`Tap(b, f)`: one tap with balance `b: nat` and fare `f: int`.

| Experiment | Verifier |
|---|---|
| probe `assert f > b;` | ✓ known |
| probe `assert f <= b && c == b - f;` | ✓ known |

### Worked combinations

**W1 · R2 + R3, mirrored:** `Back` peels the **last** element, so the induction that proves
`Back(s + t) == Back(s) + Back(t)` is on the second sequence `t`, and its two facts are the mirror
images of R2 and R3: an empty `t` gives `s + t == s`, and `s + t` without its last element is
`s + t[..|t| - 1]`. The exercise is the front version: `Walk` peels the first name, so the
induction is on `p`, the first part.

| Experiment | Verifier |
|---|---|
| off W1 `assert s + t == s;` | ✗ postcondition `ensures Back(s + t) == Back(s) + Back(t)` |
| off W1 `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | ✗ postcondition `ensures Back(s + t) == Back(s) + Back(t)` |
| off W1 `W1_back(s, t[..\|t\| - 1]);` | ✗ postcondition `ensures Back(s + t) == Back(s) + Back(t)` |

**W2 · R1 + R4:** `Ride(b, s)` taps the fares of `s` front to back, and the first refused tap
blocks the card (a negative fare is a top-up). If the ride is not blocked, it ends at
`b - Fares(s)`. Induction on `s`, matching on the first tap (R4): `Blocked` makes the whole ride
`Blocked`, so the `ensures` holds with no step. On `Bal(c)` the rest of the ride starts from `c`,
and the call on `c` and `s[1..]` is the induction hypothesis. A top-up makes `c` larger than `b`,
so the measure needs R1's `decreases s`. The exercise has this shape, with `Step` for `Tap`,
`None` for `Blocked` and the inode `c` for the balance, plus R2 and R3 for the concatenation.

| Experiment | Verifier |
|---|---|
| off W2 `decreases s` | ✗ termination `W2_balance(c, s[1..]);` |
| off W2 `W2_balance(c, s[1..]);` | ✗ postcondition `ensures Ride(b, s) == Blocked \|\| Ride(b, s).cents == b - Fares(s)` |

## Part 2 · `DotDotAtRoot`

Statement: `seq(k, _ => "..")` is the path of `k` names, all `".."`. From the root, walking that
path followed by any `rest` gives the same result as walking `rest`: since the root is its own
parent (`RootOK`), each `..` stays at the root. The proof is an induction on `k`. Here the
recursive call changes only `k`, and `fs` before it stays the same, so the default measure works
and no `decreases` is needed. At the root, `Step(fs, ROOT, "..")` is `Some(ROOT)` by itself once
`RootOK(fs)` is known: no step.

### Sequence comprehensions

**R5 · `assert seq(k, i => 3)[1..] == seq(k - 1, i => 3);`** changes the **context**.
`seq(k, f)` is the sequence of length `k` whose element `i` is `f(i)`. The verifier knows its
length and each element by itself (the probe), but not that dropping its first element gives
`seq(k - 1, f)` (for a constant `f`): again a fact about two whole sequences, proved by an
extensionality assert. With it, `Fares(seq(k, i => 3))` unfolds to `3` plus `Fares(seq(k - 1, …))`,
and the recursive call `R5_seq(k - 1)` supplies the rest. The base case `k == 0` needs nothing in
the guide, because `Fares` is applied to `seq(0, …)` alone; in the exercise there is a `+ rest`,
so the base case needs R2. In the exercise the step needs the R3 fact and the R5 fact together,
for the path after its first name: one assert that combines them, or one of each. Placeholders:
`Fares`, `k: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert \|seq(k, i => 3)\| == k && seq(k, i => 3)[0] == 3;` | ✓ known |
| off R5 `assert seq(k, i => 3)[1..] == seq(k - 1, i => 3);` | ✗ postcondition `ensures Fares(seq(k, i => 3)) == 3 * k` |
| off R5 `R5_seq(k - 1);` | ✗ postcondition `ensures Fares(seq(k, i => 3)) == 3 * k` |

## Traps

- **`{:induction false}`.** Both lemmas carry it, so Dafny does not supply the induction
  hypothesis by itself: it exists only where your proof calls the lemma on the smaller argument.
  An empty body fails on every `ensures`.
- **The missing `decreases`.** `WalkAppend`'s recursive call passes a new inode `c` in place of
  `cur`, so the default measure fails: "cannot prove termination; try supplying a decreases
  clause", at the call. Add a `decreases` on the path, on the editable line between the two
  spec regions of the header. `DotDotAtRoot` needs none.
- **Only `decreases` on the editable line.** The checker compares only the spec regions, so it
  would accept a `requires` written on that line. But any precondition you add weakens the
  statement (`requires false` makes it say nothing), and the problem is not solved.
- **An empty prefix is not an empty concatenation.** Asserting that the empty prefix is `[]`
  leaves the base case failing; the assert must be about the concatenation itself (R2).
- **The slice of a concatenation is not automatic.** `Walk(fs, cur, p[i..])` on a plain suffix
  unfolds with no help (M248), but the rest of a concatenation after its first element is not
  known to be a concatenation of the rests until you assert it (R3). Without it, both `ensures`
  fail in the case where the first `Step` succeeded.
- **Only one of the two facts for `..`.** In `DotDotAtRoot`, asserting just the R3 part or just the
  R5 part leaves the step failing: the rest of the path must reach the form that the induction
  call on `k - 1` talks about.
- **No `match`, no name.** Taking `.v` of the `Step` result with no case split gives
  "destructor 'v' can only be applied to datatype values constructed by 'Some'". Match on the
  `Step` (R4), or guard the use with `.Some?`.
- **`None` needs no call.** When the first `Step` fails, both `Walk(fs, cur, p)` and
  `Walk(fs, cur, p + q)` are `None` by unfolding; the `case None =>` branch is empty.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive lemma call whose first argument grows | `decreases s` on the header's editable line (nothing else there) | R1 |
| the induction hypothesis (with `{:induction false}`) | call the lemma on the smaller argument: `R1_measure(m + s[0], s[1..]);` | R1 |
| `s + t` is `t` when `s` is empty | `assert s + t == t;` | R2 |
| unfold a front-recursive function on `s + t` | `assert (s + t)[1..] == s[1..] + t;` (`(s + t)[0] == s[0]` is known) | R3 |
| a name for the value inside a datatype result | `match Tap(b, f) { case Blocked => … case Bal(c) => … }` | R4 |
| `seq(k, f)` minus its first element | `assert seq(k, f)[1..] == seq(k - 1, f);` (constant `f`) | R5 |
| unfold a last-element recursion on `s + t` | `assert (s + t)[..\|s + t\| - 1] == s + t[..\|t\| - 1];` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
