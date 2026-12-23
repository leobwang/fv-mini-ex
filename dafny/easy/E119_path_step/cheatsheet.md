# E119 · One path resolution step: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, `if-then-else` expressions,
datatypes, sequences, `s + t` and `|s|`. **New here:** a `match` expression with a case per
constructor (binding a field, `case _`), slices `s[..k]` and `s[1..]` and the bound goal they add,
and the path model that every path problem of the security topic shares: a directory as a
component sequence, `Seg`, and `Step` with the POSIX clamp at the root.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E119` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value on the branch the error points to breaks that `ensures` | a case of its own for that constructor (R1), or the right value on that branch |
| upper bound below lower bound or above length of sequence | a slice `s[..k]` where `0 <= k <= \|s\|` is not known; `s[..\|s\| - 1]` on a possibly empty `s` | put the slice behind a test: `if \|s\| == 0 then … else s[..\|s\| - 1]` (R2) |
| lower bound out of range | a slice `s[k..]` where `0 <= k <= \|s\|` is not known; `s[1..]` on a possibly empty `s` | the same test (R2) |
| missing case in match expression: Name(_) | the `match` has no case for that constructor | add `case Name(n) => …`, or a `case _ => …` last (R1) |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `Step`

Statement: a directory is named by its path from the root `/`, stored as the sequence of its
component names (`seq<string>`): `["usr", "lib"]` is `/usr/lib`, and `[]` is the root itself. A
raw path such as `"a/./../b//c"` is split on `'/'` into pieces, and each piece is read as a `Seg`:
`""` (from `//`) and `"."` are `Dot`, `".."` is `Up`, and any other string `n` is `Name(n)`.
`Step(cur, s)` is the directory reached from `cur` by one `Seg`: `Dot` stays, `Name(n)` enters the
child `n` (appends it), and `Up` goes to the parent (drops the last component). At the root, `Up`
stays at the root, as in POSIX, where `/..` is `/`. That clamp is the security point: no sequence
of `..` climbs above the root. Names are not looked up, so there is no file tree and no symlink
here. The four `ensures` pin the result exactly, one per case, with `Up` split at the root.
Folding `Step` over a parsed path resolves the whole path; later problems of this topic declare
`Seg` and `Step` again, byte for byte, and build canonicalization, chroot and openat2's
`RESOLVE_BENEATH` on them.

### Splitting on the constructor

**R1 · `match c { case Join(x) => … case _ => … }`** (a `match` expression) changes the **goal
list**: the body splits into one branch per case, and every `ensures` is a goal on every branch.
In the branch `case Join(x)`, `c == Join(x)` is known and `x` names the field (`x == c.id`).
`case _` catches every constructor not listed above it. A `match` must cover every constructor that
the value may have there: leaving one out is the error "missing case in match expression", unless a
known fact rules it out (`requires c != Wait`). Placeholders: the guide's
`datatype Cmd = Wait | Serve | Join(id: int)`, `R1_Code(c)` (the ticket number `c` carries, or `0`),
and the lemma `R1_cases(c)` with a `match` statement for the probes.

| Experiment | Verifier |
|---|---|
| off R1 `case Join(x) => x` | ✗ postcondition `ensures c.Join? ==> R1_Code(c) == c.id` |
| probe `assert x == c.id;` | ✓ known |
| probe `assert c == Join(x);` | ✓ known |
| probe `assert !c.Join?;` | ✓ known |
| probe `assert c.Wait?;` | ✗ unknown |

Without the step, `Join` falls into `case _ => 0`, and the error points there. The last probe is
the price of `case _`: it covers both `Wait` and `Serve`, so neither is known inside it.

### Slicing off the last component

**R2 · `s[..k]` (a slice)** changes the **goal**: it adds `0 <= k <= |s|` at the place it is
written. So `s[..|s| - 1]`, all but the last element, is legal only where `|s| > 0` is known, for
example in the `else` branch of `if |s| == 0 then … else …`. `s[1..]`, all but the first, needs
`1 <= |s|` the same way. After the slice, its length and its elements are known with no step.
Placeholders: `s: seq<int>` in the lemma `R2_slice(s)`.

| Experiment | Verifier |
|---|---|
| probe `var t := s[..\|s\| - 1];` | ✗ "upper bound below lower bound or above length of sequence" |
| probe `var t := if \|s\| == 0 then [] else s[..\|s\| - 1];` | ✓ known |
| probe `var t := s[1..];` | ✗ "lower bound out of range" |
| probe `assert \|s\| > 0 ==> \|s[..\|s\| - 1]\| == \|s\| - 1;` | ✓ known |
| probe `assert \|s\| > 0 ==> s[..\|s\| - 1] + [s[\|s\| - 1]] == s;` | ✓ known |
| probe `assert (s + [7])[..\|s\|] == s;` | ✓ known |

The first and third probes fail on the slice itself, before any `ensures` is considered: on the
empty `s` there is nothing to drop. The last probe says that entering a child and then going up
returns to where you were, with no step.

### Worked combination

**W1 · R1 + R2:** one queue event. `Wait` leaves `q` unchanged, `Serve` drops the **front**
ticket (and on an empty queue leaves it empty), and `Join(id)` appends `id` at the back. One case
per constructor that changes `q` (R1), the slice only behind the emptiness test (R2), and
`case _` for `Wait`.

| Experiment | Verifier |
|---|---|
| off W1 `case Serve => if \|q\| == 0 then [] else q[1..]` | ✗ postcondition `ensures c.Serve? && \|q\| > 0 ==> W1_Apply(q, c) == q[1..]` |
| off W1 `case Join(x) => q + [x]` | ✗ postcondition `ensures c.Join? ==> W1_Apply(q, c) == q + [c.id]` |

Without the `Serve` case only the nonempty clause fails: on the empty queue, "leave it unchanged"
and "give `[]`" are the same value. `Step` is W1 with the parent dropping the **last** component
instead of the first, and `Dot` in the role of `Wait`.

## Traps

- **At the root there is no last component.** `case Up => cur[..|cur| - 1]` is rejected at the
  slice with "upper bound below lower bound or above length of sequence", not with a postcondition
  error: the bound goal of the slice fails before any `ensures` is checked. Test `|cur| == 0`
  first; at the root the result is `[]` (which is `cur` there).
- **The parent drops the last component, not the first.** `cur[1..]` (W1's `Serve`) verifies as a
  slice behind the test but breaks the third `ensures`: `/usr/lib` would go to `/lib`.
- **The stub is right in two cases.** `cur` already satisfies the `Dot` clause and the `Up`-at-root
  clause, so the stub gives exactly two errors, both at `cur`: `Up` away from the root and `Name`.
- **All three constructors need a case.** Leaving out `case Name(n)` gives "missing case in match
  expression: Name(_)" at the `match`. A `case _` instead covers it silently, with whatever value it
  returns.
- **`""` and `"."` both mean "stay".** They are already `Dot` here; the parsing of raw strings into
  `Seg` comes in later problems. `".."` is the only string that moves up.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one branch per constructor | `match s case Dot => … case Up => … case Name(n) => …` | R1 |
| name a constructor's field | `case Name(n) => … n …` (then `s == Name(n)` and `n == s.n` are known) | R1 |
| every remaining constructor | `case _ => …`, last | R1 |
| all but the last element | `s[..\|s\| - 1]`, only where `\|s\| > 0` is known | R2 |
| all but the first element | `s[1..]`, only where `\|s\| > 0` is known | R2 |
| a clamp at the empty sequence (POSIX `/..` = `/`) | `if \|s\| == 0 then [] else s[..\|s\| - 1]` | R2, W1 |
| enter a child | `cur + [n]` | R1 |
| the error at a bare slice | "upper bound below lower bound …" / "lower bound out of range" | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
