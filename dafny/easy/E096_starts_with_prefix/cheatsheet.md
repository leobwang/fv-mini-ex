# E096 · Starts with: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, `assert`, sequences and slices
(`|s|`, `s[i]`, `s[1..]`, `s[..k]`, `+`), and `string`, which is `seq<char>` with literals such as
`"cat"` and `'c'`. **New here:** the prefix operators `p <= s` and `p < s` (every later problem in
the strings topic states prefixes with them), refuting a prefix on concrete strings by a differing
position, and induction on a string from the front (a call on the tail `s[1..]` under
`{:induction false}`).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E096` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not give the `ensures`; in an induction, usually the missing induction hypothesis; on concrete strings, a missing differing position | a call on the tails (R2), or an assert of a differing character (R3) |
| assertion might not hold | the asserted fact is not known there (or is false: `"ba"[0]` and `"bca"[0]` are both `'b'`) | assert a fact that holds, at the right position |
| lower bound out of range | a slice `s[1..]` where `1 <= \|s\|` is not known | guard the line with `if \|s\| > 0` |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller (a call on `s` itself) | call on the tails `s[1..]` |

---

## Part 1 · `StartsWithIsPrefix`

Statement: `StartsWith(p, s)` holds exactly when `p <= s`. `StartsWith` is the test a library
writes: `p` is empty, or `s` is nonempty, `p[0] == s[0]` and `StartsWith(p[1..], s[1..])`. `p <= s`
is Dafny's built-in prefix operator: `|p| <= |s|` and `p[i] == s[i]` for every `i < |p|`
(equivalently `s[..|p|] == p`). The lemma carries `{:induction false}`, so Dafny does not try an
induction of its own.

### The prefix operator

**R1 · `p <= s` and `p < s`** change the **context**. From `p <= s` the verifier knows
`|p| <= |s|` and `p[i] == s[i]` at every `i < |p|`, so slice and tail facts follow with no step:
`s[..|p|] == p`, `s == p + s[|p|..]`, and `p[1..] <= s[1..]` when `p` is nonempty. `p < s`
(a proper prefix) also needs `p != s`, which `p <= s` does not give. A goal `p <= s` is proved the
same way back, from the lengths and the characters. Placeholders: `p s: string` with
`requires p <= s && |p| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert \|p\| <= \|s\|;` | ✓ known |
| probe `assert s[..\|p\|] == p;` | ✓ known |
| probe `assert s == p + s[\|p\|..];` | ✓ known |
| probe `assert p[0] == s[0] && p[1..] <= s[1..];` | ✓ known |
| probe `assert p < s;` | ✗ unknown |

The fourth probe is the step case of the exercise: on nonempty strings, `p <= s` is "first
characters agree and the tails are in `<=`", which is how `StartsWith` is defined.

### Induction on a string

**R2 · a call on the tail `s[1..]` under `{:induction false}`** changes the **context**: the
lemma's `ensures` at `s[1..]` becomes known, the induction hypothesis. The call needs `|s| > 0`
(the slice `s[1..]`), so it sits under `if |s| > 0`; the empty string is the base case and needs
nothing. A call on `s` itself does not terminate. Placeholders: `AllSame(s, c)` = every character
of `s` is `c`, tested from the front
(`predicate AllSame(s: string, c: char) { |s| == 0 || (s[0] == c && AllSame(s[1..], c)) }`),
`ensures AllSame(s, c) <==> forall i :: 0 <= i < |s| ==> s[i] == c`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_tail(s[1..], c);` | ✗ postcondition `ensures AllSame(s, c) <==> forall i :: 0 <= i < \|s\| ==> s[i] == c` |
| probe `R2_tail(s, c);` | ✗ termination `R2_tail(s, c);` |
| probe `lemma R2_auto(s: string, c: char) ensures AllSame(s, c) <==> forall i :: 0 <= i < \|s\| ==> s[i] == c { }` | ✓ known |

The `R2_auto` probe is the same lemma without `{:induction false}` and with an empty body: Dafny
proves it by an induction of its own. That is why the exercise's lemma carries the attribute.

### Worked combinations

**W1 · R2 + R1 on two strings:** `Comparable(p, s)` (one of `p`, `s` is a prefix of the other)
peels the first character off both strings, so the induction does too: when both are nonempty,
one call on both tails. R1 does the rest by itself, in both directions, for `p <= s` and for
`s <= p`. Placeholders:
`predicate Comparable(p: string, s: string) { |p| == 0 || |s| == 0 || (p[0] == s[0] && Comparable(p[1..], s[1..])) }`.

| Experiment | Verifier |
|---|---|
| off W1 `W1_comparable(p[1..], s[1..]);` | ✗ postcondition `ensures Comparable(p, s) <==> (p <= s \|\| s <= p)` |

The exercise has the same shape, with `StartsWith` for `Comparable`: one guarded call on both
tails.

## Part 2 · `NotPrefix`

Statement: `"ba"` is not a prefix of `"bca"`. The lengths allow it (`2 <= 3`), so a position
where the two differ must be named.

### Refuting a prefix

**R3 · `assert x[i] != y[i];`** changes the **context**. On concrete strings of fitting lengths
the verifier does not search for a position where they differ, so `!(x <= y)` stays unknown.
Naming one position `i < |x|` where the characters differ gives it the counterexample to "`x[i] ==
y[i]` at every `i < |x|`". A longer string is refuted by its length alone, and a true prefix is
checked with no step. Placeholders: `!("cat" <= "cart")`, which differ at index `2` (`'t'` and
`'r'`).

| Experiment | Verifier |
|---|---|
| probe `assert "ca" <= "cart";` | ✓ known |
| probe `assert !("cart" <= "cat");` | ✓ known |
| probe `assert !("cat" <= "cart");` | ✗ unknown |
| off R3 `assert "cat"[2] != "cart"[2];` | ✗ postcondition `ensures !("cat" <= "cart")` |

## Traps

- **`{:induction false}` on `StartsWithIsPrefix`.** Without it, Dafny proves the lemma with an
  empty body by an induction of its own (R2's `R2_auto` probe), so the exercise would teach
  nothing. With it, the call on the tails is yours to write. The checker cannot stop a helper
  lemma that leaves the attribute off and has an empty body; that proves it too, and skips the
  lesson.
- **Guard both strings.** `StartsWith` recurses only when `s` is nonempty too, and `s[1..]` needs
  `|s| > 0`. A call guarded by `|p| > 0` alone gives "lower bound out of range".
- **Shorten both strings.** A call on `(p[1..], s)` is accepted (it terminates) but proves the
  wrong fact; the postcondition still fails.
- **A failed `assert` is assumed afterwards.** Comparing `"ba"` and `"bca"` at index `0` (both
  `'b'`) fails the assert, and then the postcondition is not reported. Fix the first error first.
- **`p <= s` is not `p < s`.** `<` is a proper prefix; `"ab" < "ab"` is false. On sequences `<=`
  is never "less than or equal" in alphabetical order: `"b" <= "abc"` is false.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows: here, usually a missing call or a missing differing position.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "p is a prefix of s" | `p <= s` (means `\|p\| <= \|s\| && s[..\|p\|] == p`) | R1 |
| "p is a proper prefix of s" | `p < s` (also `p != s`) | R1 |
| the rest of `s` after a prefix `p` | `s[\|p\|..]`, with `s == p + s[\|p\|..]` known from `p <= s` | R1 |
| refute `x <= y` on concrete strings | `assert x[i] != y[i];` at a position `i < \|x\|` where they differ | R3 |
| refute a prefix that is longer | nothing: `\|x\| > \|y\|` refutes `x <= y` by itself | R3 |
| induction on a string from the front | `if \|s\| > 0 { L(s[1..]); }` | R2 |
| induction on two strings peeled together | `if \|p\| > 0 && \|s\| > 0 { L(p[1..], s[1..]); }` | W1 |
| a lemma whose recursive call must be written | `lemma {:induction false} L(...)` (frozen in the exercise) | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
