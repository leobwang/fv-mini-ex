# M041 · Trie with a Contents set: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or function **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, recursive functions, lemmas with `requires`/`ensures`,
sequences and slices `s[1..]`, strings as `seq<char>`, sets and maps (`k in m`, `m[k]`), and a
lemma call adding the lemma's `ensures` at its arguments. **New here:** a datatype nested through a
map (`map<char, Trie>`), set comprehensions with two bound variables, the head/tail step that puts
a string in the form a comprehension builds, naming a hidden witness with `:|`, set equality by two
forall statements, and a lemma call inside a function body.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M041` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that branch, what the verifier knows does not imply the `ensures` | the missing step: a head/tail assert, a witness assert, or the helper lemma's call |
| possible violation of postcondition of forall statement | the body of `forall x \| x in A ensures x in B { … }` does not show `x in B` | a step inside the body: name the hidden word with `:\|`, then mention the member the target set is built from |
| assertion might not hold | the asserted fact is not known at that point | the call or step that supplies it, placed before the assert |
| cannot prove termination; try supplying a decreases clause | a recursive call is on an argument that is not smaller, such as a subtrie built anew (`Empty()`) | measure by the string: `decreases w` (the spec already has it) |
| element might not be in domain | a lookup `t.kids[c]` without knowing `c in t.kids` | guard it: `if c in t.kids then … t.kids[c] … else …` |
| a call to a ghost function is allowed only in specification contexts | compiled code (a function body) uses `Contents` or `Completions` | compute the answer by walking the trie; keep the ghost functions in specs, asserts and lemmas |

---

## Part 1 · `Member`

Statement: a trie node `Trie(isEnd, kids)` says by `isEnd` whether the path to it spells a stored
word, and `kids` maps a character `c` to the subtrie of the words that continue with `c`.
`Contents(t)` is the set of stored words: `""` when `t.isEnd`, and `[c] + v` for every key `c` of
`t.kids` and every `v` in `Contents(t.kids[c])`. Write `Member(t, w)`, true exactly when `w` is
stored. `Contents` is ghost, so the body walks the trie: the first character picks the child.

### Recursion through a map

**R1 · recursion through a map, and `decreases s`** changes the **goal list**. A value stored in
a map field is smaller than the datatype value holding it: `d.subs[c] < d` (the probe). So a
function that goes from `d` to `d.subs[c]` terminates by Dafny's default measure, the parameters
in order. A call on a value built anew, such as the empty `Dir(0, map[])` used when a child is
missing, is not smaller than `d`; then the measure must be a parameter that does shrink on every
call, the path `s`, and `decreases s` says so. The exercise's `Insert` is in this situation, so its
frozen signature carries `decreases w` (and `Member` and `Subtrie` carry it too). A lookup
`d.subs[c]` needs `c in d.subs`. Placeholders: `d: Dir`, the path `s: string`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases s` | ✗ termination `Dir(d.files, d.subs[s[0] := R1_mkdir(sub, s[1..])])` |
| probe `assert s[0] in d.subs ==> d.subs[s[0]] < d;` | ✓ known |

### The head/tail step

**R2 · `assert s == [s[0]] + s[1..];`** changes the **context**. A set comprehension
`set c, q | c in d.subs && q in Paths(d.subs[c]) :: [c] + q` has members of the form `[c] + q`, and
a string `s` is shown to be a member only through that form. The verifier does not see by itself
that a nonempty `s` equals `[s[0]] + s[1..]` (first two probes: the form is known to be a member,
`s` is not). The assert makes it compare the two strings element by element (extensionality).
The other direction needs no step when `s` is known to be nonempty: from `s in Paths(d)` the
verifier finds `s[0] in d.subs` and `s[1..] in Paths(d.subs[s[0]])` by itself (`R2_out`).
Placeholders: `d: Dir`, `Paths(d)` (all paths from `d`, `""` included), `s: string`.

| Experiment | Verifier |
|---|---|
| probe `assert [s[0]] + s[1..] in Paths(d);` | ✓ known |
| probe `assert s in Paths(d);` | ✗ unknown |
| off R2 `assert s == [s[0]] + s[1..];` | ✗ postcondition `ensures s in Paths(d)` |
| probe `assert s[0] in d.subs && s[1..] in Paths(d.subs[s[0]]);` | ✓ known |
| probe `assert "" in Paths(d);` | ✓ known |

`Member` is R1's walk plus one R2 step before the recursive branch. With it, both directions of
the `<==>`, the empty word and the branch for a missing `w[0]` need nothing else.

## Part 2 · `Insert`

Statement: `Insert(t, w)` stores `w` as well: `Contents(Insert(t, w)) == Contents(t) + {w}`. A
nonempty `w` goes into the child under `w[0]`, or into `Empty()` when there is none, and the
result goes back with a map update `t.kids[w[0] := …]`, which keeps every other key. This is R1's
`R1_mkdir` shape, and the reason for the frozen `decreases w`. The same R2 step as in `Member`
is the only proof: after it, the verifier proves the set equality member by member by itself.
No new entries.

## Part 3 · `Subtrie`

Statement: for strings `p` and `w`, `p <= w` says `p` is a prefix of `w`, and `w[|p|..]` is `w`
with that prefix removed. `Completions(t, p)` is the set of stored words that start with `p`,
each with `p` removed. Write `Subtrie(t, p)`, a trie with `Contents(Subtrie(t, p)) ==
Completions(t, p)`. The spec asks only for its contents; the natural answer is the subtrie at the
end of the path `p`, or `Empty()` when the path is missing. Going down one character
changes `t` to `t.kids[p[0]]` and `p` to `p[1..]`, so the recursive branch needs the set equality
`Completions(t.kids[p[0]], p[1..]) == Completions(t, p)`, proved in a helper lemma.

### Naming a hidden witness

**R3 · `var s :| P(s);` (assign such that)** changes the **context**. From
`x in Drop(S, 1)` the verifier knows that *some* `s` in `S` has `x == s[1..]`, but it has no name
for `s`, so no term can be built from it. The `:|` line proves that such an `s` exists (here from
the `requires`) and names it. Then the witness: `x in Drop(Prepend(c, S), 2)` needs a member of
`Prepend(c, S)` that gives `x` when two characters are removed. That is `[c] + s`, and the step
asserts exactly that slice fact. Knowing `[c] + s` is a member is not enough (second probe): the
verifier also needs to see that its slice is `x`. Placeholders: `Prepend(c, S)` (every string of
`S` with `c` in front), `Drop(S, n)` (every string of `S` with at least `n` characters, minus the
first `n`).

| Experiment | Verifier |
|---|---|
| probe `assert x in Drop(Prepend(c, S), 2);` | ✗ unknown |
| probe `assert [c] + s in Prepend(c, S);` | ✓ known |
| off R3 `assert ([c] + s)[2..] == x;` | ✗ postcondition `ensures x in Drop(Prepend(c, S), 2)` |

### Set equality

**R4 · `forall x | x in A ensures x in B { … }`** (a forall statement) changes the **context**: it
proves `x in B` for an arbitrary `x` in `A`, with the body's steps, and afterwards `A <= B` is
known. A set equality is two such inclusions, but often only one needs a body: here
`Drop(Prepend(c, T), 1) <= T` is known by itself (first probe), and the other inclusion needs, for
each `x`, the member `[c] + x` mentioned. Placeholders: `c: char`, `T: set<string>`.

| Experiment | Verifier |
|---|---|
| probe `assert Drop(Prepend(c, T), 1) <= T;` | ✓ known |
| probe `assert T <= Drop(Prepend(c, T), 1);` | ✗ unknown |
| off R4 `assert [c] + x in Prepend(c, T);` | ✗ forall postcondition `forall x \| x in T ensures x in Drop(Prepend(c, T), 1) {` |

### A lemma inside a function

**R5 · a lemma call in a function body, `L(x); e`,** changes the **context**: `L`'s `ensures` at
`x` is known while `e` and the function's own `ensures` are checked. A function body may also
hold a forall statement (or `assert … by { … }`) before its result, but a proof of that size reads
better, and can be tested on its own, as a lemma that the body calls. Placeholders: `R5_back(c, T)`, a function whose body is
`Drop(Prepend(c, T), 1)`, with R4's lemma as the call.

| Experiment | Verifier |
|---|---|
| off R5 `R4_ext(c, T);` | ✗ postcondition `ensures R5_back(c, T) == T` |

### Worked combinations

**W1 · R4 + R2 + R3:** the paths under a subdirectory, seen from its parent:
`Under(d, c) == Paths(d.subs[c])`, where `Under(d, c)` is the paths `s` of `d` with `[c] <= s`
(`s` starts with `c`), each minus its first character. One forall statement per inclusion (R4).
Into `Under`: mention the member `[c] + x` of `Paths(d)`. Out of `Under`: name the path `s` that
`x` comes from (R3); only the prefix fact `[c] <= s` is known about it, so the verifier does not
split it by itself, and the head/tail step (R2) does.

| Experiment | Verifier |
|---|---|
| off W1 `assert [c] + x in Paths(d);` | ✗ forall postcondition `forall x \| x in Paths(d.subs[c]) ensures x in Under(d, c) {` |
| probe `assert s[0] == c;` | ✓ known |
| probe `assert x in Paths(d.subs[c]);` | ✗ unknown |
| off W1 `assert s == [s[0]] + s[1..];` | ✗ forall postcondition `forall x \| x in Under(d, c) ensures x in Paths(d.subs[c]) {` |

**W2 · R5 + W1:** going down one level, `W2_down(d, c) = d.subs[c]`, with
`ensures Paths(W2_down(d, c)) == Under(d, c)`. The body calls W1's lemma before the result.

| Experiment | Verifier |
|---|---|
| off W2 `W1_under(d, c);` | ✗ postcondition `ensures Paths(W2_down(d, c)) == Under(d, c)` |

The exercise's helper is W1 for a whole prefix `p` instead of one name `c`. Into
`Completions(t, p)`, the element `x` is `v[|p| - 1..]` for a hidden `v`, so that inclusion needs
R3's `:|` as well, and the witness slice is `([p[0]] + v)[|p|..] == x`. Out of it, R3 and R2 as in
W1. `Subtrie`'s body then calls the helper as W2 does.

## Traps

- **`Contents` and `Completions` are ghost.** `Member(t, w) = w in Contents(t)` is rejected before
  verification ("a call to a ghost function is allowed only in specification contexts"). Walk the
  trie.
- **Guard every lookup.** `Member(t.kids[w[0]], w[1..])` without `w[0] in t.kids` gives "element
  might not be in domain".
- **The head/tail step is never automatic** (R2). Without it, `Member` and `Insert` each fail one
  postcondition at their recursive branch, even though the code is right. In the helper's second
  forall, `w == [w[0]] + w[1..]` and `w == [p[0]] + w[1..]` both work: `p <= w` gives
  `w[0] == p[0]`.
- **A witness needs its slice, not just its membership.** In the helper's first forall,
  `assert [p[0]] + v in Contents(t);` still leaves "possible violation of postcondition of forall
  statement"; `assert ([p[0]] + v)[|p|..] == x;` closes it (R3's second probe shows the same gap).
- **You cannot write a term from a hidden variable.** The helper's second forall needs its `:|`
  line: without it there is no `w` for the head/tail step to talk about, and an empty body leaves
  "possible violation of postcondition of forall statement".
- **`decreases w` is frozen for a reason.** `Insert` recurses into `Empty()` when the child is
  missing, and `Empty()` is not smaller than `t` (R1).
- **The Client checks the ensures, but it sees the bodies too.** While a body contradicts its own
  `ensures` on the Client's trie (for example `Subtrie` returning `t`, with `Member` and `Insert`
  done), the Client can report "Verification out of resource (Client)". Fix the function; the
  Client is frozen and passes once the three functions are right.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing step.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recurse into a child | `if c in t.kids then F(t.kids[c], w[1..]) else …` | R1 |
| recurse into a value built anew | `decreases` on a parameter that shrinks (`decreases w`) | R1 |
| show a nonempty `w` is a member `[c] + v` | `assert w == [w[0]] + w[1..];` | R2 |
| the parts of a nonempty member | nothing: `w[0] in t.kids` and `w[1..] in Contents(t.kids[w[0]])` are known | R2 |
| name the word behind `x in (set w \| P(w) :: f(w))` | `var w :\| P(w) && x == f(w);` | R3 |
| show `x` is in `set u \| Q(u) :: g(u)` | assert `g(u0) == x` at a concrete member `u0`: `assert ([c] + v)[n..] == x;` | R3 |
| prove `A == B` for sets | `forall x \| x in A ensures x in B { … }` and the same from `B` to `A` | R4 |
| a lemma's fact inside a function | `L(args);` on its own line before the result expression | R5 |
| a set equality between a node and its child | W1's two foralls; call the lemma in the function body as W2 | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
