# M100 · Is a regular expression empty?: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, datatypes,
`match`, recursive functions, sequences and slices `s[..k]`, `s[k..]`. Proof by structural
induction under `{:induction false}` (one call of the lemma per child, as in M091). **New here:**
a `requires` that lets a `match` leave out a constructor, a `forall` statement that proves a goal
over every split of a word, and the witness term an `exists` goal needs.

**Words.** A **regular expression** describes a set of words, its **language**; a word here is a
`seq<char>`. `Matches(r, w)` defines the language declaratively, by what a matching word looks
like (for `Cat`, "some split point `i` works"), not by an algorithm that searches for it. The
language is **empty** when no word matches. A **decision procedure** for a property is a total
function that answers true or false and is proved to answer correctly in both directions: here
`IsEmpty`, with `EmptySound` for the answer true and `WitnessOk` for the answer false;
`IsEmptyDecides`, given in full at the end of the exercise, combines the two into
`IsEmpty(r) <==> !exists w :: Matches(r, w)`. Because it calls both lemmas, any `requires` you
add to one of them must hold at that call (a `requires false` would make the lemma vacuous). A
**witness** is the object that proves an existence claim: the word `Witness(r)` proves "`r`
matches some word", and the split point `i = |u|` proves "`u + v` splits into a part matching
`r1` and a part matching `r2`". **The modeling rules:** words are finite sequences, `Matches`
gives the language declaratively, and every function here is total, so nothing can fail or run
forever.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the failures it gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M100` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `match` case, or the body's opening brace) the context does not imply that `ensures` | the missing recursive call, `forall` statement or witness assert in that case |
| Related location: this proposition could not be proved (pointing into `Matches`) | the failing `ensures` is about `Matches`, and this is the part of its definition that does not hold: Alt's `\|\|`, or the `exists` of Cat | for `\|\|`: a call that proves one side; for `exists`: a split point (R3) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary `i` | the lemma call inside the body, at `w[..i]` or `w[i..]` (R2) |
| function precondition could not be proved | a function with a `requires` (`Witness`) is applied where its `requires` is not known; the related location is that `requires` | guard the call with an `if` that proves it (R1) |
| a precondition for this call could not be proved | a lemma call where the lemma's `requires` is not known, e.g. `EmptySound(r1, w)` when `IsEmpty(r1)` does not follow | call it only on a part that is known to be empty, or fix `IsEmpty` |
| missing case in match statement: Star(_) (or: in match expression: Empty) | a `match` omits a constructor that the `requires` does not rule out. With a correct `IsEmpty` the omitted cases are impossible, so this points at a wrong case of `IsEmpty` | fix `IsEmpty` (or add the case) |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a `forall` statement with no `ensures` whose body is not a single lemma call. Warnings fail the checker | add the `ensures` (R2) |

---

## Part 1 · `IsEmpty`

Statement: write the body of `IsEmpty(r)`. It has no `ensures` of its own: `EmptySound` (Part 2)
and `WitnessOk` (Part 4) say what it must do, one direction each. So a wrong case is reported in
those lemmas, not here. The answer for `r` comes from the answers for its parts:

- `Empty` matches nothing; `Eps` matches `[]` and `Chr(c)` matches `[c]`, so they are non-empty.
- `Alt(r1, r2)` matches a word of either part, so it is empty only when **both** parts are.
- `Cat(r1, r2)` needs a front from `r1` **and** a back from `r2`, so it is empty when **either** part is.
- `Star(s)` matches `[]` whatever `s` is (the `w == []` half of its definition), so it is never
  empty, not even `Star(Empty)`. In that case of `Matches`, `s` is the inner expression and `r`
  the whole `Star(s)`: the recursive call `Matches(r, w[i..])` is on the starred expression.

No guide entry is needed: this is an ordinary structural recursion.

## Part 2 · `EmptySound`

Statement: `requires IsEmpty(r) ensures !Matches(r, w)`, for every word `w`. The lemma carries
`{:induction false}`: once `IsEmpty` is right, Dafny's automatic induction proves it with an
empty body (measured), and the exercise is to write that induction yourself.

### A `requires` that rules out cases

**R1 · `requires` on a recursive function** changes the **goal list**: every application must
prove the `requires` at its own argument, the function's recursive calls included. In return the
body may assume it, so a `match` may leave out a constructor that the `requires` rules out, and
Dafny checks that the case cannot occur. The same holds for a lemma: `EmptySound` needs cases only
for `Empty`, `Alt` and `Cat`, the constructors for which `IsEmpty` can be true, and each recursive
call `EmptySound(r1, …)` must prove `IsEmpty(r1)`. Placeholders: the guide's `Tree` and
`R1_Leftmost(t)`, the key of the leftmost node, with `requires t.Node?` and no case for `Leaf`.

| Experiment | Verifier |
|---|---|
| probe `assert t.Node?;` | ✓ known |
| probe `var bad := R1_Leftmost(r);` | ✗ precondition `requires t.Node?` |
| off R1 `if l.Leaf? then k else` | ✗ precondition `R1_Leftmost(l)` |

The second probe calls the function on the right child, which may be a `Leaf`: nothing proves the
`requires` there. The real call sits behind the guard `if l.Leaf? then k else`, so it runs only
when `l.Node?` holds; without the guard it fails the same way (the related location is the
`requires`). In `Witness`, the `if` on `IsEmpty(r1)` in the Alt case is this guard.

### A goal over every split

**R2 · `forall i | R(i) ensures Q(i) { … }`** (a `forall` statement) changes the **context**: its
body proves `Q(i)` for an arbitrary `i`, and may call a lemma at `i`; afterwards
`forall i :: R(i) ==> Q(i)` is known. A goal "no split works", such as `!Matches(Cat(r1, r2), w)`,
is a negated `exists`, so it is such a `forall`: every split point fails. Without the statement
the verifier has nothing that speaks about `w[..i]` for an arbitrary `i`. Placeholders: words with
`CountR(w)`, the number of `'R'`s in `w`; `Cut(w, a, b)`, "`w` splits into a front with `a` `'R'`s
and a back with `b`"; `CountRAppend(u, v)`: `CountR(u + v) == CountR(u) + CountR(v)`;
`R2_NoCut(w, a, b)`: when `a + b != CountR(w)`, no cut works.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i <= \|w\| ==> CountR(w[..i]) + CountR(w[i..]) == CountR(w);` | ✗ unknown |
| off R2 `assert w[..i] + w[i..] == w;` | ✗ forall postcondition `ensures CountR(w[..i]) + CountR(w[i..]) == CountR(w)` |
| off R2 `CountRAppend(w[..i], w[i..]);` | ✗ forall postcondition `ensures CountR(w[..i]) + CountR(w[i..]) == CountR(w)` |

The probe sits before the statement: the `forall` fact is not known until the statement proves it.
The `ensures` of the statement is what the goal needs per split point; here it is an equation, in
`EmptySound` it is `!(Matches(r1, w[..i]) && Matches(r2, w[i..]))`. In `EmptySound` the body
needs no extensionality step: the lemma call already speaks about `w[..i]` and `w[i..]`.

## Part 3 · `Witness`

Statement: write the body of `Witness(r)`, under `requires !IsEmpty(r)`. `WitnessOk` (Part 4) says
what it must do: `r` matches `Witness(r)`. This is R1 again, on a function: `Empty` needs no case,
because `!IsEmpty(Empty)` is false. In `Alt(r1, r2)` one part may be empty, so
`Witness(r1)` needs `!IsEmpty(r1)` first: an `if` on `IsEmpty(r1)` supplies it (and in the `else`
branch, `!IsEmpty(r2)` follows from `!IsEmpty(r)`). In `Cat(r1, r2)` both parts are non-empty, so
both calls are allowed as they are. `Star` matches `[]`.

## Part 4 · `WitnessOk`

Statement: `requires !IsEmpty(r) ensures Matches(r, Witness(r))`. It carries
`{:induction false}` too: without it, automatic induction supplies every recursive call and only
the Cat case's assert is left to write (measured).

### The witness of an `exists`

**R3 · an `assert` that mentions the witness** changes the **context** of an `exists` goal. To
prove `exists i :: …` the verifier needs a value for `i`, and it never invents one: it tries only
terms already in the proof. Asserting a fact about `(u + v)[..|u|]`, the front part at
`i = |u|`, puts that term in, and the `exists` is proved. For `u + v` Dafny knows by itself that
this slice is `u`, so it is the mention that matters (measured: `var front := (u + v)[..|u|];` in
place of the assert works as well, in R3 and in the exercise). Placeholders: `R3_CutAt(u, v)`:
`Cut(u + v, CountR(u), CountR(v))`.

| Experiment | Verifier |
|---|---|
| probe `assert Cut(u + v, CountR(u), CountR(v));` | ✗ unknown |
| off R3 `assert (u + v)[..\|u\|] == u;` | ✗ postcondition `ensures Cut(u + v, CountR(u), CountR(v))` |

The probe sits before the step: the goal is not known until the split point is mentioned. In
`WitnessOk`, the two recursive calls give `Matches(r1, u)` and `Matches(r2, v)`; the assert then
supplies `i = |u|`.

## Worked combinations

**W1 · R1 + R2 + recursive calls:** a blocked tree spells nothing. `Spells(t, w)` says `w` lists
`t`'s keys in order: `Leaf` spells only `[]`, and `Node(l, k, r)` spells a word with `k` at some
position `i`, `l` spelling the part before `i` and `r` the part after it; a negative key spells
nothing. `Blocked(t)` says some key is negative. The `requires Blocked(t)` rules out `Leaf` (R1).
In a node with `k >= 0` a child is blocked, and every position fails (R2): the body calls the
lemma on the blocked child, at the part of `w` it would have to spell. Each call proves its own
`requires` from the `if`.

| Experiment | Verifier |
|---|---|
| off W1 `W1_BlockedSpellsNothing(l, w[..i]);` | ✗ forall postcondition `ensures !(Spells(l, w[..i]) && Spells(r, w[i + 1..]))` |
| off W1 `W1_BlockedSpellsNothing(r, w[i + 1..]);` | ✗ forall postcondition `ensures !(Spells(l, w[..i]) && Spells(r, w[i + 1..]))` |

The statement sits under `if 0 <= k`: a negative key is blocked by the first conjunct of `Spells`
alone, and there no child need be blocked. The exercise's `Cat` case has no such third reason:
the `if` on `IsEmpty(r1)` and its `else` cover it.

**W2 · R3 + recursive calls:** an unblocked tree spells its in-order word `InOrder(t)`. The two
calls give `Spells` for each child's word (the probe); the goal is an `exists` over positions, and
the assert mentions the part before the middle key, at `i = |u|`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_InOrderSpelled(l);` | ✗ postcondition `ensures Spells(t, InOrder(t))` |
| off W2 `W2_InOrderSpelled(r);` | ✗ postcondition `ensures Spells(t, InOrder(t))` |
| probe `assert Spells(l, u) && Spells(r, v);` | ✓ known |
| off W2 `assert (u + [k] + v)[..\|u\|] == u;` | ✗ postcondition `ensures Spells(t, InOrder(t))` |

Here the equation itself is needed, not only the mention: `u + [k] + v` is `(u + [k]) + v`, and
`|u|` is not the length of its front operand, so Dafny does not know the slice by itself
(measured: `var front := (u + [k] + v)[..|u|];` fails). The exercise's `Cat` case is the simpler
`u + v`, with no middle element.

## Traps

- **`{:induction false}` on both lemmas.** Without it, `EmptySound` verifies with an empty body,
  and `WitnessOk` needs only the Cat case's assert. With it, an empty `EmptySound` gives one
  postcondition error at the opening brace and an empty `WitnessOk` two. The attribute covers only
  the lemma it is on: a helper lemma without it gets automatic induction back. Write the
  inductions in the two lemmas themselves.
- **`Star` is never empty.** `Star(s)` matches `[]` even when `s` is `Empty`. `Star(s) =>
  IsEmpty(s)` makes `EmptySound` false for `Star(Empty)`; with the solution's lemmas it shows as
  "missing case in match statement: Star(_)" at `EmptySound`'s `match`.
- **`Alt` is `&&`, `Cat` is `||`.** Emptiness flips the connective: `Alt` reads "r1 or r2",
  yet it is empty only when both sides are; `Cat` reads "r1 and then r2", and it is empty when
  either side is. `||` for `Alt` gives five "a precondition for this call
  could not be proved" errors at `EmptySound`'s Alt calls (`./check` prints the first two and
  counts five on its last line; `./check -v` prints all five).
- **The same choice in `Witness` and `WitnessOk`.** In the Alt case, `WitnessOk` must call itself
  on the part `Witness` picked. With `if !IsEmpty(r1)` in `Witness` and `if !IsEmpty(r2)` in
  `WitnessOk`, the lemma fails on its first branch when both parts are non-empty (one postcondition
  error, related location Alt's `||` in `Matches`).
- **The forall statement needs its `ensures`.** With an `if` in the body and no `ensures`, Dafny
  warns that the conclusion "will not be known outside the forall statement", plus a no-trigger
  warning, both errors under the checker, and the Cat case fails. A statement with no `ensures`
  works only when its body is a single lemma call: measured, `if IsEmpty(r1) { forall i | 0 <= i
  <= |w| { EmptySound(r1, w[..i]); } } else { … r2, w[i..] … }` verifies too.
- **A `requires` added after `// END SPEC` must hold where `IsEmptyDecides` calls the lemma.**
  The frozen region ends at the signature, so a clause written between `// END SPEC` and the
  body's `{` is yours. `IsEmptyDecides` calls `EmptySound(r, w)` knowing only `IsEmpty(r)`, for
  any `w`, and `WitnessOk(r)` knowing only `!IsEmpty(r)`: measured, `requires false` on both,
  with `IsEmpty` answering `true`, fails with one precondition error at the `EmptySound` call.
- **A "missing case" error means `IsEmpty` is wrong.** `Witness` and the lemmas may omit the
  constructors their `requires` rules out. If `IsEmpty` answers wrongly for one, the omitted case
  becomes reachable and Dafny reports the `match` instead of a postcondition.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| skip a constructor in a `match` | a `requires` that rules it out (`requires !IsEmpty(r)` rules out `Empty`) | R1 |
| call a function or lemma with a `requires` on a part | an `if` that proves it first: `if !IsEmpty(r1) then Witness(r1) else Witness(r2)` | R1 |
| guard a recursive call | `if l.Leaf? then k else R1_Leftmost(l)` | R1 |
| prove "no split of `w` works" | `forall i \| 0 <= i <= \|w\| ensures !(A(w[..i]) && B(w[i..])) { … }` | R2 |
| the per-split fact from a lemma | call it in the body at `w[..i]` or `w[i..]` | R2 |
| prove "some split of `u + v` works" | mention the split: `assert (u + v)[..\|u\|] == u;` | R3 |
| a split with a middle element | `assert (u + [k] + v)[..\|u\|] == u;` (here the equation itself is needed) | W2 |
| structural induction with auto-induction off | `match r case Cat(r1, r2) => L(r1); L(r2); …` | W1, W2 |
| emptiness of each constructor | `Empty`: yes; `Eps`, `Chr`, `Star`: no; `Alt`: both parts; `Cat`: either part | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
