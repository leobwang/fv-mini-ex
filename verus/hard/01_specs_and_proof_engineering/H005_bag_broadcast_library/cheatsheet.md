# H005 · A broadcast lemma library behind a closed count: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`, `Seq`
with `push`, `drop_last`, `subrange`, `update` and `+`. E031: `broadcast use` of a vstd group. E068:
a `broadcast proof fn` with `#[trigger]`, listed in a group of your own. E078: a broadcast lemma's
statement and trigger, fired several times in a chain, and the `=~=` step that unfolds a
last-element spec fn at a `push`. M002: a `pub closed spec fn` behind a `mod`, used through exported
lemmas. **New here:** a library of broadcast lemmas designed for clients you cannot touch, a
`pub broadcast group` used by its path from outside the module, a broadcast lemma proved by
induction, a `requires` on a broadcast lemma, reshaping a term with `=~=` so that a trigger matches
it, and induction outside a module where the group is the only source of facts.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), `✗ rejected: …` (it does not compile), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H005` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on a client's `ensures` | the group's lemmas, fired at every matching term, do not give the client's equation: a statement too weak (a missing case, a guard), or a trigger the client's terms never match | state the lemma for every case, and trigger on the term shape the client contains (R1) |
| postcondition not satisfied, on a library lemma's `ensures` | the lemma's own proof is missing a step; everything that uses the lemma still trusts its statement | the `=~=` step (R4), or the recursive call (R2) |
| postcondition not satisfied, and nothing about a lemma whose `requires` was not provable | a broadcast lemma's `requires` is a silent filter: where it cannot be proved, the lemma adds nothing, and no error says so (R3) | make the `requires` provable at the client's terms, or the statement unconditional |
| function body check: Resource limit (rlimit) exceeded, on many functions at once, after a long run | a matching loop: a trigger whose fact creates new terms that match the trigger again, without end | trigger on the composite term (`count(a + b, x)`), not on its parts |
| trigger does not cover variable i | the `#[trigger]` term does not mention every parameter, so a match could not choose a value for it | trigger on a term that mentions all of them: `count(s.update(i, v), x)` |
| recursive function must have a decreases clause | a lemma calls itself without `decreases` (nothing is verified) | a `decreases` clause after the `ensures`, on the argument that shrinks |
| could not prove termination | the recursive call is not on a smaller argument (R2's probe) | call on `s.drop_last()`, under `s.len() > 0` |
| reveal/fuel statement is not allowed here because the function … is marked 'closed' | outside its module a closed body stays hidden; `reveal` is for opaque functions | use the group (R1) |
| … is not a broadcast proof fn | a name listed in a `broadcast group` was declared without `broadcast` | keep `pub broadcast proof fn` (frozen here) |
| error[E0283]: type annotations needed | `if c { 1 } else { 0 }` in a statement: the literals' type is not fixed | write `1int`/`0int` or `1nat`/`0nat` |

When a client's postcondition fails, `note: diagnostics via expansion` shows the clause as the
verifier sees it, e.g. `clip(nat, count(old(s).update(old(i), 9), 7) + 1) == count(old(s), 7)`.
`old(s)` is the parameter `s` as passed in, and `clip(nat, e)` is `e` cast to `nat` (`count(..) + 1`
is computed as an `int`).

---

## Part 1 · `lemma_count_empty` and `lemma_count_push`

Statement: `count(s, x)` is the number of indices `i` with `s[i] == x`, defined from the right:
`0` on the empty sequence, otherwise `count(s.drop_last(), x)` plus 1 if `s.last() == x` and plus 0
if not. It lives in `mod bag` as a `pub closed spec fn`. The two lemmas' signatures
`pub broadcast proof fn lemma_count_empty(x: int)` and
`pub broadcast proof fn lemma_count_push(s: Seq<int>, y: int, x: int)` are frozen; their `ensures`
(a placeholder that is always true in the stub) and bodies are the hole. The four clients sit in
their own frozen `mod clients`, which imports `count` and `group_bag` from `bag`; the crate root
imports them with the frozen `use bag::{count, group_bag};`. client_push's goal is
`count(Seq::<int>::empty().push(1).push(2).push(1), 1) == 2`, and its body is frozen as
`broadcast use group_bag;`.

### A closed function and its exported group

**R1 · `pub closed spec fn` with a `pub broadcast group`, imported with `use m::group;` and used as
`broadcast use group;`** changes the **context** outside the module. There `total` is a bare name:
the verifier does not know its body, not even for the empty sequence, and `reveal` cannot open it.
The group, switched on by `broadcast use group_tot;` (the full path `tot::group_tot` works too), is
the only source of facts. From that line on, every term that matches one of the
group's triggers gets that lemma's fact, and the facts chain: in `r1_outside` the push lemma fires
on `total(E.push(4).push(5))` and on `total(E.push(4))`, and the empty lemma fires on `total(E)`,
where `E` is `Seq::<int>::empty()`. Inside the module the body is visible: `lemma_total_empty` needs
no proof, and `lemma_total_push` needs only E078's `=~=` step. Placeholders: module `tot` exports
`total(s)`, the sum of the elements of `s: Seq<int>` (it peels off the last element, like `count`),
and `group_tot`.

| Experiment | Verifier |
|---|---|
| probe `assert(total(Seq::<int>::empty()) == 0);` | ✗ unknown |
| probe `reveal(total);` | ✗ rejected: marked 'closed' and thus its body is not visible here |
| off R1 `broadcast use group_tot;` | ✗ postcondition `total(Seq::<int>::empty().push(4).push(5)) == 9,` |

The first probe sits above the `broadcast use` line, so the group is not in force yet, and the body
of `total` is hidden: the verifier does not know `total(E) == 0`. The library's job is to make every
client goal reachable from the triggers it contains. For the exercise that means one lemma per
operation the clients apply (the empty sequence, `push`, `+`, `update`), each triggered on the
operation's term: `count(Seq::<int>::empty(), x)`, `count(s.push(y), x)`, `count(a + b, x)`,
`count(s.update(i, v), x)`. Each such term mentions every parameter of its lemma, which a trigger
must.

## Part 2 · `lemma_count_concat`

Statement: the signature `pub broadcast proof fn lemma_count_concat(a: Seq<int>, b: Seq<int>, x: int)`
is frozen; you write its `ensures`, its `decreases` and its proof. client_concat's goal is
`count(a + b + c, x) == count(c + b + a, x)`: the lemma fires on both sides, twice each, down to
`count(a, x)`, `count(b, x)` and `count(c, x)`.

### Induction inside a broadcast lemma

**R2 · a broadcast proof fn proved by induction** changes the **goal list** of its own proof only.
It calls itself directly on a shorter argument, which adds the induction hypothesis to the
**context**, and `decreases` (written after its `ensures`) adds a termination **goal** at that call.
How it is used does not change: from outside, its fact still comes from its trigger. The step is the
one for any last-element spec fn: an `=~=` assert that moves `drop_last` inside the operation,
here `neg(s).drop_last() =~= neg(s.drop_last())`, so that `total(neg(s))` unfolds onto
`total(neg(s.drop_last()))`, the term the hypothesis is about. The empty case needs no step.
`r2_use` then shows the lemma chaining with the push lemma from outside. Placeholders: `neg(s)`,
the elementwise negation `s.map_values(|v: int| -v)`; `r2_total_neg` in module `tot`.

| Experiment | Verifier |
|---|---|
| probe `r2_total_neg(s);` | ✗ termination `r2_total_neg(s);` |
| off R2 `assert(neg(s).drop_last() =~= neg(s.drop_last()));` | ✗ postcondition `#[trigger] total(neg(s)) == -total(s),` |
| off R2 `r2_total_neg(s.drop_last());` | ✗ postcondition `#[trigger] total(neg(s)) == -total(s),` |

For the exercise: the same two lines, for `+` instead of `neg`. Which operand you induct on
decides whether the `drop_last` step can be stated at all; `count`, like `total`, peels the last
element.

## Part 3 · `lemma_count_update` (milestone `lemma_count_split`)

Statement: the signature `pub broadcast proof fn lemma_count_update(s: Seq<int>, i: int, v: int, x: int)`
with `requires 0 <= i < s.len()` is frozen. client_update asks, for an entry `s[i] == 7` replaced
by 9, that the count of 7 drops by one and the count of 9 grows by one. client_swap asks that
`count(s.update(i, s[j]).update(j, s[i]), x) == count(s, x)` for any `i`, `j` in range, `i == j`
included. The milestone `lemma_count_split` (private to `bag`) writes `count(s, x)` as the count
of the part before `i`, plus 0 or 1 for `s[i]`, plus the count of the part after `i`.

### A requires on a broadcast lemma

**R3 · `requires P` on a broadcast lemma** changes **when** it adds its fact. The fact is
`P ==> ensures` at the matched term, so the lemma helps only where `P` is provable there. If it is
not, nothing reports it: no error at the `broadcast use` line, no "precondition not satisfied";
the lemma silently adds nothing, and the error appears on the goal that needed the fact.
Placeholders: `r3_total_last(s)`, `requires s.len() > 0`,
`ensures #[trigger] total(s.drop_last()) == total(s) - s.last()`.

| Experiment | Verifier |
|---|---|
| off R3 `t.len() >= 1,` | ✗ postcondition `total(t.drop_last()) + t.last() == total(t),` |

For the exercise: in client_swap the second update's `requires` is `0 <= j < s.update(i, s[j]).len()`,
which the verifier proves from vstd's length fact about `update`, so the lemma fires twice. A guard
you add yourself, such as `s[i] != x ==> …`, works the same way as a `requires`: client_update has
`s[i] == 7` and asks about 7, so the guarded fact never applies there.

### Reshaping a term so a trigger matches it

**R4 · `assert(s =~= T);` with `T` built from the lemma's operations** changes the **context**: it
adds `s == T`, and a trigger matches a term up to the equalities the verifier knows. `total(s)`
matches no trigger as it stands; after the assert `s` equals a push of a push, so `total(s)` matches
the push lemma's trigger, and so does the shorter term the first firing produces. One assert can
make several lemmas fire on one term. Placeholders: `s: Seq<int>` with `s.len() >= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(total(s) == total(s.subrange(0, s.len() - 2)) + s[s.len() - 2] + s.last());` | ✗ unknown |
| off R4 `assert(s =~= s.subrange(0, s.len() - 2).push(s[s.len() - 2]).push(s.last()));` | ✗ postcondition `total(s) == total(s.subrange(0, s.len() - 2)) + s[s.len() - 2] + s.last(),` |

For the exercise: inside `bag`, `lemma_count_split` switches on your own lemmas by name (R1's
cheatsheet row) and needs one reshape of `s` that both the concat and the push trigger can match.
In `lemma_count_update`, `=~=` also proves the other kind of fact the split leaves open: that two
differently built sequences are equal, so their counts are too.

## Part 4 · `lemma_count_le_len` (milestone `lemma_count_drop_last`)

Statement: `count(s, x) <= s.len()` for every `s` and `x`, proved OUTSIDE `bag`, where `count` is
closed. The milestone `lemma_count_drop_last` (also outside `bag`) recovers `count`'s one-step
unfolding from the group: for `s.len() > 0`, `count(s, x)` is `count(s.drop_last(), x)` plus 0 or 1.

### Worked combinations

**W1 · R1 + R4 + induction outside the module:** `total(s) >= 0` when every element of `s` is
`>= 0`. Outside `tot`, `total(s)` unfolds only through the group. So each case first reshapes `s`
(R4): into the empty sequence, where the empty lemma fires, or into `s.drop_last()` pushed with
`s.last()`, where the push lemma fires. The recursive call on `s.drop_last()` is the induction
hypothesis, with `decreases s.len()`.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use group_tot;` | ✗ postcondition `total(s) >= 0,` |
| off W1 `assert(s =~= Seq::<int>::empty());` | ✗ postcondition `total(s) >= 0,` |
| off W1 `assert(s =~= s.drop_last().push(s.last()));` | ✗ postcondition `total(s) >= 0,` |
| off W1 `w1_nonneg(s.drop_last());` | ✗ postcondition `total(s) >= 0,` |

The milestone `lemma_count_drop_last` packages one of W1's reshapes as a lemma, so that the
induction can call it instead of repeating it.

## Traps

- **Trigger concat on the concatenation, not on its parts.** `#![trigger count(a, x), count(b, x)]`
  is accepted, and the lemma verifies. But each firing creates a new term `count(a + b, x)` that
  pairs with every other count term, without end: a matching loop. Measured at the learner's
  limit: "function body check: Resource limit (rlimit) exceeded" on all seven functions that use
  the lemmas (the four clients, both milestones, `lemma_count_le_len`), and the run takes about a
  minute. Not every loop shows up like this: a self-feeding trigger whose fact is trivial, or a
  single-term chain such as `total(s)` producing `total(neg(s))`, gave up quickly and verified.
- **No guard on the update lemma.** `s[i] != x ==> #[trigger] count(s.update(i, v), x) == …`
  verifies, but client_update (which has `s[i] == 7` and asks about 7) and client_swap fail. The
  statement has to cover every case the clients reach.
- **Mind nat and int in the update statement.** `count` is a `nat`, but `count(..) - 1` is an `int`:
  a statement with a subtraction is an `int` equation, which is fine as long as both sides make
  sense there (or move a term to the other side and add instead). Bare `1`/`0` inside an `if` give
  "type annotations needed".
- **An `if` after `+` needs no parentheses.** `count(s, x) + if c { 1nat } else { 0nat }` is an
  ordinary operand, as in the frozen milestone ensures; operators written after its `else { }`
  block still apply, with their usual precedence (measured: `a + if c { 1int } else { 0int } * 2 == a + (if c
  { 2int } else { 0int })` verifies). Parentheses do no harm and read better mid-expression.
- **The trigger must mention every parameter.** On `count(s, x)` instead of the update term:
  "trigger does not cover variable i".
- **`count` stays closed outside `bag`.** `reveal(count)` is rejected, and without
  `broadcast use group_bag;` nothing at all is known about `count` there. A goal term such as
  `count(s, x)` with a plain `s` matches no trigger until an `=~=` assert reshapes `s` (R4).
- **The empty lemma is needed even though it is trivial to prove.** client_push starts from
  `Seq::<int>::empty()`, and `lemma_count_le_len`'s base case needs `count(s, x) == 0` for an empty
  `s`, which the empty lemma gives only once its trigger term appears (R4).
- **A wrong proof inside a lemma shows up in the lemma, not in its clients.** Clients trust the
  statement. If a client fails, look at the statement and the trigger; if a library lemma fails,
  look at its proof.
- **`decreases` goes after the `ensures`** of `lemma_count_concat` and `lemma_count_le_len`, before
  `{`. Without it: "recursive function must have a decreases clause", and nothing is verified.
- **The group, the parameter lists and the clients are frozen, and the name `bag` is banned
  outside the spec regions.** You cannot add a lemma for one client to `group_bag`, so the four
  statements must serve all clients. Lemmas added elsewhere do not reach the clients either. A
  `broadcast use` at the crate level does not reach the functions in `mod clients` (measured:
  a correct update lemma switched on that way, with the group's update lemma left as the
  placeholder, still leaves client_update's two ensures and client_swap's failing). A lemma you add
  inside `bag` can be called only inside `bag`: reaching it from outside means writing `bag::…`,
  and `./check` rejects that with "banned for this problem: bag". Outside `bag`, use the frozen
  imports `count` and `group_bag`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma about a closed fn, usable by its trigger from outside | `pub broadcast proof fn l(..) ensures #[trigger] f(op(..)) == …,` inside the `mod` | R1 |
| switch an exported group on | `use m::group;` once, then `broadcast use group;` (from that line to the end of the block) | R1 |
| switch your own lemmas on inside the module | `broadcast use lemma_a, lemma_b;` | R1 |
| the trigger of a library lemma | the term of the operation it describes, mentioning every parameter: `count(a + b, x)` | R1 |
| a broadcast lemma by induction | `decreases s.len(),` after `ensures`; `if s.len() > 0 { assert(op(s).drop_last() =~= op(s.drop_last())); l(s.drop_last()); }` | R2 |
| a lemma that fires only in range | `requires 0 <= i < s.len(),` (a silent filter: no error where it fails) | R3 |
| make a term match a trigger | `assert(s =~= s.drop_last().push(s.last()));` / `assert(s =~= Seq::<int>::empty());` | R4 |
| several lemmas at once on one term | `assert(s =~= T);` with `T` built from several lemmas' operations, nested | R4 |
| induction outside a closed module | `broadcast use group;`, reshape each case with `=~=`, recursive call | W1 |
| a 0-or-1 correction in an equation | `e + if c { 1nat } else { 0nat }` (or `1int`/`0int`; parenthesize mid-expression) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
