# M176 · Stacked Landlock layers only restrict: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sequences and slices, set operators,
recursive predicates, `multiset(s)`, and E121 (`Rule`, `Granted`, the prefix test `<=`, and its
proof that one more rule never removes a right: a forall statement over set members, `:|` for the
rule index, the assert `(rules + [r])[i] == rules[i]`). **New here:** a lemma of your own that
characterizes a recursive predicate (it says the same thing with the recursion's order taken out),
proved by a recursive lemma call; reusing that one lemma for three theorems by calling it at every
sequence they mention; turning `multiset(a) == multiset(b)` into membership; and naming a member
so that a known `forall` over the members applies to it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M176` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| … + Related location: this proposition could not be proved, at the `\|\|` of `Allows` (`InAll` in the guide) | the verifier unfolded the recursive predicate one level and could not prove what it got: it does not know the predicate on the rest of the sequence | the characterization lemma, called at that sequence (R2); if it is called everywhere already, a member the `forall` was never applied to (R4) |
| … + Related location: this proposition could not be proved, at the body of `Has` (the guide) | the verifier could not prove the unfolded predicate for one set: the known `forall` was not applied to it | mention that set as a member (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the verifier cannot prove the called lemma's `requires` at these arguments | a fact that rewrites the argument into the form the `requires` needs |
| possible violation of postcondition of forall statement | inside a forall statement, the body does not establish its `ensures` for an arbitrary member | the witness and index steps of E121 |
| assertion might not hold | the asserted fact is not known there | the step that would supply it (R3 for membership from a multiset equation, R4 for a `forall` at one member) |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call on an argument that is not smaller (`L(ls)` inside `L(ls)`) | call it on `ls[1..]`, under `if \|ls\| > 0` |

---

## Part 1 · `AddLayerRestricts`

Statement: if a stack of layers with one more layer `l` on top allows `req` on `path`, then the
stack without `l` allows it too. Stacking a layer can only take access away. (Inside one layer it
is the other way round: E121 showed that adding a *rule* never removes access, and Part 3 uses
that.)

**The Landlock model** (ABI v1, the four filesystem rights `Execute`, `WriteFile`, `ReadFile`,
`ReadDir`, path-beneath rules only): a path is the list of its components, `[]` being `/`. The
kernel hands Landlock a resolved path, so no component is `""`, `"."` or `".."`; the model keeps
the plain type `seq<string>` because no lemma here depends on it. `Rule(parent, access)` grants
the rights in `access` on `parent` and on every path below it, and `Granted(rules, path)` collects
the rights of every rule whose `parent` is a prefix of `path`. A `Layer(handled, rules)` is one
ruleset: it restricts only the rights in `handled`, so `LayerAllows(l, path, req)` is
`req * l.handled <= Granted(l.rules, path)` (`*` is set intersection). The real
`landlock_add_rule` rejects a rule whose `access` is not inside `handled` (`EINVAL`); the model
allows such a rule, which changes nothing, because only `req * l.handled` is checked. A process
that calls `landlock_restrict_self` once per layer gets the stack `ls`, and `Allows(ls, path, req)`
checks `ls[0]` and then, recursively, `ls[1..]`.

### Characterizing a recursive predicate

**R1 · a recursive lemma call `R1_char(ss[1..], y);`** changes the **context**: it is the induction
hypothesis, the lemma's own `ensures` for the sequence without its first element. The lemma here
is a characterization: it says what `InAll` (the guide's `Allows`) means with membership `s in ss`
instead of the front-to-back recursion, so the order is gone from the statement. Inside
`if |ss| > 0`, two facts are known with no step (the probes): `InAll` unfolds one level, and
`s in ss` splits into `s == ss[0]` or `s in ss[1..]`. Only the fact about the rest `ss[1..]` needs
the call. The guide lemma carries `{:induction false}` so the step can be toggled; with the
attribute left off, Dafny does this induction by itself and the empty body verifies (your own
helper in the exercise may do the same). Placeholders: `ss: seq<set<int>>`, `y: int`,
`Has(s, y)` = `y in s` (the guide's `LayerAllows`), `InAll(ss, y)` = `y` is in every set of `ss`.

| Experiment | Verifier |
|---|---|
| probe `assert InAll(ss, y) <==> Has(ss[0], y) && InAll(ss[1..], y);` | ✓ known |
| probe `assert forall s :: s in ss <==> s == ss[0] \|\| s in ss[1..];` | ✓ known |
| off R1 `R1_char(ss[1..], y);` | ✗ postcondition `ensures InAll(ss, y) <==> forall s :: s in ss ==> Has(s, y)` |

### Using the characterization

**R2 · calling the characterization `R1_char(t, y);` at a sequence `t`** changes the **context**:
`InAll(t, y)` is now known to mean "`y` is in every set in `t`". A statement about several
sequences needs the call at **each** of them, the ones in the `requires` and the one in the
`ensures` alike; one missing call and the verifier is back to unfolding the recursion one level
(the related location at `||`). After the calls the goal is about membership only, and membership
in a written `ss + ts` (or `ls + [l]`) is known by itself. Placeholders as in R1, plus a second
list `ts`.

| Experiment | Verifier |
|---|---|
| probe `assert forall s :: s in ss + ts ==> s in ss \|\| s in ts;` | ✓ known |
| off R2 `R1_char(ss, y);` | ✗ postcondition `ensures InAll(ss + ts, y)` |
| off R2 `R1_char(ts, y);` | ✗ postcondition `ensures InAll(ss + ts, y)` |
| off R2 `R1_char(ss + ts, y);` | ✗ postcondition `ensures InAll(ss + ts, y)` |

The exercise's first lemma is R2 run the other way: one longer stack in the `requires`, the
shorter one in the `ensures`, and `LayerAllows` for `Has`.

## Part 2 · `LayerOrderIrrelevant`

Statement: two stacks that hold the same layers, each the same number of times
(`multiset(a) == multiset(b)`), allow exactly the same requests: the order of the
`landlock_restrict_self` calls does not matter. Your Part 1 helper does most of the work again.

### Membership from a multiset equation

**R3 · `assert forall x :: x in u <==> x in multiset(u);`** changes the **context**.
`multiset(u) == multiset(v)` is an equation between multisets, and the verifier relates it to
sequence membership `x in u` only at terms `x in multiset(u)` that occur in the proof. The assert
puts that term in for every `x`; afterwards membership in `u` carries over to `v`. Asserting the
membership equivalence of `u` and `v` directly is not known (the second probe): the multiset
terms are missing there. Placeholders: `u v: seq<int>` with `multiset(u) == multiset(v)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in multiset(u) ==> x in multiset(v);` | ✓ known |
| probe `assert forall x :: x in u <==> x in v;` | ✗ unknown |
| off R3 `assert forall x :: x in u <==> x in multiset(u);` | ✗ postcondition `ensures forall x :: x in u ==> x in v` |

### Worked combination

**W1 · R2 + R3:** a list `a` whose sets all occur in `b` (`multiset(a) <= multiset(b)`: each set
occurs in `b` at least as often as in `a`) keeps `InAll`. The characterization at both lists (R2)
turns the goal into membership; the multiset assert (R3) supplies the membership.

| Experiment | Verifier |
|---|---|
| off W1 `R1_char(a, y);` | ✗ postcondition `ensures InAll(a, y)` |
| off W1 `R1_char(b, y);` | ✗ postcondition `ensures InAll(a, y)` |
| off W1 `assert forall s :: s in a <==> s in multiset(a);` | ✗ postcondition `ensures InAll(a, y)` |

The exercise's second lemma is W1 with `==` between the multisets, and the conclusion in both
directions (`Allows(a, …) == Allows(b, …)`) on layers.

## Part 3 · `AddRuleKeepsAccess`

Statement: `AddRule(l, r)` is the ruleset `l` with the rule `r` appended (one more
`landlock_add_rule` before `l` is enforced), with the same `handled` set. If the stack with `l` on
top allows `req` on `path`, so does the stack with `AddRule(l, r)` on top: a rule only ever widens
its own layer, and the other layers are unchanged. This is where the Landlock structure enters
the proof: `LayerAllows(AddRule(l, r), path, req)` needs `Granted(l.rules, path)` to be inside
`Granted(l.rules + [r], path)`, which is E121's lemma. The verifier does not know it by itself
(the comprehension needs a witness index), so it goes in as a second helper with E121's proof.

### Applying a known forall to one member

**R4 · `assert t in ss + [t];`** changes the **context**. A known
`forall s :: s in ss + [t] ==> Has(s, y)` (what the characterization gives about a list) is used
only at sets the verifier sees named as members of `ss + [t]`. A goal about a *new* set built from
`t` (here `Has(t + u, y)`, which unfolds to `y in t + u`) never names `t` as a member, so the
forall is never applied to `t` and `y in t` is unknown (the probe). The assert names it; the same
holds for any term of the form `t in ss + [t]`, or the instance `Has(t, y)` itself. Placeholders as
in R1, plus one set `t` and a set `u` added to it.

| Experiment | Verifier |
|---|---|
| probe `assert y in t;` | ✗ unknown |
| off R4 `assert t in ss + [t];` | ✗ postcondition `ensures Has(t + u, y)` |

### Worked combination

**W2 · R2 + R4:** the last set `t` of a list grows to `t + u`, and `InAll` is kept. The
characterization at both lists (R2) turns the goal into "every set of `ss + [t + u]` contains
`y`"; for `t + u` that needs `y in t`, which the membership assert (R4) supplies.

| Experiment | Verifier |
|---|---|
| off W2 `R1_char(ss + [t], y);` | ✗ postcondition `ensures InAll(ss + [t + u], y)` |
| off W2 `R1_char(ss + [t + u], y);` | ✗ postcondition `ensures InAll(ss + [t + u], y)` |
| off W2 `assert t in ss + [t];` | ✗ postcondition `ensures InAll(ss + [t + u], y)` |

The exercise's third lemma is W2 with `AddRule(l, r)` for `t + u`. There is one more step: `y in t`
gives `y in t + u` by itself, but a right granted by `l.rules` is granted by `l.rules + [r]` only
through E121's lemma, called at `l.rules`.

## Traps

- **The first two spec lemmas carry `{:induction false}`.** Dafny does no induction on them, so an
  empty body fails with "a postcondition could not be proved on this return path" on the
  `ensures`. A helper you add without the attribute gets Dafny's automatic induction. The third
  lemma is not proved by induction and needs no attribute: its empty body fails all the same.
- **A helper stated with indices** (`forall i :: 0 <= i < |ls| ==> …ls[i]…`) verifies, but then
  all three spec lemmas fail with that postcondition error, as with empty bodies: a multiset
  equation and an appended layer are reached through membership `in`, not through indices.
- **The helper at only one of the stacks** leaves the postcondition error, with the related
  location at the `||` of `Allows`: the verifier went back to unfolding the recursion (R2).
- **A recursive call on the same stack** (`L(ls)` inside `L(ls)`) gives "cannot prove termination;
  try supplying a decreases clause". The call goes on the stack without its first layer, under a
  test that the stack is not empty.
- **A multiset equation is not membership.** Asserting directly that `a` and `b` have the same
  members gives "assertion might not hold" (R3's second probe). An R3-style assert that ties
  membership one way only (`==>`) leaves the postcondition error.
- **In Part 3, every call in place still fails** with the postcondition error at the `||` of
  `Allows` when the top layer was never named as a member of the first stack (R4): the error looks
  like a missing characterization call, but the missing fact is that one layer's instance.
- **Part 3 without E121's lemma** gives that same error. Asserting the inclusion of the two
  `Granted` sets in place of the helper call gives "assertion might not hold" on that assert:
  proving it needs E121's forall statement, and that forall statement without E121's index assert
  gives "possible violation of postcondition of forall statement".
- **A direct induction on Part 1** (no helper) also works, with a recursive call on the stack
  without its first layer and a sequence-equality assert that rewrites the tail of the appended
  stack (`ANNOTATION_EFFECTS.md`, *Common moves*). Without that assert the error is not a
  postcondition error but "a precondition for this call could not be proved" on the recursive
  call, with related locations at its `requires Allows(ls + [l], path, req)` and at the `||` of
  `Allows`: the verifier cannot see that the tail of `ls + [l]` has the form `… + [l]`. It does not
  help with Part 2, where the two stacks have different first layers.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive predicate's meaning with the order taken out | a helper lemma `ensures P(s) <==> forall x :: x in s ==> Q(x)` | R1 |
| prove such a helper by induction | `if \|s\| > 0 { L(s[1..]); }` (or no attribute and an empty body) | R1 |
| use it for a statement about several sequences | one call `L(t);` per sequence `t` the statement mentions | R2 |
| membership in `s + t` / `s + [x]` | nothing: known by itself | R2 |
| membership from `multiset(a) == multiset(b)` (or `<=`) | `assert forall x :: x in a <==> x in multiset(a);` | R3 |
| a known `forall x :: x in s ==> Q(x)` at one member `t` | `assert t in s;` (or `assert Q(t);`) | R4 |
| one more rule widens `Granted` | E121's lemma as a helper, called at the rule list | E121 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
