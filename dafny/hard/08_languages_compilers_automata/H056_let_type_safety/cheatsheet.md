# H056 · Type safety with let-bindings: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`, maps
(`m[k]`, `k in m`, `m[k := v]`), `Option` with `.Some?` and `.value`, and structural induction
under `{:induction false}` (`match t` plus a call of the lemma on each child, M091, M093).
**New here:** an induction call only on the branch where a child steps, naming a step's result
with `.value`, equalities of updated maps (shadowing and swapping), a lemma stated for every
context and called at an updated one (with `decreases t`), and induction on a step count (with
`decreases n`).

**Type safety** says a well-typed program never reaches a state where it is stuck: not a value,
and no rule applies (`Add(Num(1), Bool(true))` is such a state). The standard proof has two
halves. **Progress**: a closed well-typed term is a value or can take a step. **Preservation**: a
step keeps the type. Together, by induction on the number of steps, every term a well-typed term
reaches is well-typed, so by Progress it is not stuck (**Safety**). A **context** `g` gives the
free variables their types; a **closed** term has none, so it is typed in `map[]`.
**Substitution** `Subst(t, x, v)` replaces the free occurrences of `x`; `Let(x, e1, e2)` binds
`x` in `e2`, so a substitution for `x` stops there (the inner `x` **shadows** the outer).
Substitution can **capture** a variable when the substituted term has a free variable that a
binder catches; values here are constants with no variables, so that cannot happen.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H056` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (a `match` case, an `if` branch, or the body's opening brace) the context does not imply that `ensures` | the induction call on the child that steps (R1, R2), the call at the updated context (R4), or a map equality (R3) |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | a lemma call whose `requires` the context does not give: a term not known to be well-typed, or at another type | prove the type first (`ReducePreserves` before `Progress`, `Preservation` before the recursive call), or pass the type the rule gives (`TInt` for `Add`'s children) |
| cannot prove termination; try supplying a decreases clause | a recursive call where the default measure (the parameters in order) does not go down: the first parameter is a map, or a term after a step | `decreases t` (R4) or `decreases n` (R5) |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `o.value` where `o.Some?` is not known | read it only on the branch where the step happens (R2), or after `if o.Some?` |
| assertion might not hold | the asserted fact is not known at that point | the step that supplies it |

---

## Part 1 · `Progress`

Statement: a closed term (`TypeOf(map[], t)` is `Some`) that is not a value has a step
(`Step(t).Some?`). `Step` works in the leftmost child that is not yet a value, so the proof does
the same: the induction hypothesis is needed only for that child.

### A guarded induction call

**R1 · a lemma call inside the branch where the child is not finished** changes the **context**:
inside `if l.Node? { … }`, the call `R1_can(l);` adds the lemma's `ensures` at `l`. In the other
branch the function's own unfolding settles the goal, which the verifier does by itself. In the
exercise the branches are `if !IsValue(a) { … } else if !IsValue(b) { … }`, Step's own. The
lemma's `requires` at the child comes from unfolding the function in the parent: `t.Node?` here,
`TypeOf(map[], a).Some?` from `TypeOf(map[], Add(a, b))` there. Placeholders: `t: Tree`, `Trim`
(remove the leftmost node).

| Experiment | Verifier |
|---|---|
| probe `assert Trim(l).Some?;` | ✗ unknown |
| off R1 `R1_can(l);` | ✗ postcondition `ensures Trim(t).Some?` |

The probe sits just before the call: without the hypothesis, the verifier knows nothing about
`Trim(l)`.

## Part 2 · `Preservation`

Statement: if a closed term has type `T` and steps to `t2`, then `t2` has type `T`. The `Let`
case, `Let(y, v, e2)` stepping to `Subst(e2, y, v)`, is the milestone `SubstTyping`, stated for
every context `g`.

### Naming the result of a step

**R2 · `Trim(l).value` as a lemma argument** changes the **context**. From
`Trim(t) == Some(t2)` and `l.Node?`, unfolding `Trim(t)` one level shows `Trim(l)` is `Some`
(otherwise `Trim(t)` would be `None`) and `t2 == Node(Trim(l).value, k, r)`. So `.value` is
allowed there, and the call `R2_size(l, Trim(l).value);` meets its `requires`
`Trim(l) == Some(Trim(l).value)` by itself and adds the hypothesis about the trimmed subtree. In
the exercise: `Preservation(a, Step(a).value, TInt);`, where the third argument is the type that
`TypeOf`'s rule gives the child. Placeholders: `t t2: Tree`, `Size`.

| Experiment | Verifier |
|---|---|
| probe `assert Trim(l) != None;` | ✓ known |
| probe `assert t2 == Node(Trim(l).value, k, r);` | ✓ known |
| off R2 `R2_size(l, Trim(l).value);` | ✗ postcondition `ensures Size(t2) + 1 == Size(t)` |

### Equal maps

**R3 · `assert m1 == m2;` on two updated maps** changes the **context**. `env[s := a][s := b]`
and `env[s := b]` agree at every key, and the verifier knows that key by key, but
`Val(env[s := a][s := b], t)` and `Val(env[s := b], t)` are different terms until it knows the
two maps are equal. The assert proves the map equality key by key (extensionality); afterwards
the two applications are the same term. The two shapes the exercise needs:
**shadowing**, a second update of the same key wins, `m[x := A][x := B] == m[x := B]`; and
**swapping**, updates of two different keys commute,
`m[x := A][y := B] == m[y := B][x := A]` when `x != y`. Placeholders:
`env: map<string, int>`, `Val` (a term's value in `env`).

| Experiment | Verifier |
|---|---|
| off R3 `assert env[s := a][s := b] == env[s := b];` | ✗ postcondition `ensures Val(env[s := a][s := b], t) == Val(env[s := b], t)` |
| probe `assert env[x := a][s := b][x] == env[s := b][x := a][x];` | ✓ known |
| off R3 `assert env[x := a][s := b] == env[s := b][x := a];` | ✗ postcondition `ensures Val(env[x := a][s := b], t) == Val(env[s := b][x := a], t)` |

The probe shows the gap: one key at a time is known, the equality of the two maps is not used
until it is asserted.

### A lemma for every context

**R4 · a lemma over every map, called at an updated map** changes the **goal list**. Below a
binder the function runs with a bigger map (`Bound(env[s := k], body)` for a `Pin`;
`TypeOf(g[y := T1], e2)` for a `Let`). The hypothesis must be about that map, so the lemma takes
the map as a parameter and the binder case calls it at the updated map. That adds two goals. The
call must be at the map the function uses: a call at the old map adds a fact about the wrong
term. And termination: the default measure is the parameters in order, starting with the map,
which is not smaller at that call; `decreases t` measures the term instead. This is why
`SubstTyping` is stated for every `g` and not only for `map[]`, and why it says `decreases t`.
Placeholders: `env: map<string, int>`, `t: T`, `Bound` (names held by the environment),
`Names` (all names).

| Experiment | Verifier |
|---|---|
| off R4 `decreases t` | ✗ termination `R4_le(env[s := k], body);` |
| probe `assert Bound(env, t) == Bound(env[s := k], body);` | ✓ known |
| off R4 `R4_le(env[s := k], body);` | ✗ postcondition `ensures Bound(env, t) <= Names(t)` |
| probe `assert Bound(env[s := k], body) <= Names(body);` | ✗ unknown |

The last probe sits in `R4_wrong`, which assumes what a call at the old map, `R4_le(env, body)`,
would add: the goal at `env[s := k]` still does not follow.

## Part 3 · `Safety`

Statement: after `n` steps (`Reduce(t, n)`), a closed term of type `T` still has type `T`, and it
is a value or has a step. The milestone `ReducePreserves` is the first half, by induction on
`n`; `Progress` at `Reduce(t, n)` gives the second.

### Induction on a step count

**R5 · a recursive call on `n - 1` and the next state, with `decreases n`** changes the **goal
list**. The call is on the state after one step, which is not smaller than the current one
(`Next(x)` may be `3x + 1`; `Step(t).value` is not a part of `t`). The default measure is the
parameters in order, so it fails; `decreases n` measures only the count. The call adds the
hypothesis for the rest of the run. Placeholders: `x: int`, `n: nat`, `Iter(x, n)` (`n` Collatz
steps).

| Experiment | Verifier |
|---|---|
| off R5 `decreases n` | ✗ termination `R5_pos(Next(x), n - 1);` |
| probe `assert Iter(x, n) == Iter(Next(x), n - 1);` | ✓ known |
| off R5 `R5_pos(Next(x), n - 1);` | ✗ postcondition `ensures Iter(x, n) > 0` |

## Worked combinations

**W1 · R3 + R4:** setting a name `x` that `t` does not read leaves its value unchanged, for every
environment: `Val(env[x := a], t) == Val(env, t)`. Structural induction, every call at the map
the function uses. In the `Pin(s, k, body)` case with `s == x`, the `Pin` overwrites `x`: the
shadow step is all. With `s != x`: the call on `body` at `env[s := k]` (R4), then the swap step
to put the hypothesis's map, `env[s := k][x := a]`, in the goal's order (R3). `SubstTyping`'s
`Let` case has this shape: the `y == x` branch is the shadow step, the `y != x` branch the call
at `g[y := T1]` and the swap.

| Experiment | Verifier |
|---|---|
| off W1 `assert env[x := a][s := k] == env[s := k];` | ✗ postcondition `ensures Val(env[x := a], t) == Val(env, t)` |
| off W1 `W1_frame(env[s := k], x, a, body);` | ✗ postcondition `ensures Val(env[x := a], t) == Val(env, t)` |
| off W1 `assert env[x := a][s := k] == env[s := k][x := a];` | ✗ postcondition `ensures Val(env[x := a], t) == Val(env, t)` |

**W2 · R2 + R5:** `n` trims never make a tree bigger. Induction on `n`: when a trim happens, R2's
lemma at that step, then the lemma on the trimmed tree and `n - 1`. `ReducePreserves` has this
shape with `Preservation` for `R2_size`; without the first call, the recursive call's
`requires` (the trimmed term is well-typed) is what fails there.

| Experiment | Verifier |
|---|---|
| off W2 `R2_size(t, Trim(t).value);` | ✗ postcondition `ensures Size(TrimN(t, n)) <= Size(t)` |
| off W2 `W2_shrink(Trim(t).value, n - 1);` | ✗ postcondition `ensures Size(TrimN(t, n)) <= Size(t)` |

The exercise combines them: `Progress` is R1 per `Step` branch; `Preservation` is R2 per branch
plus `SubstTyping` (W1 with types for values, and a call on `e1` first); `Safety` is W2 followed
by one `Progress` call.

## Traps

- **`{:induction false}`.** Dafny proves `Progress` with an empty body by automatic induction, so
  the spec lemmas and the milestones carry `{:induction false}` and every recursive call is
  yours. A lemma of your own without the attribute gets the automatic induction back; give it
  `{:induction false}` too. This is a review rule that `./check` does not enforce: `Progress`
  calling a copy of itself without the attribute, with an empty body, verifies and prints PASS,
  and it is still a wrong solution.
- **The `Let` case of `Preservation` needs a lemma about open terms.** After the substitution,
  `e2` was typed in `map[][y := T1]`, not in `map[]`: no hypothesis about closed terms covers it.
  `SubstTyping` relates the two.
- **`SubstTyping` at `map[]` only is too weak.** Under an inner `Let` the context grows to
  `g[y := T1]`, and the hypothesis is needed there (R4). State it for every `g`.
- **`decreases t` and `decreases n`.** A map first in the parameter list, or a term after a step,
  is not smaller at the recursive call: "cannot prove termination". Keep the milestones'
  `decreases` clauses.
- **The order of updates matters to the verifier, not to the map.** The hypothesis for `e2` is
  about `g[y := T1][x := T]`; the goal is about `g[x := T][y := T1]`. Equal maps, different terms,
  until the swap assert (R3).
- **Shadowing is a separate case.** When the `Let` rebinds `x` (`y == x`), `Subst` leaves `e2`
  alone, and the goal's context is `g[x := T][x := T1]`: the shadow assert, no call on `e2`.
- **Pass the child's type, not `T`.** `Preservation(a, Step(a).value, TInt)` for `Add` and
  `Lt`; `TBool` for `If`'s condition; `e1`'s own type for `Let`
  (`var T1 := TypeOf(map[], e1).value;`). For `Lt`, `T` is `TBool` and a call at `T` fails its
  `requires`.
- **`Progress` needs no call on `Let`'s body or on `If`'s branches.** `Step` never works inside
  them; `e2` is not even closed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the hypothesis for the child that steps | `if !IsValue(a) { L(a); } else if !IsValue(b) { L(b); }` | R1 |
| the result of the child's step | `L(a, Step(a).value, TInt);` on the branch where `a` steps | R2 |
| name a known `Some`'s content | `var T1 := TypeOf(map[], e1).value;` | R2 |
| a second update of the same key | `assert m[x := A][x := B] == m[x := B];` | R3 |
| updates of two keys in the other order | `assert m[y := B][x := A] == m[x := A][y := B];` (`x != y`) | R3 |
| a hypothesis below a binder | state the lemma for every map `g`; call `L(g[y := T1], …, e2);` | R4 |
| termination when the map comes first | `decreases t` | R4 |
| induction on a step count | `if n > 0 && Step(t).Some? { …; L(Step(t).value, …, n - 1); }` with `decreases n` | R5 |
| frame / substitution lemma's binder case | shadow assert when the names are equal; call at the updated map + swap assert otherwise | W1 |
| a property kept by every step, for `n` steps | one-step lemma at the step, then the lemma on `n - 1` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
