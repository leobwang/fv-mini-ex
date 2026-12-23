# H106 · Noninterference for a while-free language: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `spec fn` and `proof fn`, `match`, `Box`,
`Vec` and its view `v@`, a recursive spec fn over an enum with `decreases`.
**New here:** structural induction in a `proof fn` (recursive calls as induction hypotheses),
memories as `spec_fn(nat) -> int` values, an induction hypothesis at another memory, a forall's
trigger, a lemma called under `if`, a two-run fact from a one-run lemma, exec recursion over
`&Box` children, the range test before a `Vec` read, and an exec checker with an extra parameter.

**Words.** *Noninterference* is the security property "secret inputs do not affect public
outputs": run the program twice, from two memories that agree on every public (Low) variable but
may differ on the secret (High) ones, and the two final memories still agree on every Low
variable. An attacker who sees only Low variables then learns nothing about the High ones. A
*security type system* (Volpano, Smith and Irvine, 1996) checks this statically. A direct flow
`l := h` is rejected because the assigned expression reads a High variable. An *implicit flow*
`if h { l := 1 } else { l := 0 }` copies `h`'s truth value into `l` without reading `h` in the
assignment; it is rejected with the *program counter level* `pc`: inside a branch on a High guard
`pc` is true, and then only High variables may be assigned. The language here has no `while`, so
every run ends and `run` is a plain recursive function; the Dafny (H108) and Lean (H149) versions
of this shared problem add a loop and compare only runs that end.

**Why the proof splits on the guard.** Under a Low guard both runs evaluate the guard to the same
value (`expr_ni`) and take the same branch, so the induction hypothesis on that branch relates
them. Under a High guard they may take different branches, and no hypothesis relates `c1`
in one run to `c2` in the other. *Confinement* fills the gap: a command typed at `pc = true` writes
no Low variable, so each run, on its own, ends with the Low variables it started with.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H106` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the end of the proof the context does not imply that clause. In an induction: an arm lacks a call | the missing induction hypothesis (R1, R4) or helper lemma call (R5, R6) |
| precondition not satisfied, at a lemma call, pointing at one of its `requires` | that `requires` is not known at the call | an earlier call that gives it (W1's first `Then` call), or call the lemma only in the case where it holds (R5) |
| precondition not satisfied at `v[i]` | the read's `i < v.len()` is not known | put the range test before the read, in the same `&&` / `\|\|` (R8) |
| could not prove termination | a recursive call whose argument is not a child of the `decreases` value | recurse on `*a`, `*c1`, not on the value itself (R1, R7) |
| recursive function must have a decreases clause | a recursive spec, proof or exec fn has no `decreases`. Verus stops before verifying | add `decreases e` (or `decreases c`) after `END SPEC`, or after a milestone's `ensures` |
| Could not automatically infer triggers for this quantifier | a `forall` whose only candidate terms are calls of a `spec_fn` value (`r1(z)`), which Verus does not pick by itself. Verus stops before verifying | guard it with a spec fn of the bound variable, as `below(z, lim)` or `high_var(hi, x)` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the topmost `✘` inside the case that failed; deeper `✘` lines under `wt(…)` or `high(…)` are the definition unfolded, not separate causes |

In the trees, `old(x)` is the parameter `x` as passed in (every parameter is printed that way), and
`tmp%` is an argument already computed, such as `run(*c1, m1)` in a call. A tree under `wt(…)` or
`high(…)` unfolds the definition through every `\|\|`, so it lists every way the clause could have
held, down to "reached fuel limit for recursion"; the top `✘` is what matters. When a conjunction
fails, both conjuncts can be marked: an `Assign` arm of `wt_e` that ignores `pc` gets
`!old(pc) ✘` and, beside it, `!(high(old(hi).view(), e)) ✘` with `high` unfolded below.

**Seeing the whole output.** `./check verus H106` prints the last 25 lines of Verus's output,
which can cut off the top of a ✔/✘ tree; an error that starts above them is listed by its message and
location. `./check -v verus H106`, or `tools/check-file` on `problem.rs`, prints all of it: use one of
them for the SKELETON checkpoints.

---

## Part 1 · `noninterference` (and the milestones `expr_ni`, `confinement`, `ni_high`)

Statement: if `c` is well typed at `pc = false` and `m1`, `m2` agree on every Low variable
(`low_eq(hi, m1, m2)`), then `run(c, m1)` and `run(c, m2)` agree on every Low variable.

### Induction on an AST

**R1 · a proof by structural induction**, `decreases t` and a `match t`, changes the **goal list**:
one goal per arm. In the `Max(a, b)` arm the recursive calls on `*a` and `*b` are the induction
hypotheses: each adds its `ensures` for that child to the context. `decreases t` accepts them
because a field of `t` is smaller than `t`; a call on `t` itself is rejected. The `Num` arm needs no
call: `val` unfolds one level by itself on a known constructor. Placeholders: `val(t, r)` (the value
of the term `t` in the register file `r`), `reads_below(t, lim)`, and the two-run goal
`val(t, r1) == val(t, r2)` under `same_below(lim, r1, r2)`.

| Experiment | Verifier |
|---|---|
| probe `r1_val_same(t, r1, r2, lim);` | ✗ termination `r1_val_same(t, r1, r2, lim);` |
| probe `assert(val(*a, r1) == val(*a, r2));` | ✗ unknown |
| off R1 `r1_val_same(*a, r1, r2, lim);` | ✗ postcondition `val(t, r1) == val(t, r2),` |
| off R1 `r1_val_same(*b, r1, r2, lim);` | ✗ postcondition `val(t, r1) == val(t, r2),` |

`expr_ni` is this shape over `Exp`: one call per child of `Add` and of `Lt`.

**R2 · a forall fact is used only at its trigger.** Once `same_below(lim, r1, r2)` is unfolded,
the context holds `forall|z: nat| below(z, lim) ==> r1(z) == r2(z)`, whose trigger is the term
`below(z, lim)`. It changes the **context** only where some `below(k, lim)` appears. In the `Reg(k)`
arm the context knows `k < lim` (from `reads_below`) but has no term `below(k, lim)`, so
`r1(k) == r2(k)` stays unknown. `assert(below(k as nat, lim));` puts the term there and the forall
fires at `k`. Verus does not pick a call of a `spec_fn` value such as `r1(z)` as a trigger by
itself ("Could not automatically infer triggers"), and a forall marked `#[trigger] r1(z)` would not
fire in R6, whose goal mentions `exec(p, r1)(z)`, not `r1(z)`. That is why the guide's forall is
guarded by the spec fn `below`, and the exercise's by `high_var(hi, x)`.
Placeholders: `below(z, lim)` (`z < lim`), the step in R1's `Reg` arm.

| Experiment | Verifier |
|---|---|
| probe `assert(r1(k as nat) == r2(k as nat));` | ✗ unknown |
| off R2 `assert(below(k as nat, lim));` | ✗ postcondition `val(t, r1) == val(t, r2),` |

In the exercise no step is needed: `high(hi, Var(x))` unfolds to `high_var(hi, x as nat)`, exactly
the trigger of `low_eq`'s forall, and `!high_var(hi, x)` is also what every forall goal assumes.

### Memories as functions

**R3 · a `spec_fn(nat) -> int` value** is a memory: `r(z)` reads register `z`, and a closure
`|z: nat| if z == k { v } else { r(z) }` builds a new one (`put` in the guide, `upd` in the
exercise). It unfolds by itself, so reading `put(r, k, v)` at `k` or elsewhere needs no step. A
forall goal such as `same_below(lim, r, put(r, k, v))` changes the **goal list** to one goal for an
arbitrary `z` with `below(z, lim)`; here `z < lim <= k` gives `z != k`. Placeholders: `put(r, k, v)`,
`lim <= k`.

| Experiment | Verifier |
|---|---|
| probe `assert(put(r, k, v)(k) == v);` | ✓ known |
| probe `assert(same_below(lim + 1, r, put(r, k, v)));` | ✗ unknown |

The second probe fails because `k` may equal `lim`: then register `k` is shown in `lim + 1` and
`put` changed it.

**R4 · an induction hypothesis at another memory** changes the **context**: the memory is a
parameter, so each recursive call chooses its own. In `Then(p1, p2)`, `p2` runs from
`exec(*p1, r)`, so the call on `*p2` is made at that memory; the two `same_below` facts, from `r` to
the middle and from the middle to the end, chain by themselves. `Pick` does not know which branch
runs, so it calls the lemma on both. Placeholders: `exec(p, r)`, `writes_from(p, lim)` (every `Set`
targets a register `>= lim`), the frame goal `same_below(lim, r, exec(p, r))`.

| Experiment | Verifier |
|---|---|
| off R4 `r4_frame(*p1, r, lim);` | ✗ postcondition `same_below(lim, r, exec(p, r)),` |
| off R4 `r4_frame(*p2, exec(*p1, r), lim);` | ✗ postcondition `same_below(lim, r, exec(p, r)),` |
| off R4 `r4_frame(*q1, r, lim);` | ✗ postcondition `same_below(lim, r, exec(p, r)),` |
| off R4 `r4_frame(*q2, r, lim);` | ✗ postcondition `same_below(lim, r, exec(p, r)),` |

`confinement` has this shape over `Cmd`. Its `Assign` arm needs nothing: at `pc = true`, `wt` says
the target is High.

### Lemmas that hold only in one case

**R5 · a lemma call inside `if c { … }`** changes the **context** only in that branch, and its
`requires` is a **goal** only there. `r1_val_same` needs `reads_below(u, lim)`, which the `requires`
gives only when `k` is a shown register; a scratch `k` needs no lemma, since `put` at `k >= lim`
leaves every shown register alone. Placeholders: `r5_set(k, u, …)` for the single command
`Set(k, u)`.

| Experiment | Verifier |
|---|---|
| probe `r1_val_same(u, r1, r2, lim);` | ✗ precondition `r1_val_same(u, r1, r2, lim);` · ✘ `reads_below(u, lim)` |
| off R5 `r1_val_same(u, r1, r2, lim);` | ✗ postcondition `same_below(lim, exec(Prog::Set(k, u), r1), exec(Prog::Set(k, u), r2)),` |

`noninterference`'s `Assign` arm has this split, on the label of the target.

### Two runs from a one-run lemma

**R6 · a two-run fact from a one-run lemma: call it once per run.** Each call adds "this run left
the shown registers as they were" to the **context**; with `same_below(lim, r1, r2)` the three
foralls chain by themselves (all three are triggered by `below(z, lim)`). There is no induction, so
the two runs may take different branches. Placeholders: `r6_both`, the frame lemma `r4_frame`.

| Experiment | Verifier |
|---|---|
| probe `assert(same_below(lim, r1, exec(p, r1)));` | ✗ unknown |
| off R6 `r4_frame(p, r1, lim);` | ✗ postcondition `same_below(lim, exec(p, r1), exec(p, r2)),` |
| off R6 `r4_frame(p, r2, lim);` | ✗ postcondition `same_below(lim, exec(p, r1), exec(p, r2)),` |

`ni_high` is this with `confinement`. Where `noninterference` uses it is the step the SKELETON
leaves to you: it needs a command typed at `pc = true`, and Verus unfolds `wt` one level by itself
on a known constructor.

### Worked combination

**W1 · R1 + R4 + R5: a two-run induction.** Two register files that agree on the shown registers,
run through the same `safe` program, still agree on them. `Set`: R5. `Then`: the call on `*p1`
relates the two middle files, and the call on `*p2` is made at those two middle files (R4) and needs
what the first call gave. `Pick`: the guard reads only shown registers, so R1 makes it equal in both
runs; then both runs take the same branch, and the calls on the branches relate them.

| Experiment | Verifier |
|---|---|
| off W1 `r5_set(k, t, r1, r2, lim);` | ✗ postcondition `same_below(lim, exec(p, r1), exec(p, r2)),` |
| off W1 `w1_safe(*p1, r1, r2, lim);` | ✗ precondition `w1_safe(*p2, exec(*p1, r1), exec(*p1, r2), lim);` · ✘ `same_below(lim, tmp%, tmp%)` |
| off W1 `w1_safe(*p2, exec(*p1, r1), exec(*p1, r2), lim);` | ✗ postcondition `same_below(lim, exec(p, r1), exec(p, r2)),` |
| off W1 `r1_val_same(g, r1, r2, lim);` | ✗ postcondition `same_below(lim, exec(p, r1), exec(p, r2)),` |
| off W1 `w1_safe(*q1, r1, r2, lim);` | ✗ postcondition `same_below(lim, exec(p, r1), exec(p, r2)),` |
| off W1 `w1_safe(*q2, r1, r2, lim);` | ✗ postcondition `same_below(lim, exec(p, r1), exec(p, r2)),` |

`safe` requires every guard to read only shown registers. The exercise allows High guards: that
`If` case is the one W1 does not cover.

## Part 2 · `typecheck` (and the milestones `high_e`, `wt_e`)

Statement: an exec `typecheck(hi, c)` whose result is `wt(hi@, false, *c)`.

### Recursion over `&Box` children

**R7 · an exec fn that recurses over a Box enum by reference**: with `t: &Term`, the children in a
`match` are `&Box<Term>`, and a recursive call takes them as they are. `decreases t` changes the
**goal list**: a termination goal at each recursive call; a call on `t` itself is rejected. Each
call's `ensures` is known afterwards, so `&&` (or `||`) of the two calls needs no proof.
Placeholders: `r7_reads_below_e(t, lim)` with `ensures b == reads_below(*t, lim as nat)`.

| Experiment | Verifier |
|---|---|
| probe `let again = r7_reads_below_e(t, lim);` | ✗ termination `let again = r7_reads_below_e(t, lim);` |

### The range test first

**R8 · `A && B` and `A || B` in exec code** evaluate `B` knowing `A` (for `&&`) or `!A` (for `||`):
that changes the **context** of `B`. So the range test goes first, and the read's **goal**
`x < f.len()` is known. Placeholders: `f: &Vec<bool>`, `x < f.len() && f[x]`.

| Experiment | Verifier |
|---|---|
| probe `let bad = f[x];` | ✗ precondition `let bad = f[x];` |

In the exercise a variable outside the table is High (`high_var`), so its label is an `||` whose
left side is the range test.

### A checker with an extra parameter

**R9 · a spec fn with an extra parameter** (`tidy`'s flag `inside`, `wt`'s `pc`) is computed by an
exec fn with the same parameter: each arm passes it on or changes it exactly as the spec fn does.
The entry point fixes its starting value, and its `ensures` says which one; another value is a
different spec, which changes the **goal**. Placeholders: `r9_tidy_e(p, lim, inside)` and the entry
point `r9_tidy(p, lim)` with `ensures b == tidy(*p, lim as nat, false)`.

| Experiment | Verifier |
|---|---|
| probe `return r9_tidy_e(p, lim, true);` | ✗ postcondition `b == tidy(*p, lim as nat, false),` · ✘ `tidy(old(p), old(lim), false)` |

`wt_e` is this for `wt`'s `pc`, and `typecheck` is its entry point.

## Traps

- **Under a High guard the induction hypothesis does not apply.** Calling `noninterference` on
  the branches of an `If` with a High guard gives "precondition not satisfied" on `wt(hi, false, c)`
  (✘ `wt(hi, false, c1)`): the branches are typed at `pc = true`, not `false`.
- **Under a Low guard, the runs must be shown to agree on the guard.** Without that, the two runs
  are not known to take the same branch, and the `If` arm fails its postcondition.
- **`expr_ni` only for a Low target.** Called unconditionally in the `Assign` arm, its requires
  `!high(hi, e)` fails for a High target with a High right side (✘ `!(high(hi, e))`).
- **`Seq` needs both calls, in order.** The call on `c2` is at `run(*c1, m1)`, `run(*c1, m2)` and
  needs `low_eq` of those two, which only the call on `c1` gives.
- **In `confinement`, the second part runs from the middle memory.** `confinement(hi, *c2, m)`
  proves a fact about the wrong run: "postcondition not satisfied".
- **`decreases` goes after `END SPEC`** (or after a milestone's `ensures`). Without it Verus stops
  before verifying: "recursive function must have a decreases clause".
- **The pc is the whole point of the checker.** An `Assign` arm that ignores `pc`
  (`x` High, or `e` Low) accepts `if h { l := 1 }`; the ensures `r == wt(hi@, pc, *c)` fails with
  ✘ `!old(pc)` (the tree also marks `!(high(old(hi).view(), e))`; see *Reading the verifier output*).
- **Out of range is High.** `high_var(hi, x)` is true for `x >= hi.len()`, so a program may name
  variables the table does not list; they are treated as secret.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a Box enum | `decreases t` · `match t { Term::Max(a, b) => { lemma(*a, …); lemma(*b, …); }, _ => {} }` | R1 |
| make a forall fact fire at `k` | mention its trigger: `assert(below(k as nat, lim));` | R2 |
| a memory with one register changed | `put(r, k, v)`, a closure `\|z: nat\| if z == k { v } else { r(z) }` | R3 |
| the second part of a sequence | `lemma(*p2, exec(*p1, r), …)`, at the memory the first part leaves | R4 |
| a lemma whose `requires` holds in one case | `if k < lim { r1_val_same(u, r1, r2, lim); }` | R5 |
| two runs from a one-run lemma | `r4_frame(p, r1, lim); r4_frame(p, r2, lim);` | R6 |
| a two-run induction | `lemma(*p1, r1, r2, …); lemma(*p2, exec(*p1, r1), exec(*p1, r2), …);` | W1 |
| exec recursion over `&Box` | `decreases t` · `Term::Max(a, b) => f(a, lim) && f(b, lim)` | R7 |
| read a flag table safely | `x < f.len() && f[x]` (range test first) | R8 |
| a checker with a flag | `fn f_e(…, inside: bool)` · entry point `f_e(…, false)` | R9 |
| see the whole error tree | `./check -v verus H106`, or `tools/check-file` on `problem.rs` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
