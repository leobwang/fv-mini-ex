# E068 · Your own broadcast lemma: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`, `Seq`,
`forall` with `#[trigger]`. E010 (*pow2 beats n*): induction is a `proof fn` that calls itself on a
smaller argument. E031 (*Swap keeps the multiset*): `broadcast use` switches on a vstd lemma group.
**New here:** declaring your own `broadcast proof fn` with `#[trigger]` terms, collecting it in your
own `broadcast group`, and switching that group on.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E068` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under client's `ensures`) | no broadcast lemma in force gives the fact | put the lemma's name in the group, and check that the group is the one `broadcast use` names (R1) |
| postcondition not satisfied, on the lemma's own `ensures` | the lemma itself is not proved | the recursive call (induction, E010) |
| trigger does not cover variable n | the `#[trigger]` terms do not mention every parameter, so Verus could not pick a value for `n` | mark a term containing `n` too: `#[trigger] f(m) <= #[trigger] f(n)` |
| … is not a broadcast proof fn (on the group) | a group lists a plain `proof fn` | write `broadcast proof fn` |
| found a cyclic self-reference in a definition | a module-level `broadcast use` of a group whose lemma is in the same module and recursive | write `broadcast use` inside the function body that needs it |
| warning: broadcast functions should have explicit #[trigger] | the lemma has no trigger, so Verus picked one | mark the trigger terms yourself |

A failed postcondition here shows no ✔/✘ tree: `note: diagnostics via expansion` repeats the clause
as the verifier sees it, with `old(s)` for the parameter `s` and `s.index(i)` for `s[i]`.

---

## Part 1 · `group_tri`

Statement: `tri(n) = 0 + 1 + … + n` (`tri(0) == 0`, `tri(n) == n + tri(n - 1)` for `n ≥ 1`). If
`s: Seq<nat>` is sorted (`s[i] <= s[j]` for all `0 <= i <= j < s.len()`), then
`tri(s[i]) <= tri(s[j])` for the same `i, j`. client's body is frozen as `broadcast use group_tri;`;
the hole is the group `group_tri` (empty in the stub) and the broadcast lemma you list in it.

### Broadcast lemmas and groups

**R1 · `broadcast proof fn` + `#[trigger]`, `broadcast group`, `broadcast use`** changes the
**context**. A `broadcast proof fn` is an ordinary lemma: it is proved like any other (here by
induction) and can still be called. It can also be switched on as a quantified fact,
`∀ m n. m <= n ⟹ pow3(m) <= pow3(n)`. The `#[trigger]` terms in its `ensures` say when that fact is
used: whenever the verifier meets `pow3(x)` and `pow3(y)` for some `x`, `y`, it instantiates
`m := x`, `n := y`, proves the `requires` (`x <= y`) if it can, and learns the conclusion. Together
the triggers must mention every parameter. `broadcast group g { l1, l2 }` names a list of broadcast
lemmas (or other groups); `broadcast use g;` switches them on from that line to the end of its
block. Placeholders: `pow3(n) = 3^n`, `n: nat`; `a <= b`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_pow3_mono,` | ✗ postcondition `pow3(a) <= pow3(b),` · ✗ postcondition `forall\|i: int\| 0 <= i < s.len() ==> #[trigger] pow3(s[i]) <= pow3(10),` |
| probe `assert(pow3(a) <= pow3(b));` | ✗ unknown |
| off R1 `broadcast use r1_group;` | ✗ postcondition `pow3(a) <= pow3(b),` |
| probe `assert(pow3(a) <= pow3(b + 7));` | ✓ known |
| probe `assert(pow3(b) <= pow3(a));` | ✗ unknown |

Removing the lemma from the group breaks every function that uses the group (`r1_use` and W1's
`w1_forall`): the group is empty, so `broadcast use` switches nothing on. The first probe sits
above the `broadcast use` line, so the fact is not yet in force there. Below it, any pair works
whose order is known (`a <= b + 7`); `pow3(b) <= pow3(a)` stays unknown because `b <= a` is not
known, so the lemma's `requires` fails for that pair.

### Worked combinations

**W1 · R1 inside a `forall`:** no call names the lemma's arguments, yet a quantified postcondition
verifies. For an arbitrary `i` the goal mentions `pow3(s[i])` and `pow3(10)`; that pair matches the
triggers, so the lemma is used at `m := s[i]`, `n := 10`, with `s[i] <= 10` from the `requires`. With
a plain lemma call you would write `assert forall|i: int| … implies … by { r1_pow3_mono(s[i], 10); }`.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use r1_group;` | ✗ postcondition `forall\|i: int\| 0 <= i < s.len() ==> #[trigger] pow3(s[i]) <= pow3(10),` |

The exercise is W1 with two indices: client's goal mentions `tri(s[i])` and `tri(s[j])`, and its
`requires` gives `s[i] <= s[j]`.

## Traps

- **client's body is frozen.** It cannot call your lemma, so the fact must reach it through
  `group_tri`. A plain `proof fn` listed in the group is rejected ("is not a broadcast proof fn").
- **The lemma still needs its proof.** Being broadcast changes how the lemma is used, not how it is
  proved: without the recursive call at `n - 1`, its own `ensures` fails (E010). client then
  verifies anyway (it trusts the lemma's statement), so read which function the error is in.
- **Mark both terms as triggers.** With `#[trigger]` on `tri(m)` only, Verus stops with "trigger
  does not cover variable n": from a single `tri(x)` it cannot pick `n`. With no `#[trigger]` at
  all the file verifies with a warning (Verus picks a trigger itself); the checker accepts that,
  but write the triggers so you know when the lemma fires.
- **`broadcast use` acts from its line on, in its block** (R1's first probe). In client it is the
  first line, so it covers the whole body.
- **Do not move `broadcast use group_tri;` to module level** (outside every function): with the
  recursive lemma in the same module, Verus reports "found a cyclic self-reference in a definition".
  In client it stays inside the body.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma usable as a quantified fact | `broadcast proof fn l(m: nat, n: nat) requires m <= n, ensures #[trigger] f(m) <= #[trigger] f(n),` | R1 |
| when it fires | whenever terms matching all the `#[trigger]` terms appear; every parameter must occur in a trigger | R1 |
| a named list of broadcast lemmas | `broadcast group g { l, }` | R1 |
| switch a group on, from here to the end of the block | `broadcast use g;` (inside a function body) | R1 |
| a monotonicity fact by induction | `decreases n` and `if m < n { l(m, (n - 1) as nat); }` | E010 |
| a quantified goal without `assert forall .. by` | `broadcast use g;` and let the triggers fire | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
