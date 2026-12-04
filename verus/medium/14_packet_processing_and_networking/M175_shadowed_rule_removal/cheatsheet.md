# M175 · Removing a shadowed rule: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` and `proof fn` with `requires`/`ensures`, recursive spec fns
with `decreases`, `Seq` with `s[k]`, `s.len()`, `s.drop_first()`, structs and enums, `Option`.
**New here:** an induction on an index with a recursive call on `s.drop_first()`, `s.remove(j)`
and the index shift between it and the tail, `assert forall … implies … by`, and writing out the
instance of a recursive call's `forall` so that it fires.

**Terms.** A *filter chain* is a list of rules checked in order: the first rule that *matches* a
packet decides its action (`Accept` or `Drop`), and the *default action* `d` applies when no rule
matches (iptables' chain policy). Rule `b` is *shadowed* by an earlier rule `a` when every packet
`b` matches is matched by `a` first, so `b` never decides anything; `covers(a, b)` is a sufficient,
syntactic test for this (each of `a`'s ranges contains `b`'s, and `a`'s protocol is "any" or equals
`b`'s). `rules.remove(j)` is `rules` without entry `j`: the entries after `j` move down by one. The model
gives every packet a destination port `dport`, also for protocols that have none (ICMP), so a
rule with `proto: None` and a narrow port range tests that field on every packet; real iptables
accepts `--dport` only together with `-p tcp` or `-p udp`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M175` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end of the lemma does not imply that clause | the induction hypothesis (R1), or the `=~=` assert that connects it to the goal (R2) |
| assertion failed, pointing at an `assert forall … by {` line | for an arbitrary value of the bound variable, the block does not prove the body | a lemma call inside the block (R3), or the instance assert of a recursive call's `forall` (R4) |
| assertion failed, pointing at a plain `assert(…)` | the asserted fact is not known there | the step that would supply it: often the recursive call that gives the forall (R1, R4) |
| precondition not satisfied, pointing at a lemma's `requires` | a lemma call whose `requires` is not known at that point; inside `assert forall … ==> … by`, the left side of `==>` is not known | write `implies` instead of `==>` (R3) |
| recursive function must have a decreases clause | a proof fn that calls itself has no `decreases`. Verus stops before verifying | add `decreases i,` (the index that the call makes smaller) after `END SPEC` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `s[j]` as `s.index(j)`, a parameter `x` as `old(x)` (for every
parameter, not only `&mut` ones), and an already computed argument as `tmp%%`. An equality of two
`Action` values is split per variant: `eval(…) == eval(…)` shows as `eval(…) is Accept ==> eval(…)
is Accept` and the same for `Drop`, with `✘` on both when nothing is known about either side.

---

## Part 1 · `lemma_remove_shadowed`

Statement: for a rule list `rules`, a default action `d` and indices `0 <= i < j < rules.len()`
with `covers(rules[i], rules[j])`, every packet `p` gets the same action from `rules.remove(j)` as
from `rules`.

### The induction

**R1 · a recursive call on `s.drop_first()` at `j - 1`, under `decreases j`**, changes the
**context**: it is the induction hypothesis for the tail. Entry `j - 1` of the tail is entry `j` of
`s`, which the verifier knows by itself, so the call's `requires` hold, and its `ensures` are known
afterwards. Without the call, the recursive spec fn unfolds one level and stops: nothing is known
about its value on the tail. The `decreases j` clause makes each call prove that `j` got smaller and
stays `>= 0`; the call sits under `if j > 0`. Without the clause, Verus rejects the lemma before
verifying: "recursive function must have a decreases clause". Placeholders: `cnt(s, t)`, the number
of elements of `s: Seq<int>` below `t`; the lemma "if `s[j] < t`, then `cnt(s, t) >= 1`".

| Experiment | Verifier |
|---|---|
| probe `assert(s.drop_first()[j - 1] == s[j]);` | ✓ known |
| off R1 `r1_count_pos(s.drop_first(), t, j - 1);` | ✗ postcondition `cnt(s, t) >= 1` |

In the exercise the induction is on `i`, the index of the covering rule: the call is
`lemma_remove_shadowed(rules.drop_first(), d, i - 1, j - 1)`, and `covers` still holds between
entries `i - 1` and `j - 1` of the tail.

### Removing an entry

**R2 · `assert(s.remove(j).drop_first() =~= s.drop_first().remove(j - 1));`** changes the
**context**. `s.remove(j)` is `s` without entry `j`. For `0 < j`, its first entry is `s[0]`, and its
tail is the tail of `s` without entry `j - 1`. The verifier knows each entry of these sequences, but
inside a spec fn call (`cnt(…)`, `eval(…)`) it does not equate the two sequences by itself. `=~=`
compares them entry by entry, and afterwards they are equal, so the induction hypothesis (about
`s.drop_first().remove(j - 1)`) applies to the unfolding of `cnt(s.remove(j), t)` (which mentions
`s.remove(j).drop_first()`). Placeholders: `s: Seq<int>`, `0 < j < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.remove(j)[0] == s[0]);` | ✓ known |
| probe `assert(s.remove(j).drop_first() == s.drop_first().remove(j - 1));` | ✓ known |
| off R2 `assert(s.remove(j).drop_first() =~= s.drop_first().remove(j - 1));` | ✗ postcondition `cnt(s.remove(j), t) == (if s[0] < t { 1nat } else { 0nat }) + cnt(s.drop_first().remove(j - 1), t)` |

The second probe passes because an `==` between sequences written directly in an `assert` is
proved entry by entry, like `=~=`. Either spelling works as the step.

### From one packet to every packet

**R3 · `assert forall|x| A(x) implies B(x) by { … }`** changes the **context**: the block proves
`B(x)` for an arbitrary `x`, knowing `A(x)`, and afterwards `forall|x| A(x) ==> B(x)` is known. A
lemma about **one** value becomes a fact about every value by calling it inside the block, and an
`if` inside the block may call it in one case only. With `==>` instead of `implies`, `A(x)` is not
known in the block (Verus only warns), and the call's `requires` fail. Placeholders: R1's lemma,
lifted to every index `j`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|j: int\| 0 <= j < s.len() && s[j] < t ==> cnt(s, t) >= 1 by { r1_count_pos(s, t, j); }` | ✗ precondition `s[j] < t` · ✘ `s.index(j) < t` |
| off R3 `r1_count_pos(s, t, j);` | ✗ assertion `assert forall\|j: int\| 0 <= j < s.len() && s[j] < t implies cnt(s, t) >= 1 by {` |

The exercise's ensures, `forall|p: Pkt| …`, has no left side: write `assert forall|p: Pkt| … by`.

**R4 · writing out the instance of a recursive call's `forall`** changes the **context**. A lemma
whose `ensures` is a `forall` gives, at the call, a `forall` fact, and the verifier uses a `forall`
only at terms that match its trigger: here `cnt(s.drop_first(), t)` (Verus picks it; `./check -v`
prints the choice). Unfolding `cnt(s, t)` produces the term `cnt(s.drop_first(), t)` without
"mentioning" it, so the fact does not fire. An `assert` of the instance you need mentions the term:
the `forall` fires, the assert verifies, and its fact is known. Placeholders: `r4_instance(s)`,
"`cnt(s, t) <= s.len()` for every `t`", by induction on `s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(cnt(s, 0) <= s.len());` | ✗ unknown |
| off R4 `assert(cnt(s.drop_first(), t) <= s.drop_first().len());` | ✗ assertion `assert forall\|t: int\| cnt(s, t) <= s.len() by {` |

The probe sits after the recursive call, outside the `assert forall`: even at the closed value
`t = 0` the fact is not known until `cnt(s.drop_first(), 0)` is mentioned. In the exercise, the
instance is `eval(tail.remove(j - 1), d, p) == eval(tail, d, p)` with `tail = rules.drop_first()`.

### Worked combination

**W1 · R1 + R2:** removing an element that is not below `t` keeps `cnt`. Induction on `j`: the call
at the tail and `j - 1` (R1), then R2's assert, so that the call's fact is about the tail of
`s.remove(j)`. For `j == 0`, `s.remove(0)` is `s.drop_first()`, and the verifier sees that by
itself: the `else` branch needs nothing.

| Experiment | Verifier |
|---|---|
| off W1 `w1_remove_uncounted(s.drop_first(), t, j - 1);` | ✗ postcondition `cnt(s.remove(j), t) == cnt(s, t)` |
| off W1 `assert(s.remove(j).drop_first() =~= s.drop_first().remove(j - 1));` | ✗ postcondition `cnt(s.remove(j), t) == cnt(s, t)` |
| probe `assert(s.remove(0) == s.drop_first());` | ✓ known |

The exercise's helper has W1's shape, with "rule `j` does not match `p`" in place of "`s[j]` is not
below `t`" and `eval` in place of `cnt`. The main lemma adds R3 and R4: for `i > 0` its own
recursive call gives a `forall`, which R4's instance assert makes fire inside an `assert forall`;
for `i == 0` the `assert forall` block calls the helper only when `rules[0]` does not match `p`.

In the exercise, removing the recursive call of step 1 gives "assertion failed" on the instance
assert (the R4 line), not "postcondition not satisfied" as in the R1 row: the instance assert is
the first line that needs the induction hypothesis.

## Traps

- **The recursive call's `forall` does not fire by itself** (R4). After the call and the `=~=`
  assert the `i > 0` case still fails until the block writes the instance at `p`. The fact is
  there; the verifier just never looks at it.
- **A `decreases` clause is required** on each lemma that calls itself, or Verus stops before
  verifying. `decreases i` and `decreases rules.len()` both verify for the main lemma (the call
  passes `i - 1` and a list one entry shorter); the helper's measure is `j`.
- **`rules.remove(j)` shifts indices.** Entry `j - 1` of the tail is entry `j` of `rules`, and the
  tail of `rules.remove(j)` is `rules.drop_first().remove(j - 1)`, not `.remove(j)` (R2).
- **Removing the first entry needs nothing**: `rules.remove(0)` and `rules.drop_first()` are known
  to be equal, so the helper's `j == 0` case is empty.
- **`covers` gives the contrapositive for free.** `covers` and `matches` are plain spec fns, so
  from `covers(rules[0], rules[j])` and `!matches(rules[0], p)` the verifier gets
  `!matches(rules[j], p)` with no step: the helper's `requires` holds at the call.
- **`==>` in `assert forall` does not assume the left side.** Write `implies` (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on an index over a first-element fold | `decreases i,` and, under `if i > 0`, `lemma(s.drop_first(), …, i - 1, …);` | R1 |
| the tail of `s.remove(j)` for `0 < j` | `assert(s.remove(j).drop_first() =~= s.drop_first().remove(j - 1));` | R2 |
| prove a `forall` from a one-value lemma | `assert forall\|x: T\| A(x) implies B(x) by { lemma(…, x); }` | R3 |
| a case split inside it | `by { if !c(x) { lemma(…, x); } }` | R3 |
| make a recursive call's `forall` fire at `x` | inside the block, `assert(f(tail, x) == g(tail, x));` | R4 |
| a fact about one packet, as its own lemma | `proof fn helper(…, p: Pkt) requires … ensures … decreases j` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
