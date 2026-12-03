# M031 · Max element: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants,
`u8`/`u64`/`usize`, `Vec` and its view `v@`, `forall` in specs, `proof fn`; `for i in 0..n` loops as
in E015 (R2). **New here:** a loop that starts at 1, ghost variables updated from exec code,
proving an `exists` by a witness term, a `forall` bound over the scanned prefix.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M031` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact; for an `exists`, a witness term (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | update the ghost state with the exec state (R2), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start (for `for i in 1..n`: at `i = 1`) | fix the values set before the loop (R1) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in `requires` or the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| cannot access spec-mode place in executable context | exec code assigns a ghost variable | wrap the assignment in `proof { … }` (R2) |
| The Verus types 'nat' and 'int' can only be used in ghost code | an `int` value (such as `i as int`) in exec code | the same: move it into `proof { … }` (R2) |
| Could not automatically infer triggers for this quantifier | Verus cannot pick which term makes it think of a `forall`/`exists` | mark one term with `#[trigger]` (W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `max_element`

Statement: given a non-empty `Vec<i64>`, return `r` that is `>=` every element (`forall`) and equal
to some element (`exists`). Both halves matter: the first alone is met by `i64::MAX`, the second
alone by `v[0]`.

### The loop

**R1 · `for i in 1..n`** changes the **goal list** like any `for` loop: the invariant at the
start, kept by one pass, used after the loop. The start is `i = 1`, so element 0 is handled
**before** the loop, and every invariant must already hold at `i = 1` from the lines before it. In
the body `1 <= i < n` is known by itself. Placeholders: `v: &Vec<u8>` with `v.len() > 0`, the count
`c: usize`, which starts at 1 because element 0 is counted.

| Experiment | Verifier |
|---|---|
| probe `c = 0;` | ✗ invariant on entry `c == i` |
| off R1 `c == i,` | ✗ overflow `c = c + 1;` · ✗ postcondition `c == v.len()` · ✘ `c + 1 < 4294967296` · ✘ `c + 1 < 18446744073709551616` |
| probe `assert(1 <= i < v.len());` | ✓ known |

The probe `c = 0;` forgets that element 0 was counted: the invariant is false at `i = 1`. The two
`✘` lines are Verus checking both possible sizes of `usize`.

### The ghost witness

**R2 · `let ghost mut w: int = 0;` and `proof { w = e; }`** change the **context**: `w` is a
ghost variable, a value the proof keeps that the compiled code never stores. Exec code may not
assign it directly; a `proof { … }` block inside exec code can. It is how an invariant names
something the code does not keep, such as **where** a value came from: here `w` remembers where a 0
was found, so the invariant can say `v[w] == 0`, and the `exists` after the loop has its witness.
When the code moves to a new position, the proof block moves `w` with it. Placeholders:
`v: &Vec<u8>`, the flag `found: bool`, the ghost index `w: int`.

| Experiment | Verifier |
|---|---|
| off R2 `found ==> 0 <= w < v.len(),` | ✗ postcondition `found ==> exists\|k: int\| 0 <= k < v.len() && v[k] == 0` |
| off R2 `found ==> v[w] == 0,` | ✗ postcondition `found ==> exists\|k: int\| 0 <= k < v.len() && v[k] == 0` |
| off R2 `proof { w = i as int; }` | ✗ invariant maintained `found ==> 0 <= w < v.len(),` · ✗ invariant maintained `found ==> v[w] == 0,` |

Both halves of the witness are needed: `v[w] == 0` says the value is right, `0 <= w < v.len()`
says `w` is inside the range the `exists` asks for. Without the update, `w` still points at the
old position, so neither invariant survives the pass that sets `found`.

**R3 · an `exists` goal is proved by a witness term** (it changes the **goal**): to prove
`exists|k| R(k) && P(k)`, some term `s[j]` with `R(j)` and `P(j)` known must be in the context. The
verifier never invents `j`; it tries only terms of the shape `s[_]` that already occur. An `assert`
that mentions `s[3]` puts that term in the context, and here also proves `s[3] == 6` from the
`forall` in the `requires`. In R2 (and in the exercise) the term is `v[w]`, which the invariant
mentions. Placeholders: `s: Seq<int>` with `s.len() == 10` and `s[k] == 2 * k`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| 0 <= k < s.len() && s[k] == 6);` | ✗ unknown |
| off R3 `assert(s[3] == 6);` | ✗ postcondition `exists\|k: int\| 0 <= k < s.len() && s[k] == 6` |

### The bound on the scanned part

**R4 · `forall|k: int| 0 <= k < i ==> v[k] <= t`** changes the **goal list**: the invariant
"`t` bounds every element scanned so far". Its range `k < i` grows with the loop, and at
`i = v.len()` it bounds all of `v`. When `t` changes in the body, the verifier checks again that
the old elements stay below the new `t`, and that `v[i]` is below it too. Placeholders:
`v: &Vec<u8>` with `v.len() <= 1000`, the running total `t: u64`, which can only grow. The two
other invariants of `r4_bound` are support lines that only keep `t + v[i]` inside `u64`; deleting
either gives "possible arithmetic underflow/overflow" on `t = t + v[i] as u64;`. `v.len() <= 1000`
restates the `requires`, because inside a loop the function's `requires` are not known (loop
isolation, see ANNOTATION_EFFECTS.md). `t <= i * 255` holds because each `u8` adds at most 255; with
`i <= 1000` it keeps `t` far below the `u64` limit.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < i ==> v[k] <= t,` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> v[k] <= t` |
| probe `assert(v[i as int] <= t);` | ✓ known |

### Worked combination

**W1 · R1 + R4 + R2 (+ R3):** does some later element exceed the first? Element 0 is the reference,
so the loop starts at 1 (R1). While nothing bigger is found, `v[0]` (kept in the local `first`)
bounds the scanned part (R4). Once something is, the ghost index `w` says where (R2), and after the
loop `v[w]` is the witness term for the `exists` (R3). `#[trigger] v[k]` picks `v[k]`, not `v[0]`,
as the term that makes the verifier think of each quantifier. Placeholders: `v: &Vec<u8>`, the
flag `b: bool`, the ghost index `w: int`.

| Experiment | Verifier |
|---|---|
| off W1 `b ==> 0 < w < v.len() && v[w] > first,` | ✗ postcondition `b ==> exists\|k: int\| 0 < k < v.len() && #[trigger] v[k] > v[0]` |
| off W1 `!b ==> forall\|k: int\| 0 <= k < i ==> v[k] <= first,` | ✗ postcondition `!b ==> forall\|k: int\| 0 <= k < v.len() ==> #[trigger] v[k] <= v[0]` · ✘ `old(v).view().index(k) <= old(v).view().index(0)` |
| off W1 `proof { w = i as int; }` | ✗ invariant maintained `b ==> 0 < w < v.len() && v[w] > first,` |

The exercise is W1 with a running candidate `m` in place of the fixed `first`: the bound of R4 is
`m`, the ghost index of R2 records where `m` came from, and the body moves both together.

## Traps

- **The witness needs its range too.** `v[w] == m` alone does not prove the `exists`: the
  invariant must also say `0 <= w < v.len()` (R2). Without it, `v[w]` is some unknown value outside
  the Vec as far as the `exists` is concerned.
- **Update the ghost index whenever `m` changes.** Forgetting `proof { w = i as int; }` leaves
  `v[w] == m` false after the pass that changes `m`: "invariant not satisfied at end of loop body".
- **Ghost assignments go in `proof { … }`.** Writing `w = i as int;` in exec code is rejected
  before verification ("`int` can only be used in ghost code", or "cannot access spec-mode place
  in executable context").
- **The loop starts at 1, so the invariants must hold at `i = 1`.** They do because `m = v[0]` and
  `w = 0` are set before the loop (R1). `for i in 0..v.len()` would also work, but then the first
  pass compares `v[0]` with itself.
- **`v.len() > 0` matters:** without it `v[0]` is out of bounds and there is no element to be the
  maximum. Inside the loop `1 <= i < v.len()` already says `v` is non-empty, so nothing needs
  restating there.
- **Writing `v[k] <= v[0]` without `#[trigger]`**, in an invariant or in W1's `ensures`, gives
  "Could not automatically infer triggers for this quantifier". Keep `v[0]` in a local (`first`), or
  mark `#[trigger] v[k]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| handle element 0 first, then loop over the rest | `let mut m = v[0]; … for i in 1..v.len() invariant … { … }` | R1 |
| remember a value the code does not keep | `let ghost mut w: int = 0;` | R2 |
| change a ghost variable from exec code | `proof { w = i as int; }` | R2 |
| keep a witness for an `exists` | `invariant 0 <= w < v.len(), v[w] == …` | R2 |
| prove `exists\|k\| … s[k] …` | get a term `s[j]` with the facts about `j` into the context: an invariant or `assert(s[j] == …);` | R3 |
| "`t` bounds everything scanned so far" | `invariant forall\|k: int\| 0 <= k < i ==> v[k] <= t` | R4 |
| a quantifier Verus cannot find a trigger for | `#[trigger] v[k]` on one term | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
