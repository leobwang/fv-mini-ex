# M173 · First-match packet filter: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` and `while` loops with invariants,
`u8`/`u16`/`u32`, `Vec` and its view `v@`, `spec fn`, structs and enums, `Option` and `match`.
**New here:** an `Option` field used as a wildcard, exec `&` on machine integers next to the same
`&` in spec code, the "none before `i`" invariant of a first-match scan, and the witness that an
`exists` in the `ensures` needs at an early return.

**Terms.** A *rule chain* (Linux netfilter/iptables) is a list of rules checked in order: the first
rule that matches a packet decides its fate (*first match*), and the chain's *default action* (its
policy) applies when no rule matches. A *wildcard* field matches every value; here a rule's
protocol is `Option<u8>` and `None` is the wildcard. A *mask* selects address bits: the packet's
source `src` is in the rule's network when `src & src_mask == src_net`, where `&` is bitwise and.
`src_net` is assumed to be already masked (`src_net == src_net & src_mask`, as iptables stores
`-s 10.0.0.5/8` as `10.0.0.0/8`); a rule whose `src_net` has a bit outside `src_mask` matches no
packet. The port range is tested for every protocol, so "any port" is the range `0 ..= 65535`.
A *witness* for `exists|k| P(k)` is a particular `w` with `P(w)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M173` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied … `at this exit` | the `ensures` is not proved at that `return` (here: the early return inside the loop) | a witness assert for an `exists` (R4), or an invariant that supplies the "none before" part (R3) |
| postcondition not satisfied … `at the end of the function body` | the `ensures` is not proved at the final expression (here: `default` after the loop) | the invariant, which at `i == v.len()` is the "none at all" clause (R3) |
| invariant not satisfied at end of loop body | a pass that does not return does not keep "none before `i`": the verifier cannot tell from the exec test that rule `i` does not match | write the exec test as the spec's expressions (R1, R2) |
| assertion failed | the asserted fact is not known there; on the witness assert, the exec test is not known to be `matches` | the same: the exec test must compute the spec's expressions (R2) |
| note: while loop: not all errors may have been reported; rerun with a higher value for --multiple-errors | printed for `for` loops too: Verus stopped after the first errors in that function | fix the errors shown and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`/`exists`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `o->0` (the payload of a `Some`) as `old(o).0`, a parameter `x` as
`old(x)`, `v[k]` as `old(v).view().index(k)`, `v.len()` as `spec_vec_len(v)`, and an operand
computed earlier as `tmp%%`.

---

## Part 1 · `filter`

Statement: scan `rules` in order and return the action of the first rule that matches `p`, or
`default` when none does. `matches(r, p)` holds when the rule's protocol is `None` or equals
`Some(p.proto)`, `p.src & r.src_mask == r.src_net`, and `r.dport_lo <= p.dport <= r.dport_hi`
(for every protocol, `None` included). The
`ensures` is a disjunction: some `i` matches with no match before it and `r == rules[i].action`, or
no rule matches and `r == default`.

### Testing one rule

**R1 · `if let Some(q) = o { … }` on an `Option`** changes the **context**: inside the branch
`o == Some(q)` is known (`o is Some`, and `q` is its payload `o->0`). A `match o { None => …, Some(q) => … }` gives each arm the same facts. For a
wildcard, `None` allows every value, so start from `true` and let only the `Some` case refuse.
Exec `o.is_none() || o == Some(x)` also computes `allows(o, x)`. Placeholders: `o: Option<u8>`,
`x: u8`, the guide's `allows(o, x)` = `o is None || o == Some(x)`.

| Experiment | Verifier |
|---|---|
| probe `assert(o == Some(q));` | ✓ known |
| off R1 `b = q == x;` | ✗ postcondition `b == allows(o, x),` · ✘ `old(o).0 == old(x)` |

Without the step, `b` stays `true` for every `Some(q)`, and the tree points at the missing
comparison of the payload with `x`.

**R2 · exec `x & m`** changes the **goal** only when the exec operand order differs from the
spec's: then the two terms must be related by a `bit_vector` assert. Exec `&` on a `u32` is the
same operation as `&` in spec code, so `x & m == v` in the body returns exactly the spec's bool
`x & m == v`, and nothing is left to prove. But `&` has no arithmetic meaning for the main solver,
not even that it commutes: the guide's body returns `m & x == v`, and `m & x` and `x & m` stay
unrelated terms until `assert(m & x == x & m) by (bit_vector);` relates them. Write the operands
in the spec's order and no assert is needed. Placeholders: `x m v: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x & m <= x);` | ✗ unknown |
| probe `assert(m & x == x & m);` | ✗ unknown |
| off R2 `assert(m & x == x & m) by (bit_vector);` | ✗ postcondition `b == (x & m == v)` · ✘ `old(x) & old(m) == old(v)` |

### The scan

**R3 · the invariant `forall|j: int| 0 <= j < i ==> !P(v[j])`** ("none before `i`") changes the
**goal list** of a scan that stops at the first hit. A pass that does not stop at `i` knows the
exec test was false there, which is `!P(v[i])`, so the invariant holds for `i + 1`. After the loop
it holds at `i == v.len()`: no element at all. Placeholders: `v: &Vec<u32>`, the guide's
`hot(x)` = `x % 10 == 7`, tested in exec as `v[i] % 10 == 7`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> !hot(v[j]),` | ✗ postcondition `ok ==> forall\|j: int\| 0 <= j < v.len() ==> !hot(v[j])` |
| probe `assert(!hot(v[i as int]));` | ✓ known |

The probe sits after the `if … { return false; }`: on that path the test was false, so `!hot(v[i])`
is known.

**R4 · an early `return` that must prove an `exists`** changes the **goal**: the verifier does not
search for the `k` of `exists|k| 0 <= k < n && #[trigger] hot(v[k])`. It proves the `exists` only
when a term matching the trigger, `hot(v[w])` for some `w`, is already in the context. The exec
test `v[i] % 10 == 7` computes the same bool but does not mention `hot`, so name the witness:
`assert(hot(v[i as int]));`. The `assert` proves itself by unfolding `hot`, and then the `exists`
has its `w`. In spec code a `Vec` index is an `int`: `v[i as int]` (a bare `usize` is E0308,
"mismatched types"). Placeholders: as in R3.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|k: int\| 0 <= k < v.len() && #[trigger] hot(v[k]));` | ✗ unknown |
| off R4 `assert(hot(v[i as int]));` | ✗ postcondition `b ==> exists\|k: int\| 0 <= k < v.len() && #[trigger] hot(v[k])` |

In the exercise the `exists` is triggered on `matches(rules[i], p)`, so the witness is
`assert(matches(rules[i as int], p));`, placed after the exec test (R1, R2) succeeded.

### Worked combination

**W1 · R3 + R4:** is there a hot element in `v`, with the **first** one as the witness: the
`exists` says "`k` is hot and none before `k` is". At the early return the invariant (R3) gives
the "none before" part, and the assert (R4) names `k = i`. After the loop the invariant is the
`!b` clause.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < i ==> !hot(v[j]),` | ✗ postcondition `return true;` · ✗ postcondition `!b ==> forall\|j: int\| 0 <= j < v.len() ==> !hot(v[j])` |
| off W1 `assert(hot(v[i as int]));` | ✗ postcondition `return true;` |

Without the invariant both returns fail, as in the exercise (and unlike R3, whose `ensures` covers
only one return). The exercise is W1 with a rule's `action` returned instead of `true`, `default`
instead of `false` (the two cases joined by `||` in one `ensures`), and the test for one element
built from R1 and R2.

## Traps

- **`r.src_mask & p.src` is not `p.src & r.src_mask` to the verifier** (R2). With the operands
  swapped, the witness assert fails and the invariant is "not satisfied at end of loop body". Copy
  the spec's expression.
- **`None` is the wildcard.** `None => false` makes a rule with no protocol never match in exec
  code while the spec says it matches: "invariant not satisfied at end of loop body".
- **`lo <= x <= hi` is spec-only.** In exec code it is rejected before verification: "cannot use
  `vstd::prelude::spec_chained_cmp` in executable context". Write `lo <= x && x <= hi`.
- **The verifier does not search for the witness** of an `exists` (R4). The early return needs
  `assert(matches(rules[i as int], p));`, or it fails "at this exit".
- **`rules[i]` in an `assert` needs `i as int`**, or it is E0308, "mismatched types".
- **Copying a rule out is fine:** `Rule` is `Copy`, so `let r = rules[i];` and `rules[i].action`
  both work, and `r` equals `rules@[i]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an optional field as a wildcard | `match o { None => true, Some(q) => q == x }` | R1 |
| a mask test equal to the spec's | `p.src & r.src_mask == r.src_net` (the spec's operand order) | R2 |
| relate two orders of `&` | `assert(m & x == x & m) by (bit_vector);` | R2 |
| an inclusive range in exec code | `lo <= x && x <= hi` | |
| a struct out of a `Vec` | `let r = rules[i];` (the struct is `Copy`) | |
| "no element before `i` matched" | `invariant forall\|j: int\| 0 <= j < i ==> !P(v[j])` | R3 |
| the witness for an `exists` at a return | `assert(P(v[i as int])); return …;` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
