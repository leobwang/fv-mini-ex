# E131 · Memory region remote access check: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E004 (`%`, rules joined by `&&`), E016 (asserting a witness for an `exists`) and
Dafny basics: methods with `returns`, `requires`/`ensures`, `if`, datatypes, ghost predicates.
**New here:** set membership `in` / `!in` on a set-valued field, early `return` against an
`<==>` postcondition, refuting a `forall` by naming a counterexample, and an implication used as
a conditional rule in code. Domain: the InfiniBand memory region (MR), its R_Key and access
flags, which the later RDMA problems reuse.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E131` checks that. To try a step of the
SKELETON on the exercise itself, copy `problem.dfy` to a scratch file and run
`tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path the context does not imply the `ensures`. Reported at a `return`, or at the body's opening `{` for the path that runs off the end | on a `return false` path under `ok <==> P`: show `P` is false there (R2, R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; or the assert is false (a fencepost: check `<` against `<=`) |
| out-parameter 'ok', which is subject to definite-assignment rules, might be uninitialized at this return point | a path ends without assigning `ok` | assign `ok` on every path (`return false;` assigns it) |
| a call to a ghost predicate is allowed only in specification contexts | compiled code called a `ghost predicate` (`RemoteOk`, `Covers`, `InRegion`) | compute the answer with comparisons; keep the ghost predicates for `assert`s |

---

## Part 1 · `CheckRemote`

Statement: a memory region `MR(base, length, rkey, access)` is the byte range
`base .. base + length - 1`, with its R_Key `rkey` and its set of access flags. A remote request
`(rkey, addr, len, op)` with `len > 0` touches the bytes `addr .. addr + len - 1`. `ok` must be
true exactly when `RemoteOk` holds: `op` is not `LocalWrite`, the R_Key matches, `op in
mr.access`, `Covers` (every byte of the request is `InRegion`), and an atomic is one aligned
8-byte word. The three predicates are ghost: `Covers` quantifies over all bytes, which code cannot
run. The code compares the two ends of the request with the two ends of the region instead, and
the proof says why that is the same thing.

### The direct rules

**R1 · `x in s` / `x !in s` on a set** changes the **context**. Membership in a set literal is
decided element by element: `Gym in {Pool, Gym}` and `Sauna !in {Pool, Gym}` are known. From
`k in {Pool, Gym}` the verifier knows `k == Pool || k == Gym`, but not which. A set-valued
datatype field (`p.perks`, `mr.access`) is a set like any other, and `in` / `!in` also work in
compiled code. Placeholders: `k: Perk`, `s: set<Perk>` with `s == {Pool, Gym}`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k in s` | ✗ postcondition `ensures k != Sauna` |
| probe `assert Gym in s && Sauna !in s;` | ✓ known |
| probe `assert k == Pool;` | ✗ unknown |

**R2 · `if c { return false; }` (early return)** changes the **goal list**. That `return` is a
path of its own, and every `ensures` must hold there, with `c` known. The code after the `if`
knows `!c`, so later rules may rely on the earlier ones having passed. Under `ensures ok <==> P`,
a `return false` path must show that `P` is false, and the path that sets `ok` last must show
that `ok` and `P` agree. Placeholders: `x y: int`, `ensures ok <==> 0 <= x && x <= y`.

| Experiment | Verifier |
|---|---|
| off R2 `if x < 0 { return false; }` | ✗ postcondition `ensures ok <==> 0 <= x && x <= y` |
| probe `assert 0 <= x;` | ✓ known |

### The bounds rule

**R3 · refuting a `forall` with a named counterexample** changes the **context**. `ValidAll(p, s,
n)` says every day `d` with `s <= d < s + n` is `ValidOn(p, d)`. To show it is false, the
verifier needs one day of the stay that is not valid. It never searches for one: it uses a
`forall` only at terms already in the proof (E016's witness rule, from the other side).
`assert !ValidOn(p, t);` at the right day `t` puts the term in, and the `forall` fails at `t`.
The day must lie inside the stay: the last day is `s + n - 1`, not `s + n`. Placeholders:
`p: Pass`, `s n: nat` with `0 < n` and the pass ending before the stay does.

| Experiment | Verifier |
|---|---|
| probe `assert !ValidAll(p, s, n);` | ✗ unknown |
| probe `assert !ValidOn(p, s + n);` | ✓ known |
| off R3 `assert !ValidOn(p, s + n - 1);` | ✗ postcondition `ensures !ValidAll(p, s, n)` |

The second probe is the fencepost: day `s + n` really is outside the pass, but it is not a day of
the stay, so it refutes nothing. In the exercise the same holds for `addr + len` against the last
byte `addr + len - 1`.

### The atomic rule

**R4 · an implication `(c ==> P)` as a conditional rule** changes the **goal** only where `c`
holds: where `c` is false the rule is true by itself. `(c ==> P)` is the same as `!c || P`, and
compiled code may compute it like `&&` and `||`. Keep the parentheses when it sits inside a chain
of `&&`. A remainder test such as `n % 2 == 0` or `addr % 8 == 0` (E004 R3) is the usual `P` for
an alignment rule. Placeholders: `k: Perk`, `n: nat`, the rule "a Sauna booking is for an even
number of days".

| Experiment | Verifier |
|---|---|
| off R4 `requires k == Sauna ==> n % 2 == 0` | ✗ postcondition `ensures n != 3` |
| probe `assert (Gym == Sauna ==> n % 2 == 0);` | ✓ known |
| probe `assert (k == Sauna ==> n % 2 == 0) == (k != Sauna \|\| n % 2 == 0);` | ✓ known |

### Worked combinations

**W1 · R2 + R3:** the stay fits in the pass, checked end by end. One early return per end, each
with the day that is outside named before it: the first day `s`, or the last day `s + n - 1`.
When neither return is taken, every day lies between the two ends, and `ValidAll` holds with no
step.

| Experiment | Verifier |
|---|---|
| off W1 `assert !ValidOn(p, s);` | ✗ postcondition `ensures ok <==> ValidAll(p, s, n)` |
| off W1 `assert !ValidOn(p, s + n - 1);` | ✗ postcondition `ensures ok <==> ValidAll(p, s, n)` |

**W2 · R1 + R2 + R4:** a booking with a typed pin. The simple rules first, in one early return
that uses `!in` on the perk set; then the conditional rule as one assignment.

| Experiment | Verifier |
|---|---|
| off W2 `if k == Guest \|\| pin != p.pin \|\| k !in p.perks { return false; }` | ✗ postcondition `ensures ok <==> k != Guest && pin == p.pin && k in p.perks && (k == Sauna ==> n % 2 == 0)` |

The exercise is W2's shape with W1's bounds check in the middle. W1 names one end per branch; in
the exercise one branch for both ends is enough if the assert names both bytes with `||`.

## Traps

- **The end bound is `addr + len <= base + length`, not `<`.** The last byte is `addr + len - 1`
  and the last byte of the region is `base + length - 1`. Rejecting a request that ends exactly at
  the region's end is a fencepost error; the verifier reports it as "assertion might not hold" on
  the bounds assert, because that byte is in fact inside.
- **Name a byte of the request.** `assert !InRegion(mr, addr + len);` holds when the request runs
  past the region, but `addr + len` is one past the last byte, so it refutes nothing and the
  postcondition still fails (R3's second probe).
- **The ghost predicates cannot run.** `ok := RemoteOk(mr, rkey, addr, len, op);` is rejected
  before verification ("a call to a ghost predicate is allowed only in specification contexts").
  `Covers` is a `forall` over all bytes; code compares the two ends instead.
- **`LocalWrite` never authorizes a peer**, even when it is in `mr.access`: the flag lets the
  owner's own NIC write the region (as a receive buffer or a READ target), not a remote one.
- **An atomic is one aligned 8-byte word.** CMP_SWAP and FETCH_ADD act on 8 bytes at an address
  that is a multiple of 8; any other length or address is rejected even inside the region.
- **`len > 0` is required.** A zero-length request has no bytes, so `Covers` would hold for any
  `addr`; real NICs treat zero-length transfers specially, and the problem leaves them out. It
  also keeps `addr + len - 1` a `nat`.
- **The empty stub reports two errors**: the postcondition at the body's `{`, and `ok` possibly
  uninitialized. Both go away once every path assigns `ok` correctly.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| is a flag in a set field | `op in mr.access` / `op !in mr.access` (works in code) | R1 |
| stop at the first failed rule | `if bad { return false; }` | R2 |
| several simple rules in one test | `if a \|\| b \|\| c { return false; }` | R2, W2 |
| request inside a region (code) | `mr.base <= addr && addr + len <= mr.base + mr.length` | R3, W1 |
| refute a `forall` predicate | `assert !InRegion(mr, t);` at a byte `t` of the request, before the `return` | R3 |
| first and last byte of `len > 0` bytes at `addr` | `addr` and `addr + len - 1` | R3 |
| a rule that applies only sometimes | `(c ==> P)`, same as `!c \|\| P`; usable in code | R4 |
| aligned to 8 bytes | `addr % 8 == 0` | R4 |
| try a SKELETON step on the exercise | copy `problem.dfy`, then `tools/check-file <copy>` | |
