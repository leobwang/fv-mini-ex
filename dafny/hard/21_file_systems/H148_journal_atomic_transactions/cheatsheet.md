# H148 · Journaled transactions are atomic and durable: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences and slices, `forall` statements, a lemma that calls itself on a smaller argument with
`{:induction false}` and `decreases`. The topic's crash model (`Apply`, `Crash`, E139) and the
replay-after-crash idea of M259 and M260.
**New here:** induction from the back over a plan built from the back; a crash point cut out of a
concatenated plan; an induction lemma whose accumulator changes at the recursive call; mentioning
one element so a `forall` fact fires; restating a `forall` fact for a part of a sequence; proving a
sequence equality element by element; and a case split on an existential.

**The model in one paragraph.** Blocks `0 .. H-1` are the home region (`Home(d) = d[..H]`), blocks
`H ..` the journal, all `JEmpty` at the start. A transaction `tx` is a list of home writes.
`TxPlan(tx, p)` writes `tx`'s records `JRec(home, v)` at blocks `p, p+1, …`, then `JCommit` at
`p + |tx|`, then `tx` itself to the home blocks (the checkpoint). `Plan(txs)` runs the
transactions in order, each at the journal tail `H + LogSize(earlier ones)`. `Recover(d)` parses
the journal from `H` (`Parse`: records collect in the group `cur` until a `JCommit` closes it; any
other block (`JEmpty` or a `Data` block), a record whose home is not below `H`, or the end of the
disk ends the log and drops the open group) and replays every closed group onto the disk. `H` is 4,
but no step of the proof uses the value. `Commits(ws)` counts the `JCommit` writes of `ws`. The
theorem: at crash point `k`, with `m = Commits(Plan(txs)[..k])`, the recovered home region is
`Home(d0)` after the first `m` transactions, `Apply(Home(d0), Flatten(txs[..m]))`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H148` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that return (often the `if` of a case), the context does not imply that `ensures` | the missing lemma call, or the slice identity that lets a call's `ensures` match |
| a precondition for this call could not be proved (+ related location) | a lemma's `requires` does not hold at the call; the related location says which one | a call or assert earlier on, that supplies it (often InBounds, or JournalIs) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary index | an element assert or lemma call in the body (R5, R6) |
| assertion might not hold | the asserted fact is not known there | the call that supplies it |
| upper bound below lower bound or above length of sequence | a slice `s[..m]` where `m <= \|s\|` is not known, e.g. `txs[..m]` before the commit count is known | establish the bound first (the Commits calls) |
| this proposition could not be proved (related location) | points into a predicate's body (`JournalIs`, `InBounds`) at the part that fails | the step that gives that part |
| Verification out of resource | the verifier ran into its limit, typically hunting for a fact that needs induction | call the lemma that has the induction (here ReplayAbsorbs), or add the slice identity on `txs[..m]` in CrashInLast; if no step is missing, `hide Apply, Recover;` in that lemma (SKELETON, after step 8) |

---

## Part 1 · `Atomic`

Statement: for every crash point `k <= |Plan(txs)|`, the commit count `m` is at most `|txs|`, and
recovery gives the home region after exactly the first `m` transactions. The proof is an induction
from the back on `txs` (`Plan` is built from the back), with five milestones and a few helpers of
your own; the SKELETON lists them in order. Atomic and the recursive milestones carry
`{:induction false}`, so every induction hypothesis is a recursive call you write.

### Cutting a crash point out of a plan

**R1 · `assert (a + b)[..|a| + r] == a + b[..r];`** changes the **context**. A crash point inside
the second part of a joined plan cuts the join: the first `|a| + r` entries are all of `a` and the
first `r` of `b`. The verifier knows the slice's length but not that it *is* this concatenation,
so a function of the slice (`Staples` here; `Apply`, `Commits` in the exercise) cannot be split by
a lemma about `a + b'` until the assert compares the two sequences element by element. The same
step in its other forms: `(a + b)[..k] == a[..k]` for `k <= |a|` (the crash lies in the earlier
part), and `s[..|s|] == s` when a lemma is stated for a prefix and you need the whole.
Placeholders: `a b: seq<Job>`, `r <= |b|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|(a + b)[..\|a\| + r]\| == \|a\| + r;` | ✓ known |
| probe `assert Staples((a + b)[..\|a\| + r]) == Staples(a + b[..r]);` | ✗ unknown |
| off R1 `assert (a + b)[..\|a\| + r] == a + b[..r];` | ✗ postcondition `ensures Staples((a + b)[..\|a\| + r]) == Staples(a) + Staples(b[..r])` |

In the exercise: `Plan(txs)[..k] == Plan(I)[..k]` (Atomic), `Plan(txs)[..k] == Plan(I) + T[..r]`
(CrashInLast), `TxPlan(tx, p)[..r] == J[..r]` or `== J + tx[..c]` (TxCrash), `T[..|T|] == T`
(AfterPlan), `Flatten(I + [tx])[..|Flatten(I)| + c] == Flatten(I) + tx[..c]` (CrashTx).

### Induction along the plan

**R2 · induction from the back** changes the **context**. `Plan`, `LogSize`, `Flatten` and `Log`
peel the LAST transaction, so the proof does too: the recursive call on `bs[..|bs| - 1]` (all but
the last) is the induction hypothesis, and the function unfolds by itself to "all but the last,
then the last" (the probe). `{:induction false}` turns off Dafny's automatic induction, so the
hypothesis exists only where the call is. `bs[..|bs| - 1]` is shorter than `bs`, so Dafny's default
termination measure accepts the call. Placeholders: `bs: seq<seq<int>>`, the spool `Spool`.

| Experiment | Verifier |
|---|---|
| probe `assert Spool(bs) == Spool(bs[..\|bs\| - 1]) + Doc(bs[\|bs\| - 1]);` | ✓ known |
| off R2 `R2_back(bs[..\|bs\| - 1]);` | ✗ postcondition `ensures \|Spool(bs)\| >= \|bs\|` |

### Parsing the journal

**R3 · the accumulator as a parameter** changes the **context**. A function that carries an
accumulator (`Pages(js, acc)` here, `Parse(d, pos, cur)` in the exercise) unfolds to a call with a
NEW accumulator: `Pages(js[1..], acc + x)` (the probe). So a lemma about it keeps the accumulator as
a parameter, and its recursive call passes the new one; a lemma stated only for `acc == []` would
have no usable hypothesis. A regrouping assert then lines the hypothesis up with the goal
(`(acc + x) + rest` is `acc + (x + rest)`; in the exercise, `cur + [tx[0]] + tx[1..] == cur + tx`).
Placeholders: `js: seq<Job>`, `acc: seq<int>`, `x` the first entry's page list.

| Experiment | Verifier |
|---|---|
| probe `assert Pages(js, acc) == Pages(js[1..], acc + x);` | ✓ known |
| off R3 `R3_acc(js[1..], acc + x);` | ✗ postcondition `ensures Pages(js, acc) == acc + Pages(js, [])` |
| off R3 `R3_acc(js[1..], [] + x);` | ✗ postcondition `ensures Pages(js, acc) == acc + Pages(js, [])` |

**R4 · mentioning one element, `assert (a + b)[|a|] == b[0];`** changes the **context**. A `forall`
fact in the context (a `requires` such as `InBounds(d0, Plan(I))`) is used only at terms already in
the proof that match its trigger, here `(a + b)[i]`. The goal mentions `b[0]`, never
`(a + b)[|a|]`, so the fact never fires until the assert puts that term in and says it is `b[0]`.
In the exercise this is the commit block: `InBounds(d0, Plan(I))` bounds its address only once you
assert what write `|Plan(I')| + |tx|` of `Plan(I)` is. Placeholders: `a b: seq<int>`, `|b| > 0`.

| Experiment | Verifier |
|---|---|
| off R4 `assert (a + b)[\|a\|] == b[0];` | ✗ postcondition `ensures b[0] < 10` |

**R5 · `forall i: nat | R(i) ensures Q(i) { … }`** changes the **context**: it proves `Q(i)` for an
arbitrary `i`, after which `forall i :: R(i) ==> Q(i)` is known. Here it restates a fact about
`a + b` for the part `b`, the shape a lemma about `b` alone needs as its `requires`. Its body is the
R4 step at element `|a| + i`. In ParseLog, the hypothesis about `Log(D)` is restated for `Log(I)` and
for `tx`'s records this way, before the recursive call and ParseRecs. Placeholders: `a b: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R5 `assert (a + b)[\|a\| + i] == b[i];` | ✗ forall postcondition `ensures b[i] < 10` |

### Replay absorbs the checkpoint

**R6 · a `forall` statement, then a sequence equality** changes the **goal**. Two sequences of the
same length are equal when they agree at every index, and the verifier compares them element by
element by itself once it knows every element. So prove the elements in a `forall` statement (a
lemma call per index) and leave the equality alone (the probe after it). In ReplayAbsorbs the two
disks have the same length because `Apply` keeps it. The guide lemma carries `{:induction false}`;
without it Dafny's automatic induction proves this small lemma by itself. Placeholders:
`s: seq<int>`, `Clamp` (levels above 100 cut to 100) and its index lemma `ClampAt`.

| Experiment | Verifier |
|---|---|
| off R6 `ClampAt(s, i);` | ✗ forall postcondition `ensures Clamp(Clamp(s))[i] == Clamp(s)[i]` |
| off R6 `ClampAt(Clamp(s), i);` | ✗ forall postcondition `ensures Clamp(Clamp(s))[i] == Clamp(s)[i]` |
| probe `assert Clamp(Clamp(s)) == Clamp(s);` | ✓ known |

**R7 · `if !exists i: nat :: P(i) { L(); }`** (a case split on an existential) changes the
**context**. In the branch where no `i` works, the verifier knows `forall i :: !P(i)` (the probe),
the `requires` of the lemma `L` that needs it. In the other branch the `exists` itself is what is
needed. In ReplayAbsorbs: when no write addresses block `a`, Untouched on the crash prefix says
block `a` was not changed by it; when some write does, Agree's `requires` holds by its second half.
Placeholders: `js: seq<Job>`, `NoStaple` (no Staple entry means a count of 0).

| Experiment | Verifier |
|---|---|
| probe `assert forall i: nat :: i < \|js\| ==> !js[i].Staple?;` | ✓ known |
| off R7 `NoStaple(js);` | ✗ postcondition `ensures Staples(js) == 0 \|\| exists i: nat :: i < \|js\| && js[i].Staple?` |

### Worked combinations

**W1 · R2 + R1:** every prefix of the spool holds at most `|bs|` staples. Induction from the back on
the documents. A cut point `k` lies either in the spool of the earlier documents (the two prefixes
are equal, and the hypothesis at `k` applies) or inside the last document's entries: then the
prefix is the whole earlier spool plus a prefix of the last `Doc` (R1), the earlier spool counts at
most `|bs| - 1` (the hypothesis at the FULL earlier length, after `Spool(I)[..|Spool(I)|] == Spool(I)`),
and a prefix of one `Doc` at most 1. The exercise has the same split (Atomic and CrashInLast), but
needs exact values, not a bound.

| Experiment | Verifier |
|---|---|
| off W1 `assert Spool(bs)[..k] == Spool(I)[..k];` | ✗ postcondition `ensures Staples(Spool(bs)[..k]) <= \|bs\|` |
| off W1 `W1_prefix(I, k);` | ✗ postcondition `ensures Staples(Spool(bs)[..k]) <= \|bs\|` |
| off W1 `assert Spool(bs)[..k] == Spool(I) + d[..r];` | ✗ postcondition `ensures Staples(Spool(bs)[..k]) <= \|bs\|` |
| off W1 `W1_prefix(I, \|Spool(I)\|);` | ✗ postcondition `ensures Staples(Spool(bs)[..k]) <= \|bs\|` |
| off W1 `assert Spool(I)[..\|Spool(I)\|] == Spool(I);` | ✗ postcondition `ensures Staples(Spool(bs)[..k]) <= \|bs\|` |
| off W1 `DocStaples(bs[\|bs\| - 1], r);` | ✗ postcondition `ensures Staples(Spool(bs)[..k]) <= \|bs\|` |

**W2 · R7 + R6:** a volume log is unchanged by `Clamp` exactly when no level is above 100. Split on
whether some level is above 100 (R7, here with `exists` in the `if` and `:|` to name the level): if
one is, `ClampAt` there shows `Clamp` changed it; if none is, a `forall` statement proves every
element unchanged and the sequence equality follows (R6).

| Experiment | Verifier |
|---|---|
| off W2 `ClampAt(s, j);` | ✗ postcondition `ensures Clamp(s) == s <==> forall i: nat :: i < \|s\| ==> s[i] <= 100` |
| off W2 `ClampAt(s, i);` | ✗ forall postcondition `ensures Clamp(s)[i] == s[i]` |

### What the given lemmas and definitions supply

- `ApplyAppend(d, a, b)`: `Apply(d, a + b) == Apply(Apply(d, a), b)`, plus both InBounds facts.
- `HomeApply(d, ws)` for home writes: `Home(Apply(d, ws)) == Apply(Home(d), ws)`, and journal blocks
  unchanged.
- `ApplyConsecutive(e, ws, p)` for writes to `p, p+1, …`: block `i` of the result is `ws[i - p].val`
  inside that range and `e[i]` outside it. The journal part of `TxPlan` is such a run of writes.
- `CommitsAppend`, `NoCommits`: counts add over `+`; a plan with no `JCommit` write counts 0.
- `CommitsTx(tx, p, r)`: the first `r` writes of `TxPlan(tx, p)` count 1 if `r > |tx|`, else 0.
  `CommitsPlan(I)`: `Commits(Plan(I)) == |I|`. With `CommitsAppend` on the crash prefix
  `Plan(I) + T[..r]` they give the commit count at a crash point inside the last transaction:
  `m == |I| + 1` if `r > |tx|`, else `|I|`.
- `RecoverHome(f, h, D, c)`: if the journal of `f` parses to `D` (`Parse(f, H, []) == D`) and
  `Home(f)` is `h` after the first `c` writes of `Flatten(D)`, then `Home(Recover(f))` is `h` after
  all of them. Its proof is HomeApply plus the milestone ReplayAbsorbs, so keep that statement.
- `RecBlks(tx)`, `Log(txs)`, `JournalIs(e, img)`: the journal's expected contents, and "the journal
  of `e` holds `img` from block `H` on, then `JEmpty`". With these, the SKELETON's milestones need
  no `forall` statement for `JournalIs`: the verifier proves it from `ApplyConsecutive` by itself.

## Traps

- **`{:induction false}` on Atomic and the recursive milestones.** Without it, Dafny would supply
  the induction hypothesis by itself (it does for Atomic, silently making the recursive call
  redundant). With it, the hypothesis is exactly your recursive call, and forgetting the call gives
  "a postcondition could not be proved" at the `if`.
- **The commit block's bound comes from one instance of InBounds.** `TxCrash` needs
  `H + |img| + |tx| < |e|`; `InBounds(d0, Plan(I))` contains it, but only at the commit write's
  index. Without the R4 assert: "a precondition for this call could not be proved" at TxCrash,
  related location `requires H + |img| + |tx| < |e|`.
- **`txs[..m]` before `m <= |txs|` is known** gives "upper bound below lower bound or above length of
  sequence". In Atomic the recursive call gives the bound. In CrashInLast the three Commits calls
  give it, and which errors a missing one causes depends on how the rest of the body is written
  (this one, a postcondition error, or out of resource). So state the count right after them:
  `assert Commits(Plan(txs)[..k]) == |I| + (if r > |tx| then 1 else 0);`. The proof passes without
  it, but with it a missing CommitsAppend, CommitsPlan or CommitsTx gives one error, "assertion
  might not hold", at that line.
- **The crash prefix, not the whole plan.** Every lemma about a crash disk is applied to
  `Plan(txs)[..k]` rewritten as `Plan(I) + T[..r]`, never to all of `Plan(txs)` (the same trap as
  calling a crash lemma on `ws` instead of `ws[..k]` in E139).
- **ParseRecs on a partial transaction.** In the records phase, call ParseRecs on `tx[..r]`, the
  records actually written. Block `p + r` is then still `JEmpty` (or the end of the disk), so Parse
  returns `[]` there and the open group is dropped: that is the "uncommitted tail is ignored" rule.
- **Recovery replays everything committed, from the start of the journal.** The home region already
  holds `Flatten(I)` (and in the checkpoint phase `c` writes of `tx`), and the replay writes all of
  them again. ReplayAbsorbs is what makes that harmless. The given RecoverHome calls it, so keep its
  statement; without that call RecoverHome runs out of resources.
- **Keep the last-transaction case in its own lemma.** With CrashInLast's body written inside
  Atomic instead of called, the recursive call in the *other* branch fails: "a precondition for this
  call could not be proved", related location InBounds. The proof is not wrong, the verifier only
  loses that instance in the larger lemma. Call CrashInLast, or put
  `ApplyAppend(d0, Plan(I), TxPlan(tx, H + LogSize(I)));` before the recursive call, whose first
  `ensures` is that InBounds fact. (CrashTx written inside CrashInLast verifies as it is.)
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows: look for the missing call or slice identity.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| crash point inside the second part of `a + b` | `assert (a + b)[..\|a\| + r] == a + b[..r];` | R1 |
| crash point inside the first part | `assert (a + b)[..k] == a[..k];` | R1 |
| a lemma about a prefix, used for the whole | `assert s[..\|s\|] == s;` | R1 |
| induction along `Plan`, `Log`, `Flatten` | `{:induction false}`, call `L(xs[..\|xs\| - 1])` | R2 |
| induction over `Parse` | keep `cur` a parameter; call at `p + 1`, `cur + [tx[0]]`, `tx[1..]` | R3 |
| regroup so the hypothesis matches | `assert cur + [tx[0]] + tx[1..] == cur + tx;` | R3 |
| make a `forall` fact fire at one index | `assert (a + b)[\|a\|] == b[0];` (name the element) | R4 |
| restate a fact for a part | `forall i: nat \| i < \|b\| ensures … { assert (a + b)[\|a\| + i] == b[i]; }` | R5 |
| prove `x == y` for sequences | `forall i: nat \| i < \|x\| ensures x[i] == y[i] { … }` | R6 |
| case split on an existential | `if !exists i: nat :: P(i) { L(); }` | R7 |
| name the witness | `var j: nat :\| j < \|s\| && P(j);` | W2 |
| split `Apply` over a concatenation | `ApplyAppend(d, a, b);` | given |
| journal writes land in place | `ApplyConsecutive(e, J, p);` | given |
| home writes leave the journal alone | `HomeApply(d, ws);` | given |
| count commits | `CommitsAppend(a, b);`, `NoCommits(ws);`, `CommitsTx(tx, p, r);`, `CommitsPlan(I);` | given |
| recovery after a partial checkpoint | `RecoverHome(f, h, D, c);` (after the slice identity on `Flatten(D)[..c]`) | given |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
