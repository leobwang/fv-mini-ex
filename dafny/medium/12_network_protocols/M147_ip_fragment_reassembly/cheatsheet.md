# M147 · IP fragment reassembly: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, `for` and `while` loops with
invariants, sequences and slices `s[..k]`, maps `map<K, V>` with `k in m` and `m[k]`, datatypes
and their `C?` tests. **New here:** IPv4 fragmentation and reassembly (RFC 791, byte offsets),
map updates in a loop, record updates `b.(f := e)` on a variable a loop assigns, building a
sequence in a loop, a search loop that returns from inside with a "first missing" postcondition,
and reading the field of a datatype value after a test.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M147` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `ensures Consistent(rs', P)` and its buf conjunct) | after the loop the verifier does not know that every buffered byte is right | an invariant that says so (R1) |
| a postcondition could not be proved on this return path (+ related location: `ensures Consistent(rs', P)` and its total conjunct) | the total was set from a fragment that does not end the payload | set it only from the fragment with `mf` false |
| a postcondition could not be proved on this return path (+ related location: `ensures (!f.mf \|\| rs.total.Some?) ==> rs'.total.Some?`) | the loop forgot the total (it assigns the whole record), or the last fragment's total was never set | an invariant for the field the loop does not touch (R2), and the total after the loop |
| a postcondition could not be proved on this return path (+ related location: one of the two key-membership ensures of `Add`) | the loop forgot which keys are in `rs'.buf` | the invariant for that role (R1) |
| a postcondition could not be proved on this return path, at `return Done(out);` | the verifier does not know which sequence `out` is | the prefix invariant (R3) |
| a postcondition could not be proved on this return path, at the early `return Hole(i);` (+ related location: the `forall` of the second Hole ensures) | `i` is missing, but the verifier does not know it is the first missing index | "every index below the cursor is buffered" (R4) |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | test `k in m` first, and return when it fails |
| index out of range | `P[i]` with `i` not known to be in `0 .. \|P\| - 1`; here usually because a map got `int` keys (Traps) | give the map `nat` keys |
| value of expression (of type 'map<int, int>') is not known to be an instance of type 'map<nat, int>' | a local map was inferred with `int` keys | `var buf: map<nat, int> := …`, or update a copy of the record |
| destructor 'n' can only be applied to datatype values constructed by 'Just' | a field read where the constructor that carries it is not known | test the constructor first and return in the other case (R5) |
| Warning: Could not find a trigger for this quantifier | a comprehension or quantifier with no term the verifier can match on; warnings fail the check | write the loop instead (Traps) |
| ghost variables such as P are allowed only in specification contexts | compiled code uses the ghost payload, e.g. `Some(\|P\|)` or `Done(P)` | compute the value from the fragment or the buffer: the receiver does not have `P` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` whose witness the verifier cannot find | compute the value with a loop |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Add`

Statement: IPv4 (RFC 791) sends a datagram whose payload is too big for a link as several
fragments. Here a fragment `Frag(off, data, mf)` carries the bytes `data` of the payload `P`
starting at byte `off` (real IPv4 counts offsets in units of 8 bytes; this subset uses bytes),
and its More Fragments flag `mf` is false exactly for the fragment that ends the payload.
`FragOf(P, f)` says all that: `data` is nonempty, `data == P[off..off + |data|]`, and
`mf == (off + |data| < |P|)`. `P` is `ghost`: the receiver does not have it, only the specs and
invariants mention it.

The receiver's state `RS(buf, total)` maps each payload index it has received to its byte, and
holds `Some(|P|)` in `total` once it knows the length (`None` before). The channel is
SetNetwork-style, with no state machine: fragments may be lost, duplicated, reordered or delayed,
so `Add` may be called with any fragment of `P` at any time.
`Consistent(rs, P)` is what the receiver may rely on: every buffered byte is `P`'s byte at its
index, and a known total is `|P|`. `Add` keeps it, keeps every index already buffered, buffers
every index of `f`, and knows the total afterwards when `f` ends the payload or the total was
already known.

The domain point is the total: only the fragment with `mf` false tells the receiver how long the
payload is. Until it arrives, a receiver holding bytes `0 .. k - 1` cannot tell whether the payload
ends at `k`. (A receiver that holds every byte has always seen it: the last byte travels only in
that fragment.)

### Map updates in a loop

**R1 · `m := m[k := v]` in a loop** changes the **context**: afterwards `k` is a key of `m` with
value `v`, and every other key keeps its membership and value. A loop that assigns `m` forgets
everything about `m` at its head, so every fact the code after the loop needs is an invariant:
what the entries hold, that the keys `m` started with are still there, and that the keys inserted
so far are there. Each missing invariant breaks the postcondition that says the same thing. A
named `ghost predicate` such as `Doubles` works as an invariant and unfolds by itself.
Placeholders: `Doubles(m)` (every key `k` maps to `2 * k`), the starting map `m0`, keys
`lo .. lo + n - 1`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant Doubles(m)` | ✗ postcondition `ensures Doubles(m)` |
| off R1 `invariant forall k :: k in m0 ==> k in m` | ✗ postcondition `ensures forall k :: k in m0 ==> k in m` |
| off R1 `invariant forall k :: lo <= k < lo + j ==> k in m` | ✗ postcondition `ensures forall k :: lo <= k < lo + n ==> k in m` |
| probe `assert forall k :: k in m ==> k in m0 \|\| lo <= k < lo + j;` | ✗ unknown |
| probe `assert lo + j in m;` | ✓ known |

The first probe sits at the top of the loop body. It is true, but no invariant states it, and at
the loop head the verifier knows only the invariants. The second sits right after the update: the
new key is known with no help.

### Record updates on a variable the loop assigns

**R2 · `b := b.(tab := e)`** changes the **context**: `b.tab` is `e` and every other field of `b`
keeps its value. Inside a loop that is not enough. The loop assigns the variable `b`, so at the
loop head it forgets every field of `b`, including the ones no update touches. A field the loop
must keep needs its own invariant. Placeholders: `Box(tab, tag)`, a record with a table and a
label.

| Experiment | Verifier |
|---|---|
| off R2 `invariant b.tag == b0.tag` | ✗ postcondition `ensures b.tag == b0.tag` |
| probe `assert b.tag == b0.tag;` | ✓ known |
| probe `assert forall k :: k in b0.tab ==> k in b.tab;` | ✗ unknown |

Both probes sit at the top of the loop body. The tag is known because an invariant says it. The
keys of `b0.tab` are all still in `b.tab`, but no invariant says so, and the loop head forgot it.
One update keeps the other fields; it is the loop head that forgets them.

### Worked combination

**W1 · R1 + R2:** fill the table of a `Box` with doubles and keep its tag. The loop assigns the
whole `Box`, so it needs an invariant for what the table holds (R1) and one for the field it never
updates (R2).

| Experiment | Verifier |
|---|---|
| off W1 `invariant Doubles(b.tab)` | ✗ postcondition `ensures Doubles(b.tab) && b.tag == b0.tag` |
| off W1 `invariant b.tag == b0.tag` | ✗ postcondition `ensures Doubles(b.tab) && b.tag == b0.tag` |

`Add` needs both kinds, on its own record: invariants for what `rs'.buf` holds and which keys it
has (R1), one for the field the loop does not touch (R2), and then the total, set after the loop.

## Part 2 · `TryAssemble`

Statement: return `Done(P)` when the total is known and every index below it is buffered,
`NoTotal` while the total is unknown, and otherwise `Hole(at)` with `at` the **first** index below
the total that is not buffered. `Done`, `NoTotal` and `Hole` are the three kinds of `Result`;
each postcondition `r.Done? ==> …` constrains only results of that kind. Together they leave one
answer an implementation can give in every state: returning `NoTotal` or a `Hole` when the total
is known and the payload is complete breaks a postcondition. (With no total and every byte
buffered, `Done(P)` would also meet the postconditions, but code cannot know `|P|` there.)

### Building a sequence in a loop

**R3 · `out := out + [x]` in a loop** changes the **goal list**: the loop needs an invariant that
says which sequence `out` is so far. The prefix shape `out == s[..i]` is kept by appending `s[i]`
with no step, and at the end of the loop it reads `out == s[..|s|]`, which the verifier knows is
`out == s`. Placeholders: `s: seq<int>`, the copy `out`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant out == s[..i]` | ✗ postcondition `ensures out == s` |
| probe `assert out + [s[i]] == s[..i + 1];` | ✓ known |
| probe `assert out == s[..\|s\|];` | ✓ known |

In the exercise the bytes come from `rs.buf`, not from `P`, and `Consistent` says they are `P`'s
bytes at the same indices.

### A search loop that returns from inside

**R4 · `return` from inside a search loop** changes the **goal list**: every `return` must meet
the postconditions of the kind of result it returns. The invariant "every index below the cursor
failed the test" gives both: at an early return the cursor is the first index that passes, and
after the loop no index passes. Placeholders: `Found = At(k) | Nowhere`, the test `s[j] == 0`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall j :: 0 <= j < i ==> s[j] != 0` | ✗ postcondition `ensures r.At? ==> forall j :: 0 <= j < r.k ==> s[j] != 0` · ✗ postcondition `ensures r.Nowhere? ==> forall j :: 0 <= j < \|s\| ==> s[j] != 0` |
| probe `assert forall j :: 0 <= j < \|s\| ==> s[j] != 0;` | ✓ known |

The probe sits after the loop: the invariant at the loop's end is the `Nowhere` postcondition.

### Reading a field after a test

**R5 · `if x.Nothing? { return …; }`** changes the **context**: after it `x.Just?` is known, so
the field `x.n` may be read. Dafny allows reading a field only where the value is known to have
the constructor that carries it. This entry has no step: compare the same probe before and after
the test, and read the field before it. Placeholders: `Maybe = Nothing | Just(n)`.

| Experiment | Verifier |
|---|---|
| probe `assert x.Just?; // before the test` | ✗ unknown |
| probe `r := x.n;` | ✗ "destructor 'n' can only be applied to datatype values constructed by 'Just'" |
| probe `assert x.Just?; // after the test` | ✓ known |

`rs.total` is an `Option<nat>`: after a test that returns when it is `None`, `rs.total.v` may be
read.

### Worked combination

**W2 · R3 + R4:** copy `s` up to its first negative element, and report where it stopped. One
loop: return at the first negative element (R4), otherwise append (R3). Both invariants are
needed, each for its own postcondition.

| Experiment | Verifier |
|---|---|
| off W2 `invariant out == s[..i]` | ✗ postcondition `ensures stop <= \|s\| && out == s[..stop]` |
| off W2 `invariant forall j :: 0 <= j < i ==> s[j] >= 0` | ✗ postcondition `ensures forall j :: 0 <= j < stop ==> s[j] >= 0` |
| probe `assert out == s;` | ✓ known |

`TryAssemble` is the same loop over the indices below the total, with "is buffered" as the test,
after an R5 test for the total.

## Traps

- **`var buf := rs.buf;` gives `buf` `int` keys.** With `buf := buf[f.off + j := …]` in the loop,
  Dafny infers `map<int, int>` for `buf` (the key `f.off + j` is an `int`). The verifier then
  reports "index out of range" at `P[i]` in an invariant over `buf`'s keys (`i` may be negative)
  and "value of expression (of type 'map<int, int>') is not known to be an instance of type
  'map<nat, int>'" where `buf` goes back into the record. Declare
  `var buf: map<nat, int> := rs.buf;`, or update a copy of `rs` with `rs'.(buf := …)`.
- **Only the last fragment gives the total.** Setting `total` from every fragment breaks
  `Consistent` (its total conjunct): an earlier fragment ends before the payload does. Never
  setting it breaks the last `ensures` of `Add`.
- **The loop forgets the whole record.** A loop that assigns `rs'` forgets `rs'.total` too, even
  though only `buf` is updated: without an invariant for it, the last `ensures` of `Add` fails.
- **Any missing index is not enough.** `Hole(at)` must be the first missing index. Without the
  "every index below the cursor" invariant, the early return breaks the second Hole `ensures`,
  even though the index it returns is missing. A such-that `var h: nat :| h < n && h !in rs.buf &&
  forall k :: 0 <= k < h ==> k in rs.buf;` does not help: the verifier reports "cannot establish
  the existence of LHS values that satisfy the such-that predicate", since it cannot find a least
  missing index by itself. The search loop finds it.
- **Overlaps cannot conflict here.** `FragOf` makes every fragment agree with `P`, so writing an
  index twice writes the same byte, and `Add` needs no conflict handling. Real stacks cannot
  assume this: overlapping fragments with different bytes have been used in attacks (Teardrop),
  and IPv6 (RFC 8200, after RFC 5722) discards a datagram whose fragments overlap. Real
  reassembly is also keyed by (source, destination, protocol, identification) and times out;
  neither is modeled.
- **Comprehensions instead of the loops.** For `Add`, `rs.(buf := rs.buf + map i: nat | f.off <=
  i < f.off + |f.data| :: f.data[i - f.off])` draws "Could not find a trigger for this quantifier",
  a warning, and warnings fail the check. For `TryAssemble`, the search loop with only the "every
  index below the cursor" invariant, followed by `Done(seq(n, k requires 0 <= k < n && k in
  rs.buf => rs.buf[k]))`, passes: it is correct, and it skips R3. The exercise is building `out` in
  the loop with its prefix invariant; write it that way.
- **At most five errors per method.** Dafny stops reporting after five errors in one method, so
  the stub of `TryAssemble` lists five of its failing postconditions, not all of them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| put one key into a map | `m := m[lo + j := 2 * (lo + j)];` | R1 |
| keep what a map holds across a loop | `invariant Doubles(m)` | R1 |
| keep the starting keys | `invariant forall k :: k in m0 ==> k in m` | R1 |
| the keys inserted so far | `invariant forall k :: lo <= k < lo + j ==> k in m` | R1 |
| change one field of a record | `b := b.(tab := b.tab[j := 2 * j]);` | R2 |
| keep a field the loop never updates | `invariant b.tag == b0.tag` | R2 |
| a local map with `nat` keys | `var t: map<nat, int> := …;` | Traps |
| build a sequence in a loop | `out := [];` and `out := out + [s[i]];` with `invariant out == s[..i]` | R3 |
| the whole sequence after the loop | `out == s[..\|s\|]` is `out == s` with no step | R3 |
| stop at the first index that passes a test | `if s[i] == 0 { return At(i); }` with `invariant forall j :: 0 <= j < i ==> s[j] != 0` | R4 |
| a postcondition for one kind of result | `ensures r.At? ==> …` | R4 |
| read a field after a test | `if x.Nothing? { return 0; }`, then `x.n` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
