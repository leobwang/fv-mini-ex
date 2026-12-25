# M043 · Two-state lemma: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`/`modifies`, `old(e)` in a
method's `ensures`, arrays, sequences and slices `a[..]`, `s[1..]`, a recursive function on
sequences. **New here:** `twostate lemma` (a lemma over two heaps), sequence update `s[i := v]` as
the bridge between the two heaps, induction on the updated index, and calling a twostate lemma
from a method.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M043` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the bridge assert (R2), the induction call (R3), or the lemma call (R4) that supplies the missing fact |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the caller does not know the callee's `requires`; for a twostate lemma, `old` there is the caller's entry state | make the `requires` true first: for R4, do the write before the call |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SumBumped`

Statement: between an earlier heap and the current one, element `i` of `a` grew by 1 and every
other element stayed the same; then `Sum` of the array's contents grew by exactly 1. (`Sum(s)` is
`s[0] + Sum(s[1..])`, so it peels off the first element.)

### Two heaps

**R1 · `twostate lemma`** changes the **context**: the lemma is about two heaps, the current one
and an earlier one, and `old(e)` is `e` evaluated in the earlier one. The lemma knows nothing about
how the two heaps are related except what its `requires` say. In the guide only `a[0]` is related,
so even `a[1]` may have changed. Placeholders: `a: array<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| off R1 `requires a[0] == old(a[0]) + 2` | ✗ postcondition `ensures a[0] % 2 == old(a[0]) % 2` |
| probe `assert a[0] > old(a[0]);` | ✓ known |
| probe `assert a.Length > 1 ==> a[1] == old(a[1]);` | ✗ unknown |

### The bridge: one index replaced

**R2 · `assert a[..] == old(a[..])[k := a[k]];`** changes the **context**. `s[k := v]` is the
sequence `s` with index `k` replaced by `v`: the same length, `v` at `k`, every other index
unchanged. Inside a twostate lemma the verifier has element-by-element facts about the two heaps,
but it does not see that the current contents `a[..]` *are* the old contents with one index
replaced. The assert makes it compare the two sequences element by element (extensionality).
Afterwards any function of `a[..]` can be rewritten as the same function of
`old(a[..])[k := a[k]]`, which is a plain sequence that a plain lemma can talk about.
Placeholders: `a: array<int>`, an index `k`, every other element unchanged.

| Experiment | Verifier |
|---|---|
| probe `assert \|old(a[..])[k := a[k]]\| == a.Length;` | ✓ known |
| probe `assert old(a[..])[k := a[k]][k] == a[k];` | ✓ known |
| off R2 `assert a[..] == old(a[..])[k := a[k]];` | ✗ postcondition `ensures Evens(a[..]) == Evens(old(a[..])[k := a[k]])` |

### Induction on the updated index

**R3 · a lemma that calls itself at `(s[1..], i - 1)`** changes the **context**: the call puts the
lemma's own `ensures` for the shorter sequence into the context (the induction hypothesis). The
tail of an updated sequence is known by itself (`s[i := v][1..] == s[1..][i - 1 := v]` for `i > 0`),
so `Evens(s[i := v])` unfolds to the first element plus `Evens(s[1..][i - 1 := v])`. What the
verifier cannot find alone is the hypothesis about that shorter sequence, and Dafny's automatic
induction does not supply it here. Placeholders: `s: seq<int>`, `0 <= i < |s|`, a new value `v`
with the same parity as `s[i]`.

| Experiment | Verifier |
|---|---|
| probe `assert s[i := v][1..] == s[1..][i - 1 := v];` | ✓ known |
| probe `assert Evens(s[1..][i - 1 := v]) == Evens(s[1..]);` | ✗ unknown |
| off R3 `R3_induction(s[1..], i - 1, v);` | ✗ postcondition `ensures Evens(s[i := v]) == Evens(s)` |

The second probe, placed just before the call, is the induction hypothesis: unknown until the call.

### Worked combination

**W1 · R2 + R3:** one element of `a` changed but kept its parity, every other element is unchanged,
so `a` has as many even elements as before. The bridge (R2) turns the current contents into the old
contents with index `k` replaced; then the sequence lemma (R3) at the old contents, `k` and the new
value `a[k]` gives the count.

| Experiment | Verifier |
|---|---|
| off W1 `assert a[..] == old(a[..])[k := a[k]];` | ✗ postcondition `ensures Evens(a[..]) == Evens(old(a[..]))` |
| probe `assert Evens(a[..]) == Evens(old(a[..])[k := a[k]]);` | ✓ known |
| off W1 `R3_induction(old(a[..]), k, a[k]);` | ✗ postcondition `ensures Evens(a[..]) == Evens(old(a[..]))` |

The probe, placed after the bridge, shows what the bridge buys: the array's count is now the count
of a plain updated sequence.

## Part 2 · `Bump`

Statement: increment `a[i]` and no other element (the first `ensures`), and prove `Sum` of the
contents grew by exactly 1 since the method started.

**R4 · calling a twostate lemma in a method** changes the **goal list**: `L(a);` makes `L`'s
`requires` goals at the call and puts `L`'s `ensures` into the context. In the call, `old` means the
*method's entry state* and the current heap is the heap at the call. So call it *after* the writes
it talks about. (In the guide `R4_call` has no `ensures`, so the call itself is not needed there:
the experiment only shows when the lemma's `requires` hold. W2 needs the call.) Placeholders:
`a: array<int>`, nonempty, `modifies a`.

| Experiment | Verifier |
|---|---|
| probe `R1_twostate(a);` | ✗ precondition `requires a[0] == old(a[0]) + 2` |
| off R4 `a[0] := a[0] + 2;` | ✗ precondition `requires a[0] == old(a[0]) + 2` |

The probe calls the lemma *before* the write: at that point the current heap is still the entry
heap, so `a[0] == old(a[0]) + 2` is false.

**W2 · R4 + W1:** add 2 to one element. The method cannot count the even elements by itself (that
needs induction); the twostate lemma, called after the write, carries the fact across.

| Experiment | Verifier |
|---|---|
| probe `assert a[..] == old(a[..])[k := a[k]];` | ✓ known |
| off W2 `W1_same_parity(a, k);` | ✗ postcondition `ensures Evens(a[..]) == Evens(old(a[..]))` |

The probe shows the difference from a twostate lemma: in a method, right after `a[k] := …`, the
verifier knows by itself that the contents are the old contents with index `k` replaced. What it
cannot do alone is the induction inside `Evens`.

The exercise combines them: a sequence lemma like R3, a twostate lemma like W1, and a method like W2.

## Traps

- **A twostate lemma knows only its `requires` about the earlier heap** (R1). The "every other
  element is unchanged" `requires` is what makes the bridge (R2) provable.
- **The bridge is needed in the twostate lemma, not in the method.** In a method, right after a
  write, `a[..] == old(a[..])[k := a[k]]` is known by itself (W2's probe). In a twostate lemma the
  two heaps are unrelated until the assert compares them element by element.
- **Order in the method.** Write first, then call the twostate lemma: the call's `old` is the
  method's entry state and its current heap is the heap at the call. Calling before the write gives
  "a precondition for this call could not be proved" (R4's probe).
- **The recursive call in the sequence lemma is needed** even without `{:induction false}`: Dafny's
  automatic induction does not find it here. The tail fact `s[i := v][1..] == s[1..][i - 1 := v]`
  is *not* needed: the verifier knows it (R3's probe).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma about an earlier heap and the current one | `twostate lemma L(a: array<int>) requires … old(a[k]) … ensures …` | R1 |
| relate the two heaps | `requires` clauses using `old(e)`; nothing else is known | R1 |
| a sequence with one index replaced | `s[k := v]` | R2 |
| "the current contents are the old ones with index k replaced" | `assert a[..] == old(a[..])[k := a[k]];` | R2 |
| how a function changes when one index is replaced | a plain lemma on `s[i := v]`, recursive call at `(s[1..], i - 1, v)` for `i > 0` | R3 |
| use a twostate lemma in a method | write first, then `L(a);` (its `old` = the method's entry state) | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
