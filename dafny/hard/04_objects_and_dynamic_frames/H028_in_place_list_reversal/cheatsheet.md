# H028 · In-place list reversal: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: classes, methods, `requires`/`ensures`, `modifies`, `old(e)`, `while`
loops with invariants, sequences and slices `s[..k]`, `s[k..]`; sequence extensionality
(`assert s[..k + 1][..k] == s[..k];`, M020); and H026's spine idea: a chain of objects described by
a ghost sequence of its nodes, with link facts between consecutive nodes and a null after the last.
**New here:** a frame that is a sequence of objects (`reads N`, `modifies N`), a loop that rewrites
pointers (and what Dafny forgets at its head), a ghost counter as the loop's measure, two list
segments as invariants, an induction lemma that bridges "peel the first element" and "grow at the
end", and calling a lemma that Dafny proves by itself.

**Terms.** An `LNode?` is a reference that is either an `LNode` or `null`. A **ghost** variable or
argument (`ghost var k`, `ghost N`) exists only for the verifier: specs, invariants, asserts and
lemmas may use it, compiled code may not. `N` is the **spine** of the list: its nodes in order,
first node first. An **inner node** is any node but the last. `IsList(head, N)` holds when `head`
and `N` describe a null-terminated list (see GOAL); `Distinct(N)` says no node appears twice in `N`.
`Rev(s)` is `s` backwards. A **segment** is a part of the spine, such as `N[..k]` (the first `k`
nodes) or `N[k..]` (the rest). A frame expression such as `reads N` or `modifies N` may be a set or
a sequence of objects; a sequence means "the objects in it".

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H028` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" on one part of `IsList` or `Distinct`) | at the end of the method, that part of the list description is false or unknown | the loop invariant that carries it, or the extensionality step after the loop (R4) |
| this invariant could not be proved to be maintained by the loop (+ the same related locations) | one pass of the body does not give that part back | the milestone call that supplies the missing fact (R5, R6), or an invariant restating what the loop's writes make Dafny forget (R2) |
| cannot prove termination; try supplying a decreases clause for the loop | the guard `cur != null` is no comparison, so Dafny guessed no measure | `decreases \|N\| - k` with the ghost counter (R3) |
| a precondition for this call could not be proved | a milestone call whose `requires` (usually `0 <= k < \|N\|`) is not known there | the range invariant, or the `IsList(cur, …)` invariant that says `k < \|N\|` while `cur != null` |
| assignment might update an object not in the enclosing context's modifies clause | the write `cur.next := r` to a node not known to be in `N` | the `IsList(cur, N[k..])` invariant, which makes `cur` the node `N[k]` |
| upper bound below lower bound or above length of sequence / lower bound out of range | a slice `N[..k]` or `N[k..]` with `k` not known to be in `0 .. \|N\|` | the invariant `0 <= k <= \|N\|`, first |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |

---

## Part 1 · `Reverse`

Statement: relink the nodes of the list `head`, described by the ghost spine `N`, so that it runs
backwards, and return the new first node `r`: `IsList(r, Rev(N))`. Every `val` stays as it was, and
`Reverse` may write only the nodes of `N` (`modifies N`). The result is made of `N`'s own nodes, so
the only way through is to rewrite `next` pointers. At every loop head there are two lists: `r`, the
nodes already moved, backwards, and `cur`, the nodes still to do.

### Frames that are sequences

**R1 · `reads B` with `B` a sequence of objects** changes the **context**: `AllPos(B)` depends only
on the objects in `B`. After a write to an object `x`, the verifier still knows `AllPos(B)` if it
knows `x !in B`, and forgets it otherwise (`x` might be one of the beads). `modifies B` reads the
same way: the method may write the objects in `B` and nothing else. In the exercise, `IsList(r, R)`
reads only the nodes of `R`, so the write `cur.next := r` keeps it when `cur !in R`: that is what the
milestone `PrefixFresh` supplies. Placeholders: `B: seq<Bead>`, a bead `x`, `AllPos(B)` = every bead
of `B` holds a positive `w`.

| Experiment | Verifier |
|---|---|
| off R1 `requires x !in B` | ✗ postcondition `ensures AllPos(B)` |
| probe `assert forall i :: 0 <= i < \|B\| ==> x != B[i];` | ✓ known |

The probe shows that Dafny turns `x !in B` into "`x` is no `B[i]`" by itself, with no lemma.

### The loop

**R2 · a loop that writes objects** changes the **context**: at the loop head Dafny forgets every
field of every object the method may modify, also the fields the loop never writes. `R2_loop`
writes only `nxt`, yet without the invariant the `w` fields are forgotten. In the exercise the loop
writes `next`, so the `val` postcondition needs its own invariant, word for word; and the two
`IsList` invariants are what keeps the `next` fields known. Placeholders: `B: seq<Bead>`,
`modifies B`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall x :: x in B ==> x.w == old(x.w)` | ✗ postcondition `ensures forall x :: x in B ==> x.w == old(x.w)` |
| probe `assert B[i].w == old(B[i].w);` | ✓ known |

**R3 · `decreases |B| - n`** changes the **goal list**: Dafny proves the loop ends because
`|B| - n` shrinks and stays `>= 0`. A guard such as `p != null` is no comparison, so Dafny guesses
no measure by itself; the ghost spine gives one. The invariant `if n == |B| then p == null else
p == B[n]` ties the pointer to its position. In the exercise the counter `k` is ghost (no code needs
it), the measure is `|N| - k`, and the rest-of-list invariant plays the pointer invariant's part:
it makes `cur` the node `N[k]`, or null when `k == |N|`. Placeholders: `h: Bead?`, ghost `B`, a counter `n`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases \|B\| - n` | ✗ termination `while p != null` |
| probe `assert p in B;` | ✓ known |

### After the loop

**R4 · `assert s[..k] == s;`** changes the **context**. After a loop the invariants hold at
`k == |s|`, but `s[..k]` and `s` are different terms to Dafny, so a fact about `Dup(s[..k])` is not
yet one about `Dup(s)`. The assert compares the two element by element (extensionality); afterwards
they are interchangeable. In the exercise, one such assert after the loop turns the moved part's
invariant at `k == |N|` into the postcondition. Placeholders: `s: seq<int>`, `k == |s|`, `d`.

| Experiment | Verifier |
|---|---|
| probe `assert Dup(s[..\|s\|]) == d;` | ✓ known |
| off R4 `assert s[..k] == s;` | ✗ postcondition `ensures Dup(s) == d` |

The probe is known: `k == |s|` lets Dafny rewrite `k` as `|s|`. What it does not see by itself is
that `s[..|s|]` is `s`.

### Worked combination

**W1 · R2 + R3:** walk a chain and negate every `w` in place. The walk is R3's, with a ghost `k`.
The loop writes beads, so the link facts and the last bead's null are invariants (R2): without
them the pointer invariant is lost. The beads must be distinct: otherwise writing `B[k].w` might
change some other `B[i].w`. Two invariants split `B` at `k`, the done part and the untouched part,
just as the exercise's two `IsList` invariants split `N` at `k`.

| Experiment | Verifier |
|---|---|
| off W1 `requires forall i, j :: 0 <= i < j < \|B\| ==> B[i] != B[j]` | ✗ invariant maintained `invariant forall i :: k <= i < \|B\| ==> B[i].w == old(B[i].w)` |
| off W1 `invariant forall i :: 0 <= i < \|B\| - 1 ==> B[i].nxt == B[i + 1]` | ✗ invariant maintained `invariant if k == \|B\| then p == null else p == B[k]` |
| off W1 `invariant B != [] ==> B[\|B\| - 1].nxt == null` | ✗ invariant maintained `invariant if k == \|B\| then p == null else p == B[k]` |

In the exercise distinctness needs no invariant: `Distinct(N)` mentions no field, so the
precondition's copy survives the loop. W1 states it as a `requires` for the same reason.

## Part 2 · `RevSnoc` (milestone)

Statement: `Rev(s[..k + 1]) == [s[k]] + Rev(s[..k])` for `0 <= k < |s|`. `Rev` peels off the first
element, but the loop grows the prefix `N[..k]` at its end; after `r := cur` the moved part is
`[N[k]] + Rev(N[..k])`, and the invariant wants `Rev(N[..k + 1])`. Dafny does not prove this by
itself. Prove it before you write the loop: the loop body calls it.

**R5 · an induction lemma at `s + [x]`** changes the **context**. `R5_append` proves the bridge
`Dup(s + [x]) == Dup(s) + [x, x]` by induction on `s`: the recursive call is the hypothesis for
`s[1..]`, and the assert tells Dafny that the sequences line up (`(s + [x])` minus its first element
is `s[1..] + [x]`). Without either, the postcondition fails. `{:induction false}` turns off Dafny's
own induction on `s`: with it, the assert alone would do. Placeholders: `Dup(s)` (every element
twice, peeling off the first), `s: seq<T>`, `x`.

| Experiment | Verifier |
|---|---|
| off R5 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Dup(s + [x]) == Dup(s) + [x, x]` |
| off R5 `R5_append(s[1..], x);` | ✗ postcondition `ensures Dup(s + [x]) == Dup(s) + [x, x]` |

`RevSnoc` is stated at `s[..k + 1]`, not at `s + [x]`, so R5 does not fit it as it stands. Two ways
work: prove R5's fact for `Rev` as a lemma of your own and tell Dafny that `s[..k + 1]` is
`s[..k] + [s[k]]` (one extensionality assert, as in R4); or induct on `k` in `RevSnoc` itself, with
asserts that line up `s[..k + 1]` minus its first element, and `s[..k]` minus its first element,
with prefixes of `s[1..]`. Either way, without the call `RevSnoc(N, k);` in `Reverse` the
`IsList(r, …)` invariant is not maintained, on three of its parts: `Distinct`, the links, and
`head == N[0]`.

## Part 3 · `PrefixFresh` (milestone)

Statement: for a distinct `N` and `0 <= k < |N|`, `N[k] !in Rev(N[..k])`: the node `cur` (which is
`N[k]`) is none of the moved part's nodes. This is the frame fact of R1 for the write
`cur.next := r`, and it also makes `[N[k]] + Rev(N[..k])` distinct. `N[k] !in N[..k]` follows from
`Distinct(N)` by itself; what is missing is a fact about `Rev`'s elements. Prove it before you
write the loop: the loop body calls it.

**R6 · calling a lemma that Dafny proves by itself** changes the **context**. `DupLen`
(`|Dup(s)| == 2 * |s|`) has an empty body: Dafny proves it by automatic induction. But its
`ensures` is known only where the lemma is called; the verifier never applies it by itself. For the
exercise, state a fact about which elements `Rev(s)` has as a lemma of your own (empty body), and
call it in `PrefixFresh`. Placeholders: `s: seq<int>`; `R6_call` is a method because a lemma with
parameters would get automatic induction of its own (see Traps).

| Experiment | Verifier |
|---|---|
| probe `assert \|Dup(s)\| == 2 * \|s\|;` | ✗ unknown |
| off R6 `DupLen(s);` | ✗ postcondition `ensures \|Dup(s)\| == 2 * \|s\|` |

In `Reverse`, without the call `PrefixFresh(N, k);` the `IsList(r, …)` invariant is not maintained,
on `Distinct`.

### Worked combination

**W2 · R1 + R6:** `AllPos(Dup(B))` reads the beads of `Dup(B)`. A write to `x` keeps it only if `x`
is known not to be in `Dup(B)`, and `x !in B` is not enough by itself: it takes a lemma about
`Dup`'s elements (`DupOut`: `x !in s` gives `x !in Dup(s)`, empty body), called before the write.
That is the exercise's `IsList(r, Rev(N[..k]))` and the write `cur.next := r`, in small.

| Experiment | Verifier |
|---|---|
| off W2 `DupOut(B, x);` | ✗ postcondition `ensures AllPos(Dup(B))` |

## Traps

- **`Distinct(N)` needs no invariant.** It is a fact about the sequence only (no field), so the
  precondition's copy survives the loop. Adding `invariant Distinct(N)` is harmless.
- **What the loop forgets.** The loop writes `next`, so at its head every field of every node of
  `N` is unknown except what the invariants say. The `val` postcondition needs its own invariant
  (R2), word for word.
- **The rest-of-list invariant does three jobs.** It keeps the rest a list, it says `cur` is `N[k]` (so the
  write `cur.next := r` is inside `modifies N`), and it says `k < |N|` while `cur != null` (the
  milestones' precondition). Without it Dafny reports 5 errors, among them the `modifies` error.
- **Rev grows at the front, the loop at the end.** `Rev(N[..k + 1])` is not unfolded by Dafny into
  `[N[k]] + Rev(N[..k])`: that is a theorem (RevSnoc, R5), not one unfolding step.
- **Call the lemmas; Dafny never applies one by itself** (R6). The membership lemma for `Rev`
  verifies with an empty body, but writing it is not enough: `PrefixFresh` must call it.
- **A lemma with parameters gets automatic induction.** A helper that you write as a lemma may
  verify with an empty body because Dafny inducts on its parameters by itself. That is why the
  guide's `R6_call` is a method, and why `R5_append` carries `{:induction false}` (without it the
  assert alone proves it, and the recursive call is not needed). `PrefixFresh` and `RevSnoc` do not
  verify with an empty body.
- **The counter is ghost.** `k` exists only for the proof (the measure and the segments). Code
  never reads it, so it costs nothing at run time.
- **The Client's `Rev` asserts are part of the frozen spec.** Dafny unfolds `Rev` on a literal list
  one level per assert, so the Client computes `Rev([b1, b2, b3])` in three steps before it can
  compare the result with `[b3, b2, b1]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a frame of exactly the nodes of a spine | `reads B` / `modifies B` with `B: seq<Bead>` | R1 |
| a write keeps a predicate over other nodes | know `x !in B` (a lemma or an invariant) | R1 |
| keep a field the loop does not write | `invariant forall x :: x in B ==> x.w == old(x.w)` | R2 |
| a measure for `while cur != null` | `ghost var k := 0;` … `decreases \|N\| - k`, `k := k + 1;` in the body | R3 |
| tie a pointer to its position | `invariant if k == \|B\| then p == null else p == B[k]` | R3 |
| two segments at every loop head | one invariant about the part before `k`, one about the part from `k` on | W1 |
| from `s[..\|s\|]` to `s` after the loop | `assert s[..k] == s;` | R4 |
| grow a first-peeling function at the end | an induction lemma: `if \|s\| > 0 { assert (s + [x])[1..] == s[1..] + [x]; L(s[1..], x); }` | R5 |
| turn off Dafny's own induction | `lemma {:induction false} L(…)` | R5 |
| use a lemma Dafny proves alone | `lemma L(s) ensures … { }` and call `L(…);` where you need it | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
