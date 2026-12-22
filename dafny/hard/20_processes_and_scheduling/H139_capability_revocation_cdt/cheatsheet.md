# H139 · Capability revocation removes exactly the descendants: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma (or ghost method) **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny lemmas with `requires`/`ensures`, recursive ghost functions, datatypes, maps
(`m[k]`, `k in m`, `m.Keys`), sets, `forall`/`exists`, `var x :| P(x);`, a lemma that returns a
value, and M247's capability model: `Right`, `Cap`, `CSpace`, the fuel function `Up` and an
induction on its fuel. **New here:** a `ghost method` whose loop guard is a ghost `exists`;
deleting map keys (`m - {k}`) and what it keeps; `decreases n` as what lets Dafny's automatic
induction run on the fuel; lifting a fact at every fuel to an `exists n` with a forall
statement; a witness at fuel `n + 1`; a set comprehension bounded by a map's keys; the maximum
of a finite set by recursion on the set; a ghost datatype field used as a rank.

**The domain in one paragraph.** In seL4 every access to a kernel object (a thread, an IPC
endpoint, a page of memory, ...) goes through a capability. Minting copies a capability with
fewer (or equal) rights and records the source as its parent, so the capabilities form a tree per
original, the capability derivation tree (CDT). Revoking a capability `c` takes back everything
that was ever derived from it: every descendant of `c` is deleted, and `c` itself and everything
else stays. The kernel cannot delete a subtree in one step. `cteRevoke` deletes one capability
per iteration and may be preempted between two of them (the kernel lock, which keeps everything
else from running, is released there), so each intermediate CSpace is a state the rest of the
system sees. In this exercise's subset the only deletion is M247's `Delete`, which removes a leaf
(a capability nothing was derived from), so `Revoke` must work bottom-up, and `LeafByLeaf` says
its run is a sequence of `Delete` steps. Real seL4 works top-down instead: it keeps the CDT as
the MDB (mapping database), a list of capabilities in depth-first order, and each iteration
deletes the capability right after `c` in that list (a child of `c`, which may have children of
its own) and reparents that capability's children to `c`. The proof idea here: among the
descendants still present, one of greatest depth is a leaf, because a child of it would be a
deeper descendant. Deleting a leaf changes no other capability's path up the tree, so the set of
descendants that remain is just the old set minus what was deleted. seL4 keeps no depth; here
`depth` is a ghost field, bookkeeping that only the proof reads.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the `ensures` that failed. Every row is a result the verifier really
gives on `guide.dfy`; `tools/guide_sync.py dafny H139` checks that. To try a change to the
exercise itself (the SKELETON's checkpoints), copy `problem.dfy` or your solution and run
`tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, or a line inside a predicate it unfolded) | what the lemma or method knows at the end does not give that `ensures` | the step, witness or invariant that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | the invariant and the guard at the start of the body, then the body, do not give the invariant again | a step in the body (here: the forall statement calling `DescStable`), or a stronger invariant |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the arguments are not known to meet the callee's `requires` | the fact the caller is missing: an invariant (`WF(cs')`), a membership (`assert d0 in S;`), a base case |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` for an arbitrary value | the per-value step in the body: a lemma call (R2) or a witness (R3) |
| assertion might not hold | the asserted fact is not known there | the step before it that would supply it |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order) | `decreases n` on what really shrinks (R1) |
| decreases expression at index k must be bounded below by 0 | the default measure's k-th component is an `int` that may go negative (here the cap id) | the same: name the measure with `decreases` |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure for the loop (an `exists` guard is not a comparison) | `decreases \|cs'\|` (R7) |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'x' | the comprehension's range does not bound `x` (rejected before verification) | start the range with `x in cs` (R4) |
| out-parameter 'd', which is subject to definite-assignment rules, might be uninitialized at this return point | a path through the lemma never assigns its result | assign it on every path |
| Verification of 'Revoke' timed out after 30 seconds | the verifier searched without finding a proof or a counterexample | usually a missing invariant: here the one that links `Desc` in `cs'` to `Desc` in `cs` |

---

## Part 1 · `Revoke` and its milestones

Statement: `Revoke(cs, c)` returns the CSpace `cs'` and the deletion order `del`. Every
descendant of `c` is gone, every other cap of `cs` (including `c`) is still there with the same
entry, no cap is added, `cs'` is `WF`, and `cs'` is reached from `cs` by deleting the ids in
`del` one at a time, each a present leaf when its turn comes. The plan: while a descendant of `c`
remains, find one that is a leaf (`LeafDesc`) and delete it. The milestones, in the order the
SKELETON uses them: `UpStable`, `Deeper`, `DescStable`, `Deepest`, `LeafDesc`.

### Induction on the fuel: `UpStable` and `Deeper`

**R1 · `decreases n` on a lemma** changes the **context**: it names the measure, and Dafny's
automatic induction then assumes the lemma's own `ensures` at every smaller `n`, for every value
of the other parameters. A lemma about a fuel function (`Up`, `Above`) then verifies with an
empty body. Without the clause the default measure is the parameters in order, the
automatic induction does not give the hypothesis at the parent with `n - 1`, and a hand-written
recursive call at the parent fails to terminate (the cap id changes before `n` in the order).
Placeholders: a Tidy board `b`, a post `p` on it, fuel `n`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases n` | ✗ postcondition `ensures Above(b, p, n) in b` |
| probe `assert n > 0 && b[p].replyTo != -1 ==> Above(b, b[p].replyTo, n - 1) in b;` | ✓ known |

The probe is the induction hypothesis at the parent: with `decreases n` it is simply known.
`UpStable` and `Deeper` are this shape. An explicit call (`UpStable(cs, k, cs[x].parent,
n - 1);` under `if n > 0 && x in cs && cs[x].parent != -1`) is fine too, and needs the same
clause.

### From every fuel to the `exists`: `DescStable`

**R2 · `forall n: nat ensures A(n) == B(n) { L(n); }`** changes the **context**: afterwards the
equality is known at every fuel `n`. `Desc` (like the guide's `Under`) hides `exists n`, and Dafny
proves that two such `exists` agree once their bodies agree at every `n`, not from a lemma about
one `n`. Placeholders: boards `b`, `b'` with the same reply links, posts `t`, `p`; `LinksKeep` is
the one-`n` fact.

| Experiment | Verifier |
|---|---|
| probe `assert Under(b', t, p) <==> Under(b, t, p);` | ✗ unknown |
| off R2 `LinksKeep(b, b', p, n);` | ✗ forall postcondition `ensures Above(b', p, n) == Above(b, p, n)` |

### The deepest descendant: `Deepest`

**R5 · a lemma that returns a maximum, by recursion on a finite set** changes the **goal list**:
the result must be in `S` and at least every member. Pick `x` with `var x :| x in S;`; if `S` is
`{x}`, that is the answer; otherwise recurse on `S - {x}` (smaller, so the default measure
decreases; nonempty, so the `requires` holds) and keep the larger. With a plain `int` bound
(`y <= m`) the `ensures` has only `y in S` to match, so Dafny does not split `S` into `x` and
`S - {x}` by itself: the assert does. In `Deepest` the bound reads `cs[x].depth`, that term
matches as well, and no assert is needed. Placeholders: a nonempty `S: set<int>`.

| Experiment | Verifier |
|---|---|
| probe `var bad := R5_Newest(S);` | ✗ termination `var bad := R5_Newest(S);` |
| off R5 `assert forall y :: y in S ==> y == x \|\| y in S - {x};` | ✗ postcondition `ensures m in S && forall y :: y in S ==> y <= m` |

The probe is the recursive call on `S` itself: the measure does not drop.

### A leaf among the descendants: `LeafDesc`

**R4 · `set x | x in b && P(x)` (a comprehension over a map's keys)** changes the **context**:
`y` is a member exactly when `y in b` and `P(y)`. The range must bound `x`; `x in b` does, a ghost
predicate alone does not and the line is rejected. That a given `p` is a member (so the set is
not empty) is known only once the term `p in S` is in the proof. Placeholders: a board `b`, posts
`t`, `p` with `p` under `t`.

| Experiment | Verifier |
|---|---|
| probe `var T := set x \| Under(b, t, x);` | ✗ unknown: rejected before verification, "the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'x'" |
| off R4 `assert p in S;` | ✗ postcondition `ensures (set x \| x in b && Under(b, t, x)) != {}` |

**R3 · a witness at fuel `n + 1`** changes the **context**. `var n: nat :| Above(b, p, n) == t;`
names the fuel of a known `exists`. Dafny never invents a witness, so to show that a reply `k` of
`p` reaches `t`, assert the fact at the concrete fuel `n + 1`: `k`'s first link goes to `p`. Then
the `exists` follows. In `LeafDesc` the same step shows that a child of the deepest descendant
would be a descendant. Placeholders: posts `t`, `p`, and `k` replying to `p`.

| Experiment | Verifier |
|---|---|
| probe `assert exists m: nat :: Above(b, k, m) == t;` | ✗ unknown |
| off R3 `assert Above(b, k, n + 1) == t;` | ✗ postcondition `ensures Under(b, t, k)` |

**W1 · R4 + R5 + R3:** on a Tidy board where a reply always has a larger id than its target, the
newest post under `t` has no replies. Collect the posts under `t` (R4), take the largest id (R5),
name its fuel; a reply `k` to it would be under `t` with fuel `n + 1` (R3) and newer, which
contradicts R5's `ensures` once `k in S` is written. `LeafDesc` is the same argument with depth
for the id, plus one difference: `Desc` excludes `c` itself, and `Deeper` at `d` is what shows the
child `k` is not `c` (a child of `d` is deeper than `d`, and `d` is deeper than `c`). The
witness `Up(cs, k, n + 1) == c` unfolds `Up` once at `k`, through its parent `d`; that needs
`d != -1` (`-1` marks an original), which `WF` gives because every id is `>= 0`. Dafny uses that
fact by itself, with no step.

| Experiment | Verifier |
|---|---|
| off W1 `assert p in S;` | ✗ precondition `m := R5_Newest(S);` |
| probe `assert k in S;` | ✗ unknown |
| off W1 `assert Above(b, k, n + 1) == t;` | ✗ assertion `assert k in S;` |
| off W1 `assert k in S;` | ✗ forall postcondition `ensures b[k].replyTo != m` |

### The loop: `Revoke`

**R6 · `b - {k}` (deleting a map key)** changes the **context**: `k` is not a key any more, every
other key keeps its membership and its value, and when `k` was a key the size drops by one. A
leaf deletion keeps a tree well-formed (`Tidy` here, `WF` in the exercise) with no step; deleting
a post that has replies does not. Placeholders: a Tidy board `b` and a post `k` on it.

| Experiment | Verifier |
|---|---|
| off R6 `requires Unanswered(b, k)` | ✗ postcondition `ensures Tidy(b - {k})` |
| probe `assert k !in b - {k};` | ✓ known |
| probe `assert forall x :: x in b && x != k ==> x in b - {k} && (b - {k})[x] == b[x];` | ✓ known |
| probe `assert \|b - {k}\| < \|b\|;` | ✓ known |

**R7 · a `ghost method` with `while exists x :: P(x)`** changes the **goal list**. In a ghost
method every statement is ghost, so the guard and `:|` may call a ghost predicate such as
`Desc`. In a compiled method such a guard makes the loop body a ghost context, and assigning a
compiled variable there is rejected before verification ("assignment to non-ghost variable is
not allowed in this context, because the statement is in a ghost context"); R7's own guard,
bounded by `b'` and free of ghost calls, would compile. The verifier proves each invariant on
entry and kept by the body, and termination; inside the body the guard is known, so
`var x :| P(x);` needs no proof of existence, and after the loop its negation is known. Dafny
guesses no measure for such a guard. Placeholders: a board `b` and an author `a` whose posts are
deleted.

| Experiment | Verifier |
|---|---|
| off R7 `decreases \|b'\|` | ✗ termination `while exists x :: x in b' && b'[x].author == a` |
| probe `var y :\| y in b' && b'[y].author == a;` | ✓ known |
| probe `assert forall x :: !(x in b' && b'[x].author == a);` | ✓ known |

In `Revoke` the body gets its leaf from `LeafDesc` instead of `:|`, and the loop needs one more
kind of invariant than R7's: the guard speaks of descendants in `cs'`, the postconditions of
descendants in `cs`, and an invariant has to say they are the same caps (the SKELETON's
"lesson"). `DescStable`, in a forall statement over the caps of `cs' - {d}` placed before the
deletion, keeps it: that statement's `ensures` is `DescStable`'s with the current `cs'` in the
place of `cs`, and the lesson invariant chains it with its own old value. `LeafDesc` also
requires `c in cs'`; no invariant of its own is needed for that, since the invariant "every cap
of `cs` that is not a descendant of `c` is still in `cs'`" covers `c` (`Desc` excludes `c`). The
run (`LeafByLeaf(cs, del) && cs' == After(cs, del)`) needs only to be stated as an invariant:
Dafny unfolds both at `del + [d]` by itself.

## Traps

- **Any descendant is not enough.** `var d :| Desc(cs', c, d);` deletes a cap that may still
  have children: `DescStable`'s `NoChild` requires fails, and the run would not be leaf by leaf.
  Take a deepest one (`LeafDesc`).
- **The lesson invariant.** Without "descendant of `c` in `cs'` iff descendant of `c` in `cs`",
  the loop guard and the postconditions talk about different relations. Dafny then does not
  report a clean error: it times out on `Revoke`.
- **`decreases n` on the fuel lemmas.** `UpStable`'s recursive call changes the cap id and the
  fuel, and the default measure compares the id first, so the call fails to terminate. With
  `decreases n` the call terminates, and Dafny's automatic induction even makes it for you.
- **`Desc` hides an `exists`.** A lemma about one fuel `n` does not change what Dafny knows
  about `exists n`. Lift it with a forall statement over `n` (R2).
- **Bounded comprehensions.** `set x | Desc(cs, c, x)` is rejected before verification; write
  `set x | x in cs && Desc(cs, c, x)`.
- **Membership needs its term.** `S != {}` and "this `k` is in `S`" are known only after an
  `assert d0 in S;` or `assert k in S;` (or another line that mentions the term).
- **`k == c` in `LeafDesc`.** A child `k` of the deepest descendant `d` is a descendant only if
  `k != c`. `Deeper` at `d` (d is deeper than `c`) is what rules out `k == c`.
- **Order in the loop body.** The forall statement over `cs' - {d}` talks about the CSpace
  before the deletion; placed after `cs' := cs' - {d};` it talks about the wrong map and the
  lesson invariant is "not maintained".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the fuel of a lemma | `decreases n` (empty body, or the call at the parent with `n - 1`) | R1 |
| a fact at every fuel, to compare two `exists n` | `forall n: nat ensures A(n) == B(n) { L(n); }` | R2 |
| name the fuel of a known `exists` | `var n: nat :\| Up(cs, d, n) == c;` | R3 |
| witness one link further | `assert Up(cs, k, n + 1) == c;` | R3 |
| the set of descendants | `var S := set x \| x in cs && Desc(cs, c, x);` | R4 |
| make `S != {}` known | `var d0 :\| Desc(cs, c, d0); assert d0 in S;` | R4 |
| a deepest member of a finite set | `var x :\| x in S; if S == {x} { m := x; } else { var m' := F(cs, S - {x}); … }` | R5 |
| split a set around one member (plain `int` bounds) | `assert forall y :: y in S ==> y == x \|\| y in S - {x};` | R5 |
| delete one key | `cs' := cs' - {d};` | R6 |
| loop while something exists (ghost method) | `while exists d :: Desc(cs', c, d) invariant … decreases \|cs'\|` | R7 |
| the descendant relation survives a leaf deletion | `forall x \| x in cs' - {d} ensures Desc(cs' - {d}, c, x) <==> Desc(cs', c, x) { DescStable(cs', c, d, x); }` | R2 |
| try a SKELETON checkpoint | `tools/check-file <copy>` | |
