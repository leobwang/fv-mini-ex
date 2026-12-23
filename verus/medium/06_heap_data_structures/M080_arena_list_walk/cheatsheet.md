# M080 · Walk an arena-index linked list: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u32`/`u64`, `Vec` and its view `v@`, `spec fn`, `proof fn`, structs with `spec fn`
methods; loop isolation (a loop does not see the `requires`, M037 R3); `Ghost<T>` fields and
parameters; `=~=` on sequences. **New here:** a linked list stored in a `Vec` with `usize` links
and a `NIL` sentinel; a ghost field (`order: Ghost<Seq<usize>>`) that gives the list's logical
order; a ghost position counter (`let ghost mut pos`, `proof { pos = pos + 1; }`) tied to the exec
cursor by an invariant; `decreases` on that ghost measure; a `Seq::new` view and its prefixes; and
the witness for an `exists` in `ensures`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M080` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| loop must have a decreases clause | a `while` without `decreases`; reported before verification starts | `decreases` on what is left of the ghost order: `self.order@.len() - pos` (R2) |
| decreases not satisfied at end of loop (at the `while`) | one pass of the body does not make the measure smaller | advance the ghost position in the body (`proof { pos = pos + 1; }`), and measure with it, not with the cursor or the arena (R2) |
| precondition not satisfied, at `self.nodes[cur]`, pointing into `std_specs/vec.rs` | the read needs `cur < nodes.len()`, and the verifier does not know which list position `cur` is | the invariant tying `cur` to `order@[pos]` (R2), plus the restated `well_formed` (its first `forall` then fires at `order@[pos]`, R1) |
| invariant not satisfied at end of loop body | the invariant, the guard and one pass do not give the invariant at `pos + 1` | the missing invariant (often the `cur`/`pos` tie) or the `pos` update |
| invariant not satisfied before loop | the invariant is false at the start (`pos == 0`, `cur == head`) | for a list that may be empty, the invariant's `NIL` case (W2); or return early (W1) |
| postcondition not satisfied, on an `exists\|p\| …` clause, at a `return` | no witness was found: the verifier tries only terms that match the trigger | assert the clause's body at the position you know (R4) |
| postcondition not satisfied, on `!….contains(x)` | the loop's fact covers the prefix, not (visibly) the whole view | a per-index invariant, or `s.subrange(0, s.len()) =~= s` after the loop (R3) |
| cannot index into a value of type `vstd::seq::Seq<usize>` (E0608) | exec code tried to read the ghost field (`self.order@[0]`) | walk from `self.head` instead; `order@` is for specs, invariants and asserts |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M080` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M080`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `self` and `x` as `old(self)` and `old(x)` (the values passed in),
`self.order@` as `old(self).order`, and `s[p]` as `s.index(p)`. `tmp%%` is a temporary for an
operand that was already computed (the chained `0 <= p < …` prints as `let tmp%% = …`).

---

## Part 1 · `to_vec`

Statement: an arena list keeps its nodes in `nodes: Vec<Node>` and links them by index: a node's
`next` is the arena index of the node after it, or `NIL == usize::MAX` after the last one. `head`
is the first node's index (`NIL` for the empty list). The ghost field `order` lists the arena
indices in list order: `order@[p]` is the node at position `p`. `well_formed` (given) says every
`order@[p]` is an arena index, `head` is `order@[0]`, each listed node's `next` is the following
entry, and the last one's is `NIL`. Arena nodes not on
the list may hold anything. `view()` is `Seq::new(|order|, |p| nodes[order@[p]].val)`. Return the
values in list order: `r@ == self.view()`.

The guide's own list, used as the placeholder in every entry below: a treasure hunt. `cards:
Vec<Card>` is a box of numbered cards, each with a `prize: u32` and `go: usize`, the number of the
card to read next (`END == usize::MAX` on the last card). `first` is the first card's number. The
ghost `route@[p]` is the number of the `p`-th card read, `ok()` plays `well_formed`, and
`prizes()` plays `view()`.

### One hop

**R1 · `h.cards[c].go` with `c == h.route@[p]` known** changes the **context**. `ok()`'s link
fact is a `forall` whose trigger is `cards@[route@[p]]`. When the verifier knows `c == route@[p]`,
the exec read `cards[c]` is that term, so the fact fires at `p` and the hop lands on
`route@[p + 1]`. The first `forall` of `ok()` fires at `route@[p]` too, and makes `c` a valid
index. The position `p` is ghost: exec code never sees it (here a `Ghost(p): Ghost<int>`
parameter, in the exercise a ghost local). Placeholders: the cursor `c`, the position `p`.

| Experiment | Verifier |
|---|---|
| off R1 `c == h.route@[p],` | ✗ precondition `h.cards[c].go` · ✗ postcondition `d == h.route@[p + 1],` |
| probe `assert(c < h.cards.len());` | ✓ known |

### A ghost position for the walk

**R2 · `let ghost mut pos: int = 0;`, the invariant `c == h.route@[pos]`, `proof { pos = pos + 1; }`
and `decreases h.route@.len() - pos`** change the **goal list**. `pos` names the route position
of the exec cursor `c`; the invariant ties them, so R1 fires on every hop in the body; the
`proof` block moves `pos` along with each hop; and `|route| - pos` is the loop's measure. A
pointer walk has no exec measure: the cursor jumps around the box, and nothing in the box
shrinks. The ghost route, a finite sequence that the walk follows one
position per hop, is what bounds the walk. This walk's guard looks one card ahead (`h.cards[c].go != END`), so it stops **on** the
last card and `pos` stays below `|route|`. Placeholders: the cursor `c`, the ghost `pos`.

| Experiment | Verifier |
|---|---|
| off R2 `c == h.route@[pos],` | ✗ precondition `while h.cards[c].go != END` · ✗ precondition `c = h.cards[c].go;` · ✗ invariant maintained `0 <= pos < h.route@.len(),` · ✗ postcondition `c == h.route@.last(),` |
| off R2 `decreases h.route@.len() - pos,` | ✗ termination `while h.cards[c].go != END` |
| probe `assert(pos + 1 < h.route@.len());` | ✓ known |
| off R2 `proof { pos = pos + 1; }` | ✗ invariant maintained `c == h.route@[pos],` · ✗ termination `while h.cards[c].go != END` |
| probe `assert(pos == h.route@.len() - 1);` | ✓ known |

Without the `decreases` line Verus stops before verifying: "loop must have a decreases clause".
Without the `pos` update the message is "decreases not satisfied at end of loop". The first probe
is in the body: the guard says there is a next card, so `pos` is not the last position. The
second is after the loop: the guard failed, so `c` is the last card.

The exercise's walk differs in one way: its guard is `cur != NIL`, so after the last node it takes
one more hop, to `NIL`, and `pos` reaches `|order|`. Its invariant needs a case for that.

### Prefixes of the view

**R3 · `assert(s.subrange(0, s.len() as int) =~= s);`** changes the **context**. A loop that has
seen positions `0 .. pos` keeps a fact about the prefix `s.subrange(0, pos)`. After the loop `pos`
is the length, but the verifier does not see by itself that the full-length prefix is `s`
(`!s.subrange(0, n).contains(y)` does not give `!s.contains(y)`). `=~=` compares the two element by
element, and afterwards they are equal. A `Seq::new(n, f)` view has length `n` and entry `p` equal
to `f(p)`, so both sides unfold. A fact written per index, `forall|k: int| 0 <= k < pos ==> s[k] …`,
needs no such step, and an `ensures` that compares two sequences with `==` (like `r@ ==
self.view()`) is proved element by element without one. Placeholders: `s` is `h.prizes()`, `y: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(h.prizes().len() == h.route@.len());` | ✓ known |
| probe `assert(!h.prizes().contains(y));` | ✗ unknown |
| off R3 `assert(h.prizes().subrange(0, h.route@.len() as int) =~= h.prizes());` | ✗ postcondition `!h.prizes().contains(y),` |

## Part 2 · `find`

Statement: with the same arena list, return `Some(i)` where `i` is the arena index of a list node
holding `x` (some position `p` has `order@[p] == i` and `view()[p] == x`), or `None` when no list
node holds `x` (`!self.view().contains(x)`). The `exists` is triggered on `self.view()[p]`.

### The witness for an `exists`

**R4 · `assert(h.prizes()[pos] == 7);`** changes the **goal** `exists|p: int| … h.prizes()[p] == 7`:
the verifier proves an `exists` only by finding a witness, and it looks for one only at terms that
match the trigger, here `prizes()[p]`. Knowing that the card at position `pos` holds 7 does not
mention `prizes()[pos]`; the assert does (and is proved by unfolding the `Seq::new`), so `pos`
becomes the witness. Placeholders: `pos`, the prize 7.

| Experiment | Verifier |
|---|---|
| off R4 `assert(h.prizes()[pos] == 7);` | ✗ postcondition `exists\|p: int\| 0 <= p < h.route@.len() && #[trigger] h.prizes()[p] == 7,` |

### Worked combinations

**W1 · R2 + R1** on a hunt that may have no cards: the last card's prize, or `None`. An empty hunt
has `first == END` (`ok()`), and R2's walk needs a first card to stand on, so it returns early.
Then it walks to the last card, whose prize is the last entry of `prizes()`.

| Experiment | Verifier |
|---|---|
| off W1 `if h.first == END { return None; }` | ✗ invariant on entry `0 <= pos < h.route@.len(),` · ✗ invariant on entry `c == h.route@[pos],` |
| probe `assert(h.prizes()[pos] == h.cards@[c as int].prize);` | ✓ known |

**W2 · R2 + R1 with the guard `c != END`**: W1's question without the early return (`0` for an
empty hunt). The walk takes one more hop, to `END`, so `pos` reaches `|route|`, where `route@[pos]`
does not exist. The invariant tying `c` to `pos` gets an `END` case,
`c == if pos < h.route@.len() { h.route@[pos] } else { END }`, and the same case holds at the start
of an empty hunt (`first == END`, `pos == 0`). `r` carries the prize of the card before `c`.

| Experiment | Verifier |
|---|---|
| off W2 `c == if pos < h.route@.len() { h.route@[pos] } else { END },` | ✗ precondition `c = h.cards[c].go;` · ✗ invariant maintained `0 <= pos <= h.route@.len(),` · ✗ precondition `r = h.cards[c].prize;` · ✗ postcondition `r == if h.prizes().len() == 0 { 0 } else { h.prizes().last() },` |
| probe `c == h.route@[pos],` | ✗ invariant maintained `c == h.route@[pos],` · ✗ invariant on entry `c == h.route@[pos],` |
| probe `assert(pos == h.route@.len());` | ✓ known |

The probe is the invariant without its `END` case, added next to the right one. It fails on entry
(an empty hunt starts at `END`, and `route@[0]` does not exist) and at the end of the body (the
last hop lands on `END`, and `route@[|route|]` does not exist). The second probe is after the loop:
`c == END` there, and `END` is no card's number (every `route@[p]` is below `cards.len()`, which
fits in a `usize`), so the `END` case is the one that holds. The exercise's walk is this one:
its guard `cur != NIL` fails at once when `head == NIL`, with no early return.

## Traps

- **The walk goes one hop past the last node.** With the guard `cur != NIL` the loop ends at
  `pos == |order|`, where `order@[pos]` does not exist. The invariant tying `cur` to `pos` needs a
  case for that (and the same case covers the empty list at the start).
- **Nothing exec bounds the walk** (R2). `decreases self.nodes.len() - cur,` gives "decreases not
  satisfied at end of loop": the cursor jumps to any index. The measure is `|order| - pos`.
- **Exec code cannot read `order`.** `self.order@[0]` in exec code is rejected ("cannot index into
  a value of type `vstd::seq::Seq<usize>`"). Start from `self.head` and keep `pos` as a ghost.
- **Restate `self.well_formed()` in each loop invariant.** Without it both reads of
  `self.nodes[cur]` fail with "precondition not satisfied".
- **`NIL` is never an arena index.** Every `order@[p]` is below `nodes.len()`, and Verus knows a
  `Vec`'s length fits in a `usize`, so a listed index is below `usize::MAX`. That is how
  `cur == NIL` at the exit gives `pos == |order|` with no line from you (W2's second probe).
- **`find` returns an arena index, not a position.** Return `Some(cur)`, not the ghost `pos`
  (which exec code cannot return anyway).
- **The `exists` needs its witness named** (R4): assert `view()[pos] == x` before
  `return Some(cur);`.
- **A prefix fact written with `subrange` needs R3's step** after the loop. A per-index `forall`
  does not.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

`h`/`self` is the list, `route`/`order` the ghost order, `c`/`cur` the cursor.

| Need | Write | Entry |
|---|---|---|
| one hop from a known position | with `c == h.route@[p]` known: `c = h.cards[c].go;` | R1 |
| a ghost position next to an exec cursor | `let ghost mut pos: int = 0;` … `proof { pos = pos + 1; }` | R2 |
| tie the cursor to the ghost order | `invariant c == h.route@[pos]` (plus a case for the end, if the walk passes it) | R2 |
| make a pointer walk terminate | `decreases h.route@.len() - pos,` | R2 |
| restate the list's well-formedness in the loop | `invariant h.ok(),` | (M037 R3) |
| the whole prefix is the sequence | `assert(s.subrange(0, s.len() as int) =~= s);` | R3 |
| prove an `exists` in `ensures` | assert its body at the witness: `assert(h.prizes()[pos] == 7);` | R4 |
| a list that may be empty | `first == END`: return early (W1), or give the invariant an end case (W2) | W1, W2 |
| a walk that ends on `END` | `invariant c == if pos < h.route@.len() { h.route@[pos] } else { END },` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
