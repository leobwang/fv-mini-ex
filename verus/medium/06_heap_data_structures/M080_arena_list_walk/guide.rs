/* Guide for M080 (Walk an arena-index linked list).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M080_arena_list_walk/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M080` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit
    the copy and run `tools/check-file <copy>` (it prints the whole output; plain `./check` prints
    the last 25 lines and only the message and location of each earlier error).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no arena, nodes or NIL).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u32/u64,
Vec and v@, spec fn, proof fn, structs with spec fn methods), loop isolation (M037 R3),
`Ghost<T>` fields and parameters, and `=~=` on sequences.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A treasure hunt: a box of numbered cards. Card i holds a prize and `go`, the number of the
// card to read next; END (usize::MAX) on the last card. `first` is the first card's number (END
// for a hunt with no cards). `route` is a ghost field: route@[p] is the number of the p-th card
// read. ok() says every route@[p] is a card in the box, and that following `go` from `first`
// reads route@[0], route@[1], ... and then END. prizes() is the prizes in reading order.
const END: usize = usize::MAX;

struct Card {
    prize: u32,
    go: usize,
}

struct Hunt {
    cards: Vec<Card>,
    first: usize,
    route: Ghost<Seq<usize>>,
}

impl Hunt {
    spec fn ok(&self) -> bool {
        &&& forall|p: int| 0 <= p < self.route@.len() ==> #[trigger] self.route@[p] < self.cards.len()
        &&& self.first == if self.route@.len() == 0 { END } else { self.route@[0] }
        &&& forall|p: int|
            0 <= p < self.route@.len() - 1 ==> #[trigger] self.cards@[self.route@[p] as int].go
                == self.route@[p + 1]
        &&& self.route@.len() > 0 ==> self.cards@[self.route@.last() as int].go == END
    }

    spec fn prizes(&self) -> Seq<u32> {
        Seq::new(self.route@.len(), |p: int| self.cards@[self.route@[p] as int].prize)
    }
}

// ==== Part R ==================================================================================

// R1 · one hop, `h.cards[c].go`, changes the CONTEXT only when the verifier knows WHICH route
// position c is. ok()'s link fact is a forall triggered on cards@[route@[p]]: with
// c == route@[p] known, the read cards[c] is that term, so the fact fires at p and the hop lands
// on route@[p + 1]. The same fact about route@[p] makes c a valid index. The position p is a
// ghost value (exec code never sees it): here a `Ghost(p): Ghost<int>` parameter.
fn r1_hop(h: &Hunt, c: usize, Ghost(p): Ghost<int>) -> (d: usize)
    requires
        h.ok(),
        0 <= p < h.route@.len() - 1,
        c == h.route@[p],  // ◀ R1
    ensures
        d == h.route@[p + 1],
{
    // ? assert(c < h.cards.len());
    h.cards[c].go
}

// R2 · a ghost position for a pointer walk changes the GOAL LIST. `let ghost mut pos: int = 0;`
// names the route position of the cursor; `proof { pos = pos + 1; }` moves it with each hop;
// the invariant `c == h.route@[pos]` ties the two (so R1 fires in the body); and
// `decreases h.route@.len() - pos` is the measure. A walk has no exec measure: the cursor jumps
// around the box, and nothing in the box shrinks. The ghost route is what bounds the walk.
// This walk stops ON the last card (its guard looks one card ahead), so pos stays below |route|.
fn r2_last(h: &Hunt) -> (c: usize)
    requires
        h.ok(),
        h.route@.len() > 0,
    ensures
        c == h.route@.last(),
{
    let mut c = h.first;
    let ghost mut pos: int = 0;
    while h.cards[c].go != END
        invariant
            h.ok(),
            0 <= pos < h.route@.len(),
            c == h.route@[pos],  // ◀ R2
        decreases h.route@.len() - pos,  // ◀ R2
    {
        // ? assert(pos + 1 < h.route@.len());
        c = h.cards[c].go;
        proof { pos = pos + 1; }  // ◀ R2
    }
    // ? assert(pos == h.route@.len() - 1);
    c
}

// R3 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT. A loop that has seen
// positions 0 .. pos keeps a fact about the prefix s.subrange(0, pos). At the end pos is the
// length, but the verifier does not see by itself that the full-length prefix IS s; `=~=`
// compares the two element by element. A Seq::new view (prizes() here) has length n and entry
// p equal to the closure at p, so both sides unfold. (A fact written per index,
// `forall|k| 0 <= k < pos ==> s[k] …`, needs no such step.)
proof fn r3_whole_prefix(h: &Hunt, y: u32)
    requires
        !h.prizes().subrange(0, h.route@.len() as int).contains(y),
    ensures
        !h.prizes().contains(y),
{
    // ? assert(h.prizes().len() == h.route@.len());
    // ? assert(!h.prizes().contains(y));
    assert(h.prizes().subrange(0, h.route@.len() as int) =~= h.prizes());  // ◀ R3
}

// R4 · an `exists` in a goal changes the GOAL: the verifier proves it only by finding a
// witness, and it looks for one only at terms matching the trigger, here prizes()[p]. Knowing
// the card at position pos holds 7 does not mention prizes()[pos]; asserting it does, and pos
// becomes the witness.
proof fn r4_witness(h: &Hunt, pos: int)
    requires
        0 <= pos < h.route@.len(),
        h.cards@[h.route@[pos] as int].prize == 7,
    ensures
        exists|p: int| 0 <= p < h.route@.len() && #[trigger] h.prizes()[p] == 7,
{
    assert(h.prizes()[pos] == 7);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 on a hunt that may have no cards: the last card's prize, or None. An empty hunt
// has first == END (ok()), and R2's walk needs a first card to start on, so return early. Then
// walk to the last card; its prize is the last entry of prizes().
fn w1_last_prize(h: &Hunt) -> (r: Option<u32>)
    requires
        h.ok(),
    ensures
        r is None ==> h.prizes().len() == 0,
        r is Some ==> h.prizes().len() > 0 && r->0 == h.prizes().last(),
{
    if h.first == END { return None; }  // ◀ W1
    let mut c = h.first;
    let ghost mut pos: int = 0;
    while h.cards[c].go != END
        invariant
            h.ok(),
            0 <= pos < h.route@.len(),
            c == h.route@[pos],
        decreases h.route@.len() - pos,
    {
        c = h.cards[c].go;
        proof { pos = pos + 1; }
    }
    // ? assert(h.prizes()[pos] == h.cards@[c as int].prize);
    Some(h.cards[c].prize)
}

// W2 · R2 + R1 with the guard `c != END`: W1's question without the early return (0 for an
// empty hunt). This walk takes one more hop, to END, so pos reaches |route|, where route@[pos]
// does not exist: the invariant tying c to pos needs an END case. The same case holds at the
// start of an empty hunt (first == END, pos == 0). r is the prize of the card before c.
fn w2_last_prize_or_zero(h: &Hunt) -> (r: u32)
    requires
        h.ok(),
    ensures
        r == if h.prizes().len() == 0 { 0 } else { h.prizes().last() },
{
    let mut r: u32 = 0;
    let mut c = h.first;
    let ghost mut pos: int = 0;
    while c != END
        invariant
            h.ok(),
            0 <= pos <= h.route@.len(),
            c == if pos < h.route@.len() { h.route@[pos] } else { END },  // ◀ W2
            // ? c == h.route@[pos],
            r == if pos == 0 { 0 } else { h.prizes()[pos - 1] },
        decreases h.route@.len() - pos,
    {
        r = h.cards[c].prize;
        c = h.cards[c].go;
        proof { pos = pos + 1; }
    }
    // ? assert(pos == h.route@.len());
    r
}

} // verus!
