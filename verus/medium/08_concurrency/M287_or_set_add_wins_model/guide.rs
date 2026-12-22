/* Guide for M287 (OR-set: a concurrent add wins).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M287_or_set_add_wins_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M287` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cloakroom: no replicas, no
tombstones, no merge).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs, enums, match), forall and
exists, Seq (len, indexing, update), Set (contains, insert), recursive proof fns with decreases.
Notation: `m matches Move::Fetch { r: q, who: w } ==> P` says: if m is a Fetch, then P holds, with q
and w the fields of m. `Rack { open: false, ..k }` is a copy of k with only `open` changed.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A cloakroom with two racks. A coat is (owner, ticket); the counter `ticket` is the number of the
// next ticket. Three moves: hang a coat on an open rack, fetch every coat of one owner from one
// rack, shut a rack for new coats.
type Coat = (int, nat);

struct Rack {
    coats: Set<Coat>,
    open: bool,
}

struct Room {
    racks: Seq<Rack>,
    ticket: nat,
}

enum Move {
    Hang { r: nat, who: int },
    Fetch { r: nat, who: int },
    Shut { r: nat },
}

spec fn owned(k: Rack, who: int) -> Set<Coat> {
    k.coats.filter(|c: Coat| c.0 == who)
}

// move m takes the room from c to d
spec fn moves(c: Room, d: Room, m: Move) -> bool {
    &&& c.racks.len() == 2
    &&& match m {
        Move::Hang { r, who } => {
            let k = c.racks[r as int];
            let k1 = Rack { coats: k.coats.insert((who, c.ticket)), ..k };
            r < 2 && k.open && d == Room { racks: c.racks.update(r as int, k1), ticket: c.ticket + 1 }
        },
        Move::Fetch { r, who } => {
            let k = c.racks[r as int];
            let k1 = Rack { coats: k.coats.difference(owned(k, who)), ..k };
            r < 2 && d == Room { racks: c.racks.update(r as int, k1), ..c }
        },
        Move::Shut { r } => {
            let k1 = Rack { open: false, ..c.racks[r as int] };
            r < 2 && d == Room { racks: c.racks.update(r as int, k1), ..c }
        },
    }
}

spec fn opening(c: Room) -> bool {
    c.racks.len() == 2 && c.ticket == 1 && c.racks[0].coats.is_empty() && c.racks[1].coats.is_empty()
}

// a day: cs are the rooms in order, ms the moves; ms[k] leads from cs[k] to cs[k + 1]
spec fn day(cs: Seq<Room>, ms: Seq<Move>) -> bool {
    &&& cs.len() == ms.len() + 1
    &&& opening(cs[0])
    &&& forall|k: int| 0 <= k < ms.len() ==> moves(cs[k], cs[k + 1], #[trigger] ms[k])
}

// every coat has a ticket below the counter
spec fn good(c: Room) -> bool {
    &&& c.racks.len() == 2
    &&& forall|q: int, w: Coat| 0 <= q < 2 && #[trigger] c.racks[q].coats.contains(w) ==> w.1 < c.ticket
}

proof fn good_kept(c: Room, d: Room, m: Move)
    requires
        good(c),
        moves(c, d, m),
    ensures
        good(d),
{
}

// nobody fetches who's coats from rack r in the moves after a and before n
spec fn not_fetched(ms: Seq<Move>, a: int, n: int, r: nat, who: int) -> bool {
    forall|k: int| a < k < n ==> (#[trigger] ms[k] matches Move::Fetch { r: q, who: w } ==> q != r || w != who)
}

// the coat w hangs on rack r and on no other rack
spec fn only_on(c: Room, r: nat, w: Coat) -> bool {
    &&& r < 2 && c.racks.len() == 2
    &&& c.racks[r as int].coats.contains(w)
    &&& forall|q: int| 0 <= q < 2 && q != r ==> !(#[trigger] c.racks[q]).coats.contains(w)
}

// ==== Part R ==================================================================================

// R1 · induction over a run changes the CONTEXT in two steps. The recursive call `l(cs, ms, k - 1);`
// is the induction hypothesis: the claim for the state before. The one-step lemma then carries it
// over move k - 1. State 0 has no state before it, so the calls sit under `if k > 0`.
proof fn r1_good_at(cs: Seq<Room>, ms: Seq<Move>, k: int)
    requires
        day(cs, ms),
        0 <= k < cs.len(),
    ensures
        good(cs[k]),
    decreases k,
{
    // ? r1_good_at(cs, ms, k - 1);
    if k > 0 {
        // ? assert(good(cs[k - 1]));
        r1_good_at(cs, ms, k - 1);  // ◀ R1
        good_kept(cs[k - 1], cs[k], ms[k - 1]);  // ◀ R1
    }
}

// R2 · `assert(moves(cs[k - 1], cs[k], ms[k - 1]));` changes the CONTEXT. A run says "every step is
// legal" as a forall with the trigger ms[k]: the verifier uses it only for a move that some line
// mentions. The assert mentions ms[k - 1], and afterwards that one move is known. In R1 the call of
// good_kept did the same.
proof fn r2_name_the_move(cs: Seq<Room>, ms: Seq<Move>, k: int)
    requires
        day(cs, ms),
        0 < k < cs.len(),
    ensures
        cs[k].ticket <= cs[k - 1].ticket + 1,
{
    // ? assert(cs[k].racks.len() == 2);
    assert(moves(cs[k - 1], cs[k], ms[k - 1]));  // ◀ R2
}

// R3 · a step `d == Room { racks: c.racks.update(r, k1), ..c }` in the CONTEXT gives everything about
// d by itself: the other rack is unchanged, `..k` keeps the other fields of the rack, and membership
// in a filter, difference or union is computed. Nothing to write.
proof fn r3_after_a_move(c: Room, d: Room, r: nat, who: int, w: Coat, s: Set<Coat>)
    requires
        moves(c, d, Move::Fetch { r, who }),
    ensures
        d.ticket == c.ticket,
{
    // ? assert(d.racks[1 - r] == c.racks[1 - r]);
    // ? assert(d.racks[r as int].open == c.racks[r as int].open);
    // ? assert(owned(c.racks[0], who).contains(w) == (c.racks[0].coats.contains(w) && w.0 == who));
    // ? assert(d.racks[r as int].coats.contains(w) == (c.racks[r as int].coats.contains(w) && w.0 != who));
    // ? assert(s.union(d.racks[0].coats).contains(w) == (s.contains(w) || d.racks[0].coats.contains(w)));
    // ? assert(d.racks[1 - r].coats.contains(w) ==> w.0 != who);
}

// R4 · a freshness invariant changes the CONTEXT. "This ticket is new" is not in the description of
// a move. It follows from the invariant at that state: every ticket in use is below the counter, so
// no coat has the counter's value as its ticket. The invariant holds in every state (R1).
proof fn r4_new_ticket(cs: Seq<Room>, ms: Seq<Move>, k: int, q: int, who: int)
    requires
        day(cs, ms),
        0 <= k < cs.len(),
        0 <= q < 2,
    ensures
        !cs[k].racks[q].coats.contains((who, cs[k].ticket)),
{
    // ? assert(!cs[k].racks[q].coats.contains((who, cs[k].ticket)));
    r1_good_at(cs, ms, k);  // ◀ R4
}

// R5 · an induction that starts in the middle of a run. Something happens at move a, and the claim is
// about every later state n. The base case is n == a + 1, the state right after move a: it is proved
// from the move itself. For a larger n the recursive call adds the claim for n - 1 to the CONTEXT.
proof fn r5_stays_shut(cs: Seq<Room>, ms: Seq<Move>, a: int, n: int, r: nat)
    requires
        day(cs, ms),
        0 <= a < n < cs.len(),
        ms[a] == (Move::Shut { r }),
    ensures
        r < 2,
        !cs[n].racks[r as int].open,
    decreases n,
{
    assert(moves(cs[n - 1], cs[n], ms[n - 1]));  // ◀ R5
    // ? r5_stays_shut(cs, ms, a, n - 1, r);
    if n > a + 1 {
        // ? assert(!cs[n - 1].racks[r as int].open);
        r5_stays_shut(cs, ms, a, n - 1, r);  // ◀ R5
    }
}

// R6 · a GOAL `exists|t| s.contains((who, t))` needs a witness: the verifier does not search for one.
// It takes a t for which `s.contains((who, t))` already appears in the context, with the pair
// written out. Here the known fact is about the variable w, so the assert writes w as a pair.
proof fn r6_witness(s: Set<Coat>, who: int, w: Coat)
    requires
        s.contains(w),
        w.0 == who,
    ensures
        exists|t: nat| #[trigger] s.contains((who, t)),
{
    assert(s.contains((who, w.1)));  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R5: a coat hung on rack r at move a is on r and on no other rack in every later
// state n, if nobody fetches the owner's coats from r in between. Right after move a, "on no other
// rack" is freshness: the ticket was new. After that, no move puts this coat on another rack.
proof fn w1_only_there(cs: Seq<Room>, ms: Seq<Move>, a: int, n: int, r: nat, who: int)
    requires
        day(cs, ms),
        0 <= a < n < cs.len(),
        ms[a] == (Move::Hang { r, who }),
        not_fetched(ms, a, n, r, who),
    ensures
        only_on(cs[n], r, (who, cs[a].ticket)),
        cs[a].ticket < cs[n].ticket,
    decreases n,
{
    assert(moves(cs[n - 1], cs[n], ms[n - 1]));  // ◀ W1
    if n == a + 1 {
        r1_good_at(cs, ms, a);  // ◀ W1
    } else {
        // ? assert(not_fetched(ms, a, n - 1, r, who));
        w1_only_there(cs, ms, a, n - 1, r, who);  // ◀ W1
    }
}

// W2 · R6 + W1: the owner still has some coat on rack r. W1 names one: its fact
// `coats.contains((who, cs[a].ticket))` has the pair written out, so it is the witness.
proof fn w2_has_a_coat(cs: Seq<Room>, ms: Seq<Move>, a: int, n: int, r: nat, who: int)
    requires
        day(cs, ms),
        0 <= a < n < cs.len(),
        ms[a] == (Move::Hang { r, who }),
        not_fetched(ms, a, n, r, who),
    ensures
        exists|t: nat| #[trigger] cs[n].racks[r as int].coats.contains((who, t)),
{
    // ? r1_good_at(cs, ms, n); assert(exists|t: nat| #[trigger] cs[n].racks[r as int].coats.contains((who, t)));
    w1_only_there(cs, ms, a, n, r, who);  // ◀ W2
}

} // verus!
