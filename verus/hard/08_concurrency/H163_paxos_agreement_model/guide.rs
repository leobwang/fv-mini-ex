/* Guide for H163 (Single-decree Paxos: agreement).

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
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H163_paxos_agreement_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H163` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the guest book of a mountain hut, and
a museum whose guards have keys; no ballots, no votes).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs, enums, match), forall and exists,
Seq (len, indexing, update), Set (contains, insert, subset_of, len; Set::range(0, n) is the finite set
{0, 1, .., n - 1}), Option, recursive proof fns with
decreases.
*/
use vstd::prelude::*;
use vstd::set_lib::{lemma_len_subset, lemma_set_intersect_union_lens};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A small transition system: the guest book of a mountain hut. Nothing is ever erased from it.
enum Line {
    // somebody was there on that day
    Visit { day: nat },
    // the warden stamped the book on that day and wrote r: the last visit before it, as far as he knows
    Stamp { day: nat, r: Option<nat> },
}

struct Hut {
    now: nat,               // the day of the latest line
    latest: Option<nat>,    // the warden's note to self: the day of the latest visit
    book: Set<Line>,
}

enum Act {
    Come { day: nat },      // a visit; there may be several on one day
    Check { day: nat },     // a stamp, always on a new day
}

// the single action a takes the hut from h to g
spec fn acts(h: Hut, g: Hut, a: Act) -> bool {
    match a {
        Act::Come { day } => day >= h.now && g == Hut {
            now: day,
            latest: Some(day),
            book: h.book.insert(Line::Visit { day }),
        },
        Act::Check { day } => day > h.now && g == Hut {
            now: day,
            book: h.book.insert(Line::Stamp { day, r: h.latest }),
            ..h
        },
    }
}

spec fn opened(h: Hut) -> bool {
    h.now == 0 && h.latest is None && h.book == Set::<Line>::empty()
}

// r is the last visit before the day end (None: there is no visit before that day)
spec fn last_before(book: Set<Line>, end: nat, r: Option<nat>) -> bool {
    match r {
        None => forall|d: nat| d < end ==> !#[trigger] book.contains(Line::Visit { day: d }),
        Some(e) => {
            &&& book.contains(Line::Visit { day: e })
            &&& forall|d: nat| d < end && #[trigger] book.contains(Line::Visit { day: d }) ==> d <= e
        },
    }
}

// A museum: keys contains (x, d) when guard x has the key of door d. The guards have
// the numbers 0 to 4. A crew is a set of at least three of them, so any two crews share a guard.
spec fn crew(c: Set<nat>) -> bool {
    c.subset_of(Set::range(0, 5)) && c.len() >= 3
}

// every crew can open door d: it has a member with the key
spec fn opens(keys: Set<(nat, nat)>, d: nat) -> bool {
    forall|c: Set<nat>| #[trigger] crew(c) ==> exists|x: nat| #[trigger] c.contains(x) && keys.contains((x, d))
}

// every crew can open all the doors 0 .. n - 1
spec fn opens_below(keys: Set<(nat, nat)>, n: nat) -> bool {
    forall|d: nat| d < n ==> #[trigger] opens(keys, d)
}

// The museum hangs up signs. A sign n promises that every crew can open the doors 0 .. n - 1.
enum Deed {
    Hand { x: nat, d: nat },            // guard x gets the key of door d
    Hang { n: nat, c: Set<nat> },       // a sign n; the crew c has shown all its keys
}

struct Museum {
    keys: Set<(nat, nat)>,
    signs: Set<nat>,
}

spec fn does(m: Museum, w: Museum, a: Deed) -> bool {
    match a {
        Deed::Hand { x, d } => w == Museum { keys: m.keys.insert((x, d)), ..m },
        Deed::Hang { n, c } => {
            &&& n > 0 && crew(c)
            &&& forall|x: nat, d: nat| c.contains(x) && d < n ==> #[trigger] m.keys.contains((x, d))
            &&& w == Museum { signs: m.signs.insert(n), ..m }
        },
    }
}

// a guard that two crews share
proof fn shared(c: Set<nat>, e: Set<nat>) -> (x: nat)
    requires
        crew(c),
        crew(e),
    ensures
        c.contains(x),
        e.contains(x),
{
    lemma_set_intersect_union_lens(c, e);
    lemma_len_subset(c.union(e), Set::range(0, 5));
    let both = c.intersect(e);
    assert(both.contains(both.choose()));
    both.choose()
}

// when everybody in ONE crew has the key of d, then every crew can open d
proof fn one_crew(keys: Set<(nat, nat)>, c: Set<nat>, d: nat)
    requires
        crew(c),
        forall|x: nat| #[trigger] c.contains(x) ==> keys.contains((x, d)),
    ensures
        opens(keys, d),
{
    assert forall|e: Set<nat>| #[trigger] crew(e) implies
        exists|x: nat| #[trigger] e.contains(x) && keys.contains((x, d)) by {
        let x = shared(c, e);
    }
}

// ==== Part R ==================================================================================

// R1 · strengthening an invariant changes the GOAL LIST: one more fact to prove about the new state,
// and one more fact known about the old one. A cart starts at pos 0 with speed 0, and an action
// either lets it roll (pos + speed) or pushes it (speed + 1). "pos is never negative" is true in every
// state of a run, but the rolling action does not keep it by itself: the verifier also tries an
// old state such as pos 0, speed -5. No run gets there, and a second fact has to say so.
spec fn r1_good(pos: int, speed: int) -> bool {
    &&& pos >= 0
    &&& speed >= 0  // ◀ R1
}

proof fn r1_kept(pos: int, speed: int)
    requires
        r1_good(pos, speed),
    ensures
        r1_good(pos + speed, speed),
        r1_good(pos, speed + 1),
{
    // ? assert(!(pos == 0 && speed == -5));
}

// R2 · "the last visit before day `end`" as a spec fn with the bound as a PARAMETER. Two things
// happen to such a fact, and each needs one fact in the CONTEXT:
//   the bound goes up: nothing changes if there is no visit between the two bounds;
//   the book gets a new visit: nothing changes if it is not before the bound.
proof fn r2_later_end(book: Set<Line>, now: nat, end: nat, r: Option<nat>)
    requires
        last_before(book, now + 1, r),
        forall|d: nat| #[trigger] book.contains(Line::Visit { day: d }) ==> d <= now,  // ◀ R2
    ensures
        last_before(book, end, r),
{
}

proof fn r2_new_visit(book: Set<Line>, end: nat, r: Option<nat>, day: nat)
    requires
        last_before(book, end, r),
        day >= end,  // ◀ R2
    ensures
        last_before(book.insert(Line::Visit { day }), end, r),
{
    // ? assert(last_before(book.insert(Line::Visit { day }), day + 1, r));
    // ? assert(last_before(book.insert(Line::Visit { day }), day + 1, Some(day)));
}

// R3 · the trigger of a fact about messages changes the CONTEXT: the verifier uses a forall fact only at
// terms that match its trigger. In a proof you have a line in the book, so book.contains(..) is the
// term to mark. When the conclusion is a spec fn call and you mark nothing, Verus may pick that call,
// and then the fact is used only where somebody already speaks of the conclusion.
spec fn r3_marked(book: Set<Line>) -> bool {
    forall|d: nat, r: Option<nat>| #[trigger] book.contains(Line::Stamp { day: d, r }) ==> last_before(book, d, r)
}

spec fn r3_unmarked(book: Set<Line>) -> bool {
    forall|d: nat, r: Option<nat>| book.contains(Line::Stamp { day: d, r }) ==> last_before(book, d, r)
}

proof fn r3_trigger(book: Set<Line>)
    requires
        r3_unmarked(book),
        r3_marked(book),  // ◀ R3
        book.contains(Line::Stamp { day: 9, r: Some(4) }),
    ensures
        !book.contains(Line::Visit { day: 6 }),
{
}

// R4 · `assert forall|d| A(d) implies #[trigger] P(d) by { … }` when P(d) is itself a spec fn with a
// forall inside, and the same is known about an older state. It changes the GOAL: one arbitrary d.
// The known fact is a forall too, with the trigger opens(keys, d). The goal speaks of opens(more, d),
// so the known fact stays unused until the block NAMES its instance. After that the verifier finds the
// member of each crew alone.
proof fn r4_more_keys(keys: Set<(nat, nat)>, more: Set<(nat, nat)>, n: nat)
    requires
        opens_below(keys, n),
        keys.subset_of(more),
    ensures
        opens_below(more, n),
{
    assert forall|d: nat| d < n implies #[trigger] opens(more, d) by {
        // ? assert(opens(more, d));
        assert(opens(keys, d));  // ◀ R4
    }
}

// R5 · `if exists|x| P(x) { … } else { … }` changes the CONTEXT: in the first branch there is an x
// with P(x) (name it with choose if you need it), in the second one !P(x) is known for every x. Here
// a member of c with a master key settles the claim by the last requires. When there is none,
// everybody in c has the key of d itself, and that is what one_crew asks for.
proof fn r5_split(keys: Set<(nat, nat)>, master: Set<nat>, c: Set<nat>, d: nat)
    requires
        crew(c),
        forall|x: nat| #[trigger] c.contains(x) ==> master.contains(x) || keys.contains((x, d)),
        forall|x: nat| #[trigger] master.contains(x) ==> opens(keys, d),
    ensures
        opens(keys, d),
{
    // ? one_crew(keys, c, d);
    if exists|x: nat| #[trigger] c.contains(x) && master.contains(x) {
        // ? assert(opens(keys, d));
    } else {
        // ? assert(forall|x: nat| #[trigger] c.contains(x) ==> !master.contains(x));
        one_crew(keys, c, d);  // ◀ R5
    }
}

// R6 · `if let Deed::Hang { n, c } = a { … }` changes the CONTEXT inside the block: a is that variant,
// and its fields have names, so a lemma can be called at them. In front of the block it is not known
// which action a is, and there is no crew to speak of.
proof fn r6_name_the_fields(m: Museum, w: Museum, a: Deed)
    requires
        does(m, w, a),
    ensures
        a is Hang ==> opens(m.keys, 0),
{
    // ? assert(crew(a->c));
    if let Deed::Hang { n, c } = a {
        // ? assert(crew(c));
        one_crew(m.keys, c, 0);  // ◀ R6
    }
}

// R7 · `let c = choose|c: Set<nat>| P(c);` changes the CONTEXT when exists|c| P(c) is known (here
// inside the spec fn praised): c is one such set, and P(c) is known. A proof fn with a result,
// `let x = shared(c, e);`, does the same with its ensures: x is a guard in both crews.
spec fn praised(v: Seq<int>, p: int) -> bool {
    exists|c: Set<nat>| crew(c) && #[trigger] all_say(v, c, p)
}

spec fn all_say(v: Seq<int>, c: Set<nat>, p: int) -> bool {
    forall|x: nat| #[trigger] c.contains(x) ==> v[x as int] == p
}

proof fn r7_same_choice(v: Seq<int>, p1: int, p2: int)
    requires
        praised(v, p1),
        praised(v, p2),
    ensures
        p1 == p2,
{
    let c = choose|c: Set<nat>| crew(c) && #[trigger] all_say(v, c, p1);
    let e = choose|c: Set<nat>| crew(c) && #[trigger] all_say(v, c, p2);
    // ? assert(crew(c) && all_say(v, c, p1));
    // ? assert(c == e);
    // ? assert(exists|x: nat| c.contains(x) && e.contains(x));
    let x = shared(c, e);  // ◀ R7
    // ? assert(v[x as int] == p1);
}

// R8 · a recursive call `l(…, k - 1);` in a proof fn changes the CONTEXT: it is the induction
// hypothesis, the lemma's own ensures one position earlier. It adds two goals: the lemma's requires at
// k - 1, and a smaller `decreases`. A fact about every step, `forall|j| … #[trigger] fall[j]`, is used
// only for a j for which fall[j] appears. The step INTO position k has the number k - 1.
spec fn rain(level: Seq<int>, fall: Seq<nat>) -> bool {
    &&& level.len() == fall.len() + 1 && level[0] == 0
    &&& forall|j: int| 0 <= j < fall.len() ==> level[j + 1] == level[j] + #[trigger] fall[j]
}

proof fn r8_never_negative(level: Seq<int>, fall: Seq<nat>, k: int)
    requires
        rain(level, fall),
        0 <= k < level.len(),
    ensures
        level[k] >= 0,
    decreases k,
{
    // ? r8_never_negative(level, fall, k - 1);
    if k > 0 {
        r8_never_negative(level, fall, k - 1);  // ◀ R8
        // ? assert(level[k] >= level[k - 1]);
        assert(level[k] == level[k - 1] + fall[k - 1]);  // ◀ R8
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a complete invariant for the hut. What we want to know is the last line: every stamp
// tells the truth. It is not kept alone. A stamp copies latest, so latest must be right (R1); its
// bound goes up from now + 1 to the day of the stamp (R2); and a visit that comes later must not
// make an old stamp wrong (R2).
spec fn w1_good(h: Hut) -> bool {
    &&& forall|d: nat| #[trigger] h.book.contains(Line::Visit { day: d }) ==> d <= h.now  // ◀ W1
    &&& last_before(h.book, h.now + 1, h.latest)  // ◀ W1
    &&& forall|d: nat, r: Option<nat>| #[trigger] h.book.contains(Line::Stamp { day: d, r }) ==> d <= h.now  // ◀ W1
    &&& forall|d: nat, r: Option<nat>|
            #[trigger] h.book.contains(Line::Stamp { day: d, r }) ==> last_before(h.book, d, r)
}

proof fn w1_kept(h: Hut, g: Hut, a: Act)
    requires
        w1_good(h),
        acts(h, g, a),
    ensures
        w1_good(g),
{
}

// W2 · R4 + R6: every sign is right, after every action. The new sign is right when it is hung up
// (a lemma of its own), and what was right before the action is right after it (R4).
proof fn w2_new_sign(keys: Set<(nat, nat)>, c: Set<nat>, n: nat)
    requires
        crew(c),
        forall|x: nat, d: nat| c.contains(x) && d < n ==> #[trigger] keys.contains((x, d)),
    ensures
        opens_below(keys, n),
{
    assert forall|d: nat| d < n implies #[trigger] opens(keys, d) by {
        one_crew(keys, c, d);  // ◀ W2
    }
}

proof fn w2_signs_right(m: Museum, w: Museum, a: Deed)
    requires
        forall|n: nat| #[trigger] m.signs.contains(n) ==> opens_below(m.keys, n),
        does(m, w, a),
    ensures
        forall|n: nat| #[trigger] w.signs.contains(n) ==> opens_below(w.keys, n),
{
    // ? assert(a is Hang ==> opens_below(m.keys, a->n));
    if let Deed::Hang { n, c } = a {
        w2_new_sign(m.keys, c, n);  // ◀ W2
    }
    assert forall|n: nat| #[trigger] w.signs.contains(n) implies opens_below(w.keys, n) by {
        r4_more_keys(m.keys, w.keys, n);  // ◀ W2
    }
}

// W3 · R4 + R7: a contradiction from opens. A whole crew is locked out of door d, so d cannot be one
// of the doors below n. The verifier has to be told which instance of opens_below clashes. The claim
// may be an implication, and then the instance is needed only under its hypothesis.
proof fn w3_locked_out(keys: Set<(nat, nat)>, n: nat, c: Set<nat>, d: nat)
    requires
        opens_below(keys, n),
        crew(c),
        forall|x: nat| #[trigger] c.contains(x) ==> !keys.contains((x, d)),
    ensures
        d >= n,
{
    // ? assert(!opens(keys, d));
    // ? assert(d < n ==> false);
    assert(d < n ==> opens(keys, d));  // ◀ W3
}

// W4 · R8 + W1: the hut's invariant holds after every action of every run. At k == 0 the verifier
// proves it alone. The arguments of the W1 call name doings[k - 1], so no assert is needed.
spec fn season(hs: Seq<Hut>, doings: Seq<Act>) -> bool {
    &&& hs.len() == doings.len() + 1
    &&& opened(hs[0])
    &&& forall|j: int| 0 <= j < doings.len() ==> acts(hs[j], hs[j + 1], #[trigger] doings[j])
}

proof fn w4_good_at(hs: Seq<Hut>, doings: Seq<Act>, k: int)
    requires
        season(hs, doings),
        0 <= k < hs.len(),
    ensures
        w1_good(hs[k]),
    decreases k,
{
    if k > 0 {
        w4_good_at(hs, doings, k - 1);  // ◀ W4
        w1_kept(hs[k - 1], hs[k], doings[k - 1]);  // ◀ W4
    }
}

// W5 · a claim about the last state of a run: the invariant is known nowhere until W4 is called, and
// the last position is hs.len() - 1.
proof fn w5_at_the_end(hs: Seq<Hut>, doings: Seq<Act>)
    requires
        season(hs, doings),
        hs.last().book.contains(Line::Stamp { day: 9, r: Some(4) }),
    ensures
        !hs.last().book.contains(Line::Visit { day: 6 }),
{
    // ? w4_good_at(hs, doings, hs.len() as int);
    w4_good_at(hs, doings, hs.len() - 1);  // ◀ W5
}

} // verus!
