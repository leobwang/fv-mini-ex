/* Guide for H122 (Duplicate atomics answered from the responder cache).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H122_atomic_replay_cache/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H122` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a kitchen's numbered orders
and the board over its pass that shows the last three, no memory words, no requests).
Assumed: Verus basics (fn, requires/ensures, u64, Vec and v@, spec fn, proof fn, structs, &mut self
with old/final, Ghost fields).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A kitchen numbers its orders 0, 1, 2, ... Each order is a Dish: soup by the bowl, or a pie taken
// from a shelf and cut into slices. portions(d) is how many portions the dish makes, and
// served(s) adds up the portions of the orders in s. Like most recursive spec fns on sequences,
// served peels off the LAST order: served(s) is defined from served(s.drop_last()).
#[derive(Clone, Copy)]
enum Dish {
    Soup { bowls: u64 },
    Pie { shelf: u64, slices: u64 },
}

spec fn portions(d: Dish) -> int {
    match d {
        Dish::Soup { bowls } => bowls as int,
        Dish::Pie { slices, .. } => slices as int,
    }
}

spec fn served(s: Seq<Dish>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { served(s.drop_last()) + portions(s.last()) }
}

// ==== Part R ==================================================================================

// R1 · `match d { Dish::Soup { bowls } => …, Dish::Pie { slices, .. } => … }` on an enum whose
// variants have named fields changes the CONTEXT: each arm knows which variant d is and that the
// names it binds are d's fields, so a spec fn that matches the same way unfolds by itself there.
// `..` skips the fields the arm does not use.
fn r1_portions(d: Dish) -> (n: u64)
    ensures
        n == portions(d),
{
    match d {
        Dish::Soup { bowls } => {
            // ? assert(portions(d) == bowls);
            bowls
        },
        Dish::Pie { slices, .. } => {
            // ? assert(d is Soup);
            slices
        },
    }
}

// R2 · `x.wrapping_add(y)` changes the CONTEXT and adds no overflow goal: the result is x + y when
// that fits in a u64 and x + y - 2^64 otherwise, and the solver turns that into
// (x + y) % 2^64 by itself. A plain exec `x + y` instead adds the goal x + y < 2^64.
fn r2_wrap(x: u64, y: u64) -> (z: u64)
    ensures
        z == (x + y) % 0x1_0000_0000_0000_0000,
{
    let mut z: u64 = 0;
    // ? z = x + y;
    z = x.wrapping_add(y);  // ◀ R2
    // ? assert(z == x + y);
    z
}

// R3 · `v.set(i, (a, b))` on a Vec of pairs changes the CONTEXT: afterwards v@ is the old v@ with
// entry i replaced, the same length, every other entry unchanged. `v[i].1` reads the second half
// of entry i. A value read before the set is the OLD entry; read it first if you need it.
fn r3_set_pair(v: &mut Vec<(u64, u64)>, i: usize, a: u64, b: u64) -> (prev: u64)
    requires
        i < old(v).len(),
    ensures
        final(v)@ == old(v)@.update(i as int, (a, b)),
        prev == old(v)@[i as int].1,
{
    let prev = v[i].1;
    v.set(i, (a, b));  // ◀ R3
    // ? assert(v[i as int].0 == a);
    // ? assert(prev == v[i as int].1);
    prev
}

// R4 · `assert(s.take(j + 1).drop_last() =~= s.take(j));` changes the CONTEXT. To unfold
// served(s.take(j + 1)) one order, the verifier needs "the first j + 1 orders without the last
// one are the first j orders". It does not see that by itself: `=~=` makes it compare the two
// sequences element by element (extensionality), and afterwards the unfolding works.
proof fn r4_take(s: Seq<Dish>, j: int)
    requires
        0 <= j < s.len(),
    ensures
        served(s.take(j + 1)) == served(s.take(j)) + portions(s[j]),
{
    // ? assert(s.take(j + 1).last() == s[j]);
    assert(s.take(j + 1).drop_last() =~= s.take(j));  // ◀ R4
}

// R5 · `% K` by a literal K, used as a ring index: the solver knows x == K * (x / K) + x % K and
// 0 <= x % K < K, so it decides by itself which of a few consecutive numbers share a slot. Of the
// last 3 numbers before n, the two nearest have slots other than n % 3; n - 3 has n's slot, so
// writing slot n % 3 overwrites (evicts) exactly the entry of n - 3.
proof fn r5_slots(n: int)
    requires
        n >= 3,
{
    // ? assert((n - 1) % 3 != n % 3 && (n - 2) % 3 != n % 3);
    // ? assert((n - 3) % 3 != n % 3);
}

// R6 · a well-formedness predicate wf(), given by the constructor and kept by every method
// (`requires old(self).wf()`, `ensures final(self).wf()`), changes the CONTEXT of each method: at
// its start the method knows wf of the old value, and that is all it knows about the fields. So
// wf must say everything a method needs: here the board's length (for the set) and what each
// slot holds. The board over the pass shows the portions of the last 3 orders: the ghost log
// holds every order's portions, count = log.len(), and order j sits in slot j % 3.
struct Board {
    slots: Vec<u64>,
    count: u64,
    log: Ghost<Seq<u64>>,
}

impl Board {
    spec fn wf(self) -> bool {
        &&& self.slots.len() == 3  // ◀ R6
        &&& self.log@.len() == self.count
        &&& forall|j: int| self.count - 3 <= j < self.count && 0 <= j ==> #[trigger] self.slots@[j % 3] == self.log@[j]  // ◀ R6
    }

    fn r6_new() -> (b: Board)
        ensures
            b.wf(),
            b.log@ == Seq::<u64>::empty(),
    {
        Board { slots: vec![0, 0, 0], count: 0, log: Ghost(Seq::empty()) }
    }

    fn r6_post(&mut self, x: u64)
        requires
            old(self).wf(),
            old(self).count < 0xFFFF_FFFF_FFFF_FFFF,
        ensures
            final(self).wf(),
            final(self).log@ == old(self).log@.push(x),
    {
        let s = (self.count % 3) as usize;
        self.slots.set(s, x);
        self.log = Ghost(self.log@.push(x));
        self.count = self.count + 1;
    }
}

// R7 · `ensures r is Some <==> P, r is Some ==> r->0 == e` on an Option result changes the GOAL
// LIST: every return proves both clauses for the value it returns. `r is Some` tests the variant
// and `r->0` reads the value inside. The `<==>` rules out "always None".
fn r7_lookup(v: &Vec<u64>, i: u64) -> (r: Option<u64>)
    ensures
        r is Some <==> i < v.len(),
        r is Some ==> r->0 == v[i as int],
{
    // ? return None;
    if i < v.len() as u64 {
        Some(v[i as usize])
    } else {
        None
    }
}

// R8 · "is t one of the last 3 numbers before n?" in exec u64 code: `t < n && n - t <= 3`. Each
// test is checked knowing the ones on its left, so `n - t` cannot underflow there. `t + 3 >= n`
// can overflow, and `n - t` on its own can underflow.
fn r8_recent(t: u64, n: u64) -> (b: bool)
    ensures
        b == (n - 3 <= t < n),
{
    // ? let bad = t + 3 >= n;
    // ? let bad = n - t <= 3;
    t < n && n - t <= 3
}

// ==== Part W ==================================================================================

// W1 · R6 + R7 + R8: a waiter asks the board again for order j. If j is one of the last 3 orders,
// answer from its slot j % 3 (R6's wf says what the slot holds); otherwise answer None.
impl Board {
    fn w1_recall(&self, j: u64) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r is Some <==> self.count - 3 <= j < self.count,
            r is Some ==> r->0 == self.log@[j as int],
    {
        if j < self.count && self.count - j <= 3 {
            // ? assert(self.slots@[(j % 3) as int] == self.log@[j as int]);
            Some(self.slots[(j % 3) as usize])
        } else {
            None
        }
    }
}

} // verus!
