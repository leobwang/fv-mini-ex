/* Guide for H028 (Generic sorted container).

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
  - From a terminal: `tools/check-file verus/hard/05_traits_generics_closures_iterators/H028_generic_sorted_vec/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H028` runs every experiment and prints what it says.
  - tools/check-file takes only problem.rs, solution.rs, guide.rs or cheatsheet.md in the problem
    folder; on any other name it prints "not a problem file". To try a change on the exercise,
    edit problem.rs in place and run `./check -v verus H028`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no TotalOrder, no SortedVec).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn, proof fn, proof { } blocks, assert forall … implies … by { }, Option), topic 04's
View and wf() predicates, and M063: a trait whose proof fns are laws, called as T::law(..).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Ahead: a.ahead(b) ("a is ahead of b, or level with it") is a spec fn with no body.
// Its proof fns are its LAWS (reflexive, a chain, either way round), and ahead_exec is the exec
// test. lined_up(s) says s[i] is ahead of s[j] for every pair i < j. Every entry is generic over
// T: Ahead, so the laws are the only facts about ahead.
trait Ahead: Sized + Copy {
    spec fn ahead(self, o: Self) -> bool;

    proof fn ahead_self(a: Self)
        ensures
            a.ahead(a),
    ;

    proof fn ahead_chain(a: Self, b: Self, c: Self)
        requires
            a.ahead(b),
            b.ahead(c),
        ensures
            a.ahead(c),
    ;

    proof fn ahead_either(a: Self, b: Self)
        ensures
            a.ahead(b) || b.ahead(a),
    ;

    fn ahead_exec(&self, o: &Self) -> (r: bool)
        ensures
            r == self.ahead(*o),
    ;
}

spec fn lined_up<T: Ahead>(s: Seq<T>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i].ahead(s[j])
}

// ==== Part R ==================================================================================

// R1 · a chain law once per index, `T::ahead_chain(x, s[0], s[k]);` inside an assert forall,
// changes the CONTEXT: x is ahead of s[0], and lined_up puts s[0] ahead of every later s[k], so
// x is ahead of every s[k]. The law's requires are goals at each k. At k == 0 the second one
// would be s[0].ahead(s[0]), which only a law gives: leave k == 0 out of the range (the
// requires already says it).
proof fn r1_ahead_of_all<T: Ahead>(s: Seq<T>, x: T)
    requires
        lined_up(s),
        s.len() > 0,
        x.ahead(s[0]),
    ensures
        forall|k: int| 0 <= k < s.len() ==> x.ahead(s[k]),
{
    assert forall|k: int| 0 < k < s.len() implies x.ahead(s[k]) by {
        T::ahead_chain(x, s[0], s[k]);  // ◀ R1
    }
    // ? T::ahead_chain(x, s[0], s[0]);
}

// R2 · a law call guarded by `if`, `if x.ahead(s[k]) { T::ahead_chain(x, s[k], s[m]); }`,
// changes the CONTEXT: it proves a NEGATION. To show !x.ahead(s[k]), suppose the opposite;
// inside the `if` the law's requires hold, and its ensures (x ahead of s[m]) contradicts what
// is known. So the `if` branch is impossible, and !x.ahead(s[k]) follows. Called without the
// guard, the law's requires is a goal nobody can meet.
proof fn r2_none_ahead<T: Ahead>(s: Seq<T>, x: T, m: int)
    requires
        lined_up(s),
        0 <= m < s.len(),
        !x.ahead(s[m]),
    ensures
        forall|k: int| 0 <= k <= m ==> !x.ahead(s[k]),
{
    assert forall|k: int| 0 <= k < m implies !x.ahead(s[k]) by {
        if x.ahead(s[k]) {
            T::ahead_chain(x, s[k], s[m]);  // ◀ R2
        }
    }
    // ? T::ahead_chain(x, s[0], s[m]);
}

// R3 · the either-way law per index, `T::ahead_either(x, s[k]);`, changes the CONTEXT: it gives
// x.ahead(s[k]) || s[k].ahead(x). Where !x.ahead(s[k]) is known, that is s[k].ahead(x): a "not
// ahead" fact (from an exec test, or from a search's ensures) turns into the other direction.
proof fn r3_turn_round<T: Ahead>(s: Seq<T>, x: T)
    requires
        forall|k: int| 0 <= k < s.len() ==> !x.ahead(s[k]),
    ensures
        forall|k: int| 0 <= k < s.len() ==> s[k].ahead(x),
{
    assert forall|k: int| 0 <= k < s.len() implies s[k].ahead(x) by {
        T::ahead_either(x, s[k]);  // ◀ R3
    }
}

// R4 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: without it
// nothing about to_multiset (the bag of a sequence's elements) is known. With it, the bag after
// push, insert(i, a) and remove(i) is known: insert(a) for the first two, remove(s[i]) for the
// last. It holds from its line to the end of the block.
proof fn r4_bag_push(s: Seq<u64>, a: u64)
    ensures
        s.push(a).to_multiset() == s.to_multiset().insert(a),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R4

    // ? assert(s.insert(0, a).to_multiset() == s.to_multiset().insert(a));
    // ? assert(s.len() > 0 ==> s.remove(0).to_multiset() == s.to_multiset().remove(s[0]));
}

// R5 · the reflexive law, `T::ahead_self(s.last());`, changes the CONTEXT: lined_up covers only
// pairs i < j, so "every element is ahead of the last one" misses the last element itself.
// One call at that element closes the forall.
proof fn r5_last_is_behind<T: Ahead>(s: Seq<T>)
    requires
        lined_up(s),
        s.len() > 0,
    ensures
        forall|k: int| 0 <= k < s.len() ==> s[k].ahead(s.last()),
{
    // ? assert(s.last().ahead(s.last()));
    T::ahead_self(s.last());  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · binary search + R1's chain, per index: the first position p whose element is NOT ahead
// of x (everything before p is ahead of x).
//   invariants: the bounds; lined_up(v@), restated because a while loop forgets the requires;
//   everything before lo is ahead of x; the element at hi, if there is one, is not.
//   body: if v[mid] is ahead of x, every k < mid is ahead of x too, through v[mid] (one chain
//   call per k); then lo = mid + 1. Otherwise hi = mid, and the test itself is the new fact.
fn w1_first_behind<T: Ahead>(v: &Vec<T>, x: &T) -> (p: usize)
    requires
        lined_up(v@),
    ensures
        p <= v.len(),
        forall|k: int| 0 <= k < p ==> v@[k].ahead(*x),
        p < v.len() ==> !v@[p as int].ahead(*x),
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant
            lo <= hi <= v.len(),
            lined_up(v@),  // ◀ W1
            forall|k: int| 0 <= k < lo ==> v@[k].ahead(*x),  // ◀ W1
            hi < v.len() ==> !v@[hi as int].ahead(*x),  // ◀ W1
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if v[mid].ahead_exec(x) {
            proof {
                assert forall|k: int| 0 <= k < mid implies v@[k].ahead(*x) by {
                    T::ahead_chain(v@[k], v@[mid as int], *x);  // ◀ W1
                }
            }
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

// W2 · R1 + R4 on a struct with a wf predicate: Line keeps items lined up (ok()). add_last
// pushes x, given that the current last item is ahead of x.
//   before the push, in a proof block on the CURRENT items: every item is ahead of x (the
//   last by the requires, the others by a chain through the last, R1); the bag group (R4).
//   The push itself adds nothing to prove: afterwards items@ is the old items@ with x at the
//   end, and both ensures follow.
struct Line<T: Ahead> {
    items: Vec<T>,
}

impl<T: Ahead> Line<T> {
    spec fn ok(&self) -> bool {
        lined_up(self.items@)
    }

    fn add_last(&mut self, x: T)
        requires
            old(self).ok(),
            old(self).items.len() > 0 ==> old(self).items@.last().ahead(x),
        ensures
            final(self).ok(),
            final(self).items@.to_multiset() == old(self).items@.to_multiset().insert(x),
    {
        proof {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W2

            assert forall|k: int| 0 <= k < self.items.len() implies self.items@[k].ahead(x) by {
                if k < self.items.len() - 1 {
                    T::ahead_chain(self.items@[k], self.items@.last(), x);  // ◀ W2
                }
            }
        }
        self.items.push(x);
    }
}

} // verus!
