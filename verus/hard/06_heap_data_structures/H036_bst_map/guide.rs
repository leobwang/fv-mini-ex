/* Guide for H036 (BST map).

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
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H036_bst_map/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H036` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a Rope whose keys sit in its
tips, not a tree with a key at every node).
Assumed: Verus basics (fn, requires/ensures, enums and match, Box, spec fn, proof fn, lemma
calls, recursive spec fns with decreases), and Map: m.dom().contains(k), m[k], m.insert(k, v),
m.remove(k), Map::empty().
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Chain is a linked list of key/value pairs. Viewed as a Map, the FRONT pair wins: to_map puts
// the rest in first and inserts the front pair on top.
enum Chain {
    End,
    Link { key: u64, val: u64, next: Box<Chain> },
}

impl Chain {
    spec fn to_map(self) -> Map<u64, u64>
        decreases self,
    {
        match self {
            Chain::End => Map::empty(),
            Chain::Link { key, val, next } => next.to_map().insert(key, val),
        }
    }

    // every key in the chain is below b
    spec fn all_below(self, b: u64) -> bool
        decreases self,
    {
        match self {
            Chain::End => true,
            Chain::Link { key, next, .. } => key < b && next.all_below(b),
        }
    }
}

// A Rope keeps its pairs in its tips; an inner Join only routes: keys below `split` live on the
// left, the others on the right. Its Map view joins the two sides with union_prefer_right.
enum Rope {
    Tip { key: u64, val: u64 },
    Join { left: Box<Rope>, split: u64, right: Box<Rope> },
}

impl Rope {
    spec fn view_map(self) -> Map<u64, u64>
        decreases self,
    {
        match self {
            Rope::Tip { key, val } => Map::empty().insert(key, val),
            Rope::Join { left, right, .. } => left.view_map().union_prefer_right(right.view_map()),
        }
    }

    spec fn sorted(self) -> bool
        decreases self,
    {
        match self {
            Rope::Tip { .. } => true,
            Rope::Join { left, split, right } => {
                &&& left.sorted()
                &&& right.sorted()
                &&& forall|j: u64| #[trigger] left.view_map().dom().contains(j) ==> j < split
                &&& forall|j: u64| #[trigger] right.view_map().dom().contains(j) ==> j >= split
            },
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `c is Link`, `c->key` and `unreached()`. In spec code `c is Link` tests the variant and
// `c->key` reads a field of that variant. `unreached()` is a value of any type whose call adds
// the GOAL "this point cannot be reached" (its requires is `false`): the match arm it sits in
// must be ruled out by what is known, here by the requires `c is Link`.
fn r1_first_key(c: &Chain) -> (r: u64)
    requires
        c is Link,  // ◀ R1
    ensures
        r == c->key,
{
    match c {
        Chain::End => unreached(),
        Chain::Link { key, .. } => *key,
    }
}

// R2 · `decreases c` on a Box enum changes the GOAL LIST: every recursive call must be on a value
// that is structurally smaller, and a field of c (here *next, the Chain inside the Box) is. The
// call then puts its ensures for that field (the induction hypothesis) into the CONTEXT. An exec
// fn that recurses into a subtree (`left.lookup(k)`) works the same way with `decreases self`.
proof fn r2_below(c: Chain, b: u64)
    requires
        c.all_below(b),
    ensures
        !c.to_map().dom().contains(b),
    decreases c,
{
    match c {
        Chain::End => {},
        Chain::Link { next, .. } => {
            // ? r2_below(c, b);
            r2_below(*next, b);  // ◀ R2
        },
    }
}

// R3 · `a.union_prefer_right(b)` has the keys of both maps; at a key in both, the RIGHT map's
// value wins. So a value of the left map survives only at a key the right map lacks: a fact the
// CONTEXT must contain for the left value to be known.
proof fn r3_union(a: Map<u64, u64>, b: Map<u64, u64>, k: u64)
    requires
        a.dom().contains(k),
        !b.dom().contains(k),  // ◀ R3
    ensures
        a.union_prefer_right(b).dom().contains(k),
        a.union_prefer_right(b)[k] == a[k],
{
    // ? assert(b.dom().contains(k) ==> a.union_prefer_right(b)[k] == b[k]);
}

// R4 · a `forall|j| #[trigger] T(j) ==> P(j)` in the CONTEXT is used only for a j at which the
// verifier already sees the term T(j). sorted() holds such facts with the trigger
// `right.view_map().dom().contains(j)`; nothing in this lemma's goal mentions that term at k,
// so the fact about k is never produced. An assert that mentions the term makes it fire.
proof fn r4_left(t: Rope, k: u64)
    requires
        t.sorted(),
        t is Join,
        k < t->split,
    ensures
        t.view_map().dom().contains(k) == t->left.view_map().dom().contains(k),
        t.view_map().dom().contains(k) ==> t.view_map()[k] == t->left.view_map()[k],
{
    // ? assert(t.view_map()[k] == t->left.view_map()[k]);
    assert(!t->right.view_map().dom().contains(k));  // ◀ R4
}

// R5 · `assert(m1 =~= m2);` changes the CONTEXT: the verifier compares the two maps key by key
// (same domain, same value at every key: extensionality), and afterwards m1 == m2 is known, so
// every fact about m2 holds for m1 too. Without it, the verifier treats m.remove(k) and m as
// two different maps even when they agree everywhere. (An `==` between maps written in an
// `assert` or an `ensures` is proved the same way.)
proof fn r5_ext(m: Map<u64, u64>, k: u64, p: spec_fn(Map<u64, u64>) -> bool)
    requires
        !m.dom().contains(k),
        p(m),
    ensures
        p(m.remove(k)),
{
    // ? assert(m.remove(k).dom().contains(k) == m.dom().contains(k));
    assert(m.remove(k) =~= m);  // ◀ R5
    // ? assert(m.remove(k) == m);
}

// ==== Part W ==================================================================================

impl Rope {
    // W1 · R2 + R4: look k up in a sorted Rope. Recurse into the side that can hold k
    //   (`decreases self`, R2). A proof block before the call makes the bound on the OTHER side
    //   fire at k (R4): going left by calling the lemma r4_left, going right by an assert. (The
    //   right-hand assert is not marked as a step: there the right map wins the union anyway (R3),
    //   and whether the verifier needs the assert varies with small edits elsewhere in the file.)
    fn get(&self, k: u64) -> (out: Option<u64>)
        requires
            self.sorted(),
        ensures
            out is Some <==> self.view_map().dom().contains(k),
            out is Some ==> out->0 == self.view_map()[k],
        decreases self,
    {
        match self {
            Rope::Tip { key, val } => {
                if *key == k { Some(*val) } else { None }
            },
            Rope::Join { left, split, right } => {
                if k < *split {
                    proof { r4_left(*self, k); }  // ◀ W1
                    left.get(k)
                } else {
                    proof { assert(!left.view_map().dom().contains(k)); }
                    right.get(k)
                }
            },
        }
    }

    // W2 · R3 + R4: change the value at a key that is already present, consuming the Rope and
    //   returning the new one. `match self` by value moves the Boxes out; `(*left).set(k, v)`
    //   unboxes, `Box::new(nl)` reboxes. Before recursing, say that the other side lacks k (R4):
    //   it gives the recursive call's requires and, through R3, the new view.
    fn set(self, k: u64, v: u64) -> (r: Rope)
        requires
            self.sorted(),
            self.view_map().dom().contains(k),
        ensures
            r.sorted(),
            r.view_map() == self.view_map().insert(k, v),
        decreases self,
    {
        match self {
            Rope::Tip { key, val } => {
                Rope::Tip { key, val: v }
            },
            Rope::Join { left, split, right } => {
                if k < split {
                    assert(!right.view_map().dom().contains(k));  // ◀ W2
                    let nl = (*left).set(k, v);
                    Rope::Join { left: Box::new(nl), split, right }
                } else {
                    assert(!left.view_map().dom().contains(k));  // ◀ W2
                    let nr = (*right).set(k, v);
                    Rope::Join { left, split, right: Box::new(nr) }
                }
            },
        }
    }
}

} // verus!
