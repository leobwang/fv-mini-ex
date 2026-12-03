/* Guide for M049 (Stack with a Seq view).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M049_stack_view/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M049` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stack, no single-Vec view).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, v.push, spec fn, structs and
impl blocks).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Money is an amount in dollars and cents. Its abstract value (its view) is the amount in cents,
// a nat: two Money values with the same view are the same amount.
struct Money {
    dollars: u32,
    cents: u32,
}

impl View for Money {
    type V = nat;

    closed spec fn view(&self) -> nat {
        (100 * self.dollars + self.cents) as nat
    }
}

// Split keeps one sequence in two Vecs: the view is front@ followed by back@ (`+` concatenates
// two Seqs). The last element of the view is the last of back, or of front when back is empty.
struct Split {
    front: Vec<u32>,
    back: Vec<u32>,
}

impl View for Split {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        self.front@ + self.back@
    }
}

// ==== Part R ==================================================================================

// R1 · `impl View for T { type V = …; closed spec fn view(&self) -> V { … } }` changes the
// CONTEXT: `m@` is shorthand for `m.view()`, and inside the module that declares it, the body of a
// `closed` view is known, so a contract stated on `m@` is a fact about m's fields. (Outside the
// module, `closed` hides the body: clients see only the contracts.) Changing a field changes the
// view accordingly.
fn r1_view(d: u32) -> (m: Money)
    ensures
        m@ == 100 * d + 5,
{
    let mut m = Money { dollars: d, cents: 0 };
    // ? assert(m@ == 100 * d);
    m.cents = 5;  // ◀ R1
    m
}

// R2 · a `&mut self` method changes the GOAL LIST: its `ensures` relate the value at the end,
// `final(self)`, to the value at the start, `old(self)`; its `requires` speak about `old(self)`.
// In the body, `self` is the current value: assigning a field (or calling a `&mut` method on a
// field, such as a Vec's push) changes it.
impl Money {
    fn r2_add_dollar(&mut self)
        requires
            old(self).dollars < 1000,  // ◀ R2
        ensures
            final(self)@ == old(self)@ + 100,
    {
        // ? assert(self@ == old(self)@);
        self.dollars = self.dollars + 1;  // ◀ R2
        // ? assert(self@ == old(self)@ + 100);
    }
}

// R3 · `Option<T>` in a contract: `r is None` and `r is Some` test which variant r is, and
// `r == Some(x)` says it is Some with the value x. Each `ensures` clause `P ==> …` is a goal for
// the paths where P holds, so the None path must be taken exactly when P says.
fn r3_checked_sub(a: u32, b: u32) -> (r: Option<u32>)
    ensures
        a < b ==> r is None,
        a >= b ==> r == Some((a - b) as u32),
{
    // ? let bad: u32 = a - b;
    if a < b {
        // ? return Some(0);
        return None;  // ◀ R3
    }
    Some(a - b)
}

// R4 · `v.pop()` changes the CONTEXT with Vec's own contract: on a non-empty v it returns
// Some(old(v)@.last()) and leaves v@ == old(v)@.drop_last(); on an empty v it returns None and
// leaves v unchanged. (`s.last()` is s[s.len() - 1]; `s.drop_last()` is s without it.)
fn r4_pop_twice(v: &mut Vec<u32>)
    requires
        old(v).len() >= 2,
    ensures
        final(v)@ == old(v)@.drop_last().drop_last(),
{
    let top = v.pop();  // ◀ R4
    // ? assert(top == Some(old(v)@.last()));
    // ? assert(v@ == old(v)@.drop_last());
    v.pop();  // ◀ R4
}

// R5 · reading the last element, `v[v.len() - 1]`, adds two GOALS: `v.len() - 1` must not underflow
// (usize), and the index must be below v.len() (the precondition of `[]`). Both need v.len() > 0,
// from a `requires` or an `if` guard. The value read is v@.last().
fn r5_last(v: &Vec<u32>) -> (r: u32)
    requires
        v.len() > 0,  // ◀ R5
    ensures
        r == v@.last(),
{
    // ? assert(v@.last() == v[v.len() - 1]);
    v[v.len() - 1]
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: push two values onto a Split. The view is front@ + back@, so pushing onto back
// pushes onto the view. `s1 =~= s2` is extensional equality: same length and the same element at
// every index. An `==` between two Seqs in an `ensures` or `assert` is checked that way
// automatically, so no `=~=` has to be written here.
impl Split {
    fn w1_push_pair(&mut self, x: u32, y: u32)
        ensures
            final(self)@ == old(self)@.push(x).push(y),
    {
        self.back.push(x);  // ◀ W1
        // ? assert(self@ == old(self)@.push(x));
        // ? self.front.push(y);
        self.back.push(y);  // ◀ W1
    }

    // W2 · R4 + R3 + R2: remove the last element of the view. When back is empty, the last
    // element is front's, so pop front instead (an early return); otherwise pop back. Each pop's
    // Option is passed on as it is.
    fn w2_pop_last(&mut self) -> (r: Option<u32>)
        ensures
            r is None <==> old(self)@.len() == 0,
            r is None ==> final(self)@ == old(self)@,
            r is Some ==> r == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last(),
    {
        if self.back.len() == 0 {
            return self.front.pop();  // ◀ W2
        }
        self.back.pop()
    }

    // W3 · R3 + R5: the first element of the view, if any, without changing anything. It is
    // front[0] when front is non-empty, else back[0] when back is non-empty, else None. Each
    // `[0]` sits behind a guard that makes the index valid.
    fn w3_first(&self) -> (r: Option<u32>)
        ensures
            r is None <==> self@.len() == 0,
            self@.len() > 0 ==> r == Some(self@[0]),
    {
        if self.front.len() > 0 {
            // ? assert(self@[0] == self.front[0]);
            return Some(self.front[0]);  // ◀ W3
        }
        if self.back.len() == 0 {
            return None;  // ◀ W3
        }
        Some(self.back[0])
    }
}

} // verus!
