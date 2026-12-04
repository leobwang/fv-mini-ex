/* Guide for H107 (Paged KV-cache block manager).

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
  - From a terminal: `tools/check-file verus/hard/16_ml_llm_systems/H107_paged_kv_cache_manager/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H107` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it, or run
    tools/check-file on a copy of it outside the problem folder.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cloakroom: its hooks stand in
for physical ids, its tickets for the entries that use them, the ghost map `whose` for an owner
map; bus routes: riders stand in for a length that is rounded up to whole groups).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, spec fn, proof fn, if/else,
while loops with invariants and decreases), M192 (a Ghost<Set<nat>> field updated in a proof
block, an explicit struct invariant on &mut self, `contains` witnesses, choose, assert forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// buses(n) = how many buses of 10 seats n riders need (n / 10 rounded up).
spec fn buses(n: int) -> int { (n + 9) / 10 }

// A cloakroom with hooks 0 .. 7. Tickets 0 .. cnt - 1 are out, and hook[t] is the hook that
// ticket t's coat hangs on (hook has 8 entries; only those below cnt mean anything). spare lists
// the empty hooks. whose is ghost state: for each hook in use, the ticket whose coat is on it.
struct Cloak {
    hook: Vec<u32>,
    cnt: u32,
    spare: Vec<u32>,
    whose: Ghost<Map<nat, nat>>,
}

impl Cloak {
    spec fn out(&self, t: int) -> bool {
        0 <= t < self.cnt
    }

    // Every ticket out has its hook recorded in whose, pointing back at the ticket.
    spec fn tagged(&self) -> bool {
        &&& self.hook.len() == 8
        &&& self.cnt <= 8
        &&& forall|t: int| self.out(t) ==> self.whose@.contains_key(self.hook[t] as nat) && self.whose@[self.hook[t] as nat] == t
    }

    // tagged, and the spare list has no repeats and no hook in use.
    spec fn ok(&self) -> bool {
        &&& self.tagged()
        &&& self.spare@.no_duplicates()
        &&& forall|j: int| 0 <= j < self.spare.len() ==> !self.whose@.contains_key(self.spare[j] as nat)
    }
}

// ==== Part R ==================================================================================

// R1 · a ghost map `m` that is the inverse of a sequence `v` (two-way agreement) changes the
// CONTEXT: forward agreement (`m[v[t]] == t` for every t) says that no two entries of v are
// equal, with no proof text, since an entry has one value in m. Backward agreement (`m[h]` is an
// index of v that holds h) supplies the witness of `exists t. v[t] == h`, also with no proof text:
// its terms `v[m[h]]` are the witness.
proof fn r1_inverse(v: Seq<u32>, m: Map<nat, nat>)
    requires
        forall|t: int| 0 <= t < v.len() ==> m.contains_key(v[t] as nat) && m[v[t] as nat] == t,  // ◀ R1
        forall|h: nat| m.contains_key(h) ==> m[h] < v.len() && v[m[h] as int] == h,  // ◀ R1
    ensures
        forall|t1: int, t2: int| 0 <= t1 < v.len() && 0 <= t2 < v.len() && v[t1] == v[t2] ==> t1 == t2,
        forall|h: nat| m.contains_key(h) ==> exists|t: int| 0 <= t < v.len() && v[t] == h,
{
}

// R2 · Map lookups after `m.insert(k, v)` and `m.remove(k)` change the CONTEXT with no step, given
// how the key compares: at k itself the new value (or no entry), at any key k2 != k the old entry.
// Without the fact k2 != k neither is known (k2 might be k). Values can be tuples: `.0`, `.1`.
proof fn r2_map(m: Map<nat, (nat, nat)>, k: nat, k2: nat, v: (nat, nat))
    requires
        k2 != k,  // ◀ R2
        m.contains_key(k2),
    ensures
        m.insert(k, v)[k2] == m[k2],
        m.remove(k).contains_key(k2),
{
    // ? assert(m.insert(k, v)[k].1 == v.1);
    // ? assert(!m.remove(k).contains_key(k));
}

// R3 · rounding up by a LITERAL is linear arithmetic: `(n + 9) / 10` needs no lemma, because
// division by a literal is known exactly. What it does need is the case: one more rider needs no
// new bus exactly when n % 10 != 0.
proof fn r3_round(n: int)
    requires
        0 <= n,
        n % 10 != 0,  // ◀ R3
    ensures
        buses(n + 1) == buses(n),
{
    // ? assert(n > 0 ==> 10 * (buses(n) - 1) < n);
    // ? assert(buses(10 * (buses(n) - 1)) == buses(n) - 1);
    // ? assert(n % 10 == 0 ==> buses(n + 1) == buses(n) + 1);
}

// R4 · a two-state lemma: a proof fn about two values of a struct, `pre` and `post`, with the
// change between them in its `requires`. When the invariant of `post` quantifies over a spec fn of
// post (`post.out(t)`), pre's invariant does NOT fire on it: pre's forall fires on `pre.out(..)`
// terms only. A bridging `assert forall|t| post.out(t) implies pre.out(t) by { }` changes the
// CONTEXT: it puts the pre terms next to the post ones.
impl Cloak {
    proof fn r4_bridge(pre: Cloak, post: Cloak)
        requires
            pre.tagged(),
            pre.cnt > 0,
            post.cnt == pre.cnt - 1,
            post.hook == pre.hook,
            post.whose == pre.whose,
        ensures
            post.tagged(),
    {
        // ? assert(post.tagged());
        assert forall|t: int| post.out(t) implies pre.out(t) by { }  // ◀ R4
    }
}

// R5 · `let ghost pre = *self;` names the whole struct before a change. After the change,
// `proof { Self::lemma(pre, *self); }` calls a two-state lemma: its `requires` are goals about pre
// and the current *self, and its `ensures` become CONTEXT about *self. Each lemma is checked on
// its own, so the exec fn keeps a small context (and a small resource use).
impl Cloak {
    fn r5_drop_last(&mut self)
        requires
            old(self).tagged(),
            old(self).cnt > 0,
        ensures
            final(self).tagged(),
            final(self).cnt == old(self).cnt - 1,
            final(self).hook == old(self).hook,
    {
        let ghost pre = *self;
        self.cnt = self.cnt - 1;
        // ? assert(pre.tagged());
        // ? assert(self.tagged());
        proof { Self::r4_bridge(pre, *self); }  // ◀ R5
    }
}

// R6 · a loop that calls a `&mut self` step keeps the struct invariant as a loop invariant. It
// changes the GOAL LIST: the call's `requires` is a goal at every pass, and only the invariant
// says anything about *self there. The step's `ensures` give the invariant back for the next pass.
impl Cloak {
    fn r6_drop_all(&mut self)
        requires
            old(self).tagged(),
        ensures
            final(self).tagged(),
            final(self).cnt == 0,
    {
        while self.cnt > 0
            invariant
                self.tagged(),  // ◀ R6
            decreases self.cnt,
        {
            self.r5_drop_last();
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R4 + R5: hang a coat on the last spare hook h, as ticket cnt. Pop h, write it at
// hook[cnt], record whose[h] = cnt in the ghost map, count the ticket, then a two-state lemma.
// Its bridge: every ticket out in post, other than the new one, was out in pre with the same hook.
// h was spare, so not in use: by R2, every older ticket's entry in whose is unchanged.
impl Cloak {
    proof fn w1_lemma(pre: Cloak, post: Cloak, h: u32)
        requires
            pre.ok(),
            pre.cnt < 8,
            pre.spare.len() > 0,
            h == pre.spare@.last(),
            post.spare@ == pre.spare@.drop_last(),
            post.hook@ == pre.hook@.update(pre.cnt as int, h),
            post.cnt == pre.cnt + 1,
            post.whose@ == pre.whose@.insert(h as nat, pre.cnt as nat),
        ensures
            post.ok(),
    {
        assert forall|t: int| post.out(t) && t != pre.cnt implies pre.out(t) && post.hook[t] == pre.hook[t] by { }  // ◀ W1
    }

    fn w1_hang(&mut self) -> (t: u32)
        requires
            old(self).ok(),
            old(self).cnt < 8,
            old(self).spare.len() > 0,
        ensures
            final(self).ok(),
            final(self).cnt == old(self).cnt + 1,
            t == old(self).cnt,
    {
        let ghost pre = *self;
        let h = self.spare.pop().unwrap();
        let t = self.cnt;
        self.hook.set(t as usize, h);
        proof { self.whose@ = self.whose@.insert(h as nat, t as nat); }  // ◀ W1
        self.cnt = t + 1;
        proof { Self::w1_lemma(pre, *self, h); }  // ◀ W1
        t
    }
}

// W2 · R3 + R6: three bus routes with n[r] riders each. One step sends off the last bus of
// route r (n[r] drops to 10 * (buses(n[r]) - 1), the riders of the full buses before it); the loop
// repeats it until route r is empty. The loop's frame invariant says the other routes are as
// they were at the start (`old(n)`); the step's own `ensures` carries that over each pass.
fn w2_step(n: &mut Vec<u32>, r: usize)
    requires
        old(n).len() == 3,
        r < 3,
        old(n)[r as int] > 0,
    ensures
        final(n).len() == 3,
        final(n)[r as int] == 10 * (buses(old(n)[r as int] as int) - 1),
        forall|q: int| 0 <= q < 3 && q != r ==> final(n)[q] == old(n)[q],
{
    let k = n[r] / 10 + if n[r] % 10 == 0 { 0 } else { 1 };
    n.set(r, (k - 1) * 10);
}

fn w2_empty_route(n: &mut Vec<u32>, r: usize)
    requires
        old(n).len() == 3,
        r < 3,
    ensures
        final(n)[r as int] == 0,
        forall|q: int| 0 <= q < 3 && q != r ==> final(n)[q] == old(n)[q],
{
    while n[r] > 0
        invariant
            n.len() == 3,
            r < 3,
            forall|q: int| 0 <= q < 3 && q != r ==> n[q] == old(n)[q],  // ◀ W2
        decreases n[r as int],
    {
        w2_step(n, r);
    }
}

} // verus!
