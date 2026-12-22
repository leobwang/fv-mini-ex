use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, AtomicU32, AtomicBool, atomic_with_ghost};
verus! {
::vstd::prelude::struct_with_invariants!{
    pub struct Bump { pub off: AtomicU64<_, (), _>, pub phase: Ghost<int> }
    pub open spec fn wf(&self) -> bool {
        predicate { 0 <= self.phase@ < 8 }
        invariant on off with (phase) is (v: u64, g: ()) { v as int % 8 == phase@ }
    }
}
fn current(b: &Bump) -> (r: u64)
    requires b.wf(),
    ensures r as int % 8 == b.phase@,
{ atomic_with_ghost!(&b.off => load(); ghost g => { }) }

::vstd::prelude::struct_with_invariants!{
    pub struct M { pub a: AtomicU32<_, Ghost<int>, _>, pub f: AtomicBool<_, Ghost<int>, _> }
    pub open spec fn wf(&self) -> bool {
        invariant on a is (v: u32, g: Ghost<int>) { v == g@ && v <= 100 }
        invariant on f is (v: bool, g: Ghost<int>) { v == (g@ == 1) }
    }
}
fn ops(m: &M) requires m.wf() {
    let r = atomic_with_ghost!(&m.a => load(); returning res; ghost g => { assert(res == g@); });
    assert(r <= 100);
    atomic_with_ghost!(&m.a => store(7); update prev -> next; ghost g => { assert(next == 7); g = Ghost(next as int); });
    let s = atomic_with_ghost!(&m.a => swap(9); update prev -> next; returning res; ghost g => { assert(res == prev); g = Ghost(9int); });
    assert(s <= 100);
    let c = atomic_with_ghost!(&m.a => compare_exchange(9, 10); update prev -> next; returning res; ghost g => {
        if res is Ok { assert(prev == 9 && next == 10); g = Ghost(10int); } else { assert(prev == next && prev != 9); } });
    assert(c matches Ok(v) ==> v == 9);
    let w = atomic_with_ghost!(&m.a => compare_exchange_weak(9, 10); update prev -> next; ghost g => { g = Ghost(next as int); });
    let _ = atomic_with_ghost!(&m.a => fetch_max(50); update prev -> next; ghost g => { g = Ghost(next as int); });
    let _ = atomic_with_ghost!(&m.a => fetch_min(50); update prev -> next; ghost g => { g = Ghost(next as int); });
    let _ = atomic_with_ghost!(&m.a => fetch_and(0); update prev -> next; ghost g => {
        assert(prev & 0u32 == 0u32) by (bit_vector); g = Ghost(next as int); });
    atomic_with_ghost!(&m.a => no_op(); update prev -> next; ghost g => { assert(prev == next); });
    let b = atomic_with_ghost!(&m.f => compare_exchange(false, true); update prev -> next; returning res; ghost g => {
        if res is Ok { assert(g@ != 1); g = Ghost(1int); } });
    atomic_with_ghost!(&m.f => store(false); ghost g => { g = Ghost(0int); });
}
::vstd::prelude::struct_with_invariants!{
    pub struct W { pub a: AtomicU64<_, Ghost<int>, _> }
    pub open spec fn wf(&self) -> bool { invariant on a is (v: u64, g: Ghost<int>) { v == g@ } }
}
fn ops2(m: &W) requires m.wf() {
    let _ = atomic_with_ghost!(&m.a => fetch_add_wrapping(4); update prev -> next; ghost g => { g = Ghost(prev as int + 4); });
    let _ = atomic_with_ghost!(&m.a => fetch_sub_wrapping(4); update prev -> next; ghost g => { g = Ghost(next as int); });
    let _ = atomic_with_ghost!(&m.a => fetch_or(4); update prev -> next; ghost g => { g = Ghost(next as int); });
    let _ = atomic_with_ghost!(&m.a => fetch_xor(4); update prev -> next; ghost g => { g = Ghost(next as int); });
    let _ = atomic_with_ghost!(&m.a => fetch_nand(4); update prev -> next; ghost g => { g = Ghost(next as int); });
}
fn build() {
    let m = M { a: AtomicU32::new(Ghost(()), 0, Tracked(Ghost(0int))), f: AtomicBool::new(Ghost(()), false, Tracked(Ghost(0int))) };
    ops(&m);
    let b = Bump { off: AtomicU64::new(Ghost(Ghost(3int)), 3, Tracked(())), phase: Ghost(3int) };
    let r = current(&b);
    assert(r as int % 8 == 3);
}
}
