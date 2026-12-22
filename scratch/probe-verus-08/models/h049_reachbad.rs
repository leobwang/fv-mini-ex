use vstd::prelude::*;
verus! {

pub struct T { pub next: nat, pub serving: nat, pub pc: Seq<int>, pub my: Seq<nat>, pub taken: Seq<int>, pub entered: Seq<int> }

pub open spec fn init(s: T) -> bool {
    &&& s.next == 0 && s.serving == 0 && s.pc.len() >= 1 && s.my.len() == s.pc.len()
    &&& forall|i: int| 0 <= i < s.pc.len() ==> #[trigger] s.pc[i] == 0
    &&& s.taken == Seq::<int>::empty() && s.entered == Seq::<int>::empty()
}

pub open spec fn take(s: T, t: T, i: int) -> bool {
    s.pc[i] == 0 && t == T { next: s.next + 1, pc: s.pc.update(i, 1), my: s.my.update(i, s.next), taken: s.taken.push(i), ..s }
}
pub open spec fn enter(s: T, t: T, i: int) -> bool {
    s.pc[i] == 1 && s.my[i] == s.serving && t == T { pc: s.pc.update(i, 2), entered: s.entered.push(i), ..s }
}
pub open spec fn leave(s: T, t: T, i: int) -> bool {
    s.pc[i] == 2 && t == T { pc: s.pc.update(i, 0), serving: s.serving + 1, ..s }
}
pub open spec fn step(s: T, t: T, i: int) -> bool {
    0 <= i < s.pc.len() && (take(s, t, i) || enter(s, t, i) || leave(s, t, i))
}

pub open spec fn inv(s: T) -> bool {
    &&& s.my.len() == s.pc.len()
    &&& s.taken.len() == s.next
    &&& s.serving <= s.next
    &&& s.serving <= s.entered.len() <= s.serving + 1
    &&& s.entered.len() <= s.next
    &&& forall|i: int| 0 <= i < s.pc.len() ==> 0 <= #[trigger] s.pc[i] <= 2
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] >= 1 ==>
            s.serving <= s.my[i] < s.next && s.taken[s.my[i] as int] == i
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] == 2 ==>
            s.my[i] == s.serving && s.entered.len() == s.serving + 1
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] == 1 ==> s.my[i] >= s.entered.len()
    &&& s.entered == s.taken.subrange(0, s.entered.len() as int)
}

proof fn inv_init(s: T) requires init(s) ensures inv(s) { assert(s.entered =~= s.taken.subrange(0, 0)); }
proof fn inv_step(s: T, t: T, i: int) requires inv(s), step(s, t, i) ensures inv(t) { assert(t.entered =~= t.taken.subrange(0, t.entered.len() as int)); }
proof fn mutex(s: T, i: int, j: int)
    requires inv(s), 0 <= i < s.pc.len(), 0 <= j < s.pc.len(), s.pc[i] == 2, s.pc[j] == 2
    ensures i == j {}
proof fn fifo(s: T) requires inv(s) ensures s.entered == s.taken.subrange(0, s.entered.len() as int) {}

} // verus!

verus! {
proof fn nonvacuous() {
    let s = T { next: 0, serving: 0, pc: seq![0int, 0int], my: seq![0nat, 0nat], taken: Seq::empty(), entered: Seq::empty() };
    assert(init(s));
    let t = T { next: 1, pc: s.pc.update(0, 1), my: s.my.update(0, 0), taken: s.taken.push(0), ..s };
    assert(step(s, t, 0));
    assert(false);
}
}
