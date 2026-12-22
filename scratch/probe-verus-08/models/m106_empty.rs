use vstd::prelude::*;
verus! {

pub struct S { pub w: int, pub pc: Seq<int> }

pub open spec fn count(pc: Seq<int>, x: int) -> nat
    decreases pc.len()
{
    if pc.len() == 0 { 0 } else { count(pc.drop_last(), x) + (if pc.last() == x { 1nat } else { 0nat }) }
}

pub open spec fn init(s: S) -> bool {
    s.w == 0 && s.pc.len() >= 1 && forall|i: int| 0 <= i < s.pc.len() ==> #[trigger] s.pc[i] == 0
}

pub open spec fn step(s: S, t: S, i: int) -> bool {
    0 <= i < s.pc.len() && {
        ||| s.pc[i] == 0 && s.w >= 0 && t == S { w: s.w + 1, pc: s.pc.update(i, 1) }
        ||| s.pc[i] == 1 && t == S { w: s.w - 1, pc: s.pc.update(i, 0) }
        ||| s.pc[i] == 0 && s.w == 0 && t == S { w: -1, pc: s.pc.update(i, 2) }
        ||| s.pc[i] == 2 && t == S { w: 0, pc: s.pc.update(i, 0) }
    }
}

pub open spec fn inv(s: S) -> bool {
    &&& forall|i: int| 0 <= i < s.pc.len() ==> 0 <= #[trigger] s.pc[i] <= 2
    &&& s.w >= -1
    &&& s.w == -1 ==> count(s.pc, 2) == 1 && count(s.pc, 1) == 0
    &&& s.w >= 0 ==> s.w == count(s.pc, 1) && count(s.pc, 2) == 0
}

proof fn inv_init(s: S) requires init(s) ensures inv(s) {}

proof fn inv_step(s: S, t: S, i: int) requires inv(s), step(s, t, i) ensures inv(t) {}

proof fn exclusion(s: S, i: int, j: int)
    requires inv(s), 0 <= i < s.pc.len(), 0 <= j < s.pc.len(), s.pc[i] == 2, j != i,
    ensures s.pc[j] == 0,
{}

} // verus!
