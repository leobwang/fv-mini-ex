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

proof fn lemma_count_update(pc: Seq<int>, i: int, y: int, x: int)
    requires 0 <= i < pc.len(),
    ensures count(pc.update(i, y), x) == count(pc, x) - (if pc[i] == x { 1int } else { 0int }) + (if y == x { 1int } else { 0int }),
    decreases pc.len(),
{
    if i == pc.len() - 1 {
        assert(pc.update(i, y).drop_last() =~= pc.drop_last());
    } else {
        assert(pc.update(i, y).drop_last() =~= pc.drop_last().update(i, y));
        lemma_count_update(pc.drop_last(), i, y, x);
    }
}

proof fn lemma_count_none(pc: Seq<int>, x: int)
    requires forall|i: int| 0 <= i < pc.len() ==> #[trigger] pc[i] != x,
    ensures count(pc, x) == 0,
    decreases pc.len(),
{
    if pc.len() > 0 {
        assert forall|i: int| 0 <= i < pc.len() - 1 implies #[trigger] pc.drop_last()[i] != x by { assert(pc[i] != x); }
        assert(pc[pc.len() - 1] != x);
        lemma_count_none(pc.drop_last(), x);
    }
}

proof fn lemma_count_pos(pc: Seq<int>, i: int, x: int)
    requires 0 <= i < pc.len(), pc[i] == x,
    ensures count(pc, x) >= 1,
{
    lemma_count_update(pc, i, x + 1, x);
}

proof fn lemma_count_two(pc: Seq<int>, i: int, j: int, x: int)
    requires 0 <= i < pc.len(), 0 <= j < pc.len(), i != j, pc[i] == x, pc[j] == x,
    ensures count(pc, x) >= 2,
{
    lemma_count_update(pc, i, x + 1, x);
    lemma_count_pos(pc.update(i, x + 1), j, x);
}

proof fn inv_init(s: S) requires init(s) ensures inv(s) {
    lemma_count_none(s.pc, 1);
    lemma_count_none(s.pc, 2);
}

proof fn inv_step(s: S, t: S, i: int) requires inv(s), step(s, t, i) ensures inv(t) {
    let y = t.pc[i];
    lemma_count_update(s.pc, i, y, 1);
    lemma_count_update(s.pc, i, y, 2);
    if s.pc[i] == 2 { lemma_count_pos(s.pc, i, 2); }
    if s.pc[i] == 1 { lemma_count_pos(s.pc, i, 1); }
}

proof fn exclusion(s: S, i: int, j: int)
    requires inv(s), 0 <= i < s.pc.len(), 0 <= j < s.pc.len(), s.pc[i] == 2, j != i,
    ensures s.pc[j] == 0,
{
    lemma_count_pos(s.pc, i, 2);
    if s.pc[j] == 1 { lemma_count_pos(s.pc, j, 1); }
    if s.pc[j] == 2 { lemma_count_two(s.pc, i, j, 2); }
}

} // verus!

verus! {
proof fn nonvacuous() {
    let s = S { w: 0, pc: seq![0int, 0int] };
    assert(init(s));
    let t = S { w: 1, pc: s.pc.update(0, 1) };
    assert(step(s, t, 0));
    assert(false);
}
}
