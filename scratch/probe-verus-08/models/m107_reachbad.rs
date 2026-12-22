use vstd::prelude::*;
verus! {

pub struct S { pub count: nat, pub sense: bool, pub ls: Seq<bool>, pub pc: Seq<int>, pub ep: nat, pub phase: Seq<nat> }

pub open spec fn differ(ls: Seq<bool>, b: bool) -> nat
    decreases ls.len()
{
    if ls.len() == 0 { 0 } else { differ(ls.drop_last(), b) + (if ls.last() != b { 1nat } else { 0nat }) }
}

pub open spec fn init(s: S) -> bool {
    &&& s.ls.len() >= 1 && s.pc.len() == s.ls.len() && s.phase.len() == s.ls.len()
    &&& s.count == 0 && s.ep == 0
    &&& forall|i: int| 0 <= i < s.ls.len() ==> #[trigger] s.ls[i] == s.sense
    &&& forall|i: int| 0 <= i < s.ls.len() ==> #[trigger] s.pc[i] == 0
    &&& forall|i: int| 0 <= i < s.ls.len() ==> #[trigger] s.phase[i] == 0
}

pub open spec fn arrive(s: S, t: S, i: int) -> bool {
    let ls1 = s.ls.update(i, !s.ls[i]);
    let ph1 = s.phase.update(i, s.phase[i] + 1);
    s.pc[i] == 0 && if s.count == s.ls.len() - 1 {
        t == S { count: 0, sense: !s.ls[i], ls: ls1, pc: s.pc, ep: s.ep + 1, phase: ph1 }
    } else {
        t == S { count: s.count + 1, sense: s.sense, ls: ls1, pc: s.pc.update(i, 1), ep: s.ep, phase: ph1 }
    }
}

pub open spec fn leave(s: S, t: S, i: int) -> bool {
    s.pc[i] == 1 && s.sense == s.ls[i] && t == S { pc: s.pc.update(i, 0), ..s }
}

pub open spec fn step(s: S, t: S, i: int) -> bool {
    0 <= i < s.ls.len() && (arrive(s, t, i) || leave(s, t, i))
}

pub open spec fn inv(s: S) -> bool {
    &&& s.ls.len() >= 1 && s.pc.len() == s.ls.len() && s.phase.len() == s.ls.len()
    &&& s.count == differ(s.ls, s.sense)
    &&& s.count < s.ls.len()
    &&& forall|i: int| 0 <= i < s.ls.len() ==> (#[trigger] s.pc[i] == 0 || s.pc[i] == 1)
    &&& forall|i: int| 0 <= i < s.ls.len() && #[trigger] s.pc[i] == 0 ==> s.ls[i] == s.sense
    &&& forall|i: int| 0 <= i < s.ls.len() ==> #[trigger] s.phase[i] == s.ep + (if s.ls[i] != s.sense { 1int } else { 0int })
}

proof fn lemma_update(ls: Seq<bool>, i: int, y: bool, b: bool)
    requires 0 <= i < ls.len(),
    ensures differ(ls.update(i, y), b) == differ(ls, b) - (if ls[i] != b { 1int } else { 0int }) + (if y != b { 1int } else { 0int }),
    decreases ls.len(),
{
    if i == ls.len() - 1 {
        assert(ls.update(i, y).drop_last() =~= ls.drop_last());
    } else {
        assert(ls.update(i, y).drop_last() =~= ls.drop_last().update(i, y));
        lemma_update(ls.drop_last(), i, y, b);
    }
}

proof fn lemma_none(ls: Seq<bool>, b: bool)
    requires forall|i: int| 0 <= i < ls.len() ==> #[trigger] ls[i] == b,
    ensures differ(ls, b) == 0,
    decreases ls.len(),
{
    if ls.len() > 0 {
        assert(ls[ls.len() - 1] == b);
        assert forall|i: int| 0 <= i < ls.len() - 1 implies #[trigger] ls.drop_last()[i] == b by { assert(ls[i] == b); }
        lemma_none(ls.drop_last(), b);
    }
}

proof fn lemma_split(ls: Seq<bool>, b: bool)
    ensures differ(ls, b) + differ(ls, !b) == ls.len(),
    decreases ls.len(),
{
    if ls.len() > 0 { lemma_split(ls.drop_last(), b); }
}

proof fn lemma_all(ls: Seq<bool>, b: bool)
    requires differ(ls, b) == ls.len(),
    ensures forall|i: int| 0 <= i < ls.len() ==> #[trigger] ls[i] != b,
{
    assert forall|i: int| 0 <= i < ls.len() implies #[trigger] ls[i] != b by {
        if ls[i] == b {
            lemma_update(ls, i, !b, b);
            lemma_split(ls.update(i, !b), b);
        }
    }
}

proof fn inv_init(s: S) requires init(s) ensures inv(s) {
    lemma_none(s.ls, s.sense);
}

proof fn inv_step(s: S, t: S, i: int) requires inv(s), step(s, t, i) ensures inv(t) {
    if s.pc[i] == 0 {
        let ls1 = s.ls.update(i, !s.ls[i]);
        lemma_update(s.ls, i, !s.ls[i], s.sense);
        lemma_split(ls1, s.sense);
        if s.count == s.ls.len() - 1 {
            lemma_all(ls1, s.sense);
        }
    }
}

proof fn no_early_exit(s: S, i: int)
    requires inv(s), 0 <= i < s.ls.len(), s.pc[i] == 1, s.sense == s.ls[i],
    ensures forall|j: int| 0 <= j < s.ls.len() ==> #[trigger] s.phase[j] >= s.phase[i],
{
}

} // verus!

verus! {
proof fn nonvacuous() {
    let s = S { count: 0, sense: false, ls: seq![false, false], pc: seq![0int, 0int], ep: 0, phase: seq![0nat, 0nat] };
    assert(init(s));
    let t = S { count: 1, ls: s.ls.update(0, true), pc: s.pc.update(0, 1), phase: s.phase.update(0, 1), ..s };
    assert(step(s, t, 0));
    assert(false);
}
}
