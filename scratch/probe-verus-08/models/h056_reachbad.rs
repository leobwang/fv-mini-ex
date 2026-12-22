use vstd::prelude::*;
verus! {

pub struct S { pub num: Seq<nat>, pub pc: Seq<int>, pub passed: Seq<Set<int>> }

pub open spec fn lt(a: nat, i: int, b: nat, j: int) -> bool { a < b || (a == b && i < j) }
pub open spec fn max3(a: nat, b: nat, c: nat) -> nat {
    if a >= b && a >= c { a } else if b >= c { b } else { c }
}

pub open spec fn init(s: S) -> bool {
    &&& s.num == seq![0nat, 0, 0] && s.pc == seq![0int, 0, 0]
    &&& s.passed == seq![Set::<int>::empty(), Set::<int>::empty(), Set::<int>::empty()]
}
pub open spec fn doorway(s: S, t: S, i: int) -> bool {
    s.pc[i] == 0 && t == S {
        num: s.num.update(i, max3(s.num[0], s.num[1], s.num[2]) + 1),
        pc: s.pc.update(i, 1),
        passed: s.passed.update(i, Set::empty()),
    }
}
pub open spec fn check(s: S, t: S, i: int, j: int) -> bool {
    &&& s.pc[i] == 1 && 0 <= j < 3 && j != i && !s.passed[i].contains(j)
    &&& s.num[j] == 0 || lt(s.num[i], i, s.num[j], j)
    &&& t == S { passed: s.passed.update(i, s.passed[i].insert(j)), ..s }
}
pub open spec fn enter(s: S, t: S, i: int) -> bool {
    &&& s.pc[i] == 1
    &&& s.passed[i].contains((i + 1) % 3) && s.passed[i].contains((i + 2) % 3)
    &&& t == S { pc: s.pc.update(i, 2), ..s }
}
pub open spec fn leave(s: S, t: S, i: int) -> bool {
    s.pc[i] == 2 && t == S { num: s.num.update(i, 0), pc: s.pc.update(i, 0), ..s }
}
pub open spec fn step(s: S, t: S, i: int) -> bool {
    0 <= i < 3 && (doorway(s, t, i) || (exists|j: int| #[trigger] check(s, t, i, j)) || enter(s, t, i) || leave(s, t, i))
}
pub open spec fn safe(s: S) -> bool {
    forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 && i != j ==> !(#[trigger] s.pc[i] == 2 && #[trigger] s.pc[j] == 2)
}
pub open spec fn valid_trace(t: Seq<S>, who: Seq<int>) -> bool {
    &&& t.len() >= 1 && who.len() == t.len() - 1
    &&& init(t[0])
    &&& forall|k: int| 0 <= k < t.len() - 1 ==> #[trigger] step(t[k], t[k + 1], who[k])
}

pub open spec fn pair(s: S, i: int, j: int) -> bool {
    s.pc[i] >= 1 && s.passed[i].contains(j) && s.num[j] != 0 ==> lt(s.num[i], i, s.num[j], j)
}
pub open spec fn inv(s: S) -> bool {
    &&& s.num.len() == 3 && s.pc.len() == 3 && s.passed.len() == 3
    &&& forall|i: int| 0 <= i < 3 ==> 0 <= #[trigger] s.pc[i] <= 2 && (s.num[i] != 0 <==> s.pc[i] != 0)
    &&& forall|i: int, j: int| 0 <= i < 3 && #[trigger] s.passed[i].contains(j) ==> 0 <= j < 3 && j != i
    &&& forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 && i != j && s.pc[i] == 2 ==> #[trigger] s.passed[i].contains(j)
    &&& forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 && i != j ==> #[trigger] pair(s, i, j)
}

proof fn inv_init(s: S) requires init(s) ensures inv(s) {}
proof fn inv_step(s: S, t: S, i: int) requires inv(s), step(s, t, i) ensures inv(t) {
    assert forall|a: int, b: int| 0 <= a < 3 && 0 <= b < 3 && a != b implies #[trigger] pair(t, a, b) by {
        assert(pair(s, a, b));
    }
}
proof fn inv_safe(s: S) requires inv(s) ensures safe(s) {
    assert forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 && i != j implies !(#[trigger] s.pc[i] == 2 && #[trigger] s.pc[j] == 2) by {
        assert(pair(s, i, j) && pair(s, j, i));
        assert(s.pc[i] == 2 ==> s.passed[i].contains(j));
        assert(s.pc[j] == 2 ==> s.passed[j].contains(i));
    }
}
proof fn inv_trace(t: Seq<S>, who: Seq<int>, k: int)
    requires valid_trace(t, who), 0 <= k < t.len(),
    ensures inv(t[k]),
    decreases k,
{
    if k == 0 { inv_init(t[0]); } else {
        inv_trace(t, who, k - 1);
        assert(step(t[k - 1], t[k - 1 + 1], who[k - 1]));
        inv_step(t[k - 1], t[k], who[k - 1]);
    }
}
proof fn bakery_safe(t: Seq<S>, who: Seq<int>)
    requires valid_trace(t, who),
    ensures safe(t.last()),
{
    inv_trace(t, who, t.len() - 1);
    inv_safe(t.last());
}

} // verus!

verus! {
proof fn nonvacuous() {
    let s = S { num: seq![0nat, 0, 0], pc: seq![0int, 0, 0], passed: seq![Set::empty(), Set::empty(), Set::empty()] };
    assert(init(s));
    let t = S { num: s.num.update(0, 1), pc: s.pc.update(0, 1), passed: s.passed.update(0, Set::empty()) };
    assert(step(s, t, 0));
    assert(false);
}
}
