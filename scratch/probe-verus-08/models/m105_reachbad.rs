use vstd::prelude::*;
verus! {

pub struct S { pub flag: Seq<bool>, pub turn: int, pub pc: Seq<int> }

pub open spec fn init(s: S) -> bool {
    s.flag == seq![false, false] && (s.turn == 0 || s.turn == 1) && s.pc == seq![0int, 0int]
}

pub open spec fn step(s: S, t: S, i: int) -> bool {
    (i == 0 || i == 1) && {
        ||| s.pc[i] == 0 && t == S { flag: s.flag.update(i, true), pc: s.pc.update(i, 1), ..s }
        ||| s.pc[i] == 1 && t == S { turn: 1 - i, pc: s.pc.update(i, 2), ..s }
        ||| s.pc[i] == 2 && (!s.flag[1 - i] || s.turn == i) && t == S { pc: s.pc.update(i, 3), ..s }
        ||| s.pc[i] == 3 && t == S { flag: s.flag.update(i, false), pc: s.pc.update(i, 0), ..s }
    }
}

pub open spec fn inv(s: S) -> bool {
    &&& s.flag.len() == 2 && s.pc.len() == 2
    &&& s.turn == 0 || s.turn == 1
    &&& forall|i: int| 0 <= i < 2 ==> 0 <= #[trigger] s.pc[i] <= 3 && (s.flag[i] <==> s.pc[i] != 0)
    &&& forall|i: int| 0 <= i < 2 && #[trigger] s.pc[i] == 3 && s.pc[1 - i] >= 2 ==> s.turn == i
}

proof fn inv_init(s: S) requires init(s) ensures inv(s) {}
proof fn inv_step(s: S, t: S, i: int) requires inv(s), step(s, t, i) ensures inv(t) {}
proof fn mutex(s: S) requires inv(s) ensures !(s.pc[0] == 3 && s.pc[1] == 3) {}

} // verus!

verus! {
proof fn nonvacuous() {
    let s = S { flag: seq![false, false], turn: 0, pc: seq![0int, 0int] };
    assert(init(s));
    let t = S { flag: s.flag.update(0, true), pc: s.pc.update(0, 1), ..s };
    assert(step(s, t, 0));
    assert(false);
}
}
