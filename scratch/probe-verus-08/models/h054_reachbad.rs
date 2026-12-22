use vstd::prelude::*;
verus! {

pub struct S {
    pub head: nat, pub tail: nat, pub buf: Seq<int>, pub produced: Seq<int>, pub consumed: Seq<int>,
    pub ppc: int, pub ph: nat, pub pval: int,
    pub cpc: int, pub ct: nat, pub cval: int,
}

pub open spec fn init(s: S) -> bool {
    &&& s.head == 0 && s.tail == 0 && s.buf.len() == 4
    &&& s.produced == Seq::<int>::empty() && s.consumed == Seq::<int>::empty()
    &&& s.ppc == 0 && s.ph == 0 && s.cpc == 0 && s.ct == 0
}

// ppc: 0 = about to read head, 1 = about to write the slot, 2 = about to publish
pub open spec fn p_read(s: S, t: S) -> bool {
    s.ppc == 0 && t == S { ph: s.head, ppc: if s.tail - s.head < 4 { 1 } else { 0 }, ..s }
}
pub open spec fn p_write(s: S, t: S, v: int) -> bool {
    s.ppc == 1 && t == S { buf: s.buf.update((s.tail % 4) as int, v), pval: v, ppc: 2, ..s }
}
pub open spec fn p_publish(s: S, t: S) -> bool {
    s.ppc == 2 && t == S { tail: s.tail + 1, produced: s.produced.push(s.pval), ppc: 0, ..s }
}
pub open spec fn c_read_tail(s: S, t: S) -> bool {
    s.cpc == 0 && t == S { ct: s.tail, cpc: if s.head < s.tail { 1 } else { 0 }, ..s }
}
pub open spec fn c_read(s: S, t: S) -> bool {
    s.cpc == 1 && t == S { cval: s.buf[(s.head % 4) as int], cpc: 2, ..s }
}
pub open spec fn c_publish(s: S, t: S) -> bool {
    s.cpc == 2 && t == S { head: s.head + 1, consumed: s.consumed.push(s.cval), cpc: 0, ..s }
}
pub open spec fn step(s: S, t: S, who: int) -> bool {
    ||| who == 0 && (p_read(s, t) || (exists|v: int| #[trigger] p_write(s, t, v)) || p_publish(s, t))
    ||| who == 1 && (c_read_tail(s, t) || c_read(s, t) || c_publish(s, t))
}

pub open spec fn safe(s: S) -> bool {
    &&& s.ppc == 1 && s.cpc == 1 ==> s.tail % 4 != s.head % 4
    &&& s.consumed == s.produced.subrange(0, s.consumed.len() as int)
}

pub open spec fn valid_trace(t: Seq<S>, who: Seq<int>) -> bool {
    &&& t.len() >= 1 && who.len() == t.len() - 1
    &&& init(t[0])
    &&& forall|k: int| 0 <= k < t.len() - 1 ==> #[trigger] step(t[k], t[k + 1], who[k])
}

pub open spec fn inv(s: S) -> bool {
    &&& s.buf.len() == 4
    &&& 0 <= s.ppc <= 2 && 0 <= s.cpc <= 2
    &&& s.ph <= s.head <= s.tail <= s.head + 4
    &&& s.head <= s.ct <= s.tail
    &&& s.ppc >= 1 ==> s.tail - s.ph < 4
    &&& s.cpc >= 1 ==> s.head < s.ct
    &&& s.produced.len() == s.tail && s.consumed.len() == s.head
    &&& forall|k: int| s.head <= k < s.tail ==> s.buf[k % 4] == #[trigger] s.produced[k]
    &&& s.ppc == 2 ==> s.buf[(s.tail % 4) as int] == s.pval
    &&& s.cpc == 2 ==> s.cval == s.produced[s.head as int]
    &&& s.consumed =~= s.produced.subrange(0, s.head as int)
}

proof fn inv_init(s: S) requires init(s) ensures inv(s) {}
proof fn inv_step(s: S, t: S, who: int) requires inv(s), step(s, t, who) ensures inv(t) {}
proof fn inv_safe(s: S) requires inv(s) ensures safe(s) {}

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

proof fn spsc_safe(t: Seq<S>, who: Seq<int>)
    requires valid_trace(t, who),
    ensures safe(t.last()),
{
    inv_trace(t, who, t.len() - 1);
    inv_safe(t.last());
}

} // verus!

verus! {
proof fn nonvacuous() {
    let s = S { head: 0, tail: 0, buf: seq![0int, 0, 0, 0], produced: Seq::empty(), consumed: Seq::empty(), ppc: 0, ph: 0, pval: 0, cpc: 0, ct: 0, cval: 0 };
    assert(init(s));
    let t = S { ph: 0, ppc: 1, ..s };
    assert(step(s, t, 0));
    assert(false);
}
}
