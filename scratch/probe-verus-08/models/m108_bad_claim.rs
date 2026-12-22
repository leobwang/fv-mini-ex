use vstd::prelude::*;
verus! {

pub enum L {
    Idle,
    Push { node: nat, v: int, seen: Option<nat> },
    PopSeen { h: nat },
    PopNext { h: nat, n: nat },
}

pub struct S { pub head: nat, pub mem: Map<nat, (int, nat)>, pub free: Set<nat>, pub abs: Seq<int>, pub loc: Seq<L> }

pub open spec fn list(mem: Map<nat, (int, nat)>, p: nat, s: Seq<int>) -> bool
    decreases s.len()
{
    if s.len() == 0 { p == 0 } else {
        p != 0 && mem.dom().contains(p) && mem[p].0 == s[0] && list(mem, mem[p].1, s.drop_first())
    }
}

pub open spec fn init(s: S) -> bool {
    s.loc == seq![L::Idle, L::Idle] && s.free == Set::<nat>::empty() && list(s.mem, s.head, s.abs)
}

pub open spec fn push_alloc(s: S, t: S, i: int, a: nat, v: int) -> bool {
    &&& s.loc[i] is Idle
    &&& a != 0 && (s.free.contains(a) || !s.mem.dom().contains(a))
    &&& t == S { mem: s.mem.insert(a, (v, 0)), free: s.free.remove(a), loc: s.loc.update(i, L::Push { node: a, v, seen: None }), ..s }
}
pub open spec fn push_link(s: S, t: S, i: int) -> bool {
    s.loc[i] matches L::Push { node, v, seen: None } && t == S {
        mem: s.mem.insert(node, (v, s.head)), loc: s.loc.update(i, L::Push { node, v, seen: Some(s.head) }), ..s }
}
pub open spec fn push_cas(s: S, t: S, i: int) -> bool {
    s.loc[i] matches L::Push { node, v, seen: Some(h) } && if s.head == h {
        t == S { head: node, abs: seq![v] + s.abs, loc: s.loc.update(i, L::Idle), ..s }
    } else {
        t == S { loc: s.loc.update(i, L::Push { node, v, seen: None }), ..s }
    }
}
pub open spec fn pop_read(s: S, t: S, i: int) -> bool {
    s.loc[i] is Idle && s.head != 0 && t == S { loc: s.loc.update(i, L::PopSeen { h: s.head }), ..s }
}
pub open spec fn pop_next(s: S, t: S, i: int) -> bool {
    s.loc[i] matches L::PopSeen { h } && t == S { loc: s.loc.update(i, L::PopNext { h, n: s.mem[h].1 }), ..s }
}
pub open spec fn pop_cas(s: S, t: S, i: int) -> bool {
    s.loc[i] matches L::PopNext { h, n } && if s.head == h {
        t == S { head: n, free: s.free.insert(h), abs: s.abs.drop_first(), loc: s.loc.update(i, L::Idle), ..s }
    } else {
        t == S { loc: s.loc.update(i, L::Idle), ..s }
    }
}
pub open spec fn step(s: S, t: S, i: int) -> bool {
    0 <= i < s.loc.len() && {
        ||| exists|a: nat, v: int| #[trigger] push_alloc(s, t, i, a, v)
        ||| push_link(s, t, i) ||| push_cas(s, t, i)
        ||| pop_read(s, t, i) ||| pop_next(s, t, i) ||| pop_cas(s, t, i)
    }
}

pub open spec fn valid_trace(t: Seq<S>, who: Seq<int>) -> bool {
    &&& t.len() >= 1 && who.len() == t.len() - 1
    &&& init(t[0])
    &&& forall|k: int| 0 <= k < t.len() - 1 ==> #[trigger] step(t[k], t[k + 1], who[k])
}

proof fn aba()
    ensures exists|t: Seq<S>, who: Seq<int>| #[trigger] valid_trace(t, who) && !list(t.last().mem, t.last().head, t.last().abs),
{
    let i = L::Idle;
    let m0 = map![1nat => (10int, 2nat), 2nat => (20int, 0nat)];
    let e = Set::<nat>::empty();
    let s0 = S { head: 1, mem: m0, free: e, abs: seq![10int, 20int], loc: seq![i, i] };
    // T0 reads head = A (1) and next = B (2)
    let s1 = S { loc: seq![L::PopSeen { h: 1 }, i], ..s0 };
    let z = L::PopNext { h: 1, n: 2 };
    let s2 = S { loc: seq![z, i], ..s0 };
    // T1 pops A, pops B
    let s3 = S { loc: seq![z, L::PopSeen { h: 1 }], ..s2 };
    let s4 = S { loc: seq![z, L::PopNext { h: 1, n: 2 }], ..s2 };
    let s5 = S { head: 2, free: e.insert(1), abs: s0.abs.drop_first(), loc: seq![z, i], ..s4 };
    let s6 = S { loc: seq![z, L::PopSeen { h: 2 }], ..s5 };
    let s7 = S { loc: seq![z, L::PopNext { h: 2, n: 0 }], ..s5 };
    let s8 = S { head: 0, free: s5.free.insert(2), abs: s5.abs.drop_first(), loc: seq![z, i], ..s7 };
    // T1 pushes 30 at the reused address A
    let s9 = S { mem: m0.insert(1, (30, 0)), free: s8.free.remove(1), loc: seq![z, L::Push { node: 1, v: 30, seen: None }], ..s8 };
    let s10 = S { mem: s9.mem.insert(1, (30, 0)), loc: seq![z, L::Push { node: 1, v: 30, seen: Some(0) }], ..s9 };
    let s11 = S { head: 1, abs: seq![30int] + s10.abs, loc: seq![z, i], ..s10 };
    // T0's CAS succeeds: head becomes the freed B
    let s12 = S { head: 0, free: s11.free.insert(1), abs: s11.abs.drop_first(), loc: seq![i, i], ..s11 };

    let t = seq![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12];
    let who = seq![0int, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0];

    assert(list(m0, 1, s0.abs)) by { reveal_with_fuel(list, 4); }
    assert(step(s0, s1, 0)) by { assert(s1.loc =~= s0.loc.update(0, s1.loc[0])); }
    assert(step(s1, s2, 0)) by { assert(s2.loc =~= s1.loc.update(0, z)); }
    assert(step(s2, s3, 1)) by { assert(s3.loc =~= s2.loc.update(1, s3.loc[1])); }
    assert(step(s3, s4, 1)) by { assert(s4.loc =~= s3.loc.update(1, s4.loc[1])); }
    assert(step(s4, s5, 1)) by { assert(s5.loc =~= s4.loc.update(1, i)); }
    assert(step(s5, s6, 1)) by { assert(s6.loc =~= s5.loc.update(1, s6.loc[1])); }
    assert(step(s6, s7, 1)) by { assert(s7.loc =~= s6.loc.update(1, s7.loc[1])); }
    assert(step(s7, s8, 1)) by { assert(s8.loc =~= s7.loc.update(1, i)); }
    assert(step(s8, s9, 1)) by { assert(s9.loc =~= s8.loc.update(1, s9.loc[1])); assert(push_alloc(s8, s9, 1, 1, 30)); }
    assert(step(s9, s10, 1)) by { assert(s10.loc =~= s9.loc.update(1, s10.loc[1])); }
    assert(step(s10, s11, 1)) by { assert(s11.loc =~= s10.loc.update(1, i)); }
    assert(step(s11, s12, 0)) by { assert(s12.loc =~= s11.loc.update(0, i)); }
    assert(valid_trace(t, who));
    assert(s12.abs.len() == 0);
    assert(!list(t.last().mem, t.last().head, t.last().abs));
}

} // verus!
