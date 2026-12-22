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
}

} // verus!
