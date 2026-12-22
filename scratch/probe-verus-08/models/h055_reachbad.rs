use vstd::prelude::*;
verus! {

pub enum L {
    Idle,
    Push { node: nat, v: int, seen: Option<nat> },
    PopSeen { h: nat },
    PopNext { h: nat, n: nat },
    Done { ret: Option<int> },
}

pub struct S { pub head: nat, pub mem: Map<nat, (int, nat)>, pub fresh: nat, pub abs: Seq<int>, pub bad: bool, pub loc: Seq<L> }

pub open spec fn list(mem: Map<nat, (int, nat)>, p: nat, s: Seq<int>) -> bool
    decreases s.len()
{
    if s.len() == 0 { p == 0 } else {
        p != 0 && mem.dom().contains(p) && mem[p].0 == s[0] && list(mem, mem[p].1, s.drop_first())
    }
}

pub open spec fn init(s: S) -> bool {
    &&& s.head == 0 && s.mem == Map::<nat, (int, nat)>::empty() && s.fresh == 1 && s.abs == Seq::<int>::empty() && !s.bad
    &&& forall|i: int| 0 <= i < s.loc.len() ==> #[trigger] s.loc[i] is Idle
}

pub open spec fn push_alloc(s: S, t: S, i: int, v: int) -> bool {
    s.loc[i] is Idle && t == S { mem: s.mem.insert(s.fresh, (v, 0)), fresh: s.fresh + 1, loc: s.loc.update(i, L::Push { node: s.fresh, v, seen: None }), ..s }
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
    s.loc[i] is Idle && if s.head == 0 {
        t == S { bad: s.bad || s.abs.len() > 0, loc: s.loc.update(i, L::Done { ret: None }), ..s }
    } else {
        t == S { loc: s.loc.update(i, L::PopSeen { h: s.head }), ..s }
    }
}
pub open spec fn pop_next(s: S, t: S, i: int) -> bool {
    s.loc[i] matches L::PopSeen { h } && t == S { loc: s.loc.update(i, L::PopNext { h, n: s.mem[h].1 }), ..s }
}
pub open spec fn pop_cas(s: S, t: S, i: int) -> bool {
    s.loc[i] matches L::PopNext { h, n } && if s.head == h {
        t == S {
            head: n,
            bad: s.bad || !(s.abs.len() > 0 && s.mem[h].0 == s.abs[0]),
            abs: s.abs.drop_first(),
            loc: s.loc.update(i, L::Done { ret: Some(s.mem[h].0) }), ..s }
    } else {
        t == S { loc: s.loc.update(i, L::Idle), ..s }
    }
}
pub open spec fn finish(s: S, t: S, i: int) -> bool {
    s.loc[i] is Done && t == S { loc: s.loc.update(i, L::Idle), ..s }
}
pub open spec fn step(s: S, t: S, i: int) -> bool {
    0 <= i < s.loc.len() && {
        ||| exists|v: int| #[trigger] push_alloc(s, t, i, v)
        ||| push_link(s, t, i) ||| push_cas(s, t, i)
        ||| pop_read(s, t, i) ||| pop_next(s, t, i) ||| pop_cas(s, t, i) ||| finish(s, t, i)
    }
}
pub open spec fn safe(s: S) -> bool { list(s.mem, s.head, s.abs) && !s.bad }
pub open spec fn valid_trace(t: Seq<S>, who: Seq<int>) -> bool {
    &&& t.len() >= 1 && who.len() == t.len() - 1
    &&& init(t[0])
    &&& forall|k: int| 0 <= k < t.len() - 1 ==> #[trigger] step(t[k], t[k + 1], who[k])
}

// ---- learner part
pub open spec fn on(mem: Map<nat, (int, nat)>, p: nat, n: nat, a: nat) -> bool
    decreases n
{
    n > 0 && (p == a || on(mem, mem[p].1, (n - 1) as nat, a))
}
pub open spec fn owns(s: S, i: int, a: nat) -> bool {
    s.loc[i] matches L::Push { node, .. } && node == a
}
pub open spec fn local_ok(s: S, i: int) -> bool {
    match s.loc[i] {
        L::Push { node, v, seen } => {
            &&& 0 < node < s.fresh && s.mem.dom().contains(node) && s.mem[node].0 == v
            &&& !on(s.mem, s.head, s.abs.len(), node)
            &&& (seen matches Some(h) ==> s.mem[node].1 == h)
        },
        L::PopSeen { h } => 0 < h < s.fresh && forall|j: int| 0 <= j < s.loc.len() ==> !#[trigger] owns(s, j, h),
        L::PopNext { h, n } => 0 < h < s.fresh && s.mem[h].1 == n && forall|j: int| 0 <= j < s.loc.len() ==> !#[trigger] owns(s, j, h),
        _ => true,
    }
}
pub open spec fn inv(s: S) -> bool {
    &&& s.fresh >= 1
    &&& safe(s)
    &&& forall|a: nat| #[trigger] on(s.mem, s.head, s.abs.len(), a) ==> 0 < a < s.fresh
    &&& forall|i: int| 0 <= i < s.loc.len() ==> #[trigger] local_ok(s, i)
    &&& forall|i: int, j: int, a: nat| 0 <= i < s.loc.len() && 0 <= j < s.loc.len() && #[trigger] owns(s, i, a) && #[trigger] owns(s, j, a) ==> i == j
}

proof fn frame(mem: Map<nat, (int, nat)>, p: nat, s: Seq<int>, a: nat, x: (int, nat))
    requires list(mem, p, s), !on(mem, p, s.len(), a),
    ensures
        list(mem.insert(a, x), p, s),
        forall|b: nat| #[trigger] on(mem.insert(a, x), p, s.len(), b) == on(mem, p, s.len(), b),
    decreases s.len(),
{
    if s.len() > 0 {
        frame(mem, mem[p].1, s.drop_first(), a, x);
        assert forall|b: nat| #[trigger] on(mem.insert(a, x), p, s.len(), b) == on(mem, p, s.len(), b) by {
            assert(on(mem.insert(a, x), mem[p].1, s.drop_first().len(), b) == on(mem, mem[p].1, s.drop_first().len(), b));
        }
    }
}

proof fn inv_init(s: S) requires init(s) ensures inv(s) {
    assert forall|i: int| 0 <= i < s.loc.len() implies #[trigger] local_ok(s, i) by { assert(s.loc[i] is Idle); }
}

proof fn inv_step(s: S, t: S, i: int) requires inv(s), step(s, t, i) ensures inv(t) {
    assert(local_ok(s, i));
    if exists|v: int| #[trigger] push_alloc(s, t, i, v) {
        let v = choose|v: int| #[trigger] push_alloc(s, t, i, v);
        frame(s.mem, s.head, s.abs, s.fresh, (v, 0));
    } else if push_link(s, t, i) {
        let node = s.loc[i]->node;
        frame(s.mem, s.head, s.abs, node, (s.loc[i]->v, s.head));
        assert(owns(s, i, node));
    } else if push_cas(s, t, i) && s.head == s.loc[i]->seen->0 {
        let node = s.loc[i]->node;
        assert(owns(s, i, node));
        assert(t.abs.drop_first() =~= s.abs);
        assert(forall|a: nat| #[trigger] on(t.mem, t.head, t.abs.len(), a) ==> a == node || on(s.mem, s.head, s.abs.len(), a));
    } else if pop_cas(s, t, i) && s.head == s.loc[i]->PopNext_h {
        assert(s.abs.len() > 0);
        assert(forall|a: nat| #[trigger] on(t.mem, t.head, t.abs.len(), a) ==> on(s.mem, s.head, s.abs.len(), a));
    } else if pop_read(s, t, i) && s.head != 0 {
        assert(on(s.mem, s.head, s.abs.len(), s.head));
    }
    assert forall|j: int, a: nat| 0 <= j < s.loc.len() && #[trigger] owns(s, j, a) implies 0 < a < s.fresh && !on(s.mem, s.head, s.abs.len(), a) by {
        assert(local_ok(s, j));
    }
    assert forall|j: int, a: nat| 0 <= j < t.loc.len() && #[trigger] owns(t, j, a) implies owns(s, j, a) || (j == i && a == s.fresh && t.fresh == s.fresh + 1) by {}
    assert forall|j: int| 0 <= j < t.loc.len() implies #[trigger] local_ok(t, j) by {
        assert(local_ok(s, j));
        if s.loc[j] is Push { assert(owns(s, j, s.loc[j]->node)); }
    }
}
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
proof fn treiber_safe(t: Seq<S>, who: Seq<int>)
    requires valid_trace(t, who),
    ensures safe(t.last()),
{
    inv_trace(t, who, t.len() - 1);
    inv_safe(t.last());
}

} // verus!

verus! {
proof fn nonvacuous() {
    let s = S { head: 0, mem: Map::empty(), fresh: 1, abs: Seq::empty(), bad: false, loc: seq![L::Idle, L::Idle] };
    assert(init(s));
    let t = S { mem: s.mem.insert(1, (7, 0)), fresh: 2, loc: s.loc.update(0, L::Push { node: 1, v: 7, seen: None }), ..s };
        assert(push_alloc(s, t, 0, 7));
    assert(step(s, t, 0));
    assert(false);
}
}
