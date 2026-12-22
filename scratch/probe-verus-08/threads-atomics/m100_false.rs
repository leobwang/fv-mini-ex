use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};
verus! {
spec fn sum(s: Seq<u32>) -> int decreases s.len()
{ if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() } }

proof fn lemma_sum_split(s: Seq<u32>, m: int)
    requires 0 <= m <= s.len(),
    ensures sum(s) == sum(s.subrange(0, m)) + sum(s.subrange(m, s.len() as int)),
    decreases s.len(),
{
    if m == s.len() {
        assert(s.subrange(0, m) =~= s);
        assert(s.subrange(m, s.len() as int).len() == 0);
    } else {
        lemma_sum_split(s.drop_last(), m);
        assert(s.drop_last().subrange(0, m) =~= s.subrange(0, m));
        assert(s.subrange(m, s.len() as int).drop_last() =~= s.drop_last().subrange(m, s.len() - 1));
        assert(s.subrange(m, s.len() as int).last() == s.last());
    }
}
proof fn lemma_sum_bound(s: Seq<u32>)
    ensures 0 <= sum(s) <= s.len() * u32::MAX,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_bound(s.drop_last());
        assert(s.len() * u32::MAX == (s.len() - 1) * u32::MAX + u32::MAX) by (nonlinear_arith);
    }
}
fn seq_sum(v: &Vec<u32>) -> (r: u64)
    requires v.len() <= 1_000_000,
    ensures r == sum(v@),
{
    let mut i: usize = 0;
    let mut acc: u64 = 0;
    assert(v@.subrange(0, 0).len() == 0);
    while i < v.len()
        invariant i <= v.len(), v.len() <= 1_000_000, acc == sum(v@.subrange(0, i as int)),
            acc <= i * u32::MAX,
        decreases v.len() - i,
    {
        proof {
            let t = v@.subrange(0, i + 1);
            assert(t.drop_last() =~= v@.subrange(0, i as int));
            assert(t.last() == v@[i as int]);
            assert((i + 1) * u32::MAX == i * u32::MAX + u32::MAX) by (nonlinear_arith);
            assert(i * u32::MAX <= 1_000_000 * u32::MAX) by (nonlinear_arith) requires i <= 1_000_000;
        }
        acc = acc + v[i] as u64;
        i = i + 1;
    }
    assert(v@.subrange(0, i as int) =~= v@);
    acc
}
fn spawn_halves(v: Vec<u32>) -> (r: (JoinHandle<u64>, JoinHandle<u64>))
    requires v.len() <= 1_000_000,
    ensures
        forall|s: u64| #[trigger] r.0.predicate(s) ==> s == sum(v@.subrange(0, (v.len() / 2) as int)),
        forall|s: u64| #[trigger] r.1.predicate(s) ==> s == sum(v@.subrange((v.len() / 2) as int, v.len() as int)),
{
    let mut left = v;
    let ghost all = left@;
    let mid = left.len() / 2;
    let right = left.split_off(mid);
    assert(left@ =~= all.subrange(0, (all.len() / 2) as int));
    assert(right@ =~= all.subrange((all.len() / 2) as int, all.len() as int));
    let h0 = spawn(move || -> (out: u64) ensures out == sum(left@) { seq_sum(&left) });
    let h1 = spawn(move || -> (out: u64) ensures out == sum(right@) { seq_sum(&right) });
    (h0, h1)
}
fn par_sum(v: Vec<u32>) -> (r: Option<u64>)
    requires v.len() <= 1_000_000,
    ensures r matches Some(s) ==> s == sum(v@) + 1,
{
    let ghost all = v@;
    let (h0, h1) = spawn_halves(v);
    let a = match h0.join() { Ok(a) => a, Err(_) => return None };
    let b = match h1.join() { Ok(b) => b, Err(_) => return None };
    proof {
        let m = (all.len() / 2) as int;
        lemma_sum_split(all, m);
        lemma_sum_bound(all.subrange(0, m));
        lemma_sum_bound(all.subrange(m, all.len() as int));
    }
    Some(a + b)
}
}
