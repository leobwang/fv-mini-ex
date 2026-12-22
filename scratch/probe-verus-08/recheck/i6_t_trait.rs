use vstd::prelude::*;
verus! {
pub uninterp spec fn f(n: nat, d: nat, t: nat) -> int;
pub trait P { spec fn inv(k: nat, v: u64, x: int) -> bool; }
pub struct A;
impl P for A { open spec fn inv(k: nat, v: u64, x: int) -> bool { exists|d: nat| x == #[trigger] f(v as nat, d, k) } }
pub open spec fn plain(k: nat, v: u64, x: int) -> bool { exists|d: nat| x == #[trigger] f(v as nat, d, k) }
proof fn t_plain(k: nat, v: u64) { assert(plain(k, v, f(v as nat, 0, k))); }
proof fn t_trait(k: nat, v: u64) { assert(A::inv(k, v, f(v as nat, 0, k))); }
proof fn t_trait_use(k: nat, v: u64, x: int) requires A::inv(k, v, x) { let d = choose|d: nat| x == f(v as nat, d, k); assert(x == f(v as nat, d, k)); }
}
