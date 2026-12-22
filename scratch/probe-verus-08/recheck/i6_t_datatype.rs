use vstd::prelude::*;
verus! {
pub enum E { Ok { a: Option<(nat, nat, nat)>, l: nat }, Bad }
pub open spec fn f(n: nat, d: nat, t: nat) -> E { E::Ok { a: Some((n, d, t)), l: 0 } }
pub trait P { spec fn inv(k: (int, Ghost<nat>), v: u64, x: E) -> bool; }
pub struct A;
impl P for A { open spec fn inv(k: (int, Ghost<nat>), v: u64, x: E) -> bool { let (c, t) = k; exists|d: nat| x == #[trigger] f(v as nat, d, t@) } }
pub open spec fn plain(k: (int, Ghost<nat>), v: u64, x: E) -> bool { let (c, t) = k; exists|d: nat| x == #[trigger] f(v as nat, d, t@) }
proof fn t_plain(k: nat, v: u64) { assert(plain((3, Ghost(k)), v, f(v as nat, 0, k))); }
proof fn t_trait(k: nat, v: u64) { assert(A::inv((3, Ghost(k)), v, f(v as nat, 0, k))); }
fn g<Q: P>(Ghost(k): Ghost<(int, Ghost<nat>)>, v: u64, Tracked(x): Tracked<E>) requires Q::inv(k, v, x) {}
fn t_call(v: u64, Tracked(x): Tracked<E>) requires x == f(v as nat, 0, 7) { g::<A>(Ghost((3, Ghost(7nat))), v, Tracked(x)); }
}
