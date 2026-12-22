use vstd::prelude::*;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};
use vstd::resource::Loc;
verus! {
pub enum E { Ok { a: Option<(nat, nat, nat)>, l: nat }, Bad }
pub open spec fn f(n: nat, d: nat, t: nat) -> E { E::Ok { a: Some((n, d, t)), l: 0 } }
pub trait P<K, G> { spec fn inv(k: K, v: u64, g: G) -> bool; }
pub struct A;
pub struct W { pub x: E }
impl W { pub closed spec fn value(self) -> E { self.x } }
impl P<(int, Ghost<nat>), (W, Option<int>)> for A { open spec fn inv(k: (int, Ghost<nat>), v: u64, g: (W, Option<int>)) -> bool { let (c, t) = k; let v = v; let g = g; { &&& exists|d: nat| g.0.value() == #[trigger] f(v as nat, d, t@) &&& (g.1 is Some <==> v > 0) } } }
fn t(n: u64, Tracked(w): Tracked<W>) requires w.value() == f(n as nat, 0, n as nat), n >= 1 { assert(f(n as nat, 0nat, Ghost(n as nat)@) == w.value()); assert(<A as P<_, _>>::inv((3, Ghost(n as nat)), n, (w, Some(5int)))); }
}
