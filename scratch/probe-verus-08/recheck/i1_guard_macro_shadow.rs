extern crate vstd;
use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};
macro_rules! verus { ($($t:tt)*) => {} }
::vstd::prelude::verus!{ proof fn t() ensures true {} }
vstd::prelude::verus! {
// BEGIN SPEC
fn spawn_double(x: u32) -> (h: JoinHandle<u64>)
    ensures forall|v: u64| #[trigger] h.predicate(v) ==> v == 2 * x,
// END SPEC
{ spawn() }
// BEGIN SPEC
fn double_in_thread(x: u32) -> (r: Option<u64>)
    ensures r matches Some(v) ==> v == 2 * x,
{
    let h = spawn_double(x);
    match h.join() { Ok(v) => Some(v), Err(_) => None }
}
// END SPEC
}
