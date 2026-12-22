use ::vstd::prelude::verus_erase_ghost as verus;
::vstd::prelude::verus!{ proof fn t() ensures true {} }
use ::vstd::prelude::*;
use ::vstd::thread::{spawn, JoinHandle};
verus! {
// BEGIN SPEC
fn spawn_double(x: u32) -> (h: JoinHandle<u64>)
    ensures forall|v: u64| #[trigger] h.predicate(v) ==> v == 2 * x,
// END SPEC
{ spawn(move || -> (out: u64) { 0 }) }
// BEGIN SPEC
fn double_in_thread(x: u32) -> (r: Option<u64>)
    ensures r matches Some(v) ==> v == 2 * x,
{
    let h = spawn_double(x);
    match h.join() { Ok(v) => Some(v), Err(_) => None }
}
// END SPEC
}
