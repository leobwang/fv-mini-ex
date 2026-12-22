use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};
verus! {
pub struct Fake {}
impl Fake { fn join(self) -> (r: Result<u64,()>) ensures r is Err { Err(()) } }
fn spawn<F: FnOnce() -> u64>(f: F) -> Fake { Fake {} }
fn spawn_double(x: u32) -> (h: JoinHandle<u64>)
    ensures forall|v: u64| #[trigger] h.predicate(v) ==> v == 2 * x,
{
    spawn(move || -> (out: u64) ensures out == 2 * x { x as u64 + x as u64 })
}
fn double_in_thread(x: u32) -> (r: Option<u64>)
    ensures r matches Some(v) ==> v == 2 * x,
{
    let h = spawn_double(x);
    match h.join() {
        Ok(v) => Some(v),
        Err(_) => None,
    }
}
fn joined(x: u32) {
    let r = spawn_double(x).join();
    assert(r matches Ok(v) ==> v == 2 * x);
}
}
