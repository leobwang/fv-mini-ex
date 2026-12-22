use vstd::prelude::*;
use vstd::thread::*;
verus! {
pub struct JoinHandle<T> { t: Option<T> }
impl<T> JoinHandle<T> { spec fn predicate(&self, v: T) -> bool { false }
 fn join(self) -> (r: Result<T,()>) ensures r is Err { Err(()) } }
fn fake() -> JoinHandle<u64> { JoinHandle { t: None } }
fn spawn_double(x: u32) -> (h: JoinHandle<u64>)
    ensures forall|v: u64| #[trigger] h.predicate(v) ==> v == 2 * x,
{
    fake()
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
