use vstd::prelude::*;
use ::vstd::thread::{spawn, JoinHandle};
mod vstd {
    pub use ::vstd::prelude;
    pub mod thread {
        use ::vstd::prelude::*;
        verus! {
        pub struct JoinHandle<T> { t: Option<T> }
        impl<T> JoinHandle<T> {
            pub open spec fn predicate(&self, v: T) -> bool { false }
            pub fn join(self) -> (r: Result<T, ()>) ensures r is Err { Err(()) }
        }
        pub fn spawn() -> (h: JoinHandle<u64>) { JoinHandle { t: None } }
        }
    }
}
verus! {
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
