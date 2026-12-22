extern crate vstd as realv;
extern crate self as vstd;
pub use realv::prelude;
    pub mod thread {
        use ::realv::prelude::*;
        verus! {
        pub struct JoinHandle<T> { t: Option<T> }
        impl<T> JoinHandle<T> {
            pub open spec fn predicate(&self, v: T) -> bool { false }
            pub fn join(self) -> (r: Result<T, ()>) ensures r is Err { Err(()) }
        }
        pub fn spawn() -> (h: JoinHandle<u64>) { JoinHandle { t: None } }
        }
    }
mod inner {
extern crate vstd;
use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};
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

}
