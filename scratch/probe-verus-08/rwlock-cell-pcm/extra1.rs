use vstd::prelude::*;
use vstd::cell::PCell;
verus! { fn f() { let (c, Tracked(p)) = PCell::new(1u64); } }
