// H098 | NAPT translation table | 45-90 min | #[verifier::type_invariant] you write, use_type_invariant, swap-and-rebuild of a Vec field, Map view of a Vec as a drop_last fold, induction lemmas over drop_last, exists from a recursive call, Map::len of a fresh insert, linear scans with not-found invariants, two-way injectivity, milestones
// GOAL
//   A NAPT box (RFC 3022 Network Address Port Translation) gives each internal endpoint (an
//   address a: u32 and a port p: u16 inside the private network) its own external port e on the
//   box's one public address, rewrites outgoing packets from (a, p) to e, and incoming packets to
//   e back to (a, p). Subset: one external address, no timeouts and no removal (a mapping lives
//   forever), external ports handed out by a counter next from 1024 up (ports 0..1023 are
//   reserved), so at most 65536 - 1024 = 64512 mappings exist. The table is a Vec of entries
//   {int_addr, int_port, ext_port}. table(s) reads a Seq of entries as a Map from
//   (int_addr, int_port) to ext_port, folding from the front, so a later entry for the same
//   endpoint overrides an earlier one; n@ is table(n.entries@). For a Map m: m.contains_key(k)
//   (k is mapped), m[k] (its value), m.insert(k, v) (m with k mapped to v), m.len() (the number
//   of keys), Map::empty().
//   outbound(a, p): a mapped endpoint gets its port again and the map is unchanged. A new one gets
//   a port e >= 1024 that no mapping uses yet, and the map gains (a, p) -> e. None only when the
//   endpoint is new, the map is unchanged and all 64512 ports are taken.
//   inbound(e): Some(k) exactly when the endpoint k is mapped to e. So no two endpoints share an
//   external port, and inbound undoes outbound.
//   You write the type invariant inv (its body is a hole) and the body of new, which must meet it.
//
// GUIDE
//   Entries R1–R8 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv with the milestones, new, outbound and inbound have SKELETONs: the order in which those
//   entries are used. Work bottom-up: milestones first, inv while you write outbound.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
struct Entry {
    int_addr: u32,
    int_port: u16,
    ext_port: u16,
}

spec fn table(s: Seq<Entry>) -> Map<(u32, u16), u16>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        table(s.drop_last()).insert((s.last().int_addr, s.last().int_port), s.last().ext_port)
    }
}

struct Napt {
    entries: Vec<Entry>,
    next: u32,
}

impl Napt {
    spec fn view(&self) -> Map<(u32, u16), u16> {
        table(self.entries@)
    }
}
// END SPEC

// Given (change freely): no two entries of s have the same internal endpoint.
spec fn keys_distinct(s: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==>
        (#[trigger] s[i]).int_addr != (#[trigger] s[j]).int_addr || s[i].int_port != s[j].int_port
}

/* SKELETON · inv and the milestones
  inv is yours. Its conjuncts have these roles, in words (the formulas are in H3):     R1
    the count: next is fixed by the number of entries (each push uses one port), which
      turns "next == 65536" into "64512 mappings" for outbound's None
    a cap: next is at most 65536, so next + 1 cannot overflow, and once outbound has
      tested next == 65536, `next as u16` is exact
    one entry per internal endpoint (keys_distinct), so each entry's ext_port is the value
      table gives its endpoint, and the Map has exactly entries.len() keys
    every allocated port is below next, so next itself is free
    no two entries have the same ext_port: the reverse direction is a function (inbound)
  Start with `true`, write outbound, and add a conjunct for each fact it cannot prove.
  Not needed: a lower bound 1024 <= ext_port on each entry (the count already keeps next at
  1024 or above). It holds if you add it; only one outbound checkpoint changes (see there).
  Spec +, == and < compute over int, so u32, u16 and usize mix in inv without `as int`.
  lemma_table_push: one =~= assert, as in R3.                                            R3
  lemma_table_entries, by induction on s.len() (`decreases` is given):
    1. If s is not empty, name t = s.drop_last() and call lemma_table_entries(t). Its
       requires, keys_distinct(t), follows from keys_distinct(s) without help.
    2. First ensures, as an `assert forall … implies … by`: for an i below t.len(), say that
       entry i of t is entry i of s (R4); the last entry needs nothing.                 R4
    3. Second ensures, as an `assert forall`: when k is not the last entry's endpoint, assert
       that table(t) contains k. That fires the recursive call's `exists` (R5).          R5
  lemma_table_len, by induction: the recursive call (R6), and lemma_table_entries on
    s.drop_last(), so that the last entry's endpoint is not yet a key there: an insert of a
    fresh key adds exactly one (R6's probe).                                         R5, R6
  find_int, find_ext: a while loop from 0 that returns Some(i) on a match. Invariant in words:
    no entry before i matches (R7).                                                      R7
  Checkpoints (try them on a copy with tools/check-file <copy>). With an empty body, every
  milestone lemma gives "postcondition not satisfied". In lemma_table_entries, without the
  step-2 assert: "assertion failed" on the first `assert forall`'s clause; without the step-3
  assert: "assertion failed" on the second one's `exists`; without the recursive call: both. In
  lemma_table_len, without either call: "postcondition not satisfied" on
  `table(s).len() == s.len()`. In find_ext, without the not-found invariant: "postcondition
  not satisfied" on the None clause.
*/
impl Napt {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.entries.len() + 1024 == self.next
        &&& self.next <= 65536
        &&& keys_distinct(self.entries@)
        &&& forall|i: int| 0 <= i < self.entries.len() ==> (#[trigger] self.entries[i]).ext_port < self.next
        &&& forall|i: int, j: int| 0 <= i < j < self.entries.len() ==>
                (#[trigger] self.entries[i]).ext_port != (#[trigger] self.entries[j]).ext_port
    }
}

// MILESTONE (optional: change or delete)
// Pushing an entry inserts its endpoint into the table (the newest entry wins).
proof fn lemma_table_push(s: Seq<Entry>, e: Entry)
    ensures
        table(s.push(e)) == table(s).insert((e.int_addr, e.int_port), e.ext_port),
{
    assert(s.push(e).drop_last() =~= s);
}

// MILESTONE (optional: change or delete)
// With one entry per endpoint, every entry is in the table with its own port, and every key of
// the table is some entry's endpoint.
proof fn lemma_table_entries(s: Seq<Entry>)
    requires
        keys_distinct(s),
    ensures
        forall|i: int| 0 <= i < s.len() ==>
            table(s).contains_key(((#[trigger] s[i]).int_addr, s[i].int_port))
            && table(s)[(s[i].int_addr, s[i].int_port)] == s[i].ext_port,
        forall|k: (u32, u16)| #[trigger] table(s).contains_key(k) ==>
            exists|i: int| 0 <= i < s.len() && (s[i].int_addr, s[i].int_port) == k,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        lemma_table_entries(t);
        assert forall|i: int| 0 <= i < s.len() implies
            table(s).contains_key(((#[trigger] s[i]).int_addr, s[i].int_port))
            && table(s)[(s[i].int_addr, s[i].int_port)] == s[i].ext_port by {
            if i < t.len() {
                // WHY: the recursive call speaks of t[i]; drop_last's entries are not
                // matched with s's unless an index term asks for it.
                assert(t[i] == s[i]);
            }
        }
        assert forall|k: (u32, u16)| #[trigger] table(s).contains_key(k) implies
            exists|i: int| 0 <= i < s.len() && (s[i].int_addr, s[i].int_port) == k by {
            if k != (s.last().int_addr, s.last().int_port) {
                // WHY: this is the trigger of the recursive call's second ensures.
                assert(table(t).contains_key(k));
            }
        }
    }
}

// MILESTONE (optional: change or delete)
// With one entry per endpoint, the table has one key per entry.
proof fn lemma_table_len(s: Seq<Entry>)
    requires
        keys_distinct(s),
    ensures
        table(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_table_len(s.drop_last());
        // WHY: the newest endpoint is not a key of the shorter table, so the insert adds one.
        lemma_table_entries(s.drop_last());
    }
}

impl Napt {
    // MILESTONE (optional: change or delete)
    // The position of the entry for endpoint (a, p), or None when no entry has it.
    fn find_int(&self, a: u32, p: u16) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < self.entries.len() && self.entries[i as int].int_addr == a
                && self.entries[i as int].int_port == p,
            r is None ==> forall|i: int| 0 <= i < self.entries.len() ==>
                (#[trigger] self.entries[i]).int_addr != a || self.entries[i].int_port != p,
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                i <= self.entries.len(),
                forall|j: int| 0 <= j < i ==>
                    (#[trigger] self.entries[j]).int_addr != a || self.entries[j].int_port != p,
            decreases self.entries.len() - i,
        {
            if self.entries[i].int_addr == a && self.entries[i].int_port == p {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    // MILESTONE (optional: change or delete)
    // The position of an entry with external port e, or None when no entry has it.
    fn find_ext(&self, e: u16) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < self.entries.len() && self.entries[i as int].ext_port == e,
            r is None ==> forall|i: int| 0 <= i < self.entries.len() ==>
                (#[trigger] self.entries[i]).ext_port != e,
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                i <= self.entries.len(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.entries[j]).ext_port != e,
            decreases self.entries.len() - i,
        {
            if self.entries[i].ext_port == e {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /* SKELETON · new
      1. One literal: no entries, and the counter at its first port. A literal adds the goal
         inv of its fields (R1); the table of an empty Seq is Map::empty() without help.
      Checkpoints (try them on a copy with tools/check-file <copy>). The stub's `next: 0`
      with your inv: "constructed value may fail to meet its declared type invariant".
    */
// BEGIN SPEC
    fn new() -> (r: Napt)
        ensures
            r@ == Map::<(u32, u16), u16>::empty(),
// END SPEC
    {
        Napt { entries: Vec::new(), next: 1024 }
    }

    /* SKELETON · outbound
      1. Ask for inv of self with use_type_invariant(&*self) (R2), and in the same proof block
         call lemma_table_entries on self.entries@: the ensures talk about old(self)@, so the
         facts are needed before anything changes.                                    R2, W1
      2. match self.find_int(a, p). Some(i): return Some of entry i's ext_port; self is not
         touched.
      3. None and next == 65536: call lemma_table_len on self.entries@, return None.        R6
      4. None and next < 65536: the new entry is {a, p, next as u16}. `self.entries.push(…)`
         is refused (R8). Take the Vec out instead: swap self with Napt::new(), destructure
         the old value into entries and next, call lemma_table_push on entries@, push, and
         rebuild self with one literal and next + 1. The literal re-checks inv: the endpoint is
         new (find_int's None), the port next is above every allocated port, the count grows
         with next. Return Some(the new port).                                       R3, R8
      Checkpoints (try them on a copy with tools/check-file <copy>). Without
      use_type_invariant: "postcondition not satisfied", and "precondition not satisfied" on
      the lemma_table_entries and lemma_table_len calls (lemma_table_push has no requires).
      Without the lemma_table_entries call: "postcondition not satisfied" on both ensures.
      Without the lemma_table_len call: "postcondition not satisfied", ✘ on
      `old(self)@.len() == 64512`. Without the lemma_table_push call: "postcondition not
      satisfied", ✘ on `final(self)@ == old(self)@.insert((a, p), e)`. With
      `self.entries.push(e);` in place: "this function call takes a &mut ref of a field of a
      datatype with a user-defined type invariant", and Verus stops before verifying.
      Without inv's count conjunct: "postcondition not satisfied", ✘ on `1024 <= e` and on
      `old(self)@.len() == 64512` (if your inv has the optional per-entry lower bound, the
      postcondition error comes without a ✘ tree, plus "constructed value may fail to meet
      its declared type invariant" on the rebuild, ✘ on that bound). Without the cap: "constructed value may fail to meet its
      declared type invariant" on the rebuild, and "possible arithmetic underflow/overflow" on
      `next + 1`. Without the "below next" conjunct: the same literal error, ✘ on the
      distinct-ports conjunct, and "postcondition not satisfied". Without keys_distinct:
      "precondition not satisfied" on lemma_table_entries, here and in inbound.
    */
// BEGIN SPEC
    fn outbound(&mut self, a: u32, p: u16) -> (r: Option<u16>)
        ensures
            old(self)@.contains_key((a, p)) ==> r == Some(old(self)@[(a, p)]) && final(self)@ == old(self)@,
            !old(self)@.contains_key((a, p)) ==> match r {
                Some(e) => 1024 <= e
                    && (forall|k: (u32, u16)| old(self)@.contains_key(k) ==> old(self)@[k] != e)
                    && final(self)@ == old(self)@.insert((a, p), e),
                None => final(self)@ == old(self)@ && old(self)@.len() == 64512,
            },
// END SPEC
    {
        proof {
            use_type_invariant(&*self);
            lemma_table_entries(self.entries@);
        }
        match self.find_int(a, p) {
            Some(i) => Some(self.entries[i].ext_port),
            None => {
                if self.next == 65536 {
                    proof {
                        lemma_table_len(self.entries@);
                    }
                    None
                } else {
                    let e = Entry { int_addr: a, int_port: p, ext_port: self.next as u16 };
                    // WHY: push through &mut self.entries is refused on a struct with a type
                    // invariant; take the whole struct out, change it, and put it back.
                    let mut tmp = Napt::new();
                    std::mem::swap(self, &mut tmp);
                    let Napt { mut entries, next } = tmp;
                    proof {
                        lemma_table_push(entries@, e);
                    }
                    entries.push(e);
                    *self = Napt { entries, next: next + 1 };
                    Some(e.ext_port)
                }
            },
        }
    }

    /* SKELETON · inbound
      1. use_type_invariant(self) (R2: here self is a shared reference) and
         lemma_table_entries on self.entries@.                                         R2, W1
      2. match self.find_ext(e): Some(i) gives Some of entry i's endpoint, None gives None.
         The distinct-ports conjunct of inv is what makes the found endpoint the only one;
         it fires by itself, so no `assert forall` is needed.
      Checkpoints (try them on a copy with tools/check-file <copy>). Without
      use_type_invariant: "precondition not satisfied" on the lemma call, and "postcondition
      not satisfied". Without the lemma call: "postcondition not satisfied". Without inv's distinct-ports conjunct:
      "postcondition not satisfied" here (and nowhere else).
    */
// BEGIN SPEC
    fn inbound(&self, e: u16) -> (r: Option<(u32, u16)>)
        ensures
            forall|k: (u32, u16)| r == Some(k) <==> (self@.contains_key(k) && self@[k] == e),
// END SPEC
    {
        proof {
            use_type_invariant(self);
            lemma_table_entries(self.entries@);
        }
        match self.find_ext(e) {
            Some(i) => Some((self.entries[i].int_addr, self.entries[i].int_port)),
            None => None,
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up. The table is a drop_last fold, so every table fact is an induction on s.len()
    (R4, R5, R6) after the one-step push fact (R3). inv is yours (R1) and is only known after
    use_type_invariant (R2). The Vec cannot be pushed in place: swap the struct out and rebuild
    it (R8). Scans are R7; inbound's uniqueness is W1.
H2. inv: the count, the cap, keys_distinct, every ext_port below next, ext_ports pairwise
    distinct. lemma_table_entries: recursive call on t = s.drop_last(); for the first clause
    `if i < t.len() { assert(t[i] == s[i]); }`; for the second `if k != last endpoint {
    assert(table(t).contains_key(k)); }`. lemma_table_len: recursive call plus
    lemma_table_entries(s.drop_last()). outbound: use_type_invariant + lemma_table_entries
    first; find_int; lemma_table_len for None; swap with Napt::new(), push, rebuild.
H3. inv:
        &&& self.entries.len() + 1024 == self.next
        &&& self.next <= 65536
        &&& keys_distinct(self.entries@)
        &&& forall|i: int| 0 <= i < self.entries.len() ==> (#[trigger] self.entries[i]).ext_port < self.next
        &&& forall|i: int, j: int| 0 <= i < j < self.entries.len() ==>
                (#[trigger] self.entries[i]).ext_port != (#[trigger] self.entries[j]).ext_port
    outbound's new-entry branch:
        let e = Entry { int_addr: a, int_port: p, ext_port: self.next as u16 };
        let mut tmp = Napt::new();
        std::mem::swap(self, &mut tmp);
        let Napt { mut entries, next } = tmp;
        proof { lemma_table_push(entries@, e); }
        entries.push(e);
        *self = Napt { entries, next: next + 1 };
        Some(e.ext_port)
*/
