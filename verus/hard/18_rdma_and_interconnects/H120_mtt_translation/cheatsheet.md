# H120 · MTT translation: DMA touches only registered pages: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants
and `decreases`, loop isolation (restate a `requires` in the invariant), `u64`, `Vec`, `push` and
`v@`, `Seq` and `Seq::new`, `spec fn`, `proof fn`, structs, `Option` with `is` and `matches`.
**Seen before, repeated here** so the sheet stands alone: the overflow-safe range test (M217 R1),
`x as usize` exact only once `x < v.len()` is known (M217 R3), an equation between sequences
proved entry by entry from pointwise facts (M217 W1), and unfolding a last-peeling spec fn with a
`drop_last` `=~=` (M037 R6). **New here:** `/` and `%` by a literal in a page split, a loop
invariant guarded by "after the first pass", a disjunction invariant for a walk that stops at
page boundaries, a recursive spec fn that flattens a list of segments into addresses with its push
lemma, an `exists` in a spec predicate, and an induction from the back whose step is a push lemma.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. In an
RDMA READ or WRITE the remote side names a **virtual** address, and the responder's NIC (network
interface card) reads or writes host memory itself, by **DMA** (direct memory access), with no
responder software running. The address must lie in a **memory region (MR)** that the responder
registered: the virtual range `[va, va + len)` (`[a, b)` means `a` to `b - 1`). The MR's R_Key and
access flags are checked first (M217, M218); this problem starts after that check. Registration
pinned the region's pages, and the NIC keeps, per MR, an **MTT** (memory translation table) with
the physical start of each page's **frame** (mlx4/mlx5: the MR's entry in the MPT, the memory
protection table, points to its MTT). Here a page is 4096 bytes and `va` is page-aligned, so the
page of a virtual address `a` is `(a - va) / 4096`, its offset in the page is `(a - va) % 4096`,
and its physical address is the frame start plus that offset. Consecutive virtual pages may sit in
frames anywhere in physical memory, so one request becomes a list of **segments** (DMA
descriptors, like scatter-gather entries), one per page touched. A range outside the MR is
answered with a Remote Access Error NAK (negative acknowledgement), here `None`. A zero-length
request also gets `None`, but it is not a NAK: it moves no data, and IBA (C9-88) lets the responder
skip the address and R_Key check for it, so `None` there just means "nothing to DMA". The security
property: the DMA engine never touches a physical address outside the registered frames.

| Value | Meaning |
|---|---|
| `Mr { va, len, mtt }` | the region `[va, va + len)` and its MTT: `mtt[p]` is the frame start of page `p` |
| `mr_wf(mr)` | `va % 4096 == 0`, `va + len <= u64::MAX`, `mtt.len() == (len + 4095) / 4096` (one entry per page, the last possibly partly used), each `mtt[k] % 4096 == 0` and `mtt[k] < 2^52` (so frame + offset fits `u64`) |
| `page(mr, a)` | `(a - va) / 4096`: the page of virtual address `a` |
| `pa_of(mr, a)` | `mtt[page(mr, a)] + (a - va) % 4096`: the physical address of `a` |
| `Seg { pa, slen }` | one DMA descriptor: `slen` physical bytes from `pa` |
| `seg_addrs(s)` | `Seq::new(s.slen, \|i\| s.pa + i)`: the addresses of one segment |
| `addrs(segs)` | the addresses of all segments in order; peels off the last segment: `addrs(segs.drop_last()) + seg_addrs(segs.last())` |
| `in_frame(mr, s)` | some `k < mtt.len()` has `mtt[k] <= s.pa` and `s.pa + s.slen <= mtt[k] + 4096`: `s` lies in one frame |
| `registered(mr, x)` | some `k < mtt.len()` has `mtt[k] <= x < mtt[k] + 4096` |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H120` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave `u64` (`addr + n` before the range is checked, `cur - mr.va` without `mr.va <= cur`, `len - k` without `k <= len`) | test in an order that makes each operation safe (R6), or keep the bound in the invariant |
| precondition not satisfied, pointing into `std_specs/vec.rs` for `mr.mtt[pg as usize]` | the page index is not known to be `< mr.mtt.len()` | restate `mr_wf` and `end <= mr.va + mr.len` in the invariant (loop isolation) |
| precondition not satisfied at a lemma call, tree `registered(…)` ✘ | the lemma's `requires` is not known for those arguments | the induction hypothesis: the recursive call first (R5, W2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of a pass, then the body, do not give the invariant again | the missing step (the push lemma, R2) or a missing invariant (R4's disjunction) |
| invariant not satisfied before loop | the invariant is false at the start | guard it with "after the first pass" (R3) |
| postcondition not satisfied, tree `addrs(segs.view()) =~= new(…)` ✘ | some entry of the address sequence is not known | the addrs invariant, kept by the push lemma (R2) |
| postcondition not satisfied, tree `spec_vec_len(segs) == page(…) - page(…) + 1` ✘ | the segment count is not known at the end | the guarded count invariant (R3, R4) |
| could not prove termination | a recursive call is not on a smaller argument | recurse on `segs.drop_last()` with `decreases segs.len()` (R5) |
| note: while loop: not all errors may have been reported | Verus stopped after the first errors in that loop | harmless: fix those, then rerun |
| note: recommendation not met | printed beside a real error (a cast or a spec index not known in range) | harmless: fix the real error |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`; a
by-value parameter `x` appears as `old(x)`.

---

## Part 1 · `translate`

Statement: under `mr_wf(*mr)`, return `None` exactly when `n == 0` or `[addr, addr + n)` is not
inside `[mr.va, mr.va + mr.len)`. Otherwise return `Some(segs)` with exactly
`page(addr + n - 1) - page(addr) + 1` segments (one per page touched), each nonempty and inside
one frame, whose addresses in order are `pa_of(addr), …, pa_of(addr + n - 1)`. The `<==>` rules
out "always NAK"; the count rules out splitting into more, smaller segments; `in_frame` rules out
a segment that crosses into the next frame, even when the next frame happens to follow it in
physical memory.

### The check

**R6 · an overflow-safe range test** changes the **goal list** (M217 R1). Exec
`d + k <= start + len` adds the goal "`d + k` fits in `u64`", which nothing guarantees. Leave first
when `k > len`; after that `len - k` cannot underflow, and `d - start <= len - k` says the same as
`d + k <= start + len` over the integers. In an `||` chain each test is checked knowing the earlier
ones were false. Placeholders: `start len d k: u64`, with `start + len <= u64::MAX` (as `mr_wf`
gives for `mr.va + mr.len`).

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = d + k <= start + len;` | ✗ overflow `let bad: bool = d + k <= start + len;` · ✘ `d + k < 18446744073709551616` |
| off R6 `if k > len { return false; }` | ✗ overflow `d - start <= len - k` · ✘ `0 <= len - k` |

After the check, `addr + n <= mr.va + mr.len <= u64::MAX`, so `let end = addr + n;` is safe.

### Splitting at page boundaries

**R1 · `/` and `%` by a literal** change the **context** by themselves: for `x >= 0` the verifier
knows `x == 7 * (x / 7) + x % 7` and `0 <= x % 7 < 7`. So "`d + i` is in `d`'s week" needs no step
when `d % 7 + i < 7`, and `d + (7 - d % 7)` is a week start. By a variable `m` only bounds are known
(see ANNOTATION_EFFECTS, Machine integers). This is why the exercise needs no lemma for the page
arithmetic: in a segment of `slen <= 4096 - off` bytes from `cur`, every `cur + i` is in `cur`'s
page, so `pa_of(cur + i) == pa_of(cur) + i`, and the verifier sees it entry by entry. Placeholders:
day `d`, `i`, the week length 7, a variable `m`.

| Experiment | Verifier |
|---|---|
| probe `assert((d + (7 - d % 7)) % 7 == 0);` | ✓ known |
| probe `assert((d + i) / m == d / m);` | ✗ unknown |

### The loop's invariants

**R3 · a guarded invariant** `i > 0 ==> J` changes the **goal list**: before the loop the goal is
trivially true, and each pass proves `J` for the new `i`, which is `> 0`. Use it for a fact that has
no meaning before the first pass, such as "the last value seen" or the exercise's segment count,
which mentions the page of `cur - 1`. Placeholders: `v: &Vec<u8>`, the last value `m`.

| Experiment | Verifier |
|---|---|
| off R3 `i > 0 ==> m == v[i - 1],` | ✗ postcondition `m == v[v.len() - 1],` |
| probe `m == v[i - 1],` | ✗ invariant on entry `m == v[i - 1],` |

**R4 · a disjunction invariant** `d == lo || d == hi || d % 7 == 0` changes the **goal list** of a
loop that walks `[lo, hi)` in pieces ending at a week's end or at `hi`: one more invariant to keep,
and in exchange a pass knows that a piece after the first starts a new week. With it the count of
pieces, guarded by `d > lo` (R3), grows by exactly one week per piece:
`c == week(d - 1) - week(lo) + 1`. Without it the verifier must allow a piece that starts mid-week
after the first, so the count cannot be kept. Placeholders: days `lo < hi`, the walk position `d`,
the count `c`.

| Experiment | Verifier |
|---|---|
| off R4 `d == lo \|\| d == hi \|\| d % 7 == 0,` | ✗ invariant maintained `d > lo ==> c == week(d - 1) - week(lo as int) + 1,` |
| off R4 `d > lo ==> c == week(d - 1) - week(lo as int) + 1,` | ✗ postcondition `c == week(hi - 1) - week(lo as int) + 1,` |

`c <= d - lo` (not a step) is the bound that keeps `c + 1` from overflowing. The exercise has the
same shape with `cur`, `addr`, `end` and `page(mr, ·)`, plus three more invariants: every segment so
far is nonempty and `in_frame`, the addresses so far as a `Seq::new` of `cur - addr` entries, and
the restated `mr_wf` and bounds.

### Flattening segments into addresses

**R2 · `assert(ss.push(s).drop_last() =~= ss);`** changes the **context**. `days(ss.push(s))`
unfolds by peeling off the last stay, into `days(ss.push(s).drop_last()) + stay_days(s)`. The
verifier knows `ss.push(s).last() == s`, but it does not see that `ss.push(s).drop_last()` is `ss`.
`=~=` makes it compare the two element by element, and afterwards the unfolding is about `ss`. The
exercise's `addrs` is built the same way, and the milestone `lemma_addrs_push` is this entry for
segments; the loop calls it before each `push`. Placeholders: `ss: Seq<Stay>`, `s: Stay`.

| Experiment | Verifier |
|---|---|
| probe `assert(ss.push(s).last() == s);` | ✓ known |
| off R2 `assert(ss.push(s).drop_last() =~= ss);` | ✗ postcondition `days(ss.push(s)) == days(ss) + stay_days(s),` |

## Part 2 · `dma_isolation`

Statement: for any list of segments that each lie in one registered frame, every address in
`addrs(segs)` is registered. Together with Part 1 it says that the DMA engine, walking the segments
`translate` returns, touches only registered pages.

### Induction from the back

**R5 · a recursive call on `ss.drop_last()`** in a proof fn with `decreases ss.len()` changes the
**context**: it is the induction hypothesis, the lemma's `ensures` for the shorter sequence. The
spec fns unfold one level at `ss` by themselves; the hypothesis supplies the rest. A call on `ss`
itself is rejected. Placeholders: `ss: Seq<Stay>`, `nights(ss)` (the stays' `cnt` added up).

| Experiment | Verifier |
|---|---|
| off R5 `r5_count(ss.drop_last());` | ✗ postcondition `days(ss).len() == nights(ss),` |
| probe `r5_count(ss);` | ✗ termination `r5_count(ss);` |

### Worked combinations

**W1 · R2:** if every booked day so far is before day 365 and a new stay ends by day 365, every
booked day after the push is. After R2's equation, `days(ss.push(s))` is `days(ss)` followed by
`stay_days(s)`, and the verifier splits an index `t` into the two parts by itself. The milestone
`lemma_registered_push` is this, with `registered` in place of `< 365`; `in_frame`'s witness frame
also needs no step there.

| Experiment | Verifier |
|---|---|
| off W1 `r2_days_push(ss, s);` | ✗ postcondition `forall\|t: int\| 0 <= t < days(ss.push(s)).len() ==> #[trigger] days(ss.push(s))[t] < 365,` |

**W2 · R5 + W1:** every stay ends by day 365, so every booked day is before day 365. With
`d = ss.drop_last()`: the hypothesis for `d` (R5), W1 on `d` and `ss.last()`, and one `=~=` that
tells the verifier `d.push(ss.last())` is `ss`, so W1's conclusion is about `ss`.

| Experiment | Verifier |
|---|---|
| off W2 `w2_all_in_year(d);` | ✗ precondition `w1_push_in_year(d, ss.last());` · ✘ `days(d).index(t) < 365` |
| off W2 `w1_push_in_year(d, ss.last());` | ✗ postcondition `forall\|t: int\| 0 <= t < days(ss).len() ==> #[trigger] days(ss)[t] < 365,` |
| off W2 `assert(d.push(ss.last()) =~= ss);` | ✗ postcondition `forall\|t: int\| 0 <= t < days(ss).len() ==> #[trigger] days(ss)[t] < 365,` |

`dma_isolation` is W2 with `in_frame` for "ends by day 365" and `registered` for "before day 365".

## Traps

- **`addr + n` can overflow `u64`** in exec code, although the same sum in the `ensures` is an
  `int`. Check `n == 0`, `addr < mr.va` and `n > mr.len` first, then compare `addr - mr.va` with
  `mr.len - n` (R6). Only then is `end = addr + n` safe.
- **The `requires` are not known inside the loop.** Restate `mr_wf(*mr)` (the `mtt` length and the
  frame bound `< 2^52`, which keeps `mtt[pg] + off` from overflowing) and `end <= mr.va + mr.len`
  (which puts the page index below `mtt.len()`). Without them the `mtt` read is "precondition not
  satisfied".
- **`pg as usize` from a `u64`** is exact only once `pg < mr.mtt.len()` is known (M217 R3). With
  the restated bounds that follows from `/` by the literal 4096, with no step.
- **The count invariant can be false before the first pass** (it mentions the page of `cur - 1`).
  When `addr` is page-aligned it happens to read `0 == 0` (`page(addr - 1) == page(addr) - 1`, since
  `/` rounds down), but when `addr` starts mid-page it reads `0 == 1`: unguarded, the check prints
  "invariant not satisfied before loop". Guard it with `cur > addr ==>` (R3).
- **The count needs the alignment disjunction** (R4): every segment but the first starts a page.
  The first segment starts mid-page at `addr`; the last may end mid-page at `end`.
- **`segs.len() == 0` at `cur == addr` comes from the addrs invariant**: `addrs` of a nonempty list
  of nonempty segments is not empty. So the count fails too when the addrs invariant is missing.
- **`addrs` does not unfold at `segs.push(s)` by itself** (R2). Call `lemma_addrs_push` before the
  push, while `segs@` still names the old list.
- **The equation `addrs(segs@) == Seq::new(…)` needs no `=~=`**: written directly in an invariant
  or `ensures`, it is proved entry by entry (M217 W1). The page arithmetic in each entry needs no
  lemma either (R1).
- **`in_frame` and `registered` are `exists`.** In this exercise no witness step is needed: the
  exec read `mr.mtt[pg as usize]` puts the frame `mr.mtt[pg]` in the context, which matches the
  trigger. Write `assert(mr.mtt[k] <= x)` for your witness `k` if one is ever missing.
- **The milestone talks about `d.push(segs.last())`, the goal about `segs`.** One `=~=` connects
  them (W2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `d + k <= start + len` without overflow | `k > len \|\| d - start > len - k` after `d < start` | R6 |
| the page and the offset of `cur` | `(cur - mr.va) / 4096`, `(cur - mr.va) % 4096` (no lemma: literal divisor) | R1 |
| a segment up to the page end or the range end | `let room = 4096 - off; let slen = if end - cur < room { end - cur } else { room };` | R1 |
| an invariant that holds only after the first pass | `invariant i > 0 ==> J` | R3 |
| every piece but the first starts a week | `invariant d == lo \|\| d == hi \|\| d % 7 == 0` | R4 |
| one piece per week touched so far | `invariant d > lo ==> c == week(d - 1) - week(lo as int) + 1` | R3, R4 |
| unfold a last-peeling spec fn at a push | `assert(ss.push(s).drop_last() =~= ss);` | R2 |
| the flattened list so far, as a sequence | an invariant `flat(xs@) == Seq::new(…)`, kept by calling the push lemma before each push | R2 |
| induction over a sequence | `decreases s.len()`, `if s.len() > 0 { lemma(s.drop_last()); … }` | R5 |
| use a push lemma on `s` | `lemma(d, s.last()); assert(d.push(s.last()) =~= s);` with `d = s.drop_last()` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
