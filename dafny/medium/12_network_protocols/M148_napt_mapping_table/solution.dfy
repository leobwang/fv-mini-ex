// M148 | NAPT mapping table stays a bijection | 10-15 min | method, map, map update, two-map inverse invariant, search loop, loop invariant, early return, Option, RFC 4787 NAPT
// GOAL
//   A NAPT (network address and port translator, the box between a home network and the
//   internet) gives each inside endpoint (Endpoint(ip, port)) an external port from its pool
//   [LO, LO + POOL), POOL = 8. It follows RFC 4787 endpoint-independent mapping with no expiry:
//   an endpoint keeps its port for every destination, forever. The table holds two maps:
//   out (endpoint -> external port, for traffic going out) and inb (external port -> endpoint,
//   for return traffic). Valid(t) has three conjuncts: the pool conjunct (every port in out
//   is in the pool), the out conjunct (each endpoint's port leads back to it through inb) and
//   the inb conjunct (each port of inb leads back to it through out). So out and inb are
//   inverse (each undoes the other), and the given lemma NoSharedPort holds: no two endpoints
//   share a port, and return traffic to port q reaches exactly inb[q]. Implement Translate(t,
//   src), the translation of an outgoing packet from src. If src has a mapping, it keeps it;
//   otherwise search the pool with a loop for a free port (not a key of inb) and map src to it.
//   Ensures: Valid(t'); every existing mapping is unchanged; on Some(q), src maps to q and back
//   and the endpoints of out' are those of out plus src (nothing else is added); on None, src
//   had no mapping, every pool port is taken, and t' == t. (The search need not find the
//   lowest free port; any free one is right.) `:|` is banned outside the spec: picking a free
//   port by such-that skips the search loop the exercise is about.
// BANNED: :|
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(v: T)

// RFC 4787 NAPT, endpoint-independent mapping, no expiry; a pool of POOL external ports.
const LO: nat := 0xC000      // 49152: the first port of the pool
const POOL: nat := 8         // the pool is [LO, LO + POOL)

datatype Endpoint = Endpoint(ip: nat, port: nat)

datatype Table = Table(out: map<Endpoint, nat>, inb: map<nat, Endpoint>)

ghost predicate Valid(t: Table)
{
  && (forall e :: e in t.out ==> LO <= t.out[e] < LO + POOL)                   // pool conjunct
  && (forall e :: e in t.out ==> t.out[e] in t.inb && t.inb[t.out[e]] == e)    // out conjunct
  && (forall q :: q in t.inb ==> t.inb[q] in t.out && t.out[t.inb[q]] == q)    // inb conjunct
}

// Given: in a valid table no two inside endpoints share an external port.
lemma NoSharedPort(t: Table, e1: Endpoint, e2: Endpoint)
  requires Valid(t) && e1 in t.out && e2 in t.out && t.out[e1] == t.out[e2]
  ensures e1 == e2
{
}
// END SPEC

/* SKELETON · Translate
  1. src may already have a mapping. Endpoint-independent mapping means it keeps it, and the
     table stays as it is. Mapping src a second time would replace an old entry of out (R1)
     and leave inb pointing at src from its old port.                                         R1
  2. Otherwise search the pool, from LO, for a port that is not a key of t.inb. Two
     invariants: where the cursor may be, and "every port the search has passed is taken".  R2
  3. When the search runs off the end of the pool, report None with t unchanged; the second
     invariant at the end of the pool is the exhaustion clause of the None ensures.        R2, W1
  4. Otherwise the port found is free and src is new: add the pair to both maps. Both
     freshness facts are what keep out and inb inverse (R3); Valid needs no further step.  R1, R3
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): five errors, four "a postcondition could not be proved on this return path" at
  the body's opening `{` (related locations: Valid(t') with, one each, the pool conjunct and
  the out conjunct of Valid; the forall of the unchanged-mappings ensures; and the `!in` of
  src !in t.out in the None ensures) and "out-parameter 'p', which is subject to
  definite-assignment rules, might be uninitialized at this return point". Steps 2–4 without
  step 1: three postcondition errors, two at the `{` (related locations: Valid(t') with the
  inb conjunct of Valid, and the unchanged-mappings forall) and one at the None return
  (related location: the `!in` of src !in t.out). Without the "taken" invariant of step 2: one
  postcondition error at the None return, related location the forall of the None ensures.
  Without the cursor invariant: one at the `{`, related locations Valid(t') and the pool
  conjunct of Valid. Without step 3 (no None return): the same error. Step 4 with only out
  updated, or with a port that is already taken: one at the `{`, related locations Valid(t')
  and the out conjunct.
*/

// BEGIN SPEC
method Translate(t: Table, src: Endpoint) returns (t': Table, p: Option<nat>)
  requires Valid(t)
  ensures Valid(t')
  ensures forall e :: e in t.out ==> e in t'.out && t'.out[e] == t.out[e]
  ensures p.Some? ==> src in t'.out && t'.out[src] == p.v && p.v in t'.inb && t'.inb[p.v] == src
  ensures p.Some? ==> t'.out.Keys == t.out.Keys + {src}
  ensures p.None? ==> src !in t.out && (forall q :: LO <= q < LO + POOL ==> q in t.inb) && t' == t
// END SPEC
{
  // WHY: endpoint-independent mapping: a src that already has a port keeps it. Mapping it again
  // would overwrite out[src] and leave inb pointing at src from its old port (R1).
  if src in t.out {
    return t, Some(t.out[src]);
  }
  var q := LO;
  while q < LO + POOL && q in t.inb
    invariant LO <= q <= LO + POOL
    // WHY: "every port passed is taken"; at q == LO + POOL it is the exhaustion clause of None.
    invariant forall r :: LO <= r < q ==> r in t.inb
  {
    q := q + 1;
  }
  if q == LO + POOL {
    return t, None;
  }
  // WHY: q is not a key of t.inb and src is not a key of t.out: both are needed to keep the
  // maps inverse (R3).
  t' := Table(t.out[src := q], t.inb[q := src]);
  p := Some(q);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three cases: src already has a mapping (keep it, and the table: R1 shows what a second
    mapping would break), the pool is full (None), or a free port is found (add the pair to
    both maps: R3).
H2. The search is R2 / W1 over [LO, LO + POOL), with "taken" meaning a key of t.inb. The
    invariants: LO <= cursor <= LO + POOL, and every port from LO up to the cursor is a key of
    t.inb. Check src in t.out before the search.
H3. invariant LO <= q <= LO + POOL   invariant forall r :: LO <= r < q ==> r in t.inb
    (loop guard: q < LO + POOL && q in t.inb), then None when q == LO + POOL, and otherwise
    t' := Table(t.out[src := q], t.inb[q := src]);
*/
