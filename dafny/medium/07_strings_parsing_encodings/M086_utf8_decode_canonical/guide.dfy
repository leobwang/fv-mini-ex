/* Guide for M086 (UTF-8: the decoder accepts only shortest forms).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M086_utf8_decode_canonical/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M086` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (decimal digits,
not bytes and not base 64). There is no Part W: R1's last probe already calls R2's helper inside
a branch, which is how Canonical combines them, and R3 stands alone in Complete.
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices), and
`Maybe`/`Option` results read with `.Just?` and `.get` (E097).
*/
module M086Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: the guide's stand-in for the exercise's Option<T>. A value is Nothing or Just(v);
  // r.Just? says which, and r.get is v (allowed only where r.Just? is known).
  datatype Maybe<T> = Nothing | Just(get: T)

  // Read2(d): read a decimal number of one or two digits from the front of d (each digit an int
  // 0 .. 9). Just((value, digits read)), or Nothing when d does not start with a digit. Like the
  // exercise's decoder it is a chain of cases, each with its own length and range tests.
  function Read2(d: seq<int>): Maybe<(int, nat)>
  {
    if |d| >= 2 && 0 <= d[0] <= 9 && 0 <= d[1] <= 9 then Just((d[0] * 10 + d[1], 2))
    else if |d| >= 1 && 0 <= d[0] <= 9 then Just((d[0], 1))
    else Nothing
  }

  // Q10(h, l): the quotient and remainder of h * 10 + l by 10, for a digit l. The divisor is the
  // literal 10, so the verifier proves it with an empty body.
  lemma Q10(h: int, l: int)
    requires h >= 0 && 0 <= l < 10
    ensures (h * 10 + l) / 10 == h && (h * 10 + l) % 10 == l
  {
  }

  // ==== Part R ===============================================================================

  // R1 · `if F(x).get.1 == k { … }` changes the CONTEXT. F is a chain of cases, and its result
  // alone does not say which case fired. Testing a part of the result that only one case
  // produces (here: two digits read) makes that case's tests known inside the branch: the
  // length, and the range of every digit. Outside the branch only what holds in every case is
  // known. A lemma call that needs those tests (R2's helper) belongs inside the branch.
  // R1 has no `// ◀` step to toggle: its experiments are the five probes, three before the if
  // and two inside it.
  lemma R1_branch(d: seq<int>)
    requires Read2(d).Just?
  {
    // ? assert 1 <= Read2(d).get.1 <= |d|;
    // ? var x := d[1];
    // ? Q10(d[0], d[1]);
    if Read2(d).get.1 == 2 {
      // ? assert |d| >= 2 && 0 <= d[1] <= 9;
      // ? Q10(d[0], d[1]); assert Read2(d).get.0 / 10 == d[0];
    }
  }

  // R2 · a call of a helper lemma with a LITERAL divisor, at one layer of a number, changes the
  // CONTEXT. Write h * 1000 + a * 100 + b * 10 + c in layers, ((h * 10 + a) * 10 + b) * 10 + c;
  // Q10 at a layer gives that layer's quotient and remainder by 10 outright. The verifier can find
  // each such fact alone, but not all of them at once: without the call it runs out of resource.
  // Here one call, at the middle layer, is enough (a call at the outer layer alone is not).
  lemma R2_digits(h: int, a: int, b: int, c: int)
    requires h >= 0 && 0 <= a < 10 && 0 <= b < 10 && 0 <= c < 10
    ensures var t := h * 1000 + a * 100 + b * 10 + c;
      [t / 1000, t / 100 % 10, t / 10 % 10, t % 10] == [h, a, b, c]
  {
    // ? assert (h * 100 + a * 10 + b) / 10 == h * 10 + a;
    Q10(h * 10 + a, b);         // ◀ R2
  }

  // R3 · `assert t / 1000 == t / 10 / 10 / 10;` changes the CONTEXT. A quotient by 1000 is three
  // quotients by 10 in a row. The verifier proves that in one step when asked, but it does not
  // think of it while it rebuilds t from its digits: without the assert it runs out of resource.
  lemma R3_nested(t: int)
    requires t >= 0
    ensures t / 10000 * 10000 + t / 1000 % 10 * 1000 + t / 100 % 10 * 100 + t / 10 % 10 * 10
            + t % 10 == t
  {
    // ? assert t == t / 10 * 10 + t % 10;
    assert t / 1000 == t / 10 / 10 / 10;   // ◀ R3
  }
}
