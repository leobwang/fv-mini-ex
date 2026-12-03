/* Guide for E027 (Uppercase string).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E027_uppercase/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E027` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: none; the exercise uses R1–R3 directly (a char function, then a recursion over a string).
Assumed: E003 (functions, `ensures`, the conditional expression `if … then … else`), sequences and
slices `s[1..]`.
*/
module E027Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions each entry declares: digits ('0' … '9') and their values (0 … 9),
  // and the reverse of a string. No letters change case here.

  // ==== Part R ===============================================================================

  // R1 · char literals, comparisons on chars, and `c as int`. A char is a Unicode character; 'a'
  // is a literal. Chars are ordered by their code, and comparisons chain: `'0' <= c <= '9'` means
  // `'0' <= c && c <= '9'`. `c as int` is the code as a number ('0' as int == 48), so arithmetic on
  // characters goes through int. Changes the CONTEXT: the verifier knows the code of every literal,
  // and a comparison of chars is a comparison of their codes.
  function R1_DigitVal(c: char): int
    requires '0' <= c <= '9'
    ensures 0 <= R1_DigitVal(c) <= 9
  {
    // ? assert '0' as int == 48;
    // ? assert c as int <= 57;
    c as int
    - '0' as int            // ◀ R1
  }

  // R2 · `e as char` converts an int back to a char, and changes the GOAL LIST: one more goal,
  // "e is a valid char code" (0 to 0x10FFFF, minus the surrogates 0xD800 to 0xDFFF). The fact
  // that makes it fit must be known at that point: here it comes from the requires; inside the
  // then-arm of `if g then … else …` it can come from the guard g. Afterwards the verifier knows
  // `(e as char) as int == e`.
  function R2_DigitChar(n: int): char
    requires 0 <= n <= 9
    ensures '0' <= R2_DigitChar(n) <= '9'
    ensures R2_DigitChar(n) as int - '0' as int == n
  {
    // ? var bad := (n - 10) as char;
    // ? assert (n + 48) as char as int == n + 48;
    (n
    + '0' as int            // ◀ R2
    ) as char
  }

  // R3 · `string` is `seq<char>`: `""` is the empty sequence, `"ab" == ['a', 'b']`, and every
  // sequence operation works (`|s|`, `s[i]`, `s[1..]`, `[c] + s`, `s + t`). A recursive function
  // over a string changes the CONTEXT at its recursive call: the verifier knows the function's
  // `ensures` for the smaller argument (that is the induction hypothesis) and can unfold the body
  // one level, but it does not do the induction itself. So a later `ensures` that indexes the
  // result needs an earlier one that gives its length.
  function R3_Rev(s: string): string
    ensures |R3_Rev(s)| == |s|                                          // ◀ R3
    ensures forall i :: 0 <= i < |s| ==> R3_Rev(s)[i] == s[|s| - 1 - i]
  {
    // ? assert "ab" == ['a', 'b'];
    if |s| == 0 then
      // ? assert s == "";
      ""
    else
      // ? assert s == [s[0]] + s[1..];
      R3_Rev(s[1..]) + [s[0]]
  }

  // A caller of R3_Rev knows its ensures for any string t, and on a short literal the verifier
  // also evaluates the body.
  method R3_use(t: string)
  {
    // ? assert |R3_Rev(t)| == |t|;
    // ? assert R3_Rev("ab") == "ba";
  }
}
