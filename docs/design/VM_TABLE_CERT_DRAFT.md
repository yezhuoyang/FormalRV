# VM rule 7 (draft): set-bit certificates of bounded tables

[Documentation guide](../README.md) · [Feature closure](../maintenance/FEATURE_CLOSURE_2026-11-01.md) · [System passes](QEC_TO_SYS_PASSES.md)

Status: draft. The owner approved the "table count certificate" for Pinnacle F22 on 2 November 2026. The round-5 VM edit merges it with the other approved rules, and it then needs the same independent review before any figure uses it.

## What it is for

Pinnacle's lookup table `T` has 1,603,017,344 entries at the assumed point. Its inputs know it only by its bounds, `T=bound[1603017344,0,4294967295]`. The listing writes each looked-up word bit by bit: a presence loop `for r < T[e]/2^(W-1-k) % 2` per bit, each a lattice-surgery CNOT. A bounded table's bit is charged as set, so every bit costs a full slot, set or not. The paper writes only the set bits (F22).

`compiler/analysis/residue_instance/gen_table_cert` computes `T` from the instance: N, the primes, their generators and the window products. It reads the table clauses of `Pinnacle.prog/main.spec.prog`, which store the algebraic normal form of each lookup's values. It writes a certificate: per word, its set bits; per class of words and per prime index, their sums; and an MD5 digest of `T`. The System option `table-cert` reads the certificate's per-word tables from the point. It rewrites each bit-by-bit word write into one trip per set bit, read from those tables, and the listing prints the tables and one `certificate` line.

## The rule

A top-level listing line

    certificate T pop=P pos=Q base=B width=W [md5=H]

says three things about the universally bounded input table `T` (an execution input `T=bound[extent, lower, upper]`):
- `P` and `Q` are listing tables.
- `P[i]` is the number of set bits of `T[B + i]`.
- Row `i` of `Q`, the entries `Q[i*W .. i*W + W)`, lists those bits' positions from the top bit down, padded with zeros.

`H` is the digest of `T` the certificate was computed from.

The VM refuses with `CERTIFICATE`:
- `T` that is not a universally bounded table;
- `P` or `Q` that is not a listing table;
- `Q` whose length is not `W` times the length of `P`;
- certified words past `T`'s extent;
- a count `P[i]` above `W`;
- a row whose first `P[i]` positions are not strictly descending below `W`, or whose entries after them are not zero;
- a certified word, the sum of `2^position` over its row, outside `T`'s bounds `[lower, upper]`.

- a width past the machine integers (a certificate of no words can have one: its `Q` is empty whatever `W` is);
- two certificates of one table that certify one word differently.

Every count and index in these checks is an exact integer: `B + words` against the extent and `W × words` against `Q`'s length cannot wrap.

A verdict of a listing with certificates adds two fields:
- `certificates`, one object per line: the table, its two listing tables, base, width, word count, total set bits and `table_md5`;
- `certificates_premise`: what the VM does not check. The evaluator named by `table_md5` computed `P` and `Q` from `T`'s words as above, and the listing's loops that run the set bits read them so: a loop bound `P[e − B]`, a bit index `Q[(e − B)·W + t]`.

A listing without a certificate line is unchanged: same verdict, same fields, same hash of every existing case.

## Why it is sound

The listing reads `P` and `Q` like any listing table. A loop `for t < P[e - B]` runs exactly `P[e - B]` trips, and the existing rules check each one: qubits, records, steps, services. The verdict is therefore the verdict of the listing as written; no existing check is relaxed.

What no rule can check here is that `T`'s words have the certified bits, because the VM knows `T` only by its bounds. That agreement is the certificate's claim. Nor does the VM check that the listing's rewritten loops read `P` and `Q` the way the certificate says. Both are the certificate's premise, and the verdict states them in `certificates_premise`. It rests on the evaluator that made it, which the verdict names by `table_md5`. The checks above refuse every certificate that contradicts what the VM does know: `T`'s extent and bounds, and the word width.

The compiler's rewrite keeps each set bit's trip at its own bit index, so its qubits and record slots are the original trip's. A clear bit's trip ran nothing. So the rewritten listing implements the program on every table whose words are the certified ones. The compiler's unit test checks this at small sizes (`compiler/test/table_cert.ml`), and the evaluator's test reads every block back against the table clauses (`compiler/analysis/residue_instance/pinnacle_tables_cases.ml`).

What a certificate does not cover:
- **The paper point.** There are 1.6·10⁹ certified words, above the VM's one-million-entry tables. A paper-point verdict would need the counts summed per prime, and a rule that charges a whole word-write nest by such a sum. That is not built. At the paper point the certificate gives counts, not a verdict.
- **Correctness of the evaluator.** This is a property of `Pinnacle_tables`, tested against the clauses but not proved.

## After the third review

- **C1.** A `base` near the machine integers' limit wrapped `base + words` below the extent (`k1_base_overflow`), and a huge `width` wrapped `width × words` to `Q`'s length (`k2_width_wrap`). Every check is now done in exact integers, and `Q`'s padding must be zeros. The field that asserted that the listing reads the certificate's tables in place of the bounded table is dropped. What it asserted is stated as the certificate's premise (`certificates_premise`), with what the tables say of `T`.
- Cases: `review_r5c.cases`, `a_certificate_base_past_the_machine_integers`, `a_certificate_width_past_the_machine_integers`, `a_certificate_row_is_padded_with_zeros`, `a_certificate_states_its_premise`.

## After the fourth review

- A certificate with empty `P` and `Q` and a width past the machine integers crashed the VM (`Z.Overflow`, no verdict; `k_empty2`); it is refused. Two certificates of one table must certify each common word alike (`k_dup`); certificates that agree stand. Cases: `review_r5d.cases`, `an_empty_certificate_of_a_huge_width`, `two_certificates_of_one_table_agree`, `two_certificates_that_agree`.

## Cases

`ftq_vm/ocaml/test/cases/table_cert.cases`, 14 cases:
- A certified listing runs its three set bits and reports the certificate.
- The same words read bit by bit from the bounded table charge all eight.
- Given entry by entry and read in a uniform loop, they are also charged eight.
- One refusal per check above.
- A certificate without a digest is reported with `table_md5: null`.
