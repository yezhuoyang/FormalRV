# Set-bit certificates of bounded tables

[Documentation guide](../README.md) · [Resource VM](../../ftq_vm/README.md) · [Values known only by their
bounds](VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md) · [System passes](QEC_TO_SYS_PASSES.md)

A listing can write a word of a lookup table bit by bit: for each bit, a loop that runs once if the bit is
set. When the resource VM knows the table only by its bounds (`T=bound[extent, lower, upper]`), it charges
every bit as set. A program that performs only the set bits, such as the lookup of the Pinnacle audit, is
then charged too much. A *certificate* gives the VM the number and the positions of the set bits of some
words. The listing loops over those positions, and the verdict names the certificate it rests on.

## The certificate line

At the top level of a `.sysprog` listing:

```
certificate T pop=P pos=Q base=B width=W md5=H
```

- `T` is a universally bounded table of the execution inputs. `P` and `Q` are listing tables.
- `P[i]` is the number of set bits of the word `T[B + i]`.
- The entries `Q[i*W .. i*W + W)` are the positions of those bits, from the top bit down, padded with zeros.
- `H` is the digest of the table the certificate was computed from. The field may be left out.

Example, from [`table_cert.cases`](../../ftq_vm/ocaml/test/cases/table_cert.cases), with `T=bound[2,0,15]`:

```
table rvPop_T = [2, 1]
table rvPos_T_4 = [3, 0, 0, 0, 2, 0, 0, 0]
certificate T pop=rvPop_T pos=rvPos_T_4 base=0 width=4 md5=0123abcd
program[data: 4, ancilla: 0, c: 0, syndrome: 0]:
  for 0 <= e < 2 every 4000 ns:
    for 0 <= t < rvPop_T[e] every 1000 ns:
      @0 ns H data[3 - rvPos_T_4[e*4 + t]]
```

The certificate says that the two words are 9 and 4. The listing is `RESOURCE_VALIDATED` with three gates.
The same program written bit by bit over `T` is charged eight.

## What the VM checks

The VM refuses with `CERTIFICATE` when

- `T` is not a universally bounded table, or `P` or `Q` is not a listing table;
- `Q` does not have `W` entries for each entry of `P`;
- a certified word lies past the extent of `T`;
- a count is above `W`, or a row does not list that many positions in strictly descending order below `W`,
  followed by zeros;
- a certified word, the sum of `2^position` over its row, is outside the bounds of `T`;
- two certificates of one table give one word different values;
- `W` does not fit a machine integer.

All sums and products in these checks are exact integers.

## Why it is sound

The listing reads `P` and `Q` as it reads every listing table: a loop `for 0 <= t < P[e - B]` runs exactly
`P[e - B]` trips, and every other rule applies to them. The verdict is the verdict of the listing as
written, and no rule is relaxed.

Two statements are not checked, and the verdict prints them as `certificates_premise`: the words of `T` have
the certified bits, and the loops of the listing read `P` and `Q` as set-bit counts and positions. The first
rests on the program that made the certificate, which the digest names. The field `certificates` lists each
certificate with its tables, base, width, word count, number of set bits and digest.

## How a certificate is made

- [`gen_table_cert`](../../compiler/analysis/residue_instance/gen_table_cert.ml) computes Pinnacle's table
  from the instance (modulus, primes, generators) and writes the certificate. The test
  `pinnacle_tables_cases` compares its values with the table clauses of the source program.
- The System option `table-cert` of the staged compiler
  ([`sysc_table_cert.ml`](../../compiler/lib/qec_to_sys/sysc_table_cert.ml)) reads the certificate from the
  parameter point. It turns the loop over the bits into a loop over the set bits and prints the tables and
  the certificate line. A trip keeps its bit index, so its qubits and record cells are those of the original
  trip; the trip of a clear bit runs nothing. The test is `compiler/test/qec_to_sys/table_cert.ml`.

## Tests

`table_cert.cases` holds the example, the forms without a certificate, and a listing for each refusal.
`review_r5c.cases` and `review_r5d.cases` hold values at the edge of machine integers, the padding, and
pairs of certificates. All run with `dune runtest --root ftq_vm/ocaml`.

## Limits

- `P` and `Q` are printed in the listing, one entry of `P` and `W` entries of `Q` for each word. Pinnacle's
  table has about 1.6·10⁹ words at the assumed point, which is too many. A certificate by sums over many
  words does not exist.
- The program that computes the table is tested and not proved.
