# Check a large parameter instance

Witness construction discharges source requirements without enumerating enormous RSA-size ranges. It separates parameter validity from execution and resources.

## A small example

A table requirement $`T[i]=a^{2^i}\bmod N`$ for all relevant i can be established from a recurrence and induction. Supplying a table of the right length alone is insufficient.

A valid `requires` witness does not prove the program's semantic postcondition, compiler refinement or machine admission.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Certificates.lean](Certificates.lean)
- [Tables.lean](Tables.lean)
- [Context.lean](Context.lean)
- [WindowProducts.lean](WindowProducts.lean)
- [WindowProductWord.lean](WindowProductWord.lean)
- [RSA2048.lean](RSA2048.lean)
- [TrialLucas.lean](TrialLucas.lean)
- [RSA2048Residue/Primes.lean](RSA2048Residue/Primes.lean)
- [RSA2048Residue/Distinct.lean](RSA2048Residue/Distinct.lean)
- [RSA2048ResidueAB/Primes.lean](RSA2048ResidueAB/Primes.lean)
- [RSA2048ResidueAB/Distinct.lean](RSA2048ResidueAB/Distinct.lean)
