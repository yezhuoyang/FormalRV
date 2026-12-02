# IonQ 2026: inputs

[Paper guide](../../README.md) · [Resource](../README.md)

| File | Content | Source |
|---|---|---|
| `Q66Representatives.txt` | The physical Pauli representatives on the Q66 factory block for every measurement layer of the factory: 190 rows, one a line, `table class target logical weight word`. `table` is the layer (`ry`, `acceptance`, `injection`, `singleton`, `dmg-triple`, `dmg-pair`), `class` the row group measured together, `logical` the name of the logical operator on the four logical qubits, `word` the Pauli on qubits 0 to 65 | arXiv:2609.05625v1, appendix "Q66 representatives for the Eastinthillation factory" (`7_appendix/gb66_representative_tables.tex`), transcribed row by row |
| `IonQCodes.codes` | The device's declarations, as one catalog for `prepare_qec --codes-from`: the three codes (Q102 `[[102, 22, 9]]` with the Walking Cat paper's logical basis, Q66 `[[66, 4, 10]]`, C6 `[[6, 2, 2]]`) and the cat declaration of the memory code, `cat CatQ102 on Q102 weight=30 verify=2`, with a physical representative of every logical Pauli product of at most three logical qubits: 43,725 rows `gives[g] L[l].. = [-] P[q]..`, the sign included, none heavier than 30 | ours: `compiler/analysis/ionq_codes/export_ionq_codes.exe` from the printed polynomials, the Walking Cat basis and `Q66Representatives.txt`; the representatives by a randomized search with a fixed seed (about 15 s). Neither paper prints these operators |

The Q66 table prints no signs and the paper prints no logical basis of Q66. `compiler/analysis/ionq_codes`
checks the table against the code built from the printed polynomials and takes Q66's basis from the table's
own names; a sign of a row is therefore fixed by that choice, not by the paper (66 of the 190 rows are the
negative of their named product in it).

The catalog is the record, not the search that wrote it: `ionq_code_cases` reads it with the shared reader
and checks every row of the cat declaration with the certificate of a cat-state measurement (the row is its
named product times checks, with its sign, at weight at most 30). The Walking Cat paper (arXiv:2604.19481)
states that such representatives exist and the IonQ paper sizes its memory cat states by that bound; the rows
are a witness of the bound, not of a minimum. `weight=30` is that bound and `verify=2` the Walking Cat
paper's number of verification rounds of a cat state. The lowering to cat-state measurements
(`prepare_qec --opt cat-measure`) takes its representatives from this declaration and writes into a `.qec`
only the rows that its statements use. The catalog has no cat declaration of Q66 or C6 yet.

| Folder | Content |
|---|---|
| [`Instance/`](Instance/README.md) | the secp256k1 point: `secp256k1.inputs` (the `--point` of the stages) and `spec.args` (the `--specialize` arguments) |
| [`Standard/`](Standard/README.md) | the layout of the paper's lanes (`IonQ.layout`), the machine with the factory contracts and the Clifford-frame premise (`IonQ.machine`), and the recipe of the run: encoded listing, system listing, VM. The system stage needs more than 24 GB of memory; no verdict exists yet |
