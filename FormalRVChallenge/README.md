# FormalRVChallenge: the statements `lake comparator` judges

[FormalRV](../README.md) · [Verifier](../FormalRV/Verifier/README.md) · [Lean tests](../FormalRVTest) · [Conventions](../docs/reference/CONVENTIONS.md)

`Statements/` states headline theorems of the library with `sorry` in place of each proof. `Proofs/` gives
each of those names the statement and the proof of the library's theorem. `lake comparator` builds both,
exports the named theorems with everything they depend on, and accepts only when

- every statement in `Proofs/` is the statement written in `Statements/`, over the same definitions;
- the proofs use no axiom outside `propext`, `Quot.sound` and `Classical.choice`;
- Lean's kernel accepts the exported proofs when it checks them again in a process of its own. With
  `--paranoid` the other checkers shipped with Lean (`lean4lean`, `nanoda`, `con-leche`, `con-ron` and the
  paranoid mode of `leanchecker`) must accept them as well.

[`#verify_clean`](../FormalRV/Verifier/README.md) checks the axioms under a declaration in the module that
proves it. The comparator adds two things. The statements a reader reviews are in a short file of their
own, and that file is compared with what the library proves. The proofs are checked a second time, from
an export, outside the session that elaborated them.

## Layout

| File | Holds |
|---|---|
| `Statements/Core.lean` | 14 statements from the default target: the sequencing and loop rules of the QParam program logic, the peak bound of phase estimation, the Cuccaro adder, the CSS syndrome circuit, code surgery (the structural gadget and the measurement instrument), the decoding rule, resource soundness of the system checks, soundness of the system-call checker, and the three runtime theorems |
| `Proofs/Core.lean` | the same 14 names in `FormalRV.Headline`, each `theorem name : type_of% @T := @T` for the library's theorem `T`, so that the statement compared is the one the library proves |
| [`../comparator.json`](../comparator.json) | the two modules, the theorem names and the permitted axioms |
| `Statements/Compiler.lean` | the two compilers: the printed `.qppm` artifact meets the specification of its `.prog` source, the compiled `.qec` program implements its `.qppm` source, and the two together |
| `Statements/Shor.lean` | the success probability of Shor's algorithm, for a given multiplier and with the verified one; the recoverable mass of the Ekerå–Håstad distribution; the two-register discrete logarithm |
| `Statements/<Paper>.lean` | the headline theorems of one paper audit: the program meets its printed specification, the success probability at the paper's point, and for some papers the Toffoli count |
| `Proofs/<Name>.lean`, `<Name>.json` | for each of these files, the bindings and the configuration |
| `Controls/ChangedBound.lean`, `Controls/ChangedBound.json` | a control the comparator must reject: the peak bound stated with `5/π²`, judged against `Proofs/Core.lean` |
| `Controls/Unproved.lean`, `Controls/Unproved.json` | a control the comparator must reject: the sequencing rule with `sorry` for its proof, judged as a solution of `Statements/Core.lean` |

The three folders form the library `FormalRVChallenge` of `lakefile.toml`. It is outside `FormalRV`
because the statements are `sorry`, and it is not a default target.

## What a verdict rests on

- The definitions the statements name. They come from the `FormalRV` modules that `Statements/` imports,
  and the comparator checks that the solution uses the same ones. Reading a statement means reading
  those definitions.
- `lakefile.toml`, `lake-manifest.json` and the dependencies they name.
- The kernel: Lean's own, or with `--paranoid` at least one of the six.
- A build that starts from a clean checkout. The sandbox needs `bubblewrap`, so a verdict comes from
  Linux.

## Check

```sh
lake comparator              # Linux with bubblewrap, from a clean checkout
lake comparator --paranoid   # the same, with every bundled checker
lake comparator --config FormalRVChallenge/Gidney2025.json   # one paper
```

The two controls show that an acceptance means something. Each must end with exit code 1:

```sh
lake comparator --config FormalRVChallenge/Controls/ChangedBound.json
# error: Challenge and solution theorem statement do not match: 'FormalRV.Headline.qpe_prob_peak_bound'
lake comparator --config FormalRVChallenge/Controls/Unproved.json
# error: Illegal axiom detected: 'sorryAx'
```

`.github/workflows/comparator.yml` runs the judgement and the two controls, started by hand, with the
configuration as its input.

On Windows and macOS `lake comparator --inadvisably-no-sandbox` runs the same comparison without the
sandbox. It shows that the statements match and which axioms are used; it is not a verdict.

`LEAN_NUM_THREADS=2 lake build FormalRVChallenge` builds the library alone.

## Adding a theorem

1. State it in a file of `Statements/` inside `namespace FormalRV.Headline`, with `sorry` as its proof and
   a docstring that says in plain words what it claims. Open the namespaces of the theorem's own module
   in a `section`, so that the statement reads as it does there.
2. Give the same name to the library's theorem in the matching file of `Proofs/`.
3. Add the full name to `theorem_names` in the configuration of that file: `comparator.json` for
   `Core.lean`, `<Name>.json` for the others.

A theorem of a paper audit goes in the file named after the paper. Each such file has a configuration
of its own because its build is that paper's target and not the default one.
