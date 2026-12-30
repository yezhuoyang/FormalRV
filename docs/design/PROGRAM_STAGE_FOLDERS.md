# Program stages as folders

[Documentation guide](../README.md) · [Compiler](../../compiler/README.md) ·
[Resource VM](../../ftq_vm/README.md) · [Paper audits](../../FormalRV/Audit/README.md)

A program stage (`.prog`, `.qppm`, `.qec` or `.sysprog`) of this repository is a folder. Shared declarations
are in one file, each gadget and each specification has its own file, and a list says how the files are
joined. A reviewer can then open one gadget. Every tool sees the joined text, which is the program.

## Layout

The stage [`GadgetLoop.qppm`](../../FormalRV/Examples/QParamPPM/GadgetLoop.qppm) has one gadget, `zzm`:

```text
GadgetLoop.qppm/
  sources            the list of files, one per line, in the order in which they are joined
  GadgetLoop.qppm    the header
  zzm.qppm           the gadget
  main.qppm          the program
  main.spec.qppm     its specification
```

| Member | Holds |
|---|---|
| `NAME.<ext>` | the header: parameters, definitions, codes, machine, and the specifications that stand among them |
| `<gadget>.<ext>` | the implementation of one gadget, with its `exit` block |
| `<gadget>.spec.<ext>` | the specification of that gadget |
| `main.<ext>` | the program, with the declarations written after it |
| `main.spec.<ext>` | the specification of the program |

A gadget named like the header, `main` or `sources` gets the file `<gadget>.gadget.<ext>`. The characters
`\ / : * ? " < > |` become `_` in a file name. A name longer than 64 characters is cut to its first 40, `__`
and 12 hexadecimal digits of its MD5, because Windows limits the length of a path. The text of the member
keeps the full name.

The text of a stage is its members joined in the order of `sources`. It is equal, byte for byte, to the single
file that was split, so a digest, a Lean proof about the text and a VM run do not depend on the form. A file
whose blocks cannot be grouped without changing their order is not split. Line numbers in error messages count
lines of the joined text.

## Layout `machine`

A listing is compiled for one machine. In this layout the machine is a member of its own:

```text
NAME.sysprog/
  sources
  NAME.machine            the `machine` block and the `spec` blocks directly after it, equal to the input file
  NAME.sysprog            the header: the other declarations
  <gadget>.spec.sysprog   the generated contract of a gadget that some call reaches
  <gadget>.sysprog
  main.spec.sysprog
  main.sysprog
```

A folder has this layout when its `sources` starts with `NAME.machine`, and every writer keeps it. The text
must start with a complete `machine` block, and a specification in `NAME.machine` cannot name a gadget or the
program. A text with a `#` is refused, because a writer that drops comments would change the machine.

## Reading and writing

Read a stage only with these functions. They accept a folder and a single file.

| Language | Read | Write |
|---|---|---|
| OCaml | `Artifact_io.read_file` | `Artifact_io.write_file` |
| Lean | `FormalRV.ProgramSource.readText`, `readBytes`; `program_str "path"` in place of `include_str` | `writeText`, not for the layout `machine` |
| Python | `read_program`, `read_program_bytes`, `iter_programs` in `scripts/program_sources.py` | `write_program` |

`iter_programs` finds stages below a folder and returns a stage folder as one program, never its members. A
search by suffix would find the members as well. A writer keeps the form of its target: a folder is written
beside the old one and then exchanged with it, and a new target is a single file.

```sh
python3 scripts/program_sources.py split [--layout machine] FILE OUT.qppm   # write the folder, check the join
python3 scripts/program_sources.py join DIR [OUT]                           # print or write the joined text
python3 scripts/program_sources.py check DIR FILE                           # compare the join with a file
python3 scripts/program_sources.py survey FILE...                           # show the plan, write nothing
```

The rule is implemented in OCaml (`compiler/lib/syntax/program_source.ml`) and in Python
(`scripts/program_sources.py`).

The programs under `FormalRV/` are folders. Fixtures of the tests and output of the compiler outside
`FormalRV/` are single files. Lake does not track the files that a Lean module reads: after a change of a
program, the modules that read it must be rebuilt.

## Machine points

A machine point is a listing compiled for one machine and one set of inputs, kept with the evidence for its
verdict. The tool [`point_folder`](../../ftq_vm/ocaml/points) installs and verifies it.

```text
<paper>/Resource/Reports/PaperPoint/      the point of the paper; its stage folder is at the root of the audit
  machine.ref.json  inputs.ref.json  listing.ref.json    path and MD5 of the three files
  compile.report.json                                    the report of the compiler
  vm.json                                                the output of the VM
<paper>/Resource/Sensitivity/README.md    the index: a table with the columns `point` and `verdict`
<paper>/Resource/Sensitivity/<point>/     the same program on another machine
  NAME.machine  inputs.ref.json  compile.report.json  vm.json
  NAME.sysprog/                                          the stage folder, layout `machine`
```

The report of the compiler (`qec_sys_staged --report`) names its files by the fields `machine_md5`,
`point_md5` (the inputs) and `listing_md5`.

- **A compact point** has no stage folder. Its listing can be compiled again from what the report names.
- **A refused compile** has a report with `"status": "REFUSED"` and the message, and neither a listing nor a
  verdict.
- **A verdict other than `RESOURCE_VALIDATED`** is installed only with `--accept-refusal`, and passes only if
  the index records exactly this verdict.
- A sensitivity point needs an installed paper point, and its machine must differ from that of every other
  point.

### Three levels of checking

| Level | What it shows | What it does not show |
|---|---|---|
| 1. The folder | No links, the stage folder is the split of its own text, the machine member equals the input, every referenced file has its MD5. Every contract is complete: a gadget's has `qubits`, `runtime`, `service_window` and the six services, the program's has `qubits` and `runtime` | which gadgets a run reaches |
| 2. The stored verdict | `vm.json` names the MD5 of this listing, machine and inputs, the default mode with `--require-specs`, and the SHA-1 of the VM sources in this repository. For a validated point the peak and every reservation lie within the machine, and the contracts that the VM checked are those of the folder | that the VM wrote the file |
| 3. A new run | The VM is run again and gives the same output, apart from time, paths and memory settings. Before that it must answer for a new listing with a random number, so a program that replays a file fails | that the executable was built from these sources |

`python3 scripts/check_audit_layout.py` applies levels 1 and 2 to every point, and level 3 with
`--rerun VM_EXE`. It finds the tool at the build path below, or by the variable `FORMALRV_POINT_FOLDER`.

Because a verdict names the hash of the VM sources, a change of `resource_vm.ml` or `symsum.ml` makes every
stored verdict fail level 2 until the VM has run again.

### The tool

```sh
dune build --root ftq_vm/ocaml ./points/point_folder.exe
P=ftq_vm/ocaml/_build/default/points/point_folder.exe
$P verify DIR --root . [--paper] [--recorded VERDICT] [--rerun VM_EXE]
$P install OUT --root . --name NAME --machine FILE --inputs FILE --compile-report FILE \
   [--listing STAGE --vm-json FILE] [--accept-refusal]
$P install-paper OUT --root . --stage PAPER_ROOT/NAME.sysprog --machine FILE --inputs FILE \
   --listing STAGE --compile-report FILE --vm-json FILE [--accept-refusal] [--replace]
$P recover OUT --root . [--stage PAPER_ROOT/NAME.sysprog]
dune build --root ftq_vm/ocaml @points/test/runtest
```

`--root` is the repository whose files and VM sources the point is compared with; it has no default. `facts`
and `index` print JSON for `check_audit_layout.py`.

| Exit status | Meaning |
|---:|---|
| 0 | installed, verified or recovered |
| 1 | refused; nothing has changed |
| 2 | the command line is not understood |
| 3 | installed, but an old folder could not be removed (`INSTALLED_WITH_LEFTOVER`) |

`install-paper` exchanges the stage folder and the `PaperPoint` folder together. It builds and checks both
beside their targets, exchanges them, checks again, and removes the old ones last. After an interruption
`recover` completes the exchange or puts the old folders back.

The files of a point are tied by MD5, so git must not change their line endings; `.gitattributes` turns the
conversion off for the whole repository.
