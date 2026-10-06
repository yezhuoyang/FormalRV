# Program stages as source folders

Owner decision, 2026-10-01: a program stage is reviewed like a C++ project. The shared declarations sit in
a header, each gadget's implementation and specification sit in their own files, and building the stage
compiles the list of sources against that header.

## Layout

A stage `NAME.<ext>` (`.prog`, `.qppm`, `.qec`, `.sysprog`) is a folder at the same path:

```
NAME.<ext>/
  sources              the build list: member file names, one per line, in join order
  NAME.<ext>           the header: params, defines, codes, machine, ... and the specs that stand among them
                       (a .sysprog's gadget prototypes)
  <gadget>.<ext>       one gadget's implementation, with its `exit` block
  <gadget>.spec.<ext>  that gadget's specification
  main.<ext>           the main program, with the declarations written after it (its `resource`, `witness`, ...)
  main.spec.<ext>      the main program's specification
```

A gadget named like the header, `main` or `sources` gets `<gadget>.gadget.<ext>`. The characters `\/:*?"<>|`
in a gadget name become `_` in its file name.

The stage's text is the listed members concatenated in order. It is byte-identical to the single file it
was split from, so parses, digests, Lean proofs that read the text, and VM runs all see exactly the same
string. A split never reorders: a file whose blocks cannot be grouped contiguously is refused, not
rearranged. Error line numbers are line numbers of the joined text.

## Layout `machine`

Owner decision, 2026-10-05: the machine a listing was compiled for is the compiler's input, and the stage
folder shows it as a member. A folder opts in; every other folder keeps the layout above.

```
NAME.<ext>/
  sources
  NAME.machine         first in `sources`: the text's leading `machine` block and the `spec` blocks directly
                       after it (the factory contracts), byte-equal to the machine input file
  NAME.<ext>           the header: the declarations that follow (census line, params, tables)
  <name>.spec.<ext>    a spec that names no gadget (for example `spec maintenance`)
  <gadget>.spec.<ext>  the gadget's generated specification, beside
  <gadget>.<ext>       its implementation; a gadget no call reaches has no spec member
  main.spec.<ext>  main.<ext>
```

The rule (`plan(..., layout='machine')`, OCaml `plan ~layout:Machine`): the text must start with a complete
`machine` block; that block and the `spec` blocks directly after it, up to the first block of another kind,
are `NAME.machine`; a spec there that names a gadget or the program is refused. Everything else follows the
plain rule. A folder whose `sources` starts with `NAME.machine` has this layout, and every writer keeps it;
`split --layout machine` and `Artifact_io.write_file ~layout` create it. `NAME.machine` is the only member
whose extension is not the stage's.

A text in this layout holds no `#`: a writer that drops comments (the OCaml one does) would otherwise change
the machine member, so both planners refuse such a text with the same message instead of writing it.

## Machine points

One compiled point (a machine input and an execution input) is one complete folder, installed and verified
by `scripts/point_folder.py` and checked by `scripts/check_audit_layout.py`:

```
<paper>/Resource/Reports/PaperPoint/        the paper point, whose stage folder is at the paper root
  machine.ref.json  inputs.ref.json  listing.ref.json      {"path", "md5"} of the machine input, the
                                                           execution inputs and the root stage folder
  compile.report.json  vm.json
<paper>/Resource/Sensitivity/README.md      the index: a table with the columns `point` and `verdict`
<paper>/Resource/Sensitivity/<point>/       a variation of the paper point: another machine
  NAME.machine          this point's machine input
  inputs.ref.json       {"path": the execution inputs, "md5"}
  NAME.<ext>/           the stage folder, layout `machine`; its member NAME.machine equals the file above
  compile.report.json   the compiler's report ({"status": "REFUSED", "message", "md5": {machine, point}} and
                        no listing, no verdict, for a refused compile)
  vm.json               the VM's standard output: default mode, --json --require-specs --machine --inputs
```

A sensitivity point needs an installed paper point, and its machine differs from the paper point's and from
every other point's. A verdict other than `RESOURCE_VALIDATED` (the VM's `ERROR <code>`, or `REFUSED` for a
refused compile) is installed only with `--accept-refusal` and passes only when the index row of the point
records exactly that verdict.

What the checks show, from weakest to strongest:

1. **The folder.** Computed from the files: neither the point folder nor its stage folder nor a member is a
   link or junction, and none resolves outside the paper's folder; the stage folder is the split of its own
   text in the machine layout; the machine member is byte-equal to the machine input; every referenced file
   has its recorded md5. Every spec is the full generated block: a gadget spec holds exactly `qubits`,
   `runtime`, `service_window` and the six services, the program spec exactly `qubits` and `runtime`, all
   literals. A spec names a gadget, the program or a maintenance contract, and a gadget with a spec is
   reached by some `call` statement (`call g(...)`, `call uncompute g(...)`, or a maintenance contract's
   `round_body`). Which gadgets a run reaches is the VM's finding, not this level's.
2. **The stored verdict.** `vm.json` carries the block `provenance` that the VM writes under
   `--require-specs`: `listing_md5`, `machine_md5`, `inputs_md5` (compared with the md5 the tool computes of
   the joined listing, the machine member and the inputs file), `mode` (must be `"default"`),
   `require_specs` (true), `bounds_only` and `loc_count_only` (false), and `vm_source_sha1`,
   `vm_symsum_sha1` (must equal the sha1 of `ftq_vm/ocaml/resource_vm.ml` and `symsum.ml` of the tree). A
   validated verdict also needs `full_resource_validation` true, `inferred_gadget_specs` empty, a `machine`
   echo equal to the machine member field by field, `peak_qubits_upper_bound` and every entry of
   `service_reservations` within the machine member's values, and `contracts` (one entry per gadget whose
   contract the VM checked) naming exactly the gadgets that have a spec member; `unreached_gadgets` and the
   compile report's `unreached` are the rest. No absolute path is stored. This catches a verdict of another
   listing, machine, inputs, mode or VM source. It does not show that a VM wrote the file.
3. **The VM itself.** `point_folder.py verify DIR --rerun VM_EXE` first gives the executable a one-off
   listing holding a random number, which it must answer with that listing's md5 and the tree's source
   hashes (a program that replays a stored file cannot); then it runs the VM on the folder (every
   `FORMALRV_*` and `V44_*` variable removed) and requires its JSON to equal the stored one apart from
   `cpu_seconds` and path strings. Only this level re-executes. `check_audit_layout.py` runs levels 1 and 2
   and says so; `check_audit_layout.py --rerun VM_EXE` adds level 3 for every point.

`install-paper` replaces the paper root's stage folder and the `PaperPoint` folder together. Both are built
and checked beside their targets (`.NAME.<ext>.installing/NAME.<ext>`, `.PaperPoint.installing`); the marker
`.NAME.<ext>.installing/SWAPPING` is written; the old folders are moved aside (`.NAME.<ext>.replaced`,
`.PaperPoint.replaced`) and the new ones in; the point is checked again; only then are the old folders
removed. A failure before that last check puts everything back (exit 1). A failure while removing the old
folders leaves the new ones installed and is reported as `INSTALLED_WITH_LEFTOVER` (exit 3). After a kill,
`point_folder.py recover OUT_DIR --stage STAGE` (also run by the next `install-paper`) reads the
dot-folders and prints what it does: without the marker nothing was moved, and the staging folders are
removed; with the marker and both new folders in place and passing the check, the install is completed;
otherwise the old folders are moved back. A state no interrupted run leaves is refused and named.

Line endings: the points are tied by md5 of file bytes, so `.gitattributes` marks, per paper that uses
point folders, the point folders, the paper-root `.sysprog` folder and `Resource/Inputs` as `-text`, and the
two VM source files. A paper is added there when it adopts point folders; a machine or inputs file kept
elsewhere needs the same attribute.

## Tools

`scripts/program_sources.py`:

| command | effect |
|---|---|
| `split [--layout machine] FILE OUT.<ext>` | write the folder, then check the join |
| `join DIR [OUT]` | print or write the joined text |
| `check DIR FILE` | compare a folder's join with a file |
| `survey [--layout machine] FILE...` | plan only |
| `convert ROOT SNAPSHOT [--exclude T]... [--apply]` | convert every single-file stage under ROOT, moving the originals into SNAPSHOT |
| `restore SNAPSHOT ROOT` | undo `convert` |

The OCaml port of the split rule is `compiler/lib/syntax/program_source.ml`. It agrees with the Python rule on
all 1132 corpus files.

## Readers and writers

Every reader accepts both forms:

- **OCaml:** `Artifact_io.read_file`, `Progc.read_file` and `Qppm_parse.parse_path` read both forms
  (`Program_source.join` does the joining). A walker never descends into a stage folder.
- **VM:** `ftq_vm/ocaml/resource_vm.ml` reads through `stage_text`, and `ftq_vm/sysprog.py` `parse_source`
  through `read_program_bytes`.
- **Lean:** `FormalRV.ProgramSource.readText` / `readBytes` (`FormalRV/QParamSpec/Core/ProgramSource.lean`),
  and `program_str "rel/path"` (`ProgramStr.lean`), the program form of `include_str`. `writeText` re-splits
  with the plain rule: it must not be pointed at a folder in the machine layout (the point check refuses
  the result).
- **Python:** `read_program`, `read_program_bytes`, `is_stage_folder`, and `iter_programs`. `iter_programs`
  works like `rglob`, but yields a stage folder as one program and never its members.

Writers keep the target's form. A target that is already a folder is rewritten as a folder: it is built
beside the target, then swapped in. A new target, or one that is a single file, is written as a single file.
`split` turns a single file into a folder.

## Scope

The programs under `FormalRV/` (Examples, Audit, Arithmetic) are folders. The regression fixtures in
`compiler/test`, `compiler/examples` and `ftq_vm/listings`, and every compiler output in scratch or
temporary directories, stay single files.

Lake does not track the files a module reads. A module that reads a converted program therefore keeps its
olean, and that olean stays correct because the text is unchanged.
