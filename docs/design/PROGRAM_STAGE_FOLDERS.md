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

## Tools

`scripts/program_sources.py`:

| command | effect |
|---|---|
| `split FILE OUT.<ext>` | write the folder, then check the join |
| `join DIR [OUT]` | print or write the joined text |
| `check DIR FILE` | compare a folder's join with a file |
| `survey FILE...` | plan only |
| `convert ROOT SNAPSHOT [--exclude T]... [--apply]` | convert every single-file stage under ROOT, moving the originals into SNAPSHOT |
| `restore SNAPSHOT ROOT` | undo `convert` |

The OCaml port of the split rule is `compiler/lib/program_source.ml`. It agrees with the Python rule on
all 1132 corpus files.

## Readers and writers

Every reader accepts both forms:

- **OCaml:** `Artifact_io.read_file`, `Progc.read_file` and `Qppm_parse.parse_path` read both forms
  (`Program_source.join` does the joining). A walker never descends into a stage folder.
- **VM:** `ftq_vm/ocaml/resource_vm.ml` reads through `stage_text`, and `ftq_vm/sysprog.py` `parse_source`
  through `read_program_bytes`.
- **Lean:** `FormalRV.ProgramSource.readText` / `readBytes` (`FormalRV/QParamSpec/Core/ProgramSource.lean`),
  and `program_str "rel/path"` (`ProgramStr.lean`), the program form of `include_str`.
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
