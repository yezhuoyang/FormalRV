(* A compiled machine point as one complete folder: install it, verify it, recover an interrupted
   install.  The executable is point_folder (point_folder.ml, beside this file).

   A point is one machine input and one execution input, the listing compiled for them, the
   compiler's report and the independent VM's verdict.  Two forms
   (docs/design/PROGRAM_STAGE_FOLDERS.md, "Machine points"):

     sensitivity point   <paper>/Resource/Sensitivity/<point>/
         NAME.machine          the machine input of this point
         inputs.ref.json       {"path": <execution inputs, from the repository root>, "md5": ...}
         NAME.<ext>/           the stage folder in the machine layout; its member NAME.machine is
                               byte-equal to the file above
         compile.report.json   the compiler's report; {"status": "REFUSED", "message": ...,
                               "machine_md5": ..., "point_md5": ...} for a refused compile, and then
                               the folder has no stage folder and no vm.json
         vm.json               the VM's standard output (paths in it made relative at install)

     compact point       a sensitivity point without its stage folder: the listing is regenerable
                         (the compile report names its compiler, options and md5); levels 1 and 2
                         check the verdict against the report's `listing_md5`, and level 3 needs the
                         listing compiled again

     paper point        <paper>/Resource/Reports/PaperPoint/
         machine.ref.json, inputs.ref.json, listing.ref.json   {"path", "md5"}: the authored machine
                               input, the execution inputs, and the stage folder at the paper root
         compile.report.json, vm.json                          as above

   The compile report names its inputs and its output as the staged compiler writes them
   (compiler/bin/qec_sys_staged.ml, `--report`): the top-level fields `machine_md5`, `point_md5`
   and `listing_md5`.

   What the checks prove.  Three levels, from weakest to strongest:

     1. Folder consistency ([check_point], also run by scripts/check_audit_layout.py through the
        command `facts`), computed by this tool from the files, never read from a JSON:
          - the folder holds exactly the entries above; neither it nor its stage folder nor a
            member is a link or junction, and none resolves outside the paper's folder; the stage
            folder is the split the shared rule gives for its own text, in the machine layout,
            without `#`;
          - the machine member is byte-equal to the machine input; every referenced file has its
            recorded md5;
          - every spec is the full generated block: a gadget spec holds exactly qubits, runtime,
            service_window and the six services, the program spec exactly qubits and runtime, all
            literals;
          - a spec names a gadget, the program or a maintenance contract, and a gadget with a spec
            is syntactically called (a chain of `call` statements from the program or from a
            maintenance contract's `round_body`).  Which gadgets are reached is not decided here:
            it is the VM's finding.
     2. Verdict consistency (same function): the stored vm.json carries the provenance block the VM
        writes ([provenance_values] below); its three md5s equal the md5 this tool computes of the
        joined listing, of the machine member and of the execution-inputs file; mode is "default",
        require_specs is true, bounds_only and loc_count_only are false; the VM source hashes equal
        the sha1 of the VM sources in the tree ([vm_sources]).  For RESOURCE_VALIDATED also:
        full_resource_validation true, inferred_gadget_specs empty, the VM's `machine` echo equal to
        the machine member field by field, the peak qubits and every service reservation within the
        machine member's values, and a gadget has a spec member exactly when the VM checked its
        contract (the keys of `contracts`; `unreached_gadgets` and the report's `unreached` are the
        rest).  No absolute path is stored.
        This level catches a verdict of another listing, machine, inputs, mode or VM source, and
        every careless edit.  It does not prove that a VM produced the file: someone who writes all
        the fields consistently by hand passes it.
     3. `verify --rerun VM_EXE`: the VM is first given a one-off listing holding a random number and
        must answer with that listing's md5 and with the source hashes of the tree (a program that
        replays a stored file fails here); then it is run on the folder (default mode,
        `--json --require-specs --machine M --inputs I`) and its JSON must equal the stored one
        apart from `cpu_seconds`, path strings and the memory variables of
        `provenance.environment`.  The run is given the caller's environment without its
        FORMALRV_* and V44_* variables, and with the variables the stored verdict records under
        `provenance.environment.other`, each at its recorded value: a verdict made with a mode
        variable of the VM is the verdict of a run with that variable, and the fresh verdict must
        record the same ones.  A variable recorded as `set` (its value held a path) is not given;
        a recorded name that is not a variable of the VM, a value that is not a plain word, or a
        test hook of the VM is refused before anything runs.  Only this level re-executes
        anything.  It is as strong as VM_EXE is the binary built from the tree's
        sources: the binary reports its own source hash, the tool cannot derive it; the tool prints
        the sha1 of the binary it ran.

   A verdict other than RESOURCE_VALIDATED (`ERROR <code>`, or `ERROR <code> after <limit>` when the
   VM lists a local work limit raised before the refusal, `INCONCLUSIVE <code>` for a run that a work
   limit ended, or `REFUSED` for a refused compile) is accepted only when the caller passes it as the
   recorded verdict (the index of the points states it).  `VM_FAILURE` (the VM failed, exit 4)
   is never a stored verdict.  Nothing is compiled; without --rerun no VM runs.  The tool never writes a verdict.

   Installing.  `install-paper` builds the new stage folder and the new point folder beside their
   targets (`.NAME.<ext>.installing/NAME.<ext>`, `.PaperPoint.installing`), checks them, writes the
   marker `.NAME.<ext>.installing/SWAPPING`, moves the old folders aside (`.NAME.<ext>.replaced`,
   `.PaperPoint.replaced`) and the new ones in, checks again, and only then removes the old ones.  A
   failure before the last check puts everything back.  A failure while removing the old folders
   leaves the new ones installed and is reported as `INSTALLED_WITH_LEFTOVER` (exit 3).  A run that
   was killed leaves dot-folders; the next `install-paper`, or `recover`, reads them: without the
   marker nothing was moved and the staging folders are removed; with the marker and both new
   folders in place and passing the check the install is completed (old folders removed); otherwise
   the old folders are moved back.  Each action is printed.

   exit status: 0 installed / verified / recovered; 1 refused, nothing changed; 3 installed, a
   leftover remains; 2 a command line this tool does not read.

   Text is read as bytes: a blank is one of the six the split rule knows (blank, tab, the two line
   ends, vertical tab, form feed), a digit an ASCII digit, and a byte above 127 is part of a name.
   JSON is read strictly ([Verdict_json]); a repeated key has its last value.  A suffix (`.machine`,
   `.sysprog`) is in lower case on every system.  VM_EXE is a program by the first bytes of its
   file, whatever its name.  On Windows the runtime expands `*` and `?` in a word of the command
   line that names files, as a shell does elsewhere: write `--option=VALUE` where a value may hold
   one. *)

(* The whole executable: run the command, print what it printed (the same bytes on every system),
   give its exit status. *)
let main (argv : string array) : int =
  let outcome = Point_command.command (List.tl (Array.to_list argv)) in
  set_binary_mode_out stdout true;
  set_binary_mode_out stderr true;
  print_string outcome.out;
  prerr_string outcome.err;
  outcome.code
