(* C2: the template checker (obligations 1 and 2; design 4.2).

   Translation validation of the emitted VPC against the declared code, by
   stabilizer simulation with symbolic outcomes (Sysc_stab):

   - every check of every round helper: the emitted circuit, run on its fresh
     ancilla and on physical Choi pairs of the data it touches, must leave
     exactly the state of "measure the declared signed stabilizer row, outcome =
     the bit it writes" -- for every input, not only code states;
   - every merge: the emitted round loop, unrolled at the declared distance,
     after the helper's |+> preparation and followed by the split, must leave
     exactly the state of "measure P = the product of the declared
     representatives, outcome = the parity of the last check pair", for every
     identification of its symbolic block indices (aliasing included).

   Equality is of stabilizer groups with affine signs: every generator of the
   specification's group must lie in the implementation's group with the same
   sign, once the specification's outcome is replaced by the implementation's.
   Both states are pure on the same data and reference qubits, so containment is
   equality; in particular every ancilla ends in product with the data. *)

open Sysc_ir
open Fragment_simulation
open Round_templates
open Merge_templates
open Family_templates
open Dispatch_templates
open Merge_checks
open Window_templates
open Extractor_templates

let check ~(code : Code.block) (units : unit_ list) : report =
  let helper_checks =
    Sysc_ir.timed_hook "C2 round helpers" (fun () ->
        List.fold_left
          (fun a u -> if Expand_env.is_round_helper u.uname then a + check_helper code u else a)
          0 units)
  in
  let certs = !Expand_env.merge_certs in
  obligations := [];
  shared_instances := 0;
  truncated_families := 0;
  contacts_read := 0;
  Hashtbl.reset shape_memo;
  let merge_cases = Sysc_ir.timed_hook "C2 merges" (fun () -> check_merges code certs) in
  let family_cases =
    Sysc_ir.timed_hook "C2 families as emitted" (fun () ->
        List.fold_left
          (fun a c -> a + under_unit_facts c.Expand_env.mc_unit (fun () -> family_instances code c))
          0 certs)
  in
  Hashtbl.reset fan_used;
  let dispatch_alternatives =
    Sysc_ir.timed_hook "C2 representatives" (fun () ->
        List.fold_left
          (fun a u -> if Expand_env.is_dispatch_helper u.uname then a + check_dispatch code u else a)
          0 units)
  in
  Sysc_ir.timed_hook "C2 fan callers" (fun () -> List.iter check_fan_callers units);
  window_rows :=
    Sysc_ir.timed_hook "C2 surgery windows" (fun () ->
        List.fold_left
          (fun a c ->
            let body =
              if not c.Expand_windows.wc_layered then None
              else
                match List.find_opt (fun (u : unit_) -> u.uname = c.Expand_windows.wc_unit) units with
                | Some u -> Some u.ubody
                | None ->
                    mismatch "%s: the window's round unit is not among the units" c.Expand_windows.wc_unit
            in
            match (body, Hashtbl.find_opt Expand_windows.window_unit_guards c.Expand_windows.wc_unit) with
            | Some b, Some guards -> a + check_masked_window guards b c
            | None, Some _ ->
                mismatch "%s: products under selectors outside `layered-windows`" c.Expand_windows.wc_unit
            | _, None -> a + check_window ?body c)
          0 !Expand_windows.window_certs);
  extractor_rows :=
    Sysc_ir.timed_hook "C2 extractor units" (fun () ->
        List.fold_left (fun a c -> a + check_extractor_unit units c) 0 !Expand_extractor.extractor_certs);
  Sysc_ir.timed_hook "C2 extractor merges" (fun () ->
      extractor_first_slots := 0;
      List.iter check_extractor_merge !Expand_extractor.extractor_emitted;
      extractor_merges := List.length !Expand_extractor.extractor_emitted);
  (* A parametric merge's product must be Hermitian at every instance: proved when the
     .qec says commuting=proved, otherwise a condition on the source. *)
  List.iter
    (fun c ->
      if c.Expand_env.mc_parametric && not c.Expand_env.mc_commuting then
        obligations :=
          Printf.sprintf
            "%s: a merge with a symbolic logical index is defined only where its factors commute; the .qec \
             defers this (commuting=required) to its source preconditions"
            c.Expand_env.mc_unit
          :: !obligations)
    certs;
  {
    helper_checks;
    merges = List.length certs;
    merge_cases;
    family_cases;
    unverified = !Expand_env.unverified;
    side_conditions = List.sort_uniq compare !obligations;
    dispatch_alternatives;
    dispatched_merges = List.length (List.filter (fun c -> c.Expand_env.mc_dispatched) certs);
    parametric_merges = List.length (List.filter (fun c -> c.Expand_env.mc_parametric) certs);
  }

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Dispatch_templates.reset ();
  Extractor_templates.reset ();
  Family_templates.reset ();
  Merge_templates.reset ();
  Window_templates.reset ()
