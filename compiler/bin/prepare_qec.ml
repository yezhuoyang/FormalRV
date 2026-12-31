(* Prepare a distance-dependent QEC input without invoking the system compiler.
   It lowers with the verified pass chain where that covers the input, else with R1
   (`Qec_lowering`); it never changes distances in already laid-out QEC text.
   Output is a compilation input, not a compiler-correctness or resource certificate. *)
open Formalrv_compile

let () =
  try
    let usage () =
      prerr_endline
        ("Optional passes, off by default (--opt NAME; docs/design/QPPM_TO_QEC_PASSES.md, 8.5):\n"
       ^ Optional_passes.describe ());
      failwith
        "usage: prepare_qec input.qppm --code NAME --distance D [--layout FILE] [--wires-per-block N] \
         [--codes-from FILE.qec|FILE.codes] [--specialize NAME=NAT] [--point FILE] [--opt NAME]... [--r1] \
         [--requires] [--entry-contract] [--closed-program] -o output.qec"
    in
    let source, arguments =
      match Array.to_list Sys.argv with _ :: source :: arguments -> (source, arguments) | _ -> usage ()
    in
    let code_name = ref None and distance = ref None and target = ref None and layout_path = ref None in
    let code_paths = ref [] in
    let bindings = ref [] in
    let carry_requires = ref false in
    let entry_contract = ref false in
    let closed_program = ref false in
    let point_path = ref None in
    (* Retired options (docs/design/QPPM_TO_QEC_PASSES.md §8.8, Q3): the source record
     register reads every record whose latest writer a static lookup cannot name, soundly and
     without a candidate bound or an assumed contract. *)
    let retired option =
      failwith
        (option
       ^ " is no longer an option: a read whose latest writer is ambiguous or runtime-guarded now reads the \
          source record register, without an option")
    in
    let set name cell value =
      if Option.is_some !cell then failwith ("duplicate option " ^ name) else cell := Some value
    in
    let rec options = function
      | [] -> ()
      | "--code" :: value :: rest ->
          set "--code" code_name value;
          options rest
      | "--distance" :: value :: rest ->
          set "--distance" distance value;
          options rest
      | "-o" :: value :: rest ->
          set "-o" target value;
          options rest
      | "--layout" :: value :: rest ->
          set "--layout" layout_path value;
          options rest
      | "--wires-per-block" :: value :: rest ->
          (match int_of_string_opt value with
          | Some n when n >= 1 && !Lowering_context.wires_per_block = None ->
              Lowering_context.wires_per_block := Some n
          | Some _ -> failwith "--wires-per-block is given once, a positive number"
          | None -> failwith "--wires-per-block needs a natural number");
          options rest
      | "--codes-from" :: value :: rest ->
          code_paths := !code_paths @ [ value ];
          options rest
      | "--select-record-writers" :: _ -> retired "--select-record-writers"
      | "--specialize" :: value :: rest ->
          (match String.split_on_char '=' value with
          | [ name; natural ]
            when name <> "" && natural <> "" && String.for_all (fun c -> c >= '0' && c <= '9') natural -> (
              match int_of_string_opt natural with
              | Some value -> bindings := (name, value) :: !bindings
              | None ->
                  failwith (Printf.sprintf "the value of `%s` is above the largest number, %d" name max_int))
          | _ -> failwith "--specialize expects NAME=DECIMAL_NATURAL");
          options rest
      | "--zero-on-skip" :: _ -> retired "--zero-on-skip"
      | "--r1" :: rest ->
          Qec_lowering.force_r1 := true;
          options rest
      | "--requires" :: rest ->
          carry_requires := true;
          options rest
      | "--entry-contract" :: rest ->
          entry_contract := true;
          carry_requires := true;
          options rest
      | "--closed-program" :: rest ->
          closed_program := true;
          options rest
      | "--point" :: value :: rest ->
          set "--point" point_path value;
          options rest
      | "--opt" :: name :: rest ->
          (match Optional_passes.select name with Ok () -> () | Error message -> failwith message);
          options rest
      | _ -> usage ()
    in
    options arguments;
    (* An environment variable of a pass still selects it, as a deprecated alias of `--opt`. *)
    List.iter
      (fun (o : Optional_passes.t) ->
        Printf.eprintf "%s=1 is deprecated: it selects the optional pass %s; use --opt %s\n%!" o.alias o.name
          o.name)
      (Optional_passes.aliases_in_use ());
    (match Optional_passes.selected () with
    | [] -> ()
    | passes ->
        Printf.eprintf "Optional passes: %s\n%!"
          (String.concat ", " (List.map (fun (o : Optional_passes.t) -> o.name) passes)));
    let required = function Some value -> value | None -> usage () in
    let code_name = required !code_name and distance = int_of_string (required !distance) in
    let target = required !target and layout_path = !layout_path in
    if not (Filename.check_suffix source ".qppm" && Filename.check_suffix target ".qec") then
      failwith "input must be .qppm and output must be .qec";
    if distance <= 0 then failwith "code distance must be positive";
    let source_before = Artifact_io.read_file source in
    let target_before = Artifact_io.read_optional target in
    Printf.printf "Reading complete QPPM source %s\n%!" source;
    if
      not
        (List.exists
           (fun line -> String.starts_with ~prefix:"program" line)
           (String.split_on_char '\n' source_before))
    then
      failwith "the source has gadgets and no `program`: a gadget is lowered with the program that calls it";
    let working_source =
      if not !closed_program then source_before
      else begin
        let text, dropped = Data_footprint.closed_program source_before in
        Printf.eprintf
          "Closed program: retained the program call closure; removed %d unreachable gadget declarations and \
           their matching specs. Removed gadgets are not exported: %s\n\
           %!"
          (List.length dropped) (String.concat ", " dropped);
        text
      end
    in
    let contract_source, input, entry_binding =
      if not !entry_contract then (working_source, Qppm_parse.parse_file working_source, None)
      else
        let wrapped = Qppm_entry_contract.wrap working_source in
        Printf.eprintf
          "Entry contract: %d readable program clauses carried by %s; source body retained in one identity \
           call. Unreadable clauses remain explicit projection gaps.\n\
           %!"
          wrapped.parsed_clauses wrapped.entry;
        Option.iter
          (fun width ->
            Printf.eprintf
              "Entry contract: semantic dim bound to parsed QPPM q+c = %s; this is a logical contract width, \
               not physical qubit capacity. Original gadget dimension scopes are unchanged.\n\
               %!"
              (Gexpr.pp width))
          wrapped.dimension;
        (wrapped.source, wrapped.file, Some (wrapped.entry, wrapped.dimension))
    in
    (* The cat form (--opt cat-cells): on the source as the front end wrote it, before specialisation and every other
     pass. It reads each body as the allocator's output of standard templates, which no later pass keeps, and the
     passes after it then see the source `prepare_mapped_qppm --and-open` writes. *)
    let input =
      if not (Cat_cells.enabled ()) then input
      else
        let input, r = try Cat_cells.apply input with Cat_cells.Refused message -> failwith message in
        Printf.eprintf "%s\n%!" (Cat_cells.report_line r);
        input
    in
    let input, report = Qppm_specialize.apply ~bindings:!bindings input in
    (* Root inlining (--opt root-inline): first, so every later pass sees the program's phases. *)
    let input =
      if not (Root_inline.enabled ()) then input
      else
        let input, r = Root_inline.apply input in
        Printf.eprintf "root-inline: %d calls inlined (%s)\n%!" (List.length r.Root_inline.inlined)
          (String.concat ", " r.Root_inline.inlined);
        List.iter (fun (g, why) -> Printf.eprintf "root-inline: %s kept: %s\n%!" g why) r.Root_inline.kept;
        input
    in
    (* Semiclassical readout (--opt semiclassical-readout, recycle-exponent): before rotation synthesis,
     which counts the requests this changes. *)
    let input =
      if not (Semiclassical_readout.enabled ()) then input
      else
        let input, r = Semiclassical_readout.apply input in
        Printf.eprintf
          "semiclassical-readout: %d readouts read bit by bit, %d of them recycling the exponent's wires, %d \
           dropping a coherent copy\n\
           %!"
          r.readouts r.recycled r.copies;
        List.iter (fun note -> Printf.eprintf "semiclassical-readout: %s\n%!" note) r.notes;
        input
    in
    (* Zone to use (--opt zone-to-use, CainXu2026 F22): reads --point; it restates the specification text, so every
     later reader of `contract_source` (the carried `requires`, the layout facts) reads the one zone. *)
    let contract_source, input =
      if not (Zone_to_use.enabled ()) then (contract_source, input)
      else (
        (Zone_to_use.point :=
           report.specialized
           @
           match !point_path with
           | Some path -> Factory_rate.read_point path
           | None -> failwith "--opt zone-to-use needs --point FILE");
        let text, input, r = Zone_to_use.apply ~source:contract_source input in
        Printf.eprintf
          "zone-to-use: zone %s, %d qubits reserved, %d a window, %d used; register %d wires to %d; %d \
           reservations restated\n\
           %!"
          (if r.Zone_to_use.zone = "" then "-" else r.Zone_to_use.zone)
          r.Zone_to_use.reserved r.Zone_to_use.stride r.Zone_to_use.used r.Zone_to_use.before
          r.Zone_to_use.after r.Zone_to_use.restated;
        List.iter (Printf.eprintf "zone-to-use: %s\n%!") r.Zone_to_use.notes;
        (text, input))
    in
    (* Compact layout (--opt compact-layout): reads --point, before rotation synthesis so its literals reach the items. *)
    let input =
      if not (Compact_layout.enabled ()) then input
      else (
        (Compact_layout.point :=
           report.specialized
           @
           match !point_path with
           | Some path -> Factory_rate.read_point path
           | None -> failwith "--opt compact-layout needs --point FILE");
        let input, r = Compact_layout.apply input in
        Printf.eprintf "compact-layout: %d wires to %d, %d wires reset\n%!" r.Compact_layout.before
          r.Compact_layout.after r.Compact_layout.resets;
        List.iter (Printf.eprintf "compact-layout: %s\n%!") r.Compact_layout.notes;
        input)
    in
    (* Rotation synthesis (--opt synth-rotations): the item gadgets of the certified Clifford+T
     words are added; the staged compiler lowers every `ppmrot` to the word walk for its depth, so no opaque
     `ppm_rotate` reaches the system layer. *)
    let input =
      if not (Gradient_readout.enabled ()) then input
      else
        let input, n = Gradient_readout.apply input in
        Printf.eprintf "gradient-readout: %d readouts add onto a phase gradient\n%!" n;
        input
    in
    let input =
      if not (Case_rotations.enabled ()) then input
      else
        let input, n = Case_rotations.apply input in
        Printf.eprintf "case-rotations: %d readout rows to one rotation per bit over the last %d outcomes\n%!"
          n !Case_rotations.keep;
        input
    in
    let input =
      if not (Ancilla_rotations.enabled ()) then input
      else
        let input, n = Ancilla_rotations.apply input in
        Printf.eprintf "ancilla-rotations: %d rotations run on ancillas\n%!" n;
        input
    in
    let input =
      if not (Rotation_synthesis.enabled ()) then input
      else
        let input, r =
          try Rotation_synthesis.apply input
          with Rotation_synthesis.Unsupported message -> failwith ("rotation synthesis: " ^ message)
        in
        Printf.eprintf
          "Rotation synthesis: %d requests over %d axis shapes; %d item gadgets of the certified Clifford+T \
           words (depths 1-%d; deeper requests are empty)\n\
           %!"
          r.requests r.shapes r.items Rotation_synthesis.max_depth;
        input
    in
    (* Grid layers (--opt grid-layers): a grid of trips diagonal on the data register runs as
     layers of parallel trips, the same pairs in a different order. *)
    let input =
      if not (Pauli_autoccz.enabled ()) then input
      else
        let input, n = Pauli_autoccz.apply input in
        Printf.eprintf "pauli-autoccz: %d windows of seven rotations became one AutoCCZ consumption\n%!" n;
        input
    in
    let input =
      if not (Carry_fold.enabled ()) then input
      else
        let input, r = Carry_fold.apply input in
        Printf.eprintf "carry-fold: %d adders run no carry CNOT onto the next cell (%s)\n%!"
          (List.length r.adders) (String.concat ", " r.adders);
        List.iter (fun (g, why) -> Printf.eprintf "carry-fold: %s kept: %s\n%!" g why) r.skipped;
        input
    in
    (* --opt clifford-frames (Clifford_frames): unconditional quarters become a compile-time Clifford frame per body *)
    let input =
      if not (Clifford_frames.enabled ()) then input
      else
        let r = Clifford_frames.apply ~source:contract_source input in
        Printf.eprintf
          "clifford-frames: %d quarters absorbed, %d re-emitted at boundaries, %d cancelled, %d measurements \
           conjugated\n\
           %!"
          r.Clifford_frames.report.Frame_quarters.absorbed r.report.materialized r.report.cancelled
          r.report.conjugated_measurements;
        List.iter (fun (g, why) -> Printf.eprintf "clifford-frames: %s left as it is: %s\n%!" g why) r.refused;
        let quarters (f : Qppm_ast.qppm_file) =
          List.fold_left
            (fun n (g : Qppm_ast.gadget) -> n + Pbc_frame.data_quarters g.gbody)
            (Option.fold ~none:0 ~some:Pbc_frame.data_quarters f.prog_body)
            f.gadgets
        in
        if !(Optional_passes.frame_families.cell) || !(Optional_passes.frame_contracts.cell) then
          Printf.eprintf
            "frame families: %d families, %d selections, %d split reads; %d gadgets export, %d copies; \
             static data quarters %d -> %d\n\
             %!"
            r.report.families r.report.selections r.report.splits (List.length r.exports)
            (List.length r.copies) (quarters input) (quarters r.file);
        if r.exports <> [] || r.copies <> [] then
          Printf.eprintf "frame families: exports %s; copies %s\n%!"
            (String.concat ", " (List.map (fun (g, n) -> Printf.sprintf "%s (%d quarters)" g n) r.exports))
            (if r.copies = [] then "none"
             else String.concat ", " (List.map (fun (c, g) -> c ^ " of " ^ g) r.copies));
        r.file
    in
    (* --opt record-frames (Record_frames): record-guarded quarters become a run-time Clifford frame per body *)
    let input =
      if not (Record_frames.enabled ()) then input
      else
        let r = Record_frames.apply ~source:contract_source input in
        Printf.eprintf
          "record-frames: %d quarters joined a frame, %d operations conjugated (%d with record-selected \
           factors, %d as two guarded measurements), %d frames executed at a boundary\n\
           %!"
          r.Record_frames.absorbed r.conjugated r.selected r.branched r.flushed;
        List.iter (fun (g, why) -> Printf.eprintf "record-frames: %s left as it is: %s\n%!" g why) r.refused;
        r.file
    in
    (* --opt interleave-carry (Interleave_carry): Draper's carry tree as two interleaved sweeps *)
    let input =
      if not (Interleave_carry.enabled ()) then input
      else
        let input, done_ = Interleave_carry.apply input in
        Printf.eprintf "interleave-carry: %d carry trees interleaved (%s)\n%!" (List.length done_)
          (String.concat ", " done_);
        input
    in
    (* --opt carry-ahead (Carry_ahead): a ripple chain's trailing carry CNOTs run one cell late *)
    let input =
      if not (Carry_ahead.enabled ()) then input
      else (
        if Spacelike_pass.enabled () then
          failwith "--opt carry-ahead and --opt pipeline-carry rewrite the same loops; select one";
        let input, log = Carry_ahead.apply ~source:contract_source input in
        List.iter (Printf.eprintf "carry-ahead: %s\n%!") log;
        input)
    in
    let input =
      if not (Read_frames.enabled ()) then input
      else
        let input, n = Read_frames.apply input in
        Printf.eprintf "read-frames: %d X readouts with no reset took the frame pair\n%!" n;
        input
    in
    let input =
      if not (Merge_grids.enabled ()) then input
      else
        let input, n = Merge_grids.apply input in
        Printf.eprintf "merge-grids: %d pairs of phase grids merged\n%!" n;
        input
    in
    let input =
      if not (Pending_release.enabled ()) then input
      else
        let from_file = match !point_path with None -> [] | Some path -> Factory_rate.read_point path in
        let point = report.specialized @ from_file in
        let input =
          if not (Half_lookup.enabled ()) then input
          else
            let input, n = Half_lookup.apply_pending ~point input in
            Printf.eprintf
              "half-lookup with pending-release: %d lookups left every correction to the next phaseup\n%!" n;
            input
        in
        let input, n = Pending_release.apply ~point input in
        Printf.eprintf "pending-release: %d releases left their corrections to the next phaseup\n%!" n;
        input
    in
    let input =
      if not (Half_lookup.enabled ()) then input
      else
        let input, n = Half_lookup.apply input in
        Printf.eprintf "half-lookup: %d lookups run over half products\n%!" n;
        input
    in
    let input =
      if not (Defer_fixups.enabled ()) then input
      else
        let from_file = match !point_path with None -> [] | Some path -> Factory_rate.read_point path in
        let input, r = Defer_fixups.apply ~point:(report.specialized @ from_file) input in
        Printf.eprintf "defer-fixups: %d fix-ups joined a later phaseup, %d kept in place\n%!"
          r.Defer_fixups.deferred (List.length r.Defer_fixups.kept);
        List.iter
          (fun (g, why) -> Printf.eprintf "defer-fixups: %s kept: %s\n%!" g why)
          (List.sort_uniq compare r.Defer_fixups.kept);
        input
    in
    (* the wandering wire's release gadgets carry their precondition (`--requires`), which `reset-read` reads *)
    let contract_source =
      if not (Half_lookup.enabled ()) then contract_source else contract_source ^ Half_lookup.spec_text input
    in
    let input =
      if not (Parallel_copies.enabled ()) then input
      else
        let input, n = Parallel_copies.apply input in
        Printf.eprintf "parallel-copies: %d nests start their separate trips together\n%!" n;
        input
    in
    let input =
      if not (Toggle_fold.enabled ()) then input
      else
        let input, n = Toggle_fold.apply input in
        Printf.eprintf "toggle-fold: %d readouts took a frame instead of a CNOT\n%!" n;
        input
    in
    let point_bindings what =
      match !point_path with
      | None -> failwith ("--opt " ^ what ^ " needs --point FILE")
      | Some path ->
          List.filter_map
            (fun line ->
              match String.split_on_char '=' (String.trim line) with
              | [ name; value ] ->
                  Option.map (fun n -> (String.trim name, n)) (int_of_string_opt (String.trim value))
              | _ -> None)
            (String.split_on_char '\n' (Artifact_io.read_file path))
    in
    let input =
      if not (Rank_copies.enabled ()) then input
      else (
        Rank_copies.point := point_bindings "rank-copies";
        let input, log = Rank_copies.apply input in
        List.iter (Printf.eprintf "rank-copies: %s\n%!") log;
        input)
    in
    let input =
      if not (Shape_copies.enabled ()) then input
      else (
        Shape_copies.point := point_bindings "shape-copies";
        let input, log = Shape_copies.apply input in
        List.iter (Printf.eprintf "shape-copies: %s\n%!") log;
        input)
    in
    let input =
      if not (Grid_layers.enabled ()) then input
      else
        let input, r = Grid_layers.apply input in
        Printf.eprintf "Grid layers: %d grids laid out as parallel layers\n%!" r.grids;
        List.iter
          (fun (g, why) -> Printf.eprintf "Grid layers: %s keeps a nest: %s\n%!" g why)
          (List.rev r.skipped);
        input
    in
    List.iter
      (fun (name, value) ->
        Printf.eprintf
          "Specialized declared scalar %s=%d; output represents this parameter slice, not all source inputs.\n\
           %!"
          name value)
      report.specialized;
    if report.specialized_calls <> [] then
      Printf.eprintf
        "Propagated constants through %d retained gadget interfaces using all in-file call sites.\n%!"
        (List.length report.specialized_calls);
    (* Import existing code declarations as compilation settings. The QPPM body
     and its source snapshot are unchanged; the selected concrete definitions
     are serialized into the generated QEC. Conflicting names never shadow. *)
    let code_inputs = List.map (fun path -> (path, Artifact_io.read_file path)) !code_paths in
    let catalogs =
      List.map
        (fun (_, text) ->
          (* Declarations-only catalogs use the complete QEC reader's codes-section
       grammar, including authored parts/systems. No dummy workload is added. *)
          match Qppm_parse.layout text with
          | (header : Qppm_parse.line) :: rows
            when header.ind = 0 && header.txt = "codes:" && rows <> []
                 && List.for_all (fun (row : Qppm_parse.line) -> row.ind > 0) rows ->
              Qec_text_input.parse_catalog text
          | _ ->
              let catalog = Qec_text_input.parse text in
              (catalog.Qec_ast.codes, catalog.fsurgery))
        code_inputs
    in
    let declared =
      List.fold_left
        (fun declared (codes, _) ->
          List.fold_left
            (fun declared (code : Code.block) ->
              match
                List.find_opt
                  (fun (other : Code.block) ->
                    String.lowercase_ascii other.name = String.lowercase_ascii code.name)
                  declared
              with
              | Some other when other = code -> declared
              | Some _ -> failwith ("conflicting external code declaration: " ^ code.name)
              | None -> declared @ [ code ])
            declared codes)
        input.Qppm_ast.codes_decl catalogs
    in
    let input = { input with Qppm_ast.codes_decl = declared } in
    let code_surgery =
      List.fold_left (fun acc (_, surgery) -> Window_shapes.append_declarations acc surgery) [] catalogs
    in
    (* Symmetry-driven copies use only symmetries; exact graph providers do not
     require an orbit assumption. All authored declarations remain in QEC. *)
    let code_symmetries = List.filter (function Qec_ast.SSym _ -> true | _ -> false) code_surgery in
    (* Specialisation by residue (--opt split-residues): a choice by `e mod k` on a gadget's formals becomes a
     literal at each call, through copies of the gadget and loops unrolled in order. With --opt window-copies and
     --point FILE (the VM's inputs format), also the copies at the point where the surgery-windows pass finds
     whole-orbit windows (Split_residues, window copies): the data code's orbits come from its declared symmetry,
     and each copy's pins are carried as `requires` below. *)
    if Optional_passes.window_copies.cell.contents then begin
      let path =
        match !point_path with Some p -> p | None -> failwith "--opt window-copies needs --point FILE"
      in
      Split_residues.point :=
        List.filter_map
          (fun line ->
            let line =
              String.trim
                (match String.index_opt line '#' with Some i -> String.sub line 0 i | None -> line)
            in
            match String.split_on_char '=' line with
            | [ name; value ] ->
                Option.map (fun n -> (String.trim name, n)) (int_of_string_opt (String.trim value))
            | _ -> None)
          (String.split_on_char '\n' (Artifact_io.read_file path));
      let k =
        match
          List.find_opt
            (fun (c : Code.block) -> String.lowercase_ascii c.name = String.lowercase_ascii code_name)
            declared
        with
        | Some c -> Lowering_context.data_per_block c
        | None -> failwith ("--opt window-copies: code " ^ code_name ^ " is not declared by --codes-from")
      in
      Split_residues.orbits :=
        List.find_map
          (function
            | Qec_ast.SSym y when String.lowercase_ascii y.Qec_ast.ycode = String.lowercase_ascii code_name ->
                Some { Surgery_windows.k; ell = y.Qec_ast.yorder; nfree = y.Qec_ast.ystride }
            | _ -> None)
          code_symmetries;
      if !Split_residues.orbits = None then
        failwith ("--opt window-copies: no `symmetry` of " ^ code_name ^ " in the --codes-from files")
    end;
    if !(Optional_passes.clone_fan_widths.cell) then Gexpr.keep_wide_powers := true;
    (* --opt split-conditions, before the copies: a short loop taking a remainder of its binder unrolled,
     so the copies see a residue of the formals alone (Split_conditions.unroll_residues) *)
    let input =
      if not (Split_conditions.enabled ()) then input
      else
        let input, log = Split_conditions.unroll_residues input in
        List.iter (Printf.eprintf "Split conditions: %s\n%!") log;
        input
    in
    let before_copies = input in
    let input =
      if not (Split_residues.enabled ()) then input
      else
        let input, log = Split_residues.apply input in
        List.iter (Printf.eprintf "Split residues: %s\n%!") log;
        input
    in
    (* --closed-program, after the copies: a gadget whose every call now goes to a copy is no longer in the
     program's call closure (Split_residues.close_after) *)
    let input =
      if not (!closed_program && Split_residues.enabled ()) then input
      else begin
        let input, dropped = Split_residues.close_after ~before:before_copies input in
        if dropped <> [] then
          Printf.eprintf
            "Closed program: after the copies, removed %d gadget declarations no call reaches: %s\n%!"
            (List.length dropped) (String.concat ", " dropped);
        input
      end
    in
    (* --opt split-conditions, after the copies: a copy's formal that every call passes as one number
     becomes that number (Qppm_specialize's propagation, again), then a loop split where a conditional
     of its binder changes arm (Split_conditions) *)
    let input, report =
      if not (Split_conditions.enabled ()) then (input, report)
      else
        let input, more = Qppm_specialize.apply ~calls_only:true input in
        if more.specialized_calls <> [] then
          Printf.eprintf
            "Split conditions: constants propagated through %d gadget interfaces after the copies\n%!"
            (List.length more.specialized_calls);
        ( input,
          {
            report with
            Qppm_specialize.specialized_calls = report.specialized_calls @ more.specialized_calls;
          } )
    in
    let input =
      if not (Split_conditions.enabled ()) then input
      else
        let input, log = Split_conditions.apply input in
        List.iter (Printf.eprintf "Split conditions: %s\n%!") log;
        input
    in
    let input =
      if not (Written_out.enabled ()) then input
      else
        match Written_out.apply input with
        | Some written ->
            Printf.eprintf "written-out: %d gadgets\n%!" (List.length written.gadgets);
            written
        | None ->
            Printf.eprintf "written-out: the program keeps its loops\n%!";
            input
    in
    let input =
      if not (Loops_from_zero.enabled ()) then input
      else
        let input, n = Loops_from_zero.apply input in
        Printf.eprintf "loops-from-zero: %d loops written so\n%!" n;
        input
    in
    let input =
      if not (Wires_in_range.enabled ()) then input
      else
        let input, n = Wires_in_range.apply input in
        Printf.eprintf "wires-in-range: %d indices rewritten or blocks dropped\n%!" n;
        input
    in
    let layout_before = Option.map (fun path -> (path, Artifact_io.read_file path)) layout_path in
    let layout =
      Option.map (fun (_, text) -> Code_layout.parse ~declared:input.Qppm_ast.codes_decl text) layout_before
    in
    (* A layout's symbolic endpoints follow the specialized parameter slice. *)
    let layout = Option.map (Code_layout.specialize report.specialized) layout in
    (* --opt split-conditions with a layout: a loop split where a wire meets a family's literal boundary *)
    let input =
      match layout with
      | Some fs when Split_conditions.enabled () ->
          let bounds =
            List.sort_uniq compare
              (List.concat_map
                 (fun f -> match Code_layout.literal_range f with Some (a, b) -> [ a; b ] | None -> [])
                 fs)
          in
          let input, log = Split_conditions.split_at_boundaries bounds input in
          List.iter (Printf.eprintf "Split conditions: %s\n%!") log;
          input
      | _ -> input
    in
    (* The layout analysis decides a symbolic wire's family under the `requires` of the unit it is in
     plus, in a gadget, the program's global-only conjuncts (Code_layout.requires_hook);
     `--specialize` binds them like the layout. *)
    if layout <> None then begin
      let specs = Requires.of_qppm_text contract_source
      and formals = Qec_requires.source_formals contract_source in
      Code_layout.requires_source :=
        Code_layout.requires_hook
          ~gadget_bind:(fun g ->
            List.map
              (fun (n, v) -> (n, Gexpr.Lit v))
              (Option.value ~default:[] (List.assoc_opt g report.specialized_calls)))
          ~params:input.Qppm_ast.params
          ~formals_of:(fun g -> Option.value ~default:[] (List.assoc_opt g formals))
          ~bind:(List.map (fun (n, v) -> (n, Gexpr.Lit v)) report.specialized)
          specs
    end;
    (* Streaming (--opt stream-z): a cold logical (a layout line ending in `stream-to=T`, T a family
     or `FAM[LO, HI)`: the scratch range) that a run of leaves or a gadget call reads only as Z,
     beside hot operands, is read through a hot scratch wire between split_z and erase_z_branch.
     Every candidate is reported, never written into the artifact. *)
    let input =
      if not (Stream_accesses.enabled ()) then input
      else
        let streams = match layout_before with Some (_, text) -> Code_layout.streams text | None -> [] in
        let input, r = Stream_z.apply ~bindings:report.specialized ~layout ~streams input in
        List.iter (Printf.eprintf "Stream z: %s\n%!") r.log;
        List.iter (Printf.eprintf "Stream z: fact carried as a requires conjunct: %s\n%!") r.obligations;
        Printf.eprintf
          "Stream z: %d reads rewritten (%d of them calls), %d candidates kept; fresh records: %s\n%!"
          r.rewritten r.calls r.kept
          (if r.records = [] then "none" else String.concat " + " (List.map Gexpr.pp r.records));
        input
    in
    let code = Code.resolve ~declared:input.Qppm_ast.codes_decl code_name distance in
    (* --opt transversal-gates: the code's built-in transversal gates (the rotated surface code's H̄),
     declared in the output's `codes:` block (docs/design/TRANSVERSAL_GATES.md) *)
    let code = if !(Optional_passes.transversal_gates.cell) then Code.with_builtin_tgates code else code in
    if code.Code.d <> distance then
      failwith "declared code distance differs from the explicitly requested distance";
    if code_name = "surface" && distance < 2 then
      failwith (Printf.sprintf "the code `surface` has a distance of at least 2, not %d" distance);
    Printf.printf "Preparing QEC using %s [[%d,%d,%d]], %d source gadgets\n%!" code.name code.n code.k code.d
      (List.length input.gadgets);
    (* Carry pipelining (--opt pipeline-carry): R1 reserves the records the
     rewritten trips need, and the rewrite runs on the lowered file. *)
    (if Spacelike_pass.enabled () then
       Statement_lowering.loop_record_need := fun p gs -> Spacelike_pass.record_need gs p);
    let lowering = Qec_lowering.lowering_of ~layout in
    Printf.printf "Lowering with %s\n%!" (Qec_lowering.describe ?layout lowering);
    if lowering = Qec_lowering.Chain && Qec_lowering.source_uses_s_accx input then
      Printf.printf "  (%s)\n%!" Qec_lowering.s_accx_status;
    if lowering = Qec_lowering.Chain && !(Optional_passes.reset_read.cell) then
      Printf.printf "  (%s)\n%!" Qec_lowering.reset_read_status;
    if lowering = Qec_lowering.Chain && !(Optional_passes.record_fanout.cell) then
      Printf.printf "  (%s)\n%!" Qec_lowering.record_fanout_status;
    if Cat_cells.enabled () then Printf.printf "  (%s)\n%!" Cat_cells.status;
    let lower ~quiet =
      let lowered = Qec_lowering.compile_with lowering ?layout code input in
      (* The authored parts, systems and placements of the --codes-from catalogs are carried into the
       QEC; a symmetry is declared only where surgery-windows uses one, as before them. *)
      let lowered =
        {
          lowered with
          Rules1.file =
            {
              lowered.file with
              Qec_ast.fsurgery =
                Window_shapes.append_declarations lowered.file.fsurgery
                  (List.filter (function Qec_ast.SSym _ -> false | _ -> true) code_surgery);
            };
        }
      in
      (* --requires: each gadget spec's precondition, carried into the .qec (Qec_requires) before
       the spacelike rewrite, whose trips inherit it *)
      let lowered =
        if not !carry_requires then lowered
        else begin
          let file, n =
            Qec_requires.attach
              ~fixed:(fun g -> Option.value ~default:[] (List.assoc_opt g report.specialized_calls))
              ~globals:(if !(Optional_passes.specialize_requires.cell) then report.specialized else [])
              ~placed:!(Optional_passes.placed_requires.cell)
              ~source:contract_source lowered.Rules1.file
          in
          let file =
            match entry_binding with
            | None -> file
            | Some (entry, dimension) ->
                let file = Qppm_entry_contract.bind_dimension ~entry ~dimension file in
                Qppm_entry_contract.specialize ~entry ~bindings:report.specialized file
                  ~on_drop:(fun clause ->
                    if not quiet then
                      Printf.eprintf
                        "requires: gadget %s: conjunct not carried (its specialized constants leave the \
                         native integers): %s\n\
                         %!"
                        entry (Requires.clause_text clause))
          in
          if not quiet then Printf.eprintf "Carried requires: %d gadgets\n%!" n;
          (* compact-layout: a carried conjunct false at a call the point closes is dropped *)
          let file =
            if not (Compact_layout.enabled ()) then file
            else begin
              let file, dropped = Qec_requires.drop_false_at_calls ~point:!Compact_layout.point file in
              if not quiet then
                List.iter
                  (fun (g, c) ->
                    Printf.eprintf
                      "requires: gadget %s: conjunct false at a call after compact-layout, not carried: %s\n\
                       %!"
                      g c)
                  dropped;
              file
            end
          in
          { lowered with Rules1.file }
        end
      in
      (* window copies (Split_residues): each copy's values at the point, as `requires x = v`, in the names R1's
       hygiene gave the copy's formals (Split_residues.attach_pins) *)
      let lowered =
        if !Split_residues.pins = [] then lowered
        else begin
          let normalized = Qppm_admission.source (Qppm_admission.prepare input) in
          let file, dropped =
            Split_residues.attach_pins ~source:input ~normalized !Split_residues.pins lowered.Rules1.file
          in
          if not quiet then
            List.iter
              (fun (g, pin) ->
                Printf.eprintf
                  "window copies: pin %s of %s not carried (the lowered gadget has no such formal)\n%!" pin g)
              dropped;
          { lowered with Rules1.file }
        end
      in
      let lowered = { lowered with Rules1.file = Spacelike_pass.apply lowered.Rules1.file } in
      (* --opt merge-batches (Merge_batches): runs of surgeries on commuting products become one mergebatch *)
      let lowered =
        if not (Merge_batches.enabled ()) then lowered
        else begin
          let file, n = Merge_batches.apply ~code ?layout lowered.Rules1.file in
          if not quiet then Printf.eprintf "merge-batches: %d runs of surgeries became batches\n%!" n;
          { lowered with Rules1.file }
        end
      in
      (* --opt defer-frames (Defer_frames): a loop's frame updates move to a loop of their own right after it *)
      let lowered =
        if not (Defer_frames.enabled ()) then lowered
        else begin
          let file, n = Defer_frames.apply lowered.Rules1.file in
          if not quiet then
            Printf.eprintf "defer-frames: %d loops left their frame updates to a loop after them\n%!" n;
          { lowered with Rules1.file }
        end
      in
      (* --opt factory-ancillas (Factory_ancillas): a fix-up's |+> ancilla is a block its teleport has just read in X *)
      let lowered =
        if not (Factory_ancillas.enabled ()) then lowered
        else begin
          let file, n = Factory_ancillas.apply lowered.Rules1.file in
          if not quiet then
            Printf.eprintf "factory-ancillas: %d fix-ups took a block of their magic state\n%!" n;
          { lowered with Rules1.file }
        end
      in
      (* --opt prefetch-magic (Prefetch_magic): a gadget's leading magic request moves to its callers *)
      if not (Prefetch_magic.any_enabled ()) then lowered
      else begin
        let file, dropped = Prefetch_magic.apply lowered.Rules1.file in
        if not quiet then
          List.iter
            (fun (g, why) -> Printf.eprintf "prefetch-magic: `%s` left as it is: %s\n%!" g why)
            dropped;
        { lowered with Rules1.file }
      end
    in
    (* --opt surgery-windows (Surgery_windows_pass): whole-orbit windows; the code symmetries are declared in the
     output. A window's bands go in a tail of its gadget's frame: the source is lowered twice, the second time
     with each gadget's tail reserved (Surgery_windows_pass.lower_with_windows). *)
    (* --opt cat-measure (Cat_measure_pass): every measurement through a cat state, on the representatives of
     the catalogs' `cat` declarations; the rows the output uses are declared in it *)
    let lower =
      if not (Cat_measure_pass.enabled ()) then lower
      else begin
        if lowering <> Qec_lowering.Chain then
          failwith "--opt cat-measure is lowered by the pass chain; an option selects R1";
        (* a product on three blocks is relayed through a hole of a block of the layout (`per=`, `lane=`) *)
        let holes fam = match layout with Some fs -> Code_layout.holes fs fam | None -> [] in
        let cats = Cat_measure_pass.lowerer ~holes ~catalog:(input.Qppm_ast.codes_decl, code_surgery) lower in
        fun ~quiet ->
          let lowered, log = cats ~quiet in
          if not quiet then List.iter (Printf.eprintf "%s\n%!") log;
          lowered
      end
    in
    let lowered =
      if not (Window_affine.enabled ()) then lower ~quiet:false
      else begin
        (* `lp-windows` names the data code's labels through its declared symmetry (the canonical labels are its
       orbit labels), so the symmetries are passed to the pass and declared in the output *)
        let lowered, log =
          Surgery_windows_pass.lower_with_native_windows
            ~catalog:(input.Qppm_ast.codes_decl, code_surgery)
            ~lower
            ~syms:(if !(Optional_passes.lp_windows.cell) then code_symmetries else [])
        in
        List.iter (Printf.eprintf "%s\n%!") log;
        lowered
      end
    in
    (* --opt literal-families: a family merge's members without rv_database, where every call passes it through
     from the program's 0 (Surgery_windows_pass.literal_families); with or without windows *)
    let lowered =
      let file, log = Surgery_windows_pass.literal_families lowered.Rules1.file in
      List.iter (Printf.eprintf "%s\n%!") log;
      { lowered with Rules1.file }
    in
    (* --opt literal-base: every statement without rv_database, under the same condition
     (Surgery_windows_pass.literal_base); with or without windows *)
    let lowered =
      let file, log = Surgery_windows_pass.literal_base lowered.Rules1.file in
      List.iter (Printf.eprintf "%s\n%!") log;
      { lowered with Rules1.file }
    in
    if lowered.Rules1.refusals <> [] then
      failwith (String.concat "\n" (List.map (fun (name, reason) -> name ^ ": " ^ reason) lowered.refusals));
    (match lowering with
    | Qec_lowering.Chain ->
        let made = List.filter (fun (_, r) -> !r > 0) Lower_fuse.counts in
        if made <> [] then
          Printf.eprintf "Fused (pass chain): %s\n%!"
            (String.concat ", " (List.map (fun (k, r) -> Printf.sprintf "%s %d" k !r) made));
        (* `cover-gates`: the statements of the lowered file that lay a block over logical rows, by the
          covering block's family, and the chains declared for them *)
        (let file = lowered.Rules1.file in
         let layers =
           List.concat_map Qec_ast.cover_layers
             (file.Qec_ast.body :: List.map (fun (g : Qec_ast.gadget) -> g.Qec_ast.gbody) file.Qec_ast.gadgets)
         in
         let families =
           List.sort_uniq compare (List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lfam) layers)
         in
         if layers <> [] then
           Printf.eprintf
             "Covering blocks (pass chain): %d statements lay a block over logical rows (%s)%s\n%!"
             (List.length layers)
             (String.concat ", "
                (List.map
                   (fun fam ->
                     Printf.sprintf "%s %d" fam
                       (List.length (List.filter (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lfam = fam) layers)))
                   families))
             (match Alloc_state.cover_codes () with
             | [] -> ""
             | cs -> "; declared " ^ String.concat ", " (List.map (fun (c : Code.block) -> c.Code.name) cs)));
        (* `reset-read`: the side condition of every application, proved from the unit's own
          preconditions (Reset_read_check); an application that is not proved refuses the output *)
        if !Lower_fuse.reset_reads <> [] then begin
          let fixed u =
            report.specialized @ Option.value ~default:[] (List.assoc_opt u report.specialized_calls)
          in
          let carried =
            List.map
              (fun (g : Qec_ast.gadget) -> (g.Qec_ast.gname, g.Qec_ast.grequires))
              lowered.Rules1.file.Qec_ast.gadgets
          in
          let lines, ok = Reset_read_check.report (Reset_read_check.check ~requires:carried ~fixed ()) in
          List.iter (Printf.eprintf "%s\n%!") lines;
          if not ok then
            failwith
              "`reset-read`: the read qubit of an application is not proved apart from a qubit its guarded \
               body names (lines above); the proof reads the gadget's carried preconditions (`--requires`): \
               state the one that separates them, or compile without the option"
        end
    | Qec_lowering.R1 _ ->
        if !Fused_ccz.fuse_ccz_enabled then
          Printf.eprintf "Fused CCZ-state Toffolis: %d\n%!" !Fused_ccz.fused_ccz_count;
        if !Fused_toffoli.fuse_toffoli_enabled then
          Printf.eprintf "Fused Toffolis (target coupled in X, no Hadamard): %d\n%!"
            !Fused_toffoli.fused_toffoli_count;
        if !Fused_fanout.fuse_fanout_enabled then
          Printf.eprintf "Fused fan-out loops: %d\n%!" !Fused_fanout.fused_fanout_count;
        if !Fused_two_qubit.fuse_cx_enabled || !Fused_two_qubit.fuse_cz_enabled then
          Printf.eprintf
            "Fused lattice-surgery blocks: CX %d, CZ %d (unproved symbolic operand separations kept as \
             obligations: %d)\n\
             %!"
            !Fused_two_qubit.fused_cx_count !Fused_two_qubit.fused_cz_count
            !Fused_two_qubit.fused_cx_obligations;
        if !Fused_two_qubit.fuse_cx_pair_enabled then
          Printf.eprintf "Fused CX pairs (one control, fan-out): %d\n%!" !Fused_two_qubit.fused_cx_pair_count;
        if !Fused_two_qubit.fuse_hcxh_enabled then
          Printf.eprintf "H.CX.H fused as one CZ: %d\n%!" !Fused_two_qubit.fused_hcxh_count;
        if !Measurement_lowering.reset_read_enabled then
          Printf.eprintf
            "Hadamard readouts as X read and reset: %d (guard bodies after the reset naming a wire not \
             proved distinct: %d)\n\
             %!"
            !Measurement_lowering.reset_read_count
            !Measurement_lowering.reset_read_obligations);
    if Qec_ast.drops_lost lowered.drops <> 0 || lowered.drops.anc_unprepared <> 0 then
      failwith ("incomplete lowering: " ^ Qec_ast.drops_report lowered.drops);
    if lowered.unresolved <> [] then
      failwith ("unresolved record producers: " ^ String.concat ", " lowered.unresolved);
    (* These are obligations, not erased semantics. Keep every one with the
     generated input; compilation does not claim to discharge them. *)
    let notes = Buffer.create 1024 in
    Buffer.add_string notes "# Generated QEC input; resource and source-correctness proofs are pending.\n";
    Buffer.add_string notes
      (Printf.sprintf
         "# Layout obligations: %d. These require discharge before source correctness is claimed.\n"
         (List.length lowered.bounds));
    List.iter
      (fun (b : Gadget_table.bound_obligation) ->
        Buffer.add_string notes
          (Printf.sprintf "# layout %s: forall %s <= %s < %s, %s <= %s\n" b.register (Gexpr.pp b.lower)
             b.binder (Gexpr.pp b.upper) (Gexpr.pp b.demand) (Gexpr.pp b.ceiling)))
      lowered.bounds;
    List.iter (fun note -> Buffer.add_string notes ("# conservative pitch: " ^ note ^ "\n")) lowered.pitched;
    if layout <> None && lowering = Qec_lowering.Chain then
      Buffer.add_string notes ("# " ^ Qec_lowering.layout_status ^ "\n");
    if lowering = Qec_lowering.Chain && Qec_lowering.source_uses_s_accx input then
      Buffer.add_string notes ("# " ^ Qec_lowering.s_accx_status ^ "\n");
    if lowering = Qec_lowering.Chain && !(Optional_passes.reset_read.cell) then
      Buffer.add_string notes ("# " ^ Qec_lowering.reset_read_status ^ "\n");
    if lowering = Qec_lowering.Chain && !(Optional_passes.record_fanout.cell) then
      Buffer.add_string notes ("# " ^ Qec_lowering.record_fanout_status ^ "\n");
    if Cat_cells.enabled () then Buffer.add_string notes ("# " ^ Cat_cells.status ^ "\n");
    List.iter
      (fun note -> Buffer.add_string notes ("# layout requires: " ^ note ^ "\n"))
      !Code_layout.obligations;
    (* the unproved ones are executable `requires` conjuncts of the .qec (Qec_families.carry_obligations) *)
    List.iter
      (fun (home, c) ->
        Buffer.add_string notes
          (Printf.sprintf "# layout requires, carried as a `requires` conjunct of %s: %s\n"
             (match home with
             | Some g -> "gadget " ^ g
             | None when lowered.Rules1.file.Qec_ast.gadgets = [] ->
                 "the program: NOT CARRIED, the .qec has no program-level requires and this file no gadget"
             | None -> "the program, restated on every gadget (the .qec has no program-level requires)")
             (Requires.clause_text c)))
      !Code_layout.carried;
    List.iter
      (fun text ->
        Buffer.add_string notes
          ("# layout requires NOT CARRIED (the requires reader cannot read it back): " ^ text ^ "\n"))
      !Code_layout.unreadable;
    Printf.eprintf "%s%!" (Buffer.contents notes);
    let contents = Qec_print.render lowered.file in
    Option.iter
      (fun path ->
        let oc = open_out_bin path in
        output_string oc contents;
        close_out oc)
      (Sys.getenv_opt "FORMALRV_QEC_DUMP");
    ignore (Qec_text_input.parse contents);
    Option.iter
      (fun (path, before) ->
        if Artifact_io.read_file path <> before then failwith "code layout changed during compilation")
      layout_before;
    List.iter
      (fun (path, before) ->
        if Artifact_io.read_file path <> before then
          failwith "external code declarations changed during compilation")
      code_inputs;
    Artifact_io.replace_if_unchanged ~source_path:source ~source_before ~target_path:target ~target_before
      ~contents ();
    Printf.printf "Prepared %s (%d bytes); system compilation and proof remain separate.\n%!" target
      (String.length contents)
  with error ->
    Printf.eprintf "QEC input preparation refused: %s\n%!" (Refusal.message error);
    if Printexc.backtrace_status () then Printexc.print_backtrace stderr;
    exit 1
