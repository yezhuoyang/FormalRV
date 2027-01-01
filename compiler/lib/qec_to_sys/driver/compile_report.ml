(* The report of a compile: what each check decided, and what it left open. *)

open Gexpr
open Sysc_ir
open Compile_output
open Compile_job

type verdicts = {
  c2 : Merge_checks.report;
  units_checked : int; (* C4 *)
  record_frames : Sysc_check.record_frames option (* C4c, before the allocation *);
  cursors : int * int (* and after it *);
  bounds : string list (* C4: the group bounds not proved *);
  kept : int; (* K4, K5, K6 *)
  c5 : Allocation_overlap.c5_report;
  cadence_checked : int; (* C6 *)
  maintenance_checks : int; (* C2, of the round helpers compiled only for a contract *)
  listing : string list (* the listing checkers' own lines *);
}

let templates ({ code; families; f; _ } : t) (c2 : Merge_checks.report) : string list =
  [
    (match families with
    | None ->
        Printf.sprintf
          "C2 templates: %d helper checks and %d merges (%d aliasing cases) match the declared code `%s`"
          c2.Merge_checks.helper_checks c2.Merge_checks.merges c2.Merge_checks.merge_cases code.Code.name
    | Some _ ->
        (* multi-code: each helper against its own code, each merge factor against its family's *)
        Printf.sprintf
          "C2 templates: %d helper checks and %d merges (%d aliasing cases) match the declared codes %s"
          c2.Merge_checks.helper_checks c2.Merge_checks.merges c2.Merge_checks.merge_cases
          (String.concat ", " (List.map (fun (c : Code.block) -> "`" ^ c.Code.name ^ "`") f.Qec_ast.codes)));
    (Printf.sprintf "C2 surgery windows: %d emitted rows of %d round units measure their signed merged rows"
       !Window_templates.window_rows
       (List.length !Expand_windows.window_certs)
    ^
    if !Expand_extractor.extractor_certs = [] then ""
    else
      Printf.sprintf
        "\n\
         C2 extractors: %d emitted rows of %d round units measure their rows at every valuation of their \
         guards read; %d merges measured through an extractor run as emitted at four patterns of their \
         source cells%s: the outcome is the product, every other logical and every check is kept"
        !Extractor_templates.extractor_rows
        (List.length !Expand_extractor.extractor_certs)
        !Extractor_templates.extractor_merges
        (if !Extractor_templates.extractor_first_slots = 0 then ""
         else
           Printf.sprintf " (%d of them, of more than four blocks, at their first three)"
             !Extractor_templates.extractor_first_slots));
    Printf.sprintf
      "C2 families: %d instances of the emitted family merges (sizes 1-3 at every mask pattern; a family of \
       literal size above 3 at its own size, at the all-zero, the all-ones and two sampled masks) measure \
       the declared product%s%s"
      c2.Merge_checks.family_cases
      ((if !Family_templates.shared_instances = 0 then ""
        else Printf.sprintf ", %d of them with members sharing a block" !Family_templates.shared_instances)
      ^
      if !Family_templates.truncated_families = 0 then ""
      else
        Printf.sprintf
          "; %d families of more than %d cat qubits simulated at their first members, the %d contacts of \
           their whole emissions read against the declared rows"
          !Family_templates.truncated_families
          (Expand_checks.labelled_sim_cells ())
          !Family_templates.contacts_read)
      (if !Expand_checks.families_proved = 0 then ""
       else
         Printf.sprintf "; members proved distinct blocks %d times (the others run one after another)"
           !Expand_checks.families_proved);
    Printf.sprintf
      "C2 representatives: %d helper alternatives match the declared rows; %d merges with a symbolic index \
       checked at one representative (%d of them for every block identification, by the template lemma)"
      c2.Merge_checks.dispatch_alternatives c2.Merge_checks.dispatched_merges
      c2.Merge_checks.parametric_merges;
  ]

(* the program's data register against the machine's qubits: checked (as the live-ancilla
   budget's base) only where the width is a number; a width that reads parameters is not
   compared (F31): the listing is valid on this machine only where it fits, which a VM run
   at the point checks *)
let qubits ({ machine; data_width; background_measure; _ } as job : t) : string =
  match eval job data_width with
  | Some dw -> (
      match eval job background_measure with
      | Some 0 ->
          Printf.sprintf "C6 qubits: data register %d plus the live ancillas within the machine's %d qubits"
            dw machine.Sysc_machine.qubits
      | Some bm ->
          Printf.sprintf
            "C6 qubits: data register %d, the measure qubits of its maintained blocks %d and the program's \
             own requests and packed calls within the machine's %d qubits (ancillas held inside an unpacked \
             call are not compared here: the VM's peak decides)"
            dw bm machine.Sysc_machine.qubits
      | None ->
          Printf.sprintf
            "C6 qubits: NOT DECIDED: the measure qubits %s of the maintained blocks do not evaluate; data \
             register %d, machine %d qubits"
            (pp background_measure) dw machine.Sysc_machine.qubits)
  | None -> (
      let q = machine.Sysc_machine.qubits in
      match !Parameter_point.point with
      | None ->
          Printf.sprintf
            "C6 qubits: NOT DECIDED (needs a parameter point, --point): the data register %s against the \
             machine's %d qubits"
            (pp (fold data_width))
            q
      | Some pt -> (
          match Parameter_point.value pt data_width with
          | Some dw ->
              let bm =
                match Parameter_point.value pt background_measure with
                | Some bm -> bm
                | None ->
                    refuse
                      "C6 (machine qubits): the measure qubits %s of the maintained blocks do not evaluate \
                       at the given point"
                      (pp background_measure)
              in
              if dw + bm > q then
                refuse
                  "C6 (machine qubits) refused: at the parameter point the data register %s is %d qubits and \
                   the measure qubits of its maintained blocks %d, together above the machine's %d"
                  (pp (fold data_width))
                  dw bm q;
              Printf.sprintf
                "C6 qubits: at the parameter point the data register %s is %d and the measure qubits of its \
                 maintained blocks %d of the machine's %d qubits (the live ancillas on top are the VM's \
                 peak)"
                (pp (fold data_width))
                dw bm q
          | None ->
              Printf.sprintf
                "C6 qubits: NOT DECIDED: the data register %s does not evaluate at the given point (a name \
                 without a value)"
                (pp (fold data_width))))

(* with --point: the program's end at the given values, for comparison with a VM's runtime
   bound in measured mode; said so when the span does not evaluate there (a source table
   read, a name without a value) *)
let program_end ({ f; _ } : t) (scheduled : (unit_ * (Sys_ast.prog * idx)) list) : string list =
  match !Parameter_point.point with
  | None -> []
  | Some pt -> (
      match List.find_opt (fun ((u : unit_), _) -> u.uprogram) scheduled with
      | None -> []
      | Some (_, (_, sp)) -> (
          let env x =
            match List.assoc_opt x pt with
            | Some v -> v
            | None -> ( match List.assoc_opt x f.Qec_ast.witness with Some v -> v | None -> raise Not_found)
          in
          match try Some (Gexpr.idx_eval env (fold sp)) with _ -> None with
          | Some v -> [ Printf.sprintf "program end at the parameter point: %d ns" v ]
          | None ->
              [
                "program end at the parameter point: NOT EVALUATED (the program's span reads a table or a \
                 name the point does not give)";
              ]))

let allocation (c5 : Allocation_overlap.c5_report) : string list =
  [
    Printf.sprintf "C5 allocation: %d separations of ancilla allocations proved%s, %d not proved"
      c5.Allocation_overlap.separations
      (if !Allocation_overlap.c5_point_proved = 0 then ""
       else
         Printf.sprintf " (%d of them at the parameter point only, `point-checks`)"
           !Allocation_overlap.c5_point_proved)
      (List.length c5.Allocation_overlap.c5_open);
  ]
  @
  let full = Sys.getenv_opt "SYSC_LISTING_REPORT_ONLY" = Some "1" in
  let cut = if full then 4000 else 400 in
  List.filteri
    (fun k _ -> k < if full then 400 else 12)
    (List.rev_map
       (fun m -> "C5 not proved: " ^ if String.length m > cut then String.sub m 0 cut ^ " ..." else m)
       c5.Allocation_overlap.c5_open)

let contracts ({ maintain; _ } : t) (c : contract_summary) : string list =
  let names l = if l = [] then "none" else String.concat ", " l in
  [
    Printf.sprintf "C1 contracts: %d gadgets with a derived spec; unreached (no spec): %s"
      (List.length c.c_gadgets) (names c.c_unreached);
    Printf.sprintf "C1 capacity_fallback: %s"
      (names (List.map (fun (u, sv, what) -> Printf.sprintf "%s %s (%s)" u sv what) c.c_fallback));
    Printf.sprintf "C1 qubits_at_machine: %s"
      (names (List.map (fun (u, why) -> Printf.sprintf "%s (%s)" u why) c.c_at_machine));
    Printf.sprintf "C1 qubits rule: %s%s" c.c_qubits_rule
      (match c.c_per_instance with
      | [] -> ""
      | l ->
          "; above the per-instance value: "
          ^ String.concat ", " (List.map (fun (u, v, w) -> Printf.sprintf "%s %d (per instance %d)" u v w) l));
    Printf.sprintf "C1 round room: %s"
      (match c.c_round_room with
      | Some r ->
          Printf.sprintf
            "a round holds at most %d check ancillas at once (the machine's qubits beside the data \
             register%s at the point)"
            r
            (if maintain then " and its blocks' measure qubits" else "")
      | None -> "not bounded (the data register does not evaluate at the point)");
    Printf.sprintf
      "C1 machine-file inputs the VM requires (fields of the maintenance contracts that no body verifies): %s"
      (names
         (List.map
            (fun b -> String.concat " " (List.map String.trim (String.split_on_char '\n' b)))
            c.c_required_inputs));
    Printf.sprintf "C1 budgets: %d checked against the derived contracts (after scheduling)" c.c_budgets;
    Printf.sprintf
      "C1 root (the program's services with the background maintenance, against the machine; an upper bound \
       unless exact, the VM decides): %s"
      (names
         (List.map
            (fun (sv, x, cp, exact, basis) ->
              if x < 0 then sv ^ " not evaluated"
              else
                Printf.sprintf "%s %d/%d%s (%s%s)" sv x cp
                  (if x > cp then " ABOVE" else "")
                  (if exact then "exact: " else "upper bound: ")
                  basis)
            c.c_root));
  ]

let lines ({ adm; routed; _ } as job : t) (scheduled : (unit_ * (Sys_ast.prog * idx)) list) (v : verdicts)
    (summary : contract_summary option) : string list =
  let { c2; bounds; cadence_checked; maintenance_checks; listing; _ } = v in
  templates job c2
  @ [ Printf.sprintf "C4 system calls: %d units satisfy the route/request/release judgement" v.units_checked ]
  @ (match v.record_frames with
    | None -> []
    | Some r ->
        [
          Printf.sprintf
            "C4 record frames (`frame-order`): %d `.qec` bands, %d `.qec` frames handed to gadgets and %d \
             bands of the units the compiler added lie inside their unit's `.qec` extents; %d more lie \
             inside an invented group; %d invented frames handed on lie at or above their caller's, %d of \
             them above a `.qec` frame the caller hosts: a `.qec` record and an invented record of one run \
             share no cell"
            r.Sysc_check.rf_bands r.Sysc_check.rf_frames r.Sysc_check.rf_through r.Sysc_check.rf_hosted
            (fst v.cursors) (snd v.cursors);
        ])
  @ [
      Printf.sprintf
        "C6 capacity: %d scheduled segments within every machine service and the live-ancilla budget"
        !Derived_contract.c6_checked;
      qubits job;
      Printf.sprintf
        "K4, K5, K6: the system-call pass (P4), the allocator (P5) and the scheduler (P6) keep the \
         operations of every unit (%d unit comparisons)"
        v.kept;
    ]
  @ program_end job scheduled @ allocation v.c5
  @ (if cadence_checked = 0 then []
     else
       [
         Printf.sprintf
           "C6 idle cadence: %d multi-code extractions are scheduled within the wall time their idle \
            maintenance covers (the slots' round helpers one after another)"
           cadence_checked;
       ])
  @ (if maintenance_checks = 0 then []
     else
       [
         Printf.sprintf
           "C2 maintenance: %d checks of maintenance-only round helpers (compiled for the maintenance \
            contracts, not emitted) match the declared code"
           maintenance_checks;
       ])
  @ listing
  @ List.map
      (fun (h, m) ->
        Printf.sprintf
          "L2 round blocks, routed: `%s` keeps every route in every call (local-rounds does not apply to \
           it): %s"
          h m)
      routed
  @ List.map (fun m -> "unverified: " ^ m) c2.Merge_checks.unverified
  @ List.map (fun m -> "side condition: " ^ m) c2.Merge_checks.side_conditions
  @ List.map (fun m -> "side condition: " ^ m) (List.sort_uniq compare !Expand_checks.family_conditions)
  @ List.map (fun m -> "side condition: " ^ m) (List.sort_uniq compare !Loop_windows.trip_conditions)
  (* multi-code: the layout obligations the family admission left to the program's `requires` *)
  @ List.map (fun m -> "side condition: layout: " ^ m) adm.Sysc_admit.layout_obligations
  @ [
      Printf.sprintf "C4 group bounds: %s"
        (if bounds = [] then "every group element is provably in bounds"
         else string_of_int (List.length bounds) ^ " element(s) not proved");
    ]
  @ List.map (fun m -> "unproved: " ^ m) bounds
  (* `derive-contracts`: what was derived and every value that is a fallback, not a bound *)
  @ match summary with None -> [] | Some c -> contracts job c
