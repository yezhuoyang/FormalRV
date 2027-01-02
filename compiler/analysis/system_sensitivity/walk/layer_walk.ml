(* The cost of a complete, parsed `.qppm` or `.qec` from the contracts of its statements.  It is a model for
   analysis: it checks neither resources nor meaning.

   A call keeps its body; what the cost does not depend on is left out of the keys of the memo tables.  The
   trips of a loop follow each other, and those of a loop that is declared `__par` run together: its span is
   the longest trip's and its work is the sum, as with unlimited parallel services. *)

open Formalrv_compile
open Walk_costs
open Contract_nodes

let evaluate ~trip_limit ~unknown_tables ~capture_plan ~share_calls ~no_relocate ~point ~arrays ~profile decls
    root : result =
  let root = forget_predicates ~capture_plan unknown_tables root in
  let root = prune_zero decls root in
  prepare decls;
  let placing = prepare_placements decls in
  ignore (dependencies decls root);
  let report = Walk_report.create ~unknown_tables:(unknown_tables <> []) in
  let values = Walk_values.create ~arrays report in
  let charges = Unit_charges.create ~profile ~capture_plan values in
  let relocated = Relocated_loops.create values in
  let calls = Walk_calls.create ~share:share_calls ~point decls placing values relocated in
  let loops = Walk_loops.create ~trip_limit ~capture_plan ~kept:no_relocate decls placing relocated in
  let unresolved why =
    report.stats.unknown_branches <- report.stats.unknown_branches + 1;
    Walk_report.note report why
  in
  let rec walk env (node : node) : summary =
    let loop = Walk_loops.loop loops ~walk env ~gadget:calls.gadget in
    match node with
    | Zero -> zero
    | Charges cs -> Unit_charges.of_charges charges env node cs
    | Computed (inputs, compute) -> Unit_charges.computed charges env node inputs compute
    | Computed_opt (inputs, compute) -> Unit_charges.computed_opt charges env node inputs compute
    | Computed_placed (inputs, cells, compute) ->
        Unit_charges.computed_placed charges relocated env node inputs cells compute
    | Sequence (a, b) -> serial (walk env a) (walk env b)
    | Envelope (a, b) ->
        unresolved
          "Declared unavailable-table predicates use branch envelopes; table values and address-dependent \
           predicate indices are not inferred.";
        branch_bound (walk env a) (walk env b)
    | Choice (condition, a, b) -> (
        match Walk_values.decided values env condition with
        | Some true -> walk env a
        | Some false -> walk env b
        | None ->
            unresolved
              "Unresolved input predicates use maximum branch span and componentwise maximum work; no branch \
               probabilities are assumed.";
            branch_bound (walk env a) (walk env b))
    | Loop (binder, lower, upper, parallel, body) ->
        loop ~descending:false ~parallel { binder; lower; upper; body }
    | Loop_down (binder, upper, parallel, body) ->
        loop ~descending:true ~parallel { binder; lower = Lit 0; upper; body }
    | Parallel_candidate (binder, lower, upper, body, _, probe) ->
        Walk_loops.candidate loops ~walk env { binder; lower; upper; body } probe
    | Invoke (name, arguments) -> Walk_calls.call calls ~walk env name arguments
  in
  let cost = walk calls.global root in
  Walk_values.note_maxima values;
  {
    totals = { span_ns = cost.span; work = Counts.bindings cost.counts };
    stats = report.stats;
    diagnostics = Names.elements report.notes;
    plan = (if capture_plan then Some (plan_or_empty cost.ordered_plan) else None);
    relocated = Relocated_loops.all relocated;
    repeated = List.sort_uniq compare relocated.repeated;
  }

(* [no_relocate]: loops, as gadget and binder, that are never relocated.  With [free_table_indices], an index
   into a table of [unknown_tables] is no dependency. *)
let run ?(free_table_indices = false) ?(trip_limit = 5000000) ?(unknown_tables = []) ?(capture_plan = false)
    ?(share_calls = false) ?(no_relocate = []) ~point ~arrays ~profile decls root : result =
  Hashtbl.iter
    (fun _ d ->
      d.body <- forget_predicates ~capture_plan unknown_tables d.body;
      d.needed <- Names.empty)
    decls;
  if free_table_indices then free_tables := unknown_tables;
  Fun.protect
    ~finally:(fun () -> if free_table_indices then free_tables := [])
    (fun () ->
      evaluate ~trip_limit ~unknown_tables ~capture_plan ~share_calls ~no_relocate ~point ~arrays ~profile
        decls root)

let add_decl decls n formals body =
  if Hashtbl.mem decls n then refuse ("duplicate gadget: " ^ n);
  Hashtbl.add decls n { formals; body; needed = Names.empty }

let run_ppm ?free_table_indices ?trip_limit ?parallel_rule ?(parallel_loops = []) ?unknown_tables
    ?(gadget_charges = fun (_ : Qppm_ast.gadget) -> []) ~point ~arrays ~profile (file : Qppm_ast.qppm_file) =
  let decls = Hashtbl.create (List.length file.gadgets) in
  (* A profile may annotate a certified representation at each actual call.
     The complete body is retained; this hook never replaces its leaf work. *)
  List.iter
    (fun (g : Qppm_ast.gadget) ->
      add_decl decls g.gname g.gparams
        (Sequence (charges (gadget_charges g), ppm_body ?parallel_rule profile g.gbody)))
    file.gadgets;
  mark_parallel_loops decls parallel_loops;
  let root =
    match file.prog_body with
    | Some p -> ppm_body ?parallel_rule profile p
    | None -> refuse "PPM program body absent"
  in
  run ?free_table_indices ?trip_limit ?unknown_tables ~point ~arrays ~profile decls root

let run_qec ?free_table_indices ?trip_limit ?(parallel_loops = []) ?unknown_tables ~point ~arrays ~profile
    (file : Qec_ast.qec_file) =
  let decls = Hashtbl.create (List.length file.gadgets) in
  List.iter
    (fun (g : Qec_ast.gadget) ->
      add_decl decls g.gname (formal_names g.gformals) (qec_body profile file.codes g.gformals g.gbody))
    file.gadgets;
  mark_parallel_loops decls parallel_loops;
  let root = qec_body profile file.codes file.prog_formals file.body in
  run ?free_table_indices ?trip_limit ?unknown_tables ~point ~arrays ~profile decls root
