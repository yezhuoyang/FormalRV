(* `heavy-route` (staged option, with `route-rounds` and `layered-rounds`).

   A round too large for one route is not layered as a whole: P4 routes each check's ladder on
   its own, and a qubit is in one live route at a time, so two heavy checks that share a qubit
   run their whole ladders one after the other.  With the option the heavy checks (more than 16
   sites) run after the others, under one route, their ladders packed step by step.

   The code, [[60,1,1]]: two X checks of 20 sites that share ten qubits, and 57 checks of one to
   three sites (fourteen X pairs elsewhere, the Z checks that commute with all of these).  One
   route of this machine carries 40 qubits (400 qubits/us for 100 ns); the round has 60 + 59.
   Checked:
   - without the option each heavy check has its own route and the round is the two ladders in a
     row; with it the two share one route and the round is shorter;
   - the light checks are as they were (their routes, their number);
   - C2 accepts the round (every check measures its declared row) and counts the same checks;
   - C2's reading of a round in two blocks refuses an operation on an ancilla defined after it;
   - a machine whose one route carries the whole round gets the layered round with or without the
     option, and a machine too small for the heavy checks' route the round it had. *)
open Formalrv_compile
open Sysc_ir

let check label ok =
  if not ok then (
    Printf.printf "FAIL heavy route: %s\n" label;
    exit 1)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let xs lo hi = String.concat "" (List.init (hi - lo) (fun i -> Printf.sprintf "X[%d]" (lo + i)))
let zz i j = Printf.sprintf "    stab    Z[%d]Z[%d]" i j

(* [[60,1,1]]: the two heavy X checks, fourteen X pairs, the Z checks that commute with them (pairs
   inside each of the three regions the heavy checks cut, the X pairs' own Z pairs, one triple
   across the regions, one single qubit); qubit 58 is the logical one *)
let code_lines =
  [ "codes:"; "  Heavy [[60,1,1]]:"; "    stab    " ^ xs 0 20; "    stab    " ^ xs 10 30 ]
  @ List.init 14 (fun i -> Printf.sprintf "    stab    X[%d]X[%d]" (30 + (2 * i)) (31 + (2 * i)))
  @ List.concat_map (fun lo -> List.init 9 (fun i -> zz (lo + i) (lo + i + 1))) [ 0; 10; 20 ]
  @ List.init 14 (fun i -> zz (30 + (2 * i)) (31 + (2 * i)))
  @ [ "    stab    Z[0]Z[10]Z[20]"; "    stab    Z[59]"; "    logX[0] X[58]"; "    logZ[0] Z[58]" ]

let checks = 59

let qec =
  String.concat "\n"
    (code_lines
    @ [
        "";
        Printf.sprintf "program[LogicData: 1, c: 0, ancilla: %d] (Heavy[1] LogicData):" checks;
        Printf.sprintf "  extract LogicData[0][0] rounds=1 using ancilla[0,%d) -> syndrome[0,%d)" checks
          checks;
        Printf.sprintf "  decode rounds=1 syndrome[0,%d)" checks;
        "";
      ])

let machine routing =
  String.concat ""
    [
      "machine { qubits: 100000 total, factories: 1 total, max_parallel_gates: 100000 total, ";
      "decoders: 64 total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: ";
      string_of_int routing;
      " qubits/us, ";
      "ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 100 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 100000 total, runtime_min: 1 ns, runtime: 100000000000 ns }\n"

let base = [ "route-rounds"; "colour-rounds"; "layered-rounds" ]

let compile ?(routing = 400) opts =
  Sysc.compile ~maintain:false ~keep_ir:false ~opts
    ~machine:(Sysc_machine.of_text (machine routing))
    ~spec_text (Qec_text_input.parse qec)

let helper (out : Compile_output.output) : Sys_ast.gadget =
  match
    List.find_opt
      (fun (g : Sys_ast.gadget) -> Expand_env.is_round_helper g.Sys_ast.gname)
      out.Compile_output.file.Sys_ast.gadgets
  with
  | Some g -> g
  | None ->
      Printf.printf "FAIL heavy route: no round helper in the listing\n";
      exit 1

let span (out : Compile_output.output) : int =
  match Gexpr.fold (helper out).Sys_ast.gspan with
  | Gexpr.Lit n -> n
  | e ->
      Printf.printf "FAIL heavy route: the round's span is not a number: %s\n" (Gexpr.pp e);
      exit 1

let rec ops : Sys_ast.prog -> Sys_ast.op list = function
  | Sys_ast.Skip | Sys_ast.Call _ -> []
  | Sys_ast.Op o -> [ o ]
  | Sys_ast.Seq (a, b) -> ops a @ ops b
  | Sys_ast.ForRange (_, _, _, _, b) | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> ops b
  | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> ops b) arms

(* the sizes of the round's routes, largest first *)
let routes (out : Sys_ast.gadget) : int list =
  List.sort
    (fun a b -> compare b a)
    (List.filter_map
       (fun (o : Sys_ast.op) ->
         match o.Sys_ast.kind with
         | Sys_ast.Route ->
             Some
               (List.fold_left
                  (fun n (s : Sys_ast.site) ->
                    match s.Sys_ast.shi with
                    | None -> n + 1
                    | Some hi -> (
                        match Gexpr.fold (Gexpr.Sub (Gexpr.Add (hi, Gexpr.Lit 1), s.Sys_ast.sidx)) with
                        | Gexpr.Lit c -> n + c
                        | _ -> n + 1))
                  0 o.Sys_ast.sites)
         | _ -> None)
       (ops out.Sys_ast.gbody))

let c2_line (out : Compile_output.output) =
  match List.find_opt (fun l -> has l "C2 templates") out.Compile_output.report with
  | Some l -> l
  | None -> ""

let () =
  let plain = compile base and packed = compile (base @ [ "heavy-route" ]) in
  let rp = routes (helper plain) and rk = routes (helper packed) in
  if Array.length Sys.argv > 1 then begin
    Printf.printf "plain  %d ns routes %s\n" (span plain) (String.concat "," (List.map string_of_int rp));
    Printf.printf "packed %d ns routes %s\n" (span packed) (String.concat "," (List.map string_of_int rk));
    print_endline (c2_line packed)
  end;
  let light l = List.filter (fun n -> n < 21) l in
  check
    (Printf.sprintf "without the option each heavy check has its own route of 21 qubits (routes %s)"
       (String.concat "," (List.map string_of_int rp)))
    (List.filteri (fun i _ -> i < 2) rp = [ 21; 21 ] && List.length (light rp) = List.length rp - 2);
  check
    (Printf.sprintf "with it the two heavy checks share one route of 32 qubits (routes %s)"
       (String.concat "," (List.map string_of_int rk)))
    (List.hd rk = 32 && List.length (light rk) = List.length rk - 1);
  check "the light checks keep their routes" (light rp = light rk && light rk <> []);
  check
    (Printf.sprintf "the round is shorter (%d ns with the option, %d without)" (span packed) (span plain))
    (span packed < span plain);
  check
    ("C2 counts the same 59 checks: " ^ c2_line packed)
    (c2_line packed = c2_line plain && has (c2_line packed) "59 helper checks");
  (* one route carries the whole round: the layered round, with or without the option *)
  let wide = compile ~routing:1200 base and wide' = compile ~routing:1200 (base @ [ "heavy-route" ]) in
  check "where one route carries the round the option changes nothing"
    (Sys_render.render wide.Compile_output.file = Sys_render.render wide'.Compile_output.file
    && routes (helper wide) = [ 118 ]);
  (* one route cannot carry the heavy checks: the round as without the option *)
  let narrow = compile ~routing:300 base and narrow' = compile ~routing:300 (base @ [ "heavy-route" ]) in
  check "where one route cannot carry the heavy checks the option changes nothing"
    (Sys_render.render narrow.Compile_output.file = Sys_render.render narrow'.Compile_output.file);
  (* C2 on a round in two blocks: an operation before its ancilla's definition is refused *)
  let code = List.hd (Qec_text_input.parse qec).Qec_ast.codes in
  Expand_checks.route_rounds := true;
  Expand_checks.layered_rounds := true;
  Expand_checks.heavy_route := true;
  Expand_checks.route_capacity := 40;
  let u = Round_helpers.round_helper code ~port:false in
  Sysc_expand.reset ();
  let n = Round_templates.check_helper code u in
  check "C2 accepts the round in two blocks" (n = checks);
  let its = items u.ubody in
  let is_def = function Def _ -> true | _ -> false in
  let rec blocks = function
    | a :: (b :: _ as rest) -> (if is_def b && not (is_def a) then 1 else 0) + blocks rest
    | _ -> 0
  in
  check "the round is two blocks of definitions"
    (List.length (List.filter is_def its) = checks && is_def (List.hd its) && blocks its = 1);
  (* move the last definition (a heavy check's ancilla) to the end *)
  let defs = List.filter is_def its in
  let last_def = List.nth defs (checks - 1) in
  let moved = { u with ubody = seq_all (List.filter (fun it -> it != last_def) its @ [ last_def ]) } in
  check "C2 refuses an operation on an ancilla defined after it"
    (match Round_templates.check_helper code moved with
    | _ -> false
    | exception Fragment_simulation.Mismatch m -> has m "before its definition");
  print_endline
    (Printf.sprintf
       "heavy route: the round's two heavy checks share one route and the round takes %d ns instead of %d; \
        C2 accepts it and refuses an ancilla defined after its use"
       (span packed) (span plain))
