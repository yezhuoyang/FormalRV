(* Hook-safe round ladders (Expand_checks.hook_safe).

   A fault on a check's ancilla after two gates of a weight-4 face spreads the check's Pauli onto the
   two data qubits the ladder reaches last.  Along the logical of that Pauli such hooks halve the
   circuit distance: compiled in declared order, the d = 5 rounds below measured 3 against Z̄ and the
   d = 27 round of GE2021's machine 14 (Stim's shortest graph-like error, docs/design/STIM_LER_EXPORT.md,
   "Hook order"); in hook-safe order every one of them measures d.

   The code is the rotated surface code of Code.rotated_surface, declared as a .qec: logical Z̄ is
   row 0, X̄ column 0, and every face lists its sites row by row (a Z check's last two sites are one
   row, along Z̄).  Checked, for the sequential round and the layered one (`route-rounds`,
   `colour-rounds`, `layered-rounds` on a machine whose one route carries the round):
   - the compiler reads the tiles and the directions from the declaration: width d, Z̄ along a row,
     X̄ along a column;
   - in time order, the last two CNOTs of every Z face are one column and of every X face one row;
   - C2 accepts the round and counts every check;
   - a code whose logicals run in no single direction keeps its declared order. *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL hook order: %s\n" label;
    exit 1)

let d = 5
let code = Code.rotated_surface d

let row (o : Code.oper) =
  String.concat "" (List.map (fun (i, p) -> Printf.sprintf "%s[%d]" (Code.pauli_pretty p) i) o.Code.sites)

let checks = List.length code.Code.stabs

let qec =
  String.concat "\n"
    ([ "codes:"; Printf.sprintf "  Surface [[%d,1,%d]]:" (d * d) d ]
    @ List.map (fun o -> "    stab    " ^ row o) code.Code.stabs
    @ [
        "    logX[0] " ^ row (List.hd code.Code.log_x);
        "    logZ[0] " ^ row (List.hd code.Code.log_z);
        "";
        Printf.sprintf "program[LogicData: 1, c: 0, ancilla: %d] (Surface[1] LogicData):" checks;
        Printf.sprintf "  extract LogicData[0][0] rounds=1 using ancilla[0,%d) -> syndrome[0,%d)" checks
          checks;
        Printf.sprintf "  decode rounds=1 syndrome[0,%d)" checks;
        "";
      ])

let machine =
  Sysc_machine.of_text
    "machine { qubits: 100000 total, factories: 1 total, max_parallel_gates: 100000 total, decoders: 64 \
     total, classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 100000 qubits/us, \
     ancilla_bandwidth: 10000 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
     250 ns, route_latency_ns: 100 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, \
     pauli_frame_update_ns: 25 ns }\n"

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 100000 total, runtime_min: 1 ns, runtime: 100000000000 ns }\n"

let compile opts =
  Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine ~spec_text (Qec_text_input.parse qec)

let helper (out : Compile_output.output) : Sys_ast.gadget =
  match
    List.find_opt
      (fun (g : Sys_ast.gadget) -> Expand_env.is_round_helper g.Sys_ast.gname)
      out.Compile_output.file.Sys_ast.gadgets
  with
  | Some g -> g
  | None ->
      Printf.printf "FAIL hook order: no round helper in the listing\n";
      exit 1

let rec ops : Sys_ast.prog -> Sys_ast.op list = function
  | Sys_ast.Skip | Sys_ast.Call _ -> []
  | Sys_ast.Op o -> [ o ]
  | Sys_ast.Seq (a, b) -> ops a @ ops b
  | Sys_ast.ForRange (_, _, _, _, b) | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> ops b
  | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> ops b) arms

let lit e =
  match Gexpr.fold e with
  | Gexpr.Lit n -> n
  | e ->
      Printf.printf "FAIL hook order: not a number: %s\n" (Gexpr.pp e);
      exit 1

(* per check ancilla: the Pauli its CNOTs put on data (X: ancilla controls) and the data qubits in
   time order *)
let ladders (g : Sys_ast.gadget) : (char * int list) list =
  let per = Hashtbl.create 64 in
  List.iter
    (fun (o : Sys_ast.op) ->
      match (o.Sys_ast.kind, o.Sys_ast.sites) with
      | Sys_ast.Gate2q "CNOT", [ a; b ] ->
          let anc, dat, p = if a.Sys_ast.sreg = Sys_ast.RAnc then (a, b, 'X') else (b, a, 'Z') in
          let k = Gexpr.pp anc.Sys_ast.sidx in
          let i = lit (Gexpr.Sub (dat.Sys_ast.sidx, Gexpr.Var "dbase")) in
          let _, l = Option.value ~default:(p, []) (Hashtbl.find_opt per k) in
          Hashtbl.replace per k (p, (lit o.Sys_ast.at, i) :: l)
      | _ -> ())
    (ops g.Sys_ast.gbody);
  Hashtbl.fold (fun _ (p, l) acc -> (p, List.map snd (List.sort compare l)) :: acc) per []

let hook_safe_round label (out : Compile_output.output) =
  let ls = ladders (helper out) in
  check (label ^ ": every check has a ladder") (List.length ls = checks);
  let faces = List.filter (fun (_, l) -> List.length l = 4) ls in
  check (label ^ ": the faces are there") (List.length faces = (d - 1) * (d - 1));
  List.iter
    (fun (p, l) ->
      let a = List.nth l 2 and b = List.nth l 3 in
      let ok = if p = 'Z' then a mod d = b mod d else a / d = b / d in
      check
        (Printf.sprintf "%s: the %c face ending on %d, %d takes last two sites across its logical" label p a b)
        ok)
    faces;
  let c2 =
    List.find_opt
      (fun l ->
        let n = String.length "C2 templates" in
        String.length l >= n && String.sub l 0 n = "C2 templates")
      out.Compile_output.report
  in
  check (label ^ ": C2 accepts the round") (c2 <> None)

let () =
  check "the tiles are the patch" (Code.face_width code.Code.n code.Code.stabs = Some d);
  check "Z̄ runs along a row" (Code.logical_direction code ~w:d Code.PZ = Some `Row);
  check "X̄ runs along a column" (Code.logical_direction code ~w:d Code.PX = Some `Col);
  check "the declared Z faces end on a row (the order that halves the distance)"
    (List.for_all
       (fun (o : Code.oper) ->
         match (Code.uniform_kind o, Code.support o) with
         | Some Code.PZ, [ _; _; a; b ] -> a / d = b / d
         | _ -> true)
       code.Code.stabs);
  hook_safe_round "sequential" (compile []);
  let layered = compile [ "route-rounds"; "colour-rounds"; "layered-rounds" ] in
  check "the layered round is layered (one route over the round)"
    (List.length
       (List.filter
          (fun (o : Sys_ast.op) -> o.Sys_ast.kind = Sys_ast.Route)
          (ops (helper layered).Sys_ast.gbody))
    = 1);
  hook_safe_round "layered" layered;
  (* logicals in no single direction: Z̄ bent over two rows; the declared order stays *)
  let bent =
    {
      code with
      Code.log_z =
        [ { Code.negative = false; sites = [ (0, Code.PZ); (1, Code.PZ); (6, Code.PZ); (7, Code.PZ) ] } ];
    }
  in
  check "a bent logical has no direction" (Code.logical_direction bent ~w:d Code.PZ = None);
  check "its Z faces keep their declared order"
    (List.for_all
       (fun ((h' : Code.oper), set) -> Code.uniform_kind h' <> Some Code.PZ || not set)
       (Expand_checks.hook_safe bent bent.Code.stabs));
  print_endline
    (Printf.sprintf
       "hook order: d = %d rounds, sequential and layered, end every face across its logical; C2 accepts them"
       d)
