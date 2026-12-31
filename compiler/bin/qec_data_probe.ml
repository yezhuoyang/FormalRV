(* A source-linked necessary memory check. This follows one unconditional call
   path and one selected iteration per loop; it never expands the workload and
   never replaces its body by a small example. Success is not full admission. *)
open Formalrv_compile
open Gexpr
open Qec_ast

let () =
  try
    let source, machine, witness, path =
      match Array.to_list Sys.argv with
      | [ _; source; machine; witness; "--path"; path ] ->
          (source, machine, witness, String.split_on_char ',' path)
      | _ ->
          failwith
            "usage: qec_data_probe source.qec machine.machine parameters.witness --path caller,child,leaf"
    in
    let f = Qec_text_input.parse (Artifact_io.read_file source) in
    let code = match f.codes with [ c ] -> c | _ -> failwith "one concrete data code is required" in
    if not (Code.check_wf code).Code.wf_ok then failwith "invalid signed data code";
    Sys_scope.unique "resource preflight gadgets" (List.map (fun g -> g.gname) f.gadgets);
    (match Qec_operand_families.validate f with Ok () -> () | Error m -> failwith m);
    (match Qec_global_capacity.validate f with Ok () -> () | Error m -> failwith m);
    let capacity = match Qec_data_capacity.admit f with Ok c -> c | Error m -> failwith m in
    let env =
      String.split_on_char '\n' (Artifact_io.read_file witness)
      |> List.filter_map (fun line ->
             let line = String.trim line in
             if line = "" || line.[0] = '#' then None
             else
               match String.split_on_char '=' line with
               | [ name; value ] ->
                   let name = String.trim name and value = int_of_string (String.trim value) in
                   if value < 0 || not (List.mem name f.params) then failwith "invalid supplied parameter";
                   Some (name, Lit value)
               | _ -> failwith "expected one name=natural per line")
    in
    Sys_scope.unique "resource preflight parameters" (List.map fst env);
    let resolve env e = fold (subst_idx env e) in
    let constant env e =
      match resolve env e with
      | Lit n -> n
      | e -> failwith ("selected path needs a concrete loop bound: " ^ pp e)
    in
    let rec contains wanted = function
      | Call (name, _) -> name = wanted
      | Seq (a, b) -> contains wanted a || contains wanted b
      | ForRange (_, _, _, b) -> contains wanted b
      | _ -> false
    in
    let rec call wanted env = function
      | Call (name, args) when name = wanted -> Some (List.map (resolve env) args)
      | Seq (a, b) -> ( match call wanted env a with Some _ as found -> found | None -> call wanted env b)
      | ForRange (v, lo, hi, body) ->
          if not (contains wanted body) then None
          else
            let lo = constant env lo and hi = constant env hi in
            if hi <= lo then None else call wanted ((v, Lit (hi - 1)) :: env) body
      | Guard _ -> None (* no assumption about a measurement outcome *)
      | _ -> None
    in
    let trace = ref [] in
    let enter (body, env, family) wanted =
      let args =
        match call wanted env body with
        | Some args -> args
        | None -> failwith ("no unconditional reachable call to " ^ wanted)
      in
      let g = List.find (fun g -> g.gname = wanted) f.gadgets in
      let bindings =
        match Qec_call_arguments.project_identity g.gformals args with
        | Ok x -> x
        | Error message -> failwith message
      in
      trace := wanted :: !trace;
      let family =
        match Qec_operand_families.data_name family g.gformals with Ok name -> name | Error m -> failwith m
      in
      (g.gbody, bindings @ env, family)
    in
    (* A chosen call path is a witness, not an asserted cost. Every edge, expression
     and nonempty loop is checked against the actual parsed source. *)
    let body, env, family = List.fold_left enter (f.body, env, Qec_data_capacity.family capacity) path in
    let rec floor = function
      | Lit n -> n
      | Add (a, b) -> checked_add (floor a) (floor b)
      | Mul (a, b) -> checked_mul (floor a) (floor b)
      | _ -> 0
    in
    let candidates = ref [] in
    let rec inspect env = function
      | Seq (a, b) ->
          inspect env a;
          inspect env b
      | ForRange (v, lo, hi, b) ->
          let lo = constant env lo and hi = constant env hi in
          if hi > lo then inspect ((v, Lit (hi - 1)) :: env) b
      | Guard _ -> ()
      | Stmt s ->
          List.iter
            (fun factor ->
              if factor.lfam = family then
                let expression = resolve env factor.patch in
                candidates := (floor expression, expression) :: !candidates)
            (Qec_operand_families.factors s)
      | _ -> ()
    in
    inspect env body;
    let index, expression =
      match List.sort (fun (a, _) (b, _) -> compare b a) !candidates with
      | x :: _ -> x
      | [] -> failwith "selected path contains no unconditional data operand"
    in
    let required = checked_mul (checked_add index 1) code.n in
    let machine_fields = Machine_decl.required_of_text (Artifact_io.read_file machine) in
    let capacity = List.assoc "qubits" machine_fields in
    Printf.printf
      "{\"status\":%S,\"scope\":\"necessary initial-data capacity, not full \
       execution\",\"data_code\":[%d,%d,%d],\"call_path\":[%s],\"reachable_logical_index\":%S,\"logical_index_lower_bound\":%d,\"initial_data_qubits_required_at_least\":%d,\"machine_qubits\":%d,\"omits_nonnegative_resources\":[\"ancillas\",\"factory \
       workspace\",\"magic outputs\"],\"full_resource_validation\":false}\n"
      (if required > capacity then "RESOURCE_VIOLATION" else "PREFLIGHT_ONLY")
      code.n code.k code.d
      (String.concat "," (List.map (Printf.sprintf "%S") (List.rev !trace)))
      (pp expression) index required capacity;
    if required > capacity then exit 2
  with error ->
    Printf.eprintf "resource preflight refused: %s\n" (Refusal.message error);
    exit 1
