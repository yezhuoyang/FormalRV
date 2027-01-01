(* The `qubits` of the derived contracts of a dumped listing, for `tools/sysc_listing_replay`. *)

open Gexpr
open Sysc_ir
open Listing_report
open Gadget_qubits

(* The `qubits` of the derived contracts of a dumped listing, without the compile: the same
   derivation (`qubits_contracts`) on the dump's listing and kept units, each gadget with the
   value the dump's listing printed, the parts of the new one, and the self-check on both. *)
let qubits_replay ?(region = false) ~(params : (string * int) list) (i : listing_inputs)
    (file : Sys_ast.sys_file) : string list =
  let units = i.lasc in
  let formals = Hashtbl.create 64 in
  List.iter (fun (u : unit_) -> Hashtbl.replace formals u.uname u.uformals) units;
  let table = Hashtbl.create 64 in
  List.iter
    (fun (u : unit_) ->
      let fr = if Expand_env.is_round_helper u.uname then Footprints.round_frame else Footprints.no_frame in
      Hashtbl.replace table u.uname
        (Option.bind (Footprints.summarize ~fr ~table formals u.ubody) Footprints.compress))
    units;
  (* a field of a printed spec *)
  let field text key =
    let k = key ^ ": " in
    let n = String.length k in
    let rec find j =
      if j + n > String.length text then None
      else if String.sub text j n = k && (j = 0 || text.[j - 1] = ' ') then (
        let e = ref (j + n) in
        while !e < String.length text && text.[!e] >= '0' && text.[!e] <= '9' do
          incr e
        done;
        int_of_string_opt (String.sub text (j + n) (!e - j - n)))
      else find (j + 1)
    in
    find 0
  in
  let spec name =
    List.find_opt
      (fun t ->
        let h = "spec " ^ name ^ ":" in
        String.length t >= String.length h && String.sub t 0 (String.length h) = h)
      file.Sys_ast.sblock
  in
  let patch =
    match spec "maintenance" with
    | Some t -> (
        match (field t "block_qubits", field t "measure_qubits") with
        | Some b, Some m -> Some (b, m)
        | _ -> None)
    | None -> None
  in
  let env = List.map (fun (k, v) -> (k, Sysc_box.point v)) params in
  let helper name =
    if Expand_env.is_walk name then None
    else if
      Expand_env.is_round_helper name || Expand_env.is_derived_helper name
      || Expand_windows.is_window_unit name
    then Option.bind (spec name) (fun t -> field t "qubits")
    else None
  in
  let qb =
    qubits_contracts ~region ~machine:i.lmachine ~patch ~params:env ~roots:[]
      ~footprint:(fun name -> Option.join (Hashtbl.find_opt table name))
      ~data_register:(Sysc_box.upper env (fold file.Sys_ast.ftotals.Sys_ast.t_data))
      ~helper file.Sys_ast.gadgets file.Sys_ast.body
  in
  let show = function Some v -> string_of_int v | None -> "?" in
  let old name = Option.bind (spec name) (fun t -> field t "qubits") in
  let violations label printed =
    match Sysc_qubits.check ~called:qb.q_called ~from_program:qb.q_from_program printed with
    | [] -> [ Printf.sprintf "self-check on the %s values: no gadget above its callers" label ]
    | l ->
        List.map
          (fun (caller, cq, callee, q) ->
            Printf.sprintf "self-check on the %s values: VIOLATED: `%s` %d, called by `%s` %d" label callee q
              caller cq)
          l
  in
  List.map
    (fun (name, (q, why, (b : Sysc_qubits.bound))) ->
      Printf.sprintf "%-28s printed %s new %d instances %d live %s data %s ancilla %s lendable %s%s" name
        (show (old name))
        q b.Sysc_qubits.instances (show b.Sysc_qubits.live) (show b.Sysc_qubits.data)
        (show b.Sysc_qubits.ancilla) (show b.Sysc_qubits.lendable)
        ((match List.find_opt (fun (u, _, _) -> u = name) qb.q_per_instance with
         | Some (_, _, w) -> Printf.sprintf "  PER INSTANCE %d" w
         | None -> "")
        ^ match why with Some m -> "  AT MACHINE: " ^ m | None -> ""))
    qb.q_gadgets
  @ [ ("rule: " ^ if region then "per summarised region" else "per called instance") ]
  @ [
      Printf.sprintf "program live %s"
        (match qb.q_program_live with Ok v -> string_of_int v | Error m -> "? " ^ m);
    ]
  @ violations "printed"
      (List.filter_map (fun (name, _) -> Option.map (fun v -> (name, v)) (old name)) qb.q_gadgets)
  @ violations "new" (List.map (fun (name, (q, _, _)) -> (name, q)) qb.q_gadgets)
  @ begin
      let services =
        [|
          "gates";
          "factories";
          "decoders";
          "classical_data_bandwidth";
          "qubit_routing_bandwidth";
          "ancilla_bandwidth";
        |]
      in
      let value t k = Option.value ~default:0 (field t k) in
      (* `service_window: lo .. hi ns` *)
      let window t =
        match field t "service_window" with
        | None -> None
        | Some lo ->
            let k = "service_window: " ^ string_of_int lo ^ " .. " in
            let n = String.length k in
            let rec find j =
              if j + n > String.length t then None
              else if String.sub t j n = k then begin
                let e = ref (j + n) in
                while !e < String.length t && t.[!e] >= '0' && t.[!e] <= '9' do
                  incr e
                done;
                Option.map (fun hi -> (lo, hi)) (int_of_string_opt (String.sub t (j + n) (!e - j - n)))
              end
              else find (j + 1)
            in
            find 0
      in
      let callee name =
        Option.bind (spec name) (fun t ->
            Option.map (fun (lo, hi) -> (Array.map (value t) services, lo, hi)) (window t))
      in
      let blocks =
        match (patch, Sysc_box.upper env (fold file.Sys_ast.ftotals.Sys_ast.t_data)) with
        | Some (b, _), Some d when b > 0 -> (d + b - 1) / b
        | _ -> 0
      in
      let cap = Sysc_machine.capacity i.lmachine in
      match root_services ~machine:i.lmachine ~params:env ~callee file.Sys_ast.gadgets file.Sys_ast.body with
      | Error why -> [ "root: no bound of " ^ why ]
      | Ok (peaks, units) ->
          Array.to_list
            (Array.mapi
               (fun j sv ->
                 let background = blocks * match spec "maintenance" with Some t -> value t sv | None -> 0 in
                 Printf.sprintf "root %-26s program %d (%s) + background %d = %d / machine %d%s" sv peaks.(j)
                   (String.concat ", " units.(j))
                   background
                   (peaks.(j) + background)
                   cap.(j)
                   (if peaks.(j) + background > cap.(j) then "  ABOVE" else ""))
               services)
    end
