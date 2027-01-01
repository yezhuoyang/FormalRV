(* What is held back from the scheduler: background maintenance, the factories' load, and admission control's margin. *)

open Gexpr
open Sysc_ir
open Compile_options
open Compile_job

let show (v : int array) =
  String.concat " "
    (List.filter_map
       (fun i ->
         if v.(i) = 0 then None else Some (Printf.sprintf "%s=%d" Sysc_machine.service_names.(i) v.(i)))
       [ 0; 2; 3; 4; 5 ])

(* One maintained block of code [c]: the sum of its round helpers' loads (one helper, or one
   per phase: the VM charges a block every contract of its code), each from the helper
   compiled alone on a context of its own. *)
let block_load ({ machine; code; _ } as job : t) ~alone (c : Code.block) : int array =
  List.fold_left
    (fun acc name ->
      let ctx = schedule_context job in
      Schedule_options.set job;
      let { Lone_helper.span; _ } = Gexpr.with_physical_fold_cache (fun () -> alone ctx name) in
      let round =
        match fold span with Lit v -> v | e -> refuse "maintenance round `%s` is not a literal" (pp e)
      in
      let peaks =
        match Hashtbl.find_opt Service_load.last_peaks name with
        | Some p -> p
        | None -> Sysc_machine.zero_services ()
      in
      let per = List.length (Expand_env.helper_checks code name) in
      (* the contract P3 prints: gates, decoders, classical and ancilla rates *)
      let load = Service_demand.maintenance_services machine ~checks:per ~round peaks in
      Printf.eprintf "[sysc] reserve-maintenance: `%s` %d checks, round %d ns, peaks %s, load %s\n%!" name per
        round
        (String.concat "," (Array.to_list (Array.map string_of_int peaks)))
        (String.concat "," (Array.to_list (Array.map string_of_int load)));
      Array.mapi (fun i x -> Gexpr.checked_add x load.(i)) acc)
    (Sysc_machine.zero_services ()) (maintenance_rounds job c)

(* an extent of the program as the number the reserve needs *)
let at_point what (e : idx) : int =
  match (fold e, !Parameter_point.point) with
  | Lit v, _ -> v (* a literal count needs no point *)
  | _, None ->
      refuse
        "`reserve-maintenance` needs the parameter point (--point): the data register's maintenance load is \
         its block count times one block's"
  | _, Some pt -> (
      match Parameter_point.value pt e with
      | Some b -> b
      | None -> refuse "`reserve-maintenance`: %s %s does not evaluate at the given point" what (pp (fold e)))

(* `reserve-maintenance`: the load of one maintained block, from its round helper compiled
   alone on a context of its own, and the data register's at the parameter point *)
let maintenance ({ machine; code; families; adm; _ } as job : t) ~alone : unit =
  (* every maintained code with its data blocks at the point: the file's one code, or each
     data family's (a code without a data family, the encoded ancillas', has none) *)
  let loads =
    List.map
      (fun (c : Code.block) ->
        let blocks =
          match families with
          | None -> at_point "the data register" adm.Sysc_admit.data_blocks
          | Some fs ->
              List.fold_left
                (fun acc (fm : Qec_families.family) ->
                  if fm.Qec_families.code.Code.name = c.Code.name then
                    acc + at_point ("the family " ^ fm.Qec_families.name) fm.Qec_families.count
                  else acc)
                0 (Qec_families.data fs)
        in
        (c, block_load job ~alone c, blocks))
      (maintained_codes job)
  in
  (* a `patch` request is a block of the file's code *)
  (match List.find_opt (fun ((c : Code.block), _, _) -> c.Code.name = code.Code.name) loads with
  | Some (_, load, _) -> Service_load.patch_maintenance := Some (code.Code.n, load)
  | None -> ());
  let reserve =
    List.fold_left
      (fun acc (_, load, blocks) ->
        Array.mapi (fun i x -> Gexpr.checked_add x (Gexpr.checked_mul load.(i) blocks)) acc)
      (Sysc_machine.zero_services ()) loads
  in
  Array.iteri
    (fun i c ->
      if c <> max_int && reserve.(i) > c then
        refuse
          "`reserve-maintenance`: the background maintenance of the data blocks needs %d of %s, above the \
           machine's %d (%s)"
          reserve.(i) Sysc_machine.service_names.(i) c
          (String.concat "; "
             (List.map
                (fun ((cd : Code.block), load, blocks) ->
                  Printf.sprintf "`%s`: %d blocks of %d" cd.Code.name blocks load.(i))
                loads)))
    (Sysc_machine.capacity machine);
  Service_load.background_reserve := Some reserve;
  List.iter
    (fun ((c : Code.block), load, blocks) ->
      Printf.eprintf "[sysc] reserve-maintenance: `%s` one block %s; %d data blocks\n%!" c.Code.name
        (show load) blocks)
    loads;
  Printf.eprintf "[sysc] reserve-maintenance: reserved (%s)\n%!" (show reserve)

let set ({ machine; code; maintain; _ } as job : t) ~alone : unit =
  Service_load.patch_maintenance := None;
  Service_load.background_reserve := None;
  (* admission control: a maintained patch's live count includes its measure qubits (Sysc_schedule) *)
  Service_demand.patch_measure := if maintain then Some (code.Code.n, Code.check_count code) else None;
  if has job "reserve-maintenance" && maintain then maintenance job ~alone;
  (* `factory-supply`: the factories' load comes off every service *)
  let load, _, _ = Machine_text.supply_load machine in
  if !Sysc_machine.factory_supply && Array.exists (( <> ) 0) load then
    Service_load.background_reserve :=
      Some
        (match !Service_load.background_reserve with
        | Some r -> Array.mapi (fun i x -> x + load.(i)) r
        | None -> load)

(* Admission control's planning margin (Service_load.headroom): `<service>-headroom=K`
   (`decoder-headroom`, `classical-headroom`, `gate-headroom`, `routing-headroom`,
   `ancilla-headroom`) and [extra], the excess C6 found on an earlier plan of this compile
   (`Sysc.compile` plans again with it).  P6 plans with the margin held back; C6 and the listing keep
   the machine, which the VM judges.  P6's count of a service can fall short of the VM's and C6's:
   a live `patch` is charged its blocks' maintenance from its request to its release, which P6
   places only in a pipelined loop's trips (Gidney2025 at 1,240 decoders: one `Surface` patch's 3
   decoders above the machine). *)
let set_margin ({ machine; opts; extra; _ } : t) : unit =
  let margin = Array.copy extra in
  List.iter
    (fun o ->
      match headroom_of o with None -> () | Some (i, k) -> margin.(i) <- Gexpr.checked_add margin.(i) k)
    opts;
  Array.iteri
    (fun i k ->
      if k > 0 then begin
        let reserve = match !Service_load.background_reserve with Some r -> r.(i) | None -> 0 in
        let c = (Sysc_machine.capacity machine).(i) in
        if c <> max_int && reserve + k >= c then
          refuse
            "admission control: with %d of %s held for maintenance and %d held back, the machine's %d leave \
             none to plan with"
            reserve Sysc_machine.service_names.(i) k c;
        Printf.eprintf "[sysc] admission control: %d of %s held back, %s planned for the program\n%!" k
          Sysc_machine.service_names.(i)
          (if c = max_int then "all" else string_of_int (c - reserve - k))
      end)
    margin;
  Service_load.headroom := margin

(* SYSC_MACHINE_CHECK=1: the machine's admission of what no schedule can avoid, before P6.
   The storage of the data register and its maintained blocks' measure qubits, and the steady
   background maintenance (under `reserve-maintenance`), have been checked above; a machine
   below either was refused there.  Their figures are printed as one JSON line and the compile
   stops: a sweep learns in a minute whether a setting can be compiled at all. *)
let machine_check ({ machine; data_width; background_measure; _ } as job : t) : unit =
  if Sys.getenv_opt "SYSC_MACHINE_CHECK" = Some "1" then begin
    let num = function Some v -> string_of_int v | None -> "null" in
    let services (v : int array) =
      String.concat ","
        (List.filter_map
           (fun i ->
             if v.(i) = max_int then None
             else Some (Printf.sprintf "\"%s\":%d" Sysc_machine.service_names.(i) v.(i)))
           (List.init (Array.length v) Fun.id))
    in
    Printf.printf
      "{\"machine_check\":\"admitted\",\"machine_qubits\":%d,\"data_qubits\":%s,\"maintained_measure_qubits\":%s,\"maintenance_reserve\":%s,\"machine_capacity\":{%s}}\n\
       %!"
      machine.Sysc_machine.qubits
      (num (eval_at_point job data_width))
      (num (eval_at_point job background_measure))
      (match !Service_load.background_reserve with Some r -> "{" ^ services r ^ "}" | None -> "null")
      (services (Sysc_machine.capacity machine));
    exit 0
  end
