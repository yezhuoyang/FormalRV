(* What P6 reserves for a call: the service profile of every contract known before it, and the tables it fills. *)

open Sysc_ir
open Compile_job

let set ({ machine; declarations; _ } as job : t) (units : unit_ list) : unit =
  Hashtbl.reset Footprints.footprints;
  Hashtbl.reset Footprints.live_peaks;
  Hashtbl.reset Footprints.peak_exact;
  Hashtbl.reset Footprints.contract_services;
  Hashtbl.reset Derived_contract.printed_services;
  Hashtbl.reset Derived_contract.printed_fallbacks;
  Hashtbl.reset Derived_contract.printed_windows;
  Hashtbl.reset Footprints.printed_patch_peaks;
  Hashtbl.reset Footprints.contract_footprints;
  Derived_contract.box_env := [];
  List.iter
    (fun (u : unit_) ->
      if (not u.uprogram) && unlimited job u.uname then
        Hashtbl.replace Footprints.contract_services u.uname
          (Array.init Sysc_machine.n_services (fun i ->
               if i < 6 then (Sysc_machine.capacity machine).(i)
               else match machine.Sysc_machine.routes with Some x -> x | None -> 0)))
    units;
  List.iter
    (fun (d : System_contracts.declaration) ->
      let get k = List.assoc_opt k d.System_contracts.fields in
      match
        ( get "gates",
          get "factories",
          get "decoders",
          get "classical_data_bandwidth",
          get "qubit_routing_bandwidth",
          get "ancilla_bandwidth" )
      with
      | Some g, Some f, Some dc, Some c, Some r, Some a ->
          Hashtbl.replace Footprints.contract_services d.System_contracts.name
            [| g; f; dc; c; r; a; (match machine.Sysc_machine.routes with Some x -> x | None -> 0) |]
      | _ -> ())
    declarations;
  (* An emitted gadget whose authored profile exceeds the machine can never be called:
     the VM reserves the whole profile for every call. *)
  let cap = Sysc_machine.capacity machine in
  List.iter
    (fun (u : unit_) ->
      match Hashtbl.find_opt Footprints.contract_services u.uname with
      | Some d when not u.uprogram ->
          for i = 0 to 5 do
            if d.(i) > cap.(i) then
              refuse
                "the contract of `%s` reserves %d %s, above the machine's %d: no call of it can be admitted"
                u.uname d.(i) Sysc_machine.service_names.(i) cap.(i)
          done
      | _ -> ())
    units
