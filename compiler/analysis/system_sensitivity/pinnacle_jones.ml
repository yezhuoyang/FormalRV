(* Pinnacle: the call of a Jones Toffoli, its contract and its lowering. *)

open Formalrv_compile
open Pinnacle_placement

type jones_contract = {
  t_inputs : int list;
  y_preparations : int;
  source_measurements : int;
  source_frames : int;
  source_guards : int;
  private_record_width : int;
}

(* Check the actual source body before any physical expansion. Every T
   preparation must be unconditional and the first use of its distinct cell.
   Only then may an explicit independent preloaded-T entry state discharge
   that reset. This supplies no distillation, idle-maintenance or delivery cost. *)
let jones_preloaded_contract (g : Qppm_ast.gadget) =
  let open Qppm_ast in
  if g.gname <> Jones_toffoli.helper_name || g.gparams <> Jones_toffoli.params then
    invalid_arg "Pinnacle Jones source helper signature differs";
  let t_inputs = ref [] and touched = Hashtbl.create 40 and written = Hashtbl.create 80 in
  let y = ref 0 and measurements = ref 0 and frames = ref 0 and guards = ref 0 in
  let record (s : csite) =
    if s.creg <> M then invalid_arg "Pinnacle Jones helper may not capture source C records";
    literal_operand s.cidx
  in
  let read available s =
    let r = record s in
    if not (List.mem r available) then invalid_arg "Pinnacle Jones record is not dominated by its measurement"
  in
  let use prepared (f : pfactor) =
    if f.sel <> None then invalid_arg "Pinnacle Jones selected operand is unsupported";
    if f.reg = Anc then begin
      let i = literal_operand f.qubit in
      Hashtbl.replace touched i ();
      if not (List.mem i prepared) then
        invalid_arg "Pinnacle Jones ancilla use is not dominated by preparation"
    end
  in
  let rec walk guarded available prepared = function
    | Nop -> (available, prepared)
    | App (a, b) ->
        let available, prepared = walk guarded available prepared a in
        walk guarded available prepared b
    | Cond (s, b) ->
        incr guards;
        read available s;
        ignore (walk true available prepared b);
        (available, prepared)
    | MeasP (fs, d) ->
        incr measurements;
        List.iter (use prepared) fs;
        let r = record d in
        if Hashtbl.mem written r then invalid_arg "Pinnacle Jones source record is written more than once";
        Hashtbl.add written r ();
        (r :: available, prepared)
    | FrameP fs ->
        incr frames;
        List.iter (use prepared) fs;
        (available, prepared)
    | PrepMagic (YPlus, e) ->
        incr y;
        let i = literal_operand e in
        Hashtbl.replace touched i ();
        (available, i :: prepared)
    | PrepMagic (TState, e) ->
        let i = literal_operand e in
        if guarded || Hashtbl.mem touched i || List.mem i !t_inputs then
          invalid_arg "Pinnacle preloaded T requires an unconditional first-use preparation";
        t_inputs := i :: !t_inputs;
        Hashtbl.replace touched i ();
        (available, i :: prepared)
    | PrepMagic _ -> invalid_arg "Pinnacle Jones non-T resource species is unsupported"
    | CondNot _ | FrameC _ | PpmRot _ | Gate _ | Rot _ | Meas _ | ParityC _ | ForRange _ | ForRangeH _
    | ForRangeDown _ | Ite _ | Embed _ | Call _ ->
        invalid_arg "Pinnacle Jones source body has an unsupported control or operation"
  in
  ignore (walk false [] [] g.gbody);
  {
    t_inputs = List.sort compare !t_inputs;
    y_preparations = !y;
    source_measurements = !measurements;
    source_frames = !frames;
    source_guards = !guards;
    private_record_width = Hashtbl.fold (fun i () n -> max n (i + 1)) written 0;
  }

type jones_physical = {
  source_contract : jones_contract;
  physical_unit : Sysc_ir.unit_;
  checked_physical_rows : int;
  measurement_protocols : int;
}

(* Ground one actual call, retaining its data map and privately scoped M
   register. Input processing blocks start in their codespaces; the supplied
   T cells are independent logical |T> states. Other logicals are arbitrary.
   This is a callable physical component, not a complete Pinnacle workload. *)
let lower_jones_call ~name ~rounds ~physical_base ~blocks ~placement ~preloaded_t family
    (file : Qppm_ast.qppm_file) call =
  let open Qppm_ast in
  let args, shift =
    match call with
    | Call (n, args, map) when n = Jones_toffoli.helper_name ->
        (args, match map with MapId -> 0 | MapShift e -> literal_operand e)
    | _ -> invalid_arg "Pinnacle Jones lowering requires the actual helper call"
  in
  let g =
    match find_gadget file Jones_toffoli.helper_name with
    | Some g -> g
    | None -> invalid_arg "Pinnacle source has no Jones helper"
  in
  let source_contract = jones_preloaded_contract g in
  if
    List.sort_uniq compare preloaded_t <> List.sort compare preloaded_t
    || List.sort compare preloaded_t <> source_contract.t_inputs
  then invalid_arg "Pinnacle preloaded-T declaration does not match every source preparation";
  if List.length args <> List.length g.gparams then invalid_arg "Pinnacle Jones call arity";
  let values = List.map (fun e -> Gexpr.checked_add shift (literal_operand e)) args in
  if List.length (List.sort_uniq compare values) <> 3 then invalid_arg "Pinnacle Jones data operands alias";
  check_placement ~physical_base ~blocks ~placement family;
  let body =
    List.fold_left2
      (fun body formal value -> Grid_layers.subst_ast formal (Gexpr.Lit value) body)
      g.gbody g.gparams values
  in
  let serial = ref 0 and rows = ref 0 and protocols = ref 0 in
  let records = "pinnacle_jones_records" in
  let band (s : csite) =
    if s.creg <> M then invalid_arg "Pinnacle Jones source C record";
    Sysc_ir.BI (records, Gexpr.Lit (literal_operand s.cidx), Gexpr.Lit 1)
  in
  let take unit_ checked =
    incr serial;
    rows := !rows + checked;
    incr protocols;
    Unit_rewrites.rename_groups
      (fun group -> if group = records then group else group ^ "#pinnacle" ^ string_of_int !serial)
      unit_.Sysc_ir.ubody
  in
  let rec lower = function
    | Nop -> Sysc_ir.Skip
    | App (a, b) ->
        let a = lower a in
        let b = lower b in
        Sysc_ir.seq a b
    | Cond (s, b) -> Sysc_ir.Guard ([ band s ], lower b)
    | MeasP (fs, d) ->
        let _, unit_, checked =
          measure_placed ~name ~rounds ~physical_base ~blocks ~placement ~destination:(band d) family fs
        in
        take unit_ checked
    | FrameP fs -> lower_frame_placed ~physical_base ~blocks ~placement ~reads:[] family fs
    | PrepMagic (YPlus, _) as p ->
        let _, unit_, checked = lower_yplus_placed ~name ~rounds ~physical_base ~blocks ~placement family p in
        take unit_ checked
    | PrepMagic (TState, e) ->
        ignore (placed_logical placement { qubit = e; kind = Z; reg = Anc; sel = None });
        Sysc_ir.Skip
    | _ -> invalid_arg "Pinnacle Jones source changed after contract admission"
  in
  let body = lower body in
  let physical_unit =
    {
      Sysc_ir.uname = name;
      uformals = [];
      uprogram = false;
      ubody =
        Sysc_ir.seq (Sysc_ir.IDef (records, Gexpr.Lit source_contract.private_record_width, Sysc_ir.Rec)) body;
    }
  in
  { source_contract; physical_unit; checked_physical_rows = !rows; measurement_protocols = !protocols }
