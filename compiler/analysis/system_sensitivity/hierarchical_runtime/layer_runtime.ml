(* The longest path of a complete stage under its written services: plan the
   stage into units, extract each unit's events with the layer's extractor,
   price them by the services (durations only: finite limits belong to the
   System layer), and compose with Longest_path. One driver per layer. *)
open Formalrv_compile

let fail s = invalid_arg ("layer runtime: "^s)

(* The layer's contract: one duration per named primitive. *)
let pure_contract (s : Runtime_spec.services) names =
  List.iter (fun (x : Runtime_spec.service) ->
    if not (List.mem x.sname names) then fail ("this layer prices no service "^x.sname)) s.services;
  let services=Array.of_list (Source_events.ideal :: List.map (fun n ->
    if List.exists (fun (x : Runtime_spec.service) -> x.sname=n) s.services then Runtime_spec.event_service s n
    else fail ("services "^s.label^" declare no "^n)) names) in
  let contract={Source_events.tick_ns=s.tick_ns;services} in
  Source_events.validate contract;
  let index n = let rec go i = if services.(i).name=n then i else go (i+1) in go 1 in
  contract,index

(* FORMALRV_HRS_TRACE=1: one line per extracted unit (label, events, cpu). *)
let trace = Sys.getenv_opt "FORMALRV_HRS_TRACE" = Some "1"
let traced label n =
  if trace then Printf.eprintf "unit %s: %d events at %.1f cpu-s\n%!" label n (Sys.time ())

let id_charge iid = [{Layer_walk.tag=Unit_keys.id_tag;count=Gexpr.Lit iid}]

let durations (contract : Source_events.contract) (events : Source_events.event array) =
  Array.map (fun (e : Source_events.event) -> contract.services.(e.service).ticks) events

(* Plans can fail on a unit too large for one event list: decompose and retry.
   A run too large walks one more loop level of its owner ([split] holds the
   depth), up to [max_split]. *)
let rec with_decomposition ?(decompose=[]) ?(split=[]) ~max_split attempt =
  match attempt ~decompose ~split with
  | r -> r,List.rev decompose
  | exception (Prog_plan.Unit_too_large n | Qppm_plan.Unit_too_large n) when String.contains n '#' ->
      let owner=String.sub n 0 (String.index n '#') in
      let depth=1+Option.value ~default:0 (List.assoc_opt owner split) in
      if depth > max_split then fail ("a loop-free run is too large in "^owner);
      Printf.eprintf "run %s is larger than one unit; %d loop level(s) of %s are walked\n%!" n depth owner;
      with_decomposition ~decompose ~split:((owner,depth)::List.remove_assoc owner split) ~max_split attempt
  | exception (Prog_plan.Unit_too_large n | Qppm_plan.Unit_too_large n | Qec_plan.Unit_too_large n)
      when not (List.mem n decompose) ->
      Printf.eprintf "unit %s is larger than one unit; its loops and calls become units\n%!" n;
      with_decomposition ~decompose:(n::decompose) ~split ~max_split attempt

(* A decomposition plans again from the start: the units of whole gadgets
   extracted before stay valid (the same gadget and arguments have the same
   events); the runs of statements are numbered anew, so they are dropped. *)
(* A registered unit's key: the unit and its argument slots, with a hash of all of it in front.
   The polymorphic hash reads only the first few values, and the slots of one segment's calls
   agree there (the program's parameters come first, the loop's values later), so every call of
   a loop fell in one bucket and each lookup compared it with every earlier call: Pinnacle's QEC
   planning was quadratic in its 10^5 segment calls. The keys and their equality are unchanged. *)
let unit_key k = (Hashtbl.hash_param 256 1024 k,k)
let keep_gadget_units (registered : (int * ('k * 'a), int) Hashtbl.t) ~(is_run : 'k -> bool) =
  Hashtbl.filter_map_inplace (fun (_,(k,_)) v -> if is_run k then None else Some v) registered

let base_name n =
  let cut c n = match String.index_opt n c with Some i -> String.sub n 0 i | None -> n in
  cut '@' (cut '#' n)

(* [local_ticks]: the summed lifetime of the wires private to their unit (the
   fresh PPM qubits; the logical ancilla blocks of a QEC program). *)
type result = { ticks : int; counts : (string * Z.t) list; local_ticks : Z.t; json : Yojson.Safe.t;
  plan : Layer_walk.execution_plan }

(* A planned stage: its plan and the summary fields of planning; the units are
   in the walker. [cache] (file, key) stores it after planning and reloads it
   when the key matches, so a restart or a later check does not plan again; the
   key is the caller's digest of the executable, program, inputs and services. *)
type planned = { p_plan : Layer_walk.execution_plan; p_extra : (string * Yojson.Safe.t) list }
let planned ?cache (lp:Longest_path.t) (plan_stage : unit -> planned) =
  let load (path,key) =
    if not (Sys.file_exists path) then None else
    let ch=open_in_bin path in
    Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
      let (k : string)=Marshal.from_channel ch in
      if k<>key then None else begin
        let (s : Longest_path.snapshot)=Marshal.from_channel ch in
        let (p : planned)=Marshal.from_channel ch in
        Longest_path.restore lp s;
        Printf.eprintf "plan loaded from %s\n%!" path;
        Some p
      end) in
  match Option.bind cache load with
  | Some p -> p
  | None ->
      let p=plan_stage () in
      (match cache with
       | Some (path,key) ->
           let ch=open_out_bin (path^".tmp") in
           Marshal.to_channel ch key [];
           Marshal.to_channel ch (Longest_path.snapshot lp) [];
           Marshal.to_channel ch p [];
           close_out ch;
           (try Sys.remove path with _ -> ());
           Sys.rename (path^".tmp") path
       | None -> ());
      p

let summary (lp : Longest_path.t) extra =
  `Assoc ([
    "unit_forms",`Int (Hashtbl.length lp.forms);
    "unit_instances",`Int (Hashtbl.length lp.instances);
    "unit_applications_computed",`Int lp.applied;
    "memo_hits",`Int lp.memo_hits;
    "certificates_checked",`Int lp.checked;
    "certificates",`Int (Hashtbl.length lp.certificates);
    "longest_unit_alone_ticks",`Int lp.d_max] @ extra)

(* .prog: Toffoli services by timed macro (innermost on the gadget stack). *)
(* The program's declared parameters: their input values, hidden when the input
   does not fit the machine integers. *)
let program_globals ~point ~unknown_tables params =
  List.filter_map (fun v ->
    match List.assoc_opt v point with
    | Some n -> Some (v,Source_events.Known (Source_events.const n))
    | None -> if List.mem v unknown_tables then Some (v,Source_events.Hidden) else None) params

let prog ?cache ?(decompose=[]) ?(split=[]) ~(lp:Longest_path.t) ~(services:Runtime_spec.services) ~(macros:(string*string) list)
    ~point ~arrays ~unknown_tables (file : Prog.prog_file) =
  let names=List.sort_uniq compare (List.map snd macros) in
  let contract,index=pure_contract services names in
  let extended=ref file in
  let uncovered=ref 0 in
  let classify ~stack gate =
    if gate<>"CCX" then 0 else
    match List.find_map (fun g -> List.assoc_opt (base_name g) macros) stack with
    | Some s -> index s
    | None -> incr uncovered; 0 in
  let options={Source_events.unknown_tables;unitary_only=false;event_limit=8_000_000;classify} in
  let registered=Hashtbl.create 1024 in
  let globals=program_globals ~point ~unknown_tables file.fparams in
  let register (call : Prog_plan.unit_call) =
    let k=unit_key (call.gadget,call.arguments) in
    let iid=match Hashtbl.find_opt registered k with Some i -> i | None ->
      let x=try Source_events.extract ~globals options ~arrays !extended ~gadget:call.gadget ~arguments:call.arguments
        with Invalid_argument m when m="source events: event limit exceeded" -> raise (Prog_plan.Unit_too_large call.label) in
      traced (call.gadget^"("^String.concat "," (List.map (function
        | Source_events.Value n -> string_of_int n | Withheld_argument -> "?" | Record_origin -> "o") call.arguments)^")")
        (Array.length x.events);
      let iid=Longest_path.register lp ~label:call.label ~durations:(durations contract x.events)
        ~is_local:(fun _ -> false) x.events in
      Hashtbl.add registered k iid; iid in
    id_charge (Longest_path.translate lp iid call.shift) in
  let timed=List.map fst macros in
  let pl=planned ?cache lp (fun () ->
    (* A run found too large has every loop level walked; a written split, its depth. *)
    let written=split in
    let plan,decomposed=with_decomposition ~decompose ~split ~max_split:1 (fun ~decompose ~split ->
      let split=List.map (fun (g,d) -> g,if List.mem_assoc g written then d else max_int) split in
      keep_gadget_units registered ~is_run:(fun g -> String.contains g '#');
      Prog_plan.plan ~decompose ~split ~on_segments:(fun segs -> extended:={file with fgadgets=file.fgadgets @ segs})
        ~point ~arrays ~unknown_tables ~timed file ~register) in
    if !uncovered>0 then fail (Printf.sprintf "%d Toffolis outside the timed macros have no service" !uncovered);
    {p_plan=plan.plan;p_extra=["unit_gadgets",`List (List.map (fun s -> `String s) plan.unit_gadgets);
      "decomposed",`List (List.map (fun s -> `String s) decomposed);
      "unresolved_branches",`Int plan.interpreted.stats.unknown_branches]}) in
  let ticks,counts=Longest_path.run lp pl.p_plan in
  let counts,local_ticks=Longest_path.split_local counts in
  let counts=List.map (fun (k,v) -> contract.services.(k).name,v) counts in
  {ticks;counts;local_ticks;plan=pl.p_plan;json=summary lp pl.p_extra}

(* .qppm: every event priced by its kind. *)
let qppm_services=["joint_pauli_product_measurement";"single_qubit_measurement";"measured_outcome_reaction";
  "ccz_state_preparation";"t_state_preparation";"y_state_preparation";"rotation_t_step"]
let qppm_service = function
  | "M" -> Some "joint_pauli_product_measurement"
  | "M1" -> Some "single_qubit_measurement"
  | "settle" -> Some "measured_outcome_reaction"
  | "prep:CCZ" | "prep:AutoCCZ" -> Some "ccz_state_preparation"
  | "prep:T" -> Some "t_state_preparation"
  | "prep:Y" -> Some "y_state_preparation"
  | "rot:T" -> Some "rotation_t_step"
  | "frame" | "parity" -> None
  | g -> fail ("unpriced PPM event kind "^g)

(* PPM records (Source_events.ppm_extract): a source record is the program's;
   an outcome of the call frame a run of statements belongs to (frame 1 of the
   run) is a record of its gadget's frame, fresh at each call, and the run's
   outcomes are named in runs of consecutive indices, each run as one record
   (naming several records alike only adds dependencies; a table write's row
   then names two runs, not two records per cell); an outcome of a unit
   gadget's frames lives inside the unit; the frame record of a data wire is
   that wire's (moved with it), an ancilla's is local. *)
let ppm_record_id ~owner (events : Source_events.event array) =
  let index r = (r lsr 3) land ((1 lsl 33)-1) and reg r = if r land 7=3 then 1 else 0 in
  let own r = (r land 7=2 || r land 7=3) && Source_events.record_frame r=Some 1 in
  let runs=Hashtbl.create 64 in
  if owner<>None then begin
    let seen=[|Hashtbl.create 64;Hashtbl.create 64|] in
    let see r = if own r then Hashtbl.replace seen.(reg r) (index r) () in
    Array.iter (fun (e:Source_events.event) -> Array.iter see e.reads; Array.iter see e.writes) events;
    Array.iteri (fun g t ->
      let rec go = function
        | [] -> ()
        | lo::rest ->
            let rec extend hi = function k::rest when k=hi -> extend (hi+1) rest | rest -> hi,rest in
            let hi,rest=extend (lo+1) rest in
            for k=lo to hi-1 do Hashtbl.replace runs (g,k) (lo,hi) done;
            go rest in
      go (List.sort Int.compare (Hashtbl.fold (fun k () acc -> k::acc) t []))) seen
  end;
  fun r -> match r land 7 with
    | 0 | 1 -> Longest_path.Program r
    | 2 | 3 -> (match owner with
        | Some o when own r -> let lo,hi=Hashtbl.find runs (reg r,index r) in Longest_path.Run (o,reg r,lo,hi)
        | _ -> Longest_path.Local)
    | 4 -> let w=r lsr 3 in if w land 1=0 then Longest_path.Wire_frame w else Longest_path.Local
    | 5 -> Longest_path.Program_all
    | _ -> fail "an unknown PPM record kind"

(* [wide_parity]: `walk wide-parities` (Source_events.ppm_extract). *)
let qppm ?cache ?wide_parity ?free_table_indices ?(decompose=[]) ?(split=[]) ~(lp:Longest_path.t) ~(services:Runtime_spec.services) ~timed ~point ~arrays ~unknown_tables
    (file : Qppm_ast.qppm_file) =
  let contract,index=pure_contract services qppm_services in
  let classify g = match qppm_service g with Some n -> index n | None -> 0 in
  let extended=ref file in
  let registered=Hashtbl.create 1024 in
  (* Runs extracted once per relocation key (marshalled, so the hash reads all
     of it): the instance and its lowest data qubit. *)
  let relocated=Hashtbl.create 1024 in
  let relocation_key (call : Qppm_plan.unit_call) k = call.gadget,Marshal.to_string k [] in
  let globals=program_globals ~point ~unknown_tables file.params in
  let register key (call : Qppm_plan.unit_call) =
    match call.relocation with
    | Some (k,low) when Hashtbl.mem relocated (relocation_key call k) ->
        let iid,low0=Hashtbl.find relocated (relocation_key call k) in
        id_charge (Longest_path.translate lp iid (2*(low-low0+call.shift)))
    | _ ->
    let owner=match key with
      | Qppm_plan.Unit_segment _ -> Some (String.sub call.label 0 (String.rindex call.label '#'))
      | Qppm_plan.Unit_gadget _ -> None in
    let k=unit_key (call.gadget,call.arguments) in
    let iid=match Hashtbl.find_opt registered k with Some i -> i | None ->
      let x=try Source_events.ppm_extract ~globals ?wide_parity ~rotations:true ~event_limit:8_000_000 ~unknown_tables ~arrays
          ~classify !extended ~gadget:call.gadget ~arguments:call.arguments
        with Invalid_argument m when m="source events: PPM event limit exceeded" -> raise (Qppm_plan.Unit_too_large call.label) in
      traced call.gadget (Array.length x.events);
      let iid=Longest_path.register lp ~label:call.label ~durations:(durations contract x.events)
        ~is_local:Source_events.ppm_ancilla ~record_id:(ppm_record_id ~owner x.events) x.events in
      Hashtbl.add registered k iid; iid in
    Option.iter (fun (k,low) -> Hashtbl.replace relocated (relocation_key call k) (iid,low)) call.relocation;
    (* Data qubit q is wire 2q: a shift of s qubits moves wires by 2s. *)
    id_charge (Longest_path.translate lp iid (2*call.shift)) in
  let pl=planned ?cache lp (fun () ->
    let plan,decomposed=with_decomposition ~decompose ~split ~max_split:16 (fun ~decompose ~split ->
      keep_gadget_units registered ~is_run:(fun g -> String.contains g '#');
      Hashtbl.reset relocated;
      Qppm_plan.plan ~decompose ~split ~on_segments:(fun segs -> extended:={file with gadgets=file.gadgets @ segs})
        ~point ~arrays ~unknown_tables ~timed file ~register) in
    {p_plan=plan.plan;p_extra=["unit_gadgets",`List (List.map (fun s -> `String s) plan.unit_gadgets);
      "decomposed",`List (List.map (fun s -> `String s) decomposed);
      "unresolved_branches",`Int plan.interpreted.stats.unknown_branches]}) in
  let ticks,counts=Longest_path.run lp pl.p_plan in
  let counts,local_ticks=Longest_path.split_local counts in
  let counts=List.map (fun (k,v) -> contract.services.(k).name,v) counts in
  let census=Qppm_plan.census ?free_table_indices ~point ~arrays ~unknown_tables !extended in
  let get k l = Option.value ~default:Z.zero (List.assoc_opt k l) in
  List.iter (fun (kind,service) ->
    if not (Z.equal (get kind census) (get service counts)) then
      fail (Printf.sprintf "%s: census %s, scheduled %s" kind (Z.to_string (get kind census)) (Z.to_string (get service counts))))
    ["prep:T","t_state_preparation";"rot:T","rotation_t_step"];
  if not (Z.equal (Z.add (get "prep:CCZ" census) (get "prep:AutoCCZ" census)) (get "ccz_state_preparation" counts)) then
    fail "CCZ preparations differ from the census";
  {ticks;counts;local_ticks;plan=pl.p_plan;json=summary lp (pl.p_extra @
    ["census",`Assoc (List.map (fun (k,v) -> k,`String (Z.to_string v)) census)])}

(* .qec: merges and extractions take their rounds, readouts their rounds,
   decodes the reaction, magic-state production its latency; requests,
   preparations, frames and parities take no time. Data blocks are program
   wires, and their Pauli frame records move with them; a source cell is the
   program's; the bands of a run of statements are its gadget's frame's
   (Source_events.qec_extract ~record_names); every other record and every
   logical ancilla lives inside its unit. A logical ancilla used in one unit
   and allocated in another is refused: nothing would order the two. *)
let qec_names=["syndrome_round";"readout_round";"decode_reaction";"magic_state_production"]

let qec ?cache ?wide_parity ?(decompose=[]) ?(loop_runs=false) ?(shared_calls=false) ~(lp:Longest_path.t) ~(services:Runtime_spec.services) ~timed ~point ~arrays ~unknown_tables
    (file : Qec_ast.qec_file) =
  let contract,index=pure_contract services qec_names in
  let tick name = contract.services.(index name).ticks in
  let duration gate =
    let kind,_,_,r=Qec_plan.gate_parts gate in
    match kind with
    | "merge" | "extract" -> r*tick "syndrome_round"
    | "readout" -> r*tick "readout_round"
    | "decode" -> tick "decode_reaction"
    | "magic" -> tick "magic_state_production"
    | _ -> 0 in
  (* Events are counted by kind; a CCZ or AutoCCZ request is its own class, so
     the requests can be compared with the source Toffoli census. *)
  let classify ~template:_ gate =
    let kind,_,_,_=Qec_plan.gate_parts gate in
    match kind with
    | "merge" | "extract" -> 1
    | "readout" -> 2
    | "decode" -> 3
    | "magic" -> if gate="magic:CCZ" || gate="magic:AutoCCZ" then 5 else 4
    | _ -> 0 in
  (* The program's parameters at the point, for gadget bodies that name them; a
     parameter without a value (Beverland2022's 2,048-bit N) is hidden, as at
     the other layers, and its predicates take both alternatives. *)
  let globals=program_globals ~point ~unknown_tables file.params in
  let blocks=Hashtbl.create 4096 and block_of=Hashtbl.create 4096 in
  let global (fam,block) = match Hashtbl.find_opt blocks (fam,block) with
    | Some g -> g | None -> let g=Hashtbl.length blocks in
        Hashtbl.add blocks (fam,block) g; Hashtbl.add block_of g (fam,block); g in
  (* Runs extracted once per relocation key (marshalled, so the hash reads all
     of it): the instance and its lowest data block; and the instances moved. *)
  let relocated=Hashtbl.create 1024 and moved=Hashtbl.create 1024 in
  let relocation_key key k = (match key with Qec_plan.Unit_segment i -> i | Unit_gadget _ -> -1),Marshal.to_string k [] in
  let move iid d =
    if d=0 then iid else match Hashtbl.find_opt moved (iid,d) with
    | Some j -> j
    | None ->
        let j=Longest_path.relabel lp iid (fun w ->
          let fam,block=Hashtbl.find block_of (w/2) in 2*global (fam,block+d)) in
        Hashtbl.add moved (iid,d) j; j in
  let sources=Hashtbl.create 1024 in
  let registered=Hashtbl.create 1024 in
  (* A unit gadget with calls inside (a lookup and its table writes) is walked
     through its loops and calls once it has been extracted for more than
     [repeats] distinct arguments at more than [composite_limit] events each:
     its large callees then depend on fewer arguments than it does (not on the
     window's address register), so they are extracted once and shared by every
     window instead of once per window. A large unit extracted for few
     arguments stays whole. *)
  let composite=Hashtbl.create 64 in
  let rec calls (p : Qec_ast.prog) = match p with
    | Qec_ast.Call _ -> true
    | Seq (a,b) -> calls a || calls b
    | ForRange (_,_,_,b) | Guard (_,b) -> calls b
    | Skip | Stmt _ -> false in
  List.iter (fun (g : Qec_ast.gadget) -> if calls g.gbody then Hashtbl.replace composite g.gname ()) file.gadgets;
  let composite_limit=1_000_000 and repeats=16 in
  let large=Hashtbl.create 16 in
  let register key slots segment relocation =
    match relocation with
    | Some (k,low) when Hashtbl.mem relocated (relocation_key key k) ->
        let iid,low0=Hashtbl.find relocated (relocation_key key k) in
        id_charge (move iid (low-low0))
    | _ ->
    let k=unit_key (key,slots) in
    let iid=match Hashtbl.find_opt registered k with Some i -> i | None ->
      let names=Hashtbl.create 64 and outside=Hashtbl.create 16 and record_names=Hashtbl.create 64 in
      let label,x=try match key,segment with
        | _,Some ((name,_,_) as seg) ->
            name,Source_events.qec_extract ?wide_parity ~event_limit:8_000_000 ~intern_data:true ~data_names:names ~outside
              ~record_names ~segment:seg ~globals ~unknown_tables ~arrays ~classify file ~gadget:name ~arguments:[]
        | Qec_plan.Unit_gadget n,None ->
            let x=Source_events.qec_extract ?wide_parity ~event_limit:8_000_000 ~intern_data:true ~data_names:names ~outside
              ~record_names ~call_values:slots ~globals ~unknown_tables ~arrays ~classify file ~gadget:n ~arguments:[] in
            if Hashtbl.mem composite n && Array.length x.events > composite_limit then begin
              let c=1+Option.value ~default:0 (Hashtbl.find_opt large n) in
              Hashtbl.replace large n c;
              if c > repeats then raise (Qec_plan.Unit_too_large n)
            end;
            n,x
        | Qec_plan.Unit_segment _,None -> fail "segment unit without its statements"
        with Invalid_argument why when why="source events: QEC event limit exceeded"
            && (match key with Qec_plan.Unit_gadget _ -> true | _ -> false) ->
          raise (Qec_plan.Unit_too_large (match key with Qec_plan.Unit_gadget n -> n | _ -> "segment")) in
      if Hashtbl.length outside > 0 then
        fail (Printf.sprintf "%s uses %d logical ancillas allocated in another unit" label (Hashtbl.length outside));
      let data w = match Hashtbl.find_opt names w with Some fb -> 2*global fb | None -> fail ("unnamed data wire in "^label) in
      let events=Array.map (fun (e:Source_events.event) ->
        {e with quantum=Array.map (fun w -> if w land 1=0 then data w else w) e.quantum}) x.events in
      (* The gadget whose frame a run of statements runs in. *)
      let owner=match key with
        | Qec_plan.Unit_segment _ -> Some (String.sub label 0 (String.rindex label '#'))
        | Qec_plan.Unit_gadget _ -> None in
      let reg_index = function Qec_ast.CSyn -> 0 | Qec_ast.CRec -> 1 in
      let record_id r : Longest_path.record_id = match Hashtbl.find_opt record_names r with
        | Some (Source_events.Qec_frame w) -> if w land 1=0 then Wire_frame (data w) else Local
        | Some (Qec_source (c,o,b)) ->
            Program (match Hashtbl.find_opt sources (c,o,b) with
              | Some i -> i | None -> let i=Hashtbl.length sources in Hashtbl.add sources (c,o,b) i; i)
        | Some (Qec_band_read (reg,lo,hi)) -> Band_read (Option.get owner,reg_index reg,lo,hi)
        | Some (Qec_band_write (reg,lo,hi)) -> Band_write (Option.get owner,reg_index reg,lo,hi)
        | Some Qec_all_sources -> Program_all
        | None -> Local in
      traced label (Array.length events);
      let durations=Array.map (fun (e:Source_events.event) -> duration e.gate) events in
      let iid=Longest_path.register lp ~label ~durations ~is_local:(fun w -> w land 1=1) ~record_id events in
      Hashtbl.add registered k iid; iid in
    Option.iter (fun (k,low) -> Hashtbl.replace relocated (relocation_key key k) (iid,low)) relocation;
    id_charge iid in
  let pl=planned ?cache lp (fun () ->
    let plan,decomposed=with_decomposition ~decompose ~max_split:0 (fun ~decompose ~split:_ ->
      keep_gadget_units registered ~is_run:(function Qec_plan.Unit_segment _ -> true | _ -> false);
      Hashtbl.reset relocated; Hashtbl.reset moved;
      Qec_plan.plan ~decompose ~loop_runs ~shared_calls ~point ~arrays ~unknown_tables ~timed file ~register) in
    {p_plan=plan.plan;p_extra=["unit_gadgets",`List (List.map (fun s -> `String s) plan.unit_gadgets);
      "decomposed",`List (List.map (fun s -> `String s) decomposed);
      "data_blocks",`Int (Hashtbl.length blocks);
      "unresolved_branches",`Int plan.interpreted.stats.unknown_branches]}) in
  let ticks,counts=Longest_path.run lp pl.p_plan in
  let counts,local_ticks=Longest_path.split_local counts in
  let counts=List.map (fun (k,v) -> (match k with
    | 1 -> "syndrome_or_merge_rounds_events" | 2 -> "readout_events" | 3 -> "decode_events"
    | 4 -> "magic_requests_other" | 5 -> "magic_requests_ccz" | _ -> "ideal_events"),v) counts in
  {ticks;counts;local_ticks;plan=pl.p_plan;json=summary lp pl.p_extra}
