(* The timed events of one .qppm unit, and the Toffoli templates among them. *)

open Formalrv_compile
open Gexpr
open Event_index
open Prog_events
open Event_services

(* With [rotations], a synthesized rotation `ppmrot(θ) P with k magic states`
   becomes k sequential "rot:T" events on its axis wires, one T-teleport step
   each; otherwise it is refused as opaque. *)
(* [wide_parity]: a parity over more than this many program records reads
   every program record at once (all_program_records) instead of each; a
   program record written after it in the same unit is refused, since nothing
   in the unit would order the two. One written before it in the unit is read
   by it as well: across units all_program_records stands for every program
   record, but inside a unit only the records an event names order it. *)
(* [one_record] (`walk one-record`): a gadget name (a run's "owner#k" as given)
   whose source records, raw and settled, are one record each
   ([ppm_one_record]); a parity over them reads that one record. *)
let ppm_extract ?(globals = []) ?(event_limit = 8_000_000) ?(skip_guarded = false) ?(rotations = false) ?sink
    ?(on_exit = fun _ -> ()) ?(wide_parity = max_int) ?cells ?one_record ~unknown_tables ~arrays ~classify
    (file : Qppm_ast.qppm_file) ~gadget ~arguments =
  let open Qppm_ast in
  let declarations = Hashtbl.create 64 in
  List.iter
    (fun (g : gadget) ->
      if Hashtbl.mem declarations g.gname then refuse "duplicate PPM gadget: %s" g.gname;
      Hashtbl.add declarations g.gname g)
    file.gadgets;
  let unknown = unknown_tables in
  let value env e =
    try symbolic ~arrays ~unknown env e
    with Withheld x -> refuse "unavailable input %s determines a PPM operand, bound or record" x
  in
  let plain env what e = natural what (value env e) in
  let outcome_index env e =
    try plain env "outcome register" e with Gexpr.Refused m when beyond_machine m -> max_int
  in
  let frames = ref 0 and records = ref None in
  let events = ref [] and count = ref 0 and calls = ref 0 and envelopes = ref 0 and guarded = ref 0 in
  let wide_read = ref false in
  (* the program records written so far in the unit, for a wide parity after them *)
  let written = Hashtbl.create 64 and written_list = ref [] in
  let invocations = Hashtbl.create 16 in
  let emit active stack gate quantum reads writes =
    incr count;
    if sink = None && !count > event_limit then refuse "PPM event limit exceeded";
    if List.length (List.sort_uniq compare quantum) <> List.length quantum then
      refuse "PPM %s aliases its operands" gate;
    if reads <> [] then incr guarded;
    if !wide_read && List.exists (fun r -> r land 7 = 0 || r land 7 = 1) writes then
      refuse "a program record written after a wide parity in one unit";
    let reads =
      if List.mem all_program_records reads then begin
        wide_read := true;
        reads @ List.rev !written_list
      end
      else reads
    in
    List.iter
      (fun r ->
        if (r land 7 = 0 || r land 7 = 1) && not (Hashtbl.mem written r) then begin
          Hashtbl.add written r ();
          written_list := r :: !written_list
        end)
      writes;
    let e =
      {
        gate;
        quantum = Array.of_list quantum;
        reads = Array.of_list reads;
        writes = Array.of_list writes;
        service = classify gate;
      }
    in
    match sink with Some f -> f ~frames:active ~stack e | None -> events := e :: !events
  in
  let merged stack = match (one_record, stack) with Some f, g :: _ -> f g | _ -> false in
  let rec run fuel env frame active stack mapping ancillas reads p =
    let emit = emit active stack in
    let wire (f : pfactor) =
      match f.reg with
      | Q -> 2 * mapping (plain env "data operand" f.qubit)
      | Anc -> (
          let k = plain env "ancilla operand" f.qubit in
          match Hashtbl.find_opt ancillas k with
          | Some i -> anc_wire frame i
          | None -> refuse "ancilla %d used before it is prepared" k)
    in
    (* Record and outcome indices beyond the machine integers name one merged
       record (outcome) each: merging adds dependencies only. *)
    let site (s : csite) settled =
      match s.creg with
      | C when merged stack -> source_record ~settled false ppm_one_record
      | C -> (
          match value env s.cidx with
          | exception Gexpr.Refused m when beyond_machine m -> source_record ~settled false ((1 lsl 55) - 1)
          | v -> (
              (match !records with
              | None -> records := Some v.origin
              | Some o when o <> v.origin -> refuse "PPM macro mixes origin-relative and absolute records"
              | Some _ -> ());
              match
                moved_cell cells (fun () -> Printf.sprintf "a source record's index (%s)" (Gexpr.pp s.cidx)) v
              with
              | Some k -> source_record ~settled false (ppm_moved_base + k)
              | None -> source_record ~settled v.origin (min v.base ((1 lsl 55) - 1))))
      | M -> outcome_record ~settled frame (outcome_index env s.cidx)
    in
    let selectors fs = List.filter_map (fun (f : pfactor) -> Option.map (fun s -> site s true) f.sel) fs in
    let continue_with = run fuel env frame active stack mapping ancillas in
    let bind v i =
      run fuel ((v, Known (const i)) :: List.remove_assoc v env) frame active stack mapping ancillas
    in
    match p with
    | Nop -> ()
    | App (a, b) ->
        continue_with reads a;
        continue_with reads b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        let lo = plain env "loop bound" lo and hi = plain env "loop bound" hi in
        for i = lo to hi - 1 do
          bind v i reads b
        done
    | ForRangeDown (v, hi, b) ->
        for i = plain env "loop bound" hi - 1 downto 0 do
          bind v i reads b
        done
    | Ite (c, a, b) -> (
        match decide ~arrays ~unknown env c with
        | true -> continue_with reads a
        | false -> continue_with reads b
        | exception Withheld _ ->
            incr envelopes;
            continue_with reads a;
            continue_with reads b)
    | Cond (s, b) | CondNot (s, b) -> if not skip_guarded then continue_with (site s true :: reads) b
    | Embed (offset, b) ->
        let offset = plain env "embedding offset" offset in
        run fuel env frame active stack (fun q -> mapping (checked_add q offset)) ancillas reads b
    | MeasP ([], _) -> ()
    | MeasP (fs, s) ->
        let wires = List.map wire fs in
        let raw = site s false in
        (* "M" is a joint Pauli-product measurement, "M1" a single-qubit one. *)
        emit (if List.length wires > 1 then "M" else "M1") wires (selectors fs @ reads) [ raw ];
        emit "settle" [] (raw :: List.map frame_record wires) [ site s true ]
    | Meas (q, dst) ->
        let w = 2 * mapping (plain env "data operand" q) in
        let raw = site { cidx = dst; creg = C } false in
        emit "M1" [ w ] reads [ raw ];
        emit "settle" [] [ raw; frame_record w ] [ site { cidx = dst; creg = C } true ]
    | PrepMagic (species, start) ->
        let width, name =
          match species with
          | CczState -> (3, "prep:CCZ")
          | TState -> (1, "prep:T")
          | YPlus -> (1, "prep:Y")
          | AutoCczState -> (9, "prep:AutoCCZ")
        in
        let first = plain env "ancilla operand" start in
        (* Key -1 holds the frame's instance counter; ancilla indices are naturals. *)
        let wires =
          List.init width (fun i ->
              let instance = 1 + Option.value ~default:0 (Hashtbl.find_opt ancillas (-1)) in
              Hashtbl.replace ancillas (-1) instance;
              Hashtbl.replace ancillas (first + i) instance;
              anc_wire frame instance)
        in
        emit name wires reads []
    | FrameP fs ->
        let wires = List.map wire fs in
        emit "frame" [] (selectors fs @ reads) (List.map frame_record wires)
    | ParityC (_, n, { creg = C; _ }, _, dst) when merged stack ->
        let sources =
          if plain env "parity count" n > 0 then [ source_record ~settled:true false ppm_one_record ] else []
        in
        emit "parity" [] (sources @ reads) [ site dst true ]
    | ParityC (_, n, { creg = C; _ }, _, dst) when plain env "parity count" n > wide_parity ->
        emit "parity" [] (all_program_records :: reads) [ site dst true ]
    | ParityC (binder, n, src, _, dst) ->
        let sources =
          List.init (plain env "parity count" n) (fun i ->
              let env = (binder, Known (const i)) :: env in
              match src.creg with
              | C -> (
                  let v = value env src.cidx in
                  match
                    moved_cell cells
                      (fun () -> Printf.sprintf "a source record's index (%s)" (Gexpr.pp src.cidx))
                      v
                  with
                  | Some k -> source_record ~settled:true false (ppm_moved_base + k)
                  | None -> source_record ~settled:true v.origin v.base)
              | M -> outcome_record ~settled:true frame (outcome_index env src.cidx))
        in
        emit "parity" [] (sources @ reads) [ site dst true ]
    | Call (raw, args, placement) ->
        let values = List.map (fun a -> known_or_hidden ~arrays ~unknown env a) args in
        let shift = match placement with MapId -> 0 | MapShift e -> plain env "call shift" e in
        invoke (fuel - 1) active stack (fun q -> mapping (checked_add q shift)) reads raw values
    | FrameC _ -> refuse "Clifford frames have no PPM service contract"
    | PpmRot r when rotations ->
        let wires = List.map wire r.paxis in
        for _ = 1 to plain env "rotation T count" r.pmagic do
          emit "rot:T" wires reads []
        done
    | PpmRot _ -> refuse "opaque rotation inside a timed PPM macro"
    | Gate _ | Rot _ -> refuse "unlowered circuit primitive in a PPM body"
  and invoke fuel active stack mapping reads raw values =
    if fuel <= 0 then refuse "recursive PPM macro or excessive call depth";
    incr calls;
    incr frames;
    let frame = !frames in
    let name = Prog.callee_of raw in
    Hashtbl.replace invocations name (1 + Option.value ~default:0 (Hashtbl.find_opt invocations name));
    let g =
      match Hashtbl.find_opt declarations name with
      | Some g -> g
      | None -> refuse "unknown PPM gadget: %s" name
    in
    if Prog.is_reversed raw then refuse "reversed PPM call: %s" name;
    if List.length values <> List.length g.gparams then refuse "PPM call arity: %s" name;
    run fuel
      (List.combine g.gparams values @ globals)
      frame (frame :: active) (name :: stack) mapping (Hashtbl.create 16) reads g.gbody;
    on_exit frame
  in
  if List.length (List.filter (( = ) Record_origin) arguments) > 1 then refuse "more than one record origin";
  invoke 128 [] [] (fun q -> q) [] gadget (List.map argument_slot arguments);
  {
    events = Array.of_list (List.rev !events);
    calls = !calls;
    invocations = Hashtbl.fold (fun k v acc -> (k, v) :: acc) invocations [] |> List.sort compare;
    envelopes = !envelopes;
    guarded_events = !guarded;
    relative_records = !records = Some true;
  }

(* A structural signature of an event block: gate names and operand patterns
   up to a consistent renaming of wires and records in first-occurrence order.
   Two blocks with equal signatures have identical dependency structure. *)
let signature (events : event array) lo hi =
  let wires = Hashtbl.create 64 and records = Hashtbl.create 64 in
  let name tbl k =
    match Hashtbl.find_opt tbl k with
    | Some i -> i
    | None ->
        let i = Hashtbl.length tbl in
        Hashtbl.add tbl k i;
        i
  in
  List.init (hi - lo) (fun i ->
      let e = events.(lo + i) in
      ( e.gate,
        e.service,
        Array.map (name wires) e.quantum,
        Array.map (name records) e.reads,
        Array.map (name records) e.writes ))

(* Streaming classification of an installed PPM body into Toffoli templates
   and zero-duration runs. A fixed-length block opens at every [block_start]
   event and must equal the canonical template signature; every call of a
   [call_gadgets] entry is one template with its own canonical signature.
   Template events receive [timed] services, and the event that draws the
   factory unit is joined to the template's data wires, so it starts when
   the Toffoli can start. Every other event is zero-duration; a maximal run
   of them becomes one event with the union of its operands, which is a
   valid way to schedule the run (all at one instant). A frame-local
   ancilla or record is dropped from a merged run only when its whole call
   frame lived inside the run, never appeared in a template, and has
   returned: no later event can name it. *)

type template_rule = {
  block_start : string;
  block_length : int;
  block_signature : (string * int * int array * int array * int array) list;
  call_gadgets : (string * (string * int * int array * int array * int array) list) list;
  timed : string -> int;
  consumer : int;
  (* Some service: each call template is checked, then replaced by one event
     of that service on its data wires (a Toffoli kept at its logical service). *)
  collapse_calls : int option;
}

type template_stream = {
  stream_events : event array;
  block_templates : int;
  call_templates : int;
  merged_runs : int;
  streamed : int;
}

let template_stream ?(merge_threshold = 4096) rule ~extract =
  let out = ref [] and blocks = ref 0 and call_blocks = ref 0 and runs = ref 0 and streamed = ref 0 in
  let run_id = ref 0 in
  (* Per frame: the free run in which it was first seen (-1 if first seen in
     a template), whether it ever appeared in a template, and whether it has
     returned. *)
  let first_run = Hashtbl.create 64 and templated = Hashtbl.create 64 and exited = Hashtbl.create 64 in
  let see_frames frames in_template =
    List.iter
      (fun f ->
        if not (Hashtbl.mem first_run f) then Hashtbl.add first_run f (if in_template then -1 else !run_id);
        if in_template then Hashtbl.replace templated f ())
      frames
  in
  let droppable frame =
    match frame with
    | None -> false
    | Some f ->
        Hashtbl.mem exited f && (not (Hashtbl.mem templated f)) && Hashtbl.find_opt first_run f = Some !run_id
  in
  (* A run is kept event by event unless it exceeds [merge_threshold]; it is
     then merged into two zero-duration events: unguarded quantum operations
     first, then classical and guarded work. An unguarded quantum event that
     shares a wire or record with earlier second-group work joins the second
     group, so the first group never depends on the second. *)
  let group () = (Hashtbl.create 1024, Hashtbl.create 1024, Hashtbl.create 1024, Hashtbl.create 1024) in
  let first = group () and second = group () in
  let second_wires = Hashtbl.create 1024 and second_records = Hashtbl.create 1024 in
  let buffer = ref [] and pending = ref 0 and merging = ref false in
  let add_to (q, r, w, written) (e : event) =
    Array.iter (fun x -> Hashtbl.replace q x ()) e.quantum;
    Array.iter (fun x -> if not (Hashtbl.mem written x) then Hashtbl.replace r x ()) e.reads;
    Array.iter
      (fun x ->
        Hashtbl.replace w x ();
        Hashtbl.replace written x ())
      e.writes
  in
  let merge (e : event) =
    if
      Array.length e.quantum > 0
      && Array.length e.reads = 0
      && (not (Array.exists (Hashtbl.mem second_wires) e.quantum))
      && not (Array.exists (Hashtbl.mem second_records) e.writes)
    then add_to first e
    else begin
      add_to second e;
      Array.iter (fun w -> Hashtbl.replace second_wires w ()) e.quantum;
      Array.iter (fun r -> Hashtbl.replace second_records r ()) (Array.append e.reads e.writes)
    end
  in
  let emit_group (q, r, w, written) =
    let keys tbl keep =
      Hashtbl.fold (fun k () acc -> if keep k then k :: acc else acc) tbl []
      |> List.sort compare |> Array.of_list
    in
    let quantum = keys q (fun w -> not (droppable (wire_frame w))) in
    let reads = keys r (fun _ -> true) in
    let writes = keys w (fun r -> not (droppable (record_frame r))) in
    if Array.length quantum + Array.length reads + Array.length writes > 0 then begin
      out := { gate = "free"; quantum; reads; writes; service = 0 } :: !out;
      incr runs
    end;
    List.iter Hashtbl.reset [ q; w ];
    Hashtbl.reset r;
    Hashtbl.reset written
  in
  let flush () =
    if !merging then begin
      emit_group first;
      emit_group second;
      Hashtbl.reset second_wires;
      Hashtbl.reset second_records;
      merging := false
    end
    else List.iter (fun e -> out := { e with service = 0 } :: !out) (List.rev !buffer);
    buffer := [];
    pending := 0;
    incr run_id
  in
  let add_free (e : event) =
    incr pending;
    if !merging then merge e
    else begin
      buffer := e :: !buffer;
      if !pending > merge_threshold then begin
        merging := true;
        List.iter merge (List.rev !buffer);
        buffer := []
      end
    end
  in
  (* Emit a checked template: services from the rule, consumer joined to data. *)
  let emit_template ?collapse (buffer : event list) canonical consumer_gate =
    let events = Array.of_list (List.rev buffer) in
    if signature events 0 (Array.length events) <> canonical then
      refuse "installed Toffoli template instance differs from its canonical template";
    let prepared = Hashtbl.create 16 in
    Array.iter
      (fun (e : event) ->
        if String.length e.gate > 5 && String.sub e.gate 0 5 = "prep:" then
          Array.iter (fun w -> Hashtbl.replace prepared w ()) e.quantum)
      events;
    let data = Hashtbl.create 16 in
    Array.iter
      (fun (e : event) ->
        Array.iter (fun w -> if not (Hashtbl.mem prepared w) then Hashtbl.replace data w ()) e.quantum)
      events;
    match collapse with
    | Some service ->
        let quantum = Hashtbl.fold (fun w () acc -> w :: acc) data [] |> List.sort compare |> Array.of_list in
        out := { gate = "toffoli"; quantum; reads = [||]; writes = [||]; service } :: !out
    | None ->
        let consumer_index = ref (-1) in
        Array.iteri
          (fun i (e : event) -> if !consumer_index < 0 && e.gate = consumer_gate then consumer_index := i)
          events;
        if !consumer_index < 0 then refuse "template has no factory-drawing event";
        Array.iteri
          (fun i (e : event) ->
            let e =
              if i = !consumer_index then
                let extra =
                  Hashtbl.fold (fun w () acc -> if Array.mem w e.quantum then acc else w :: acc) data []
                in
                {
                  e with
                  quantum = Array.append e.quantum (Array.of_list (List.sort compare extra));
                  service = rule.consumer;
                }
              else { e with service = rule.timed e.gate }
            in
            out := e :: !out)
          events
  in
  let block = ref None and call = ref None in
  let finish_call () =
    match !call with
    | None -> ()
    | Some (name, _, buffer) ->
        call := None;
        incr call_blocks;
        emit_template ?collapse:rule.collapse_calls buffer (List.assoc name rule.call_gadgets) "prep:T"
  in
  let sink ~frames ~stack (e : event) =
    incr streamed;
    let innermost = match frames with f :: _ -> f | [] -> -1 in
    let call_name = match stack with g :: _ when List.mem_assoc g rule.call_gadgets -> Some g | _ -> None in
    (match !call with Some (_, f, _) when f <> innermost -> finish_call () | _ -> ());
    match (!block, !call, call_name) with
    | Some (f, remaining, buffer), _, _ ->
        if f <> innermost then refuse "Toffoli template block interrupted by another call frame";
        see_frames frames true;
        let buffer = e :: buffer in
        if remaining = 1 then begin
          block := None;
          incr blocks;
          emit_template buffer rule.block_signature rule.block_start
        end
        else block := Some (f, remaining - 1, buffer)
    | None, Some (name, f, buffer), _ ->
        see_frames frames true;
        call := Some (name, f, e :: buffer)
    | None, None, Some name ->
        flush ();
        see_frames frames true;
        call := Some (name, innermost, [ e ])
    | None, None, None when e.gate = rule.block_start ->
        flush ();
        see_frames frames true;
        if rule.block_length = 1 then begin
          incr blocks;
          emit_template [ e ] rule.block_signature rule.block_start
        end
        else block := Some (innermost, rule.block_length - 1, [ e ])
    | None, None, None ->
        see_frames frames false;
        add_free e
  in
  let on_exit f =
    (match !call with Some (_, g, _) when g = f -> finish_call () | _ -> ());
    Hashtbl.replace exited f ()
  in
  extract ~sink ~on_exit;
  if !block <> None then refuse "Toffoli template block truncated at the end of the macro";
  finish_call ();
  flush ();
  {
    stream_events = Array.of_list (List.rev !out);
    block_templates = !blocks;
    call_templates = !call_blocks;
    merged_runs = !runs;
    streamed = !streamed;
  }
