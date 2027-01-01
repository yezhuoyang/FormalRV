(* `software-frames` (Service_demand.software_frames): a Pauli frame update is a table the controller keeps.  A surgery on
   the updated qubit need not wait for it; a guard's read of a later outcome does.  Run with SF_OUT=DIR to write the
   listings for the resource VM. *)
open Formalrv_compile

let machine_text =
  String.concat ""
    [
      "machine { qubits: 100000000 total, decoders: 640 total, factories: 8 total, classical_data_bandwidth: \
       10000000 bits/us, ";
      "qubit_routing_bandwidth: 1000000 qubits/us, ancilla_bandwidth: 1000000 qubits/us, max_parallel_gates: \
       1000000 total, ";
      "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, ";
      "decoder_latency_ns: 20000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n";
    ]

let base =
  [
    "derive-contracts";
    "pack-calls";
    "pipeline-loops";
    "pack-loops";
    "parallel-decode";
    "late-items";
    "trip-clocks";
  ]

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let code = Code.resolve ~declared:[] "surface" 3

let lowered source =
  (Qec_lowering.compile_with Qec_lowering.Chain code (Qppm_parse.parse_file source)).Rules1.file

let rec listing ~on file = listing_opts ~on ~extra:[] file
and listing_with ~extra file = listing_opts ~on:true ~extra file

and listing_opts ~on ~extra file =
  Parameter_point.point := Some [];
  let machine = Sysc_machine.of_text machine_text in
  let strip text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  let opts = extra @ if on then "software-frames" :: base else base in
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts
      ~machine_inputs:(Machine_text.machine_inputs machine_text)
      ~machine ~spec_text:""
      (Qec_text_input.parse (strip (Qec_print.render file)))
  in
  Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file

let runtime text =
  let rec find = function
    | "spec program:" :: r :: _ -> r
    | _ :: rest -> find rest
    | [] -> failwith "no program contract"
  in
  let line = find (String.split_on_char '\n' text) in
  let key = "runtime: " in
  let rec at i = if String.sub line i (String.length key) = key then i + String.length key else at (i + 1) in
  let i = at 0 in
  int_of_string (String.sub line i (String.index_from line i ' ' - i))

(* each frame operation of a listing as (time, band it reads, the text after the arrow), in listing order *)
let frames text =
  List.filter_map
    (fun line ->
      match
        Str.search_forward
          (Str.regexp "@\\([0-9]+\\) ns +\\(c\\[[^]]*\\]\\) -> pauli_frame_update\\(.*\\)$")
          line 0
      with
      | exception Not_found -> None
      | _ ->
          Some (int_of_string (Str.matched_group 1 line), Str.matched_group 2 line, Str.matched_group 3 line))
    (String.split_on_char '\n' text)

let write path text =
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc

let chain =
  String.concat "\n"
    [
      "gadget cell(i):";
      "  measure Z q[i] Z q[i+1] -> m[0]";
      "  when m[0]:";
      "    frame X q[i+1]";
      "gadget walk(n):";
      "  for 0 <= i < n:";
      "    cell(i)";
      "program[q: 8, c: 100]:";
      "  walk(6)";
      "";
    ]

(* an update, then a surgery on its qubit, then a guard on that surgery's outcome *)
let ordered =
  String.concat "\n"
    [
      "gadget g():";
      "  measure Z q[0] Z q[1] -> c[0]";
      "  when c[0]:";
      "    frame X q[2]";
      "  measure Z q[2] Z q[3] -> c[1]";
      "  when c[1]:";
      "    measure X q[0] X q[1] -> c[2]";
      "program[q: 4, c: 10]:";
      "  g()";
      "";
    ]

(* nested guards beside an unguarded update: the update must not start at a guard's read *)
let tied =
  String.concat "\n"
    [
      "gadget g():";
      "  measure Z q[0] Z q[1] -> c[0]";
      "  measure Z q[2] Z q[3] -> c[1]";
      "  measure Z q[4] Z q[5] -> c[2]";
      "  when c[0]:";
      "    when c[1]:";
      "      frame X q[6]";
      "  when c[2]:";
      "    frame Z q[7]";
      "  when c[1]:";
      "    frame Z q[6]";
      "program[q: 8, c: 10]:";
      "  g()";
      "";
    ]

(* The VM reads the whole table at a guard's start (`when`): every table update outside the guard's body that starts by
   then must be complete by then.  Straight-line listings only: (line, indent, time, text). *)
let guard_ties text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  let indent l =
    let n = String.length l in
    let rec go i = if i < n && l.[i] = ' ' then go (i + 1) else i in
    go 0
  in
  let time l =
    match Str.search_forward (Str.regexp "@\\([0-9]+\\) ns") l 0 with
    | exception Not_found -> None
    | _ -> Some (int_of_string (Str.matched_group 1 l))
  in
  let is_table l =
    match Str.search_forward (Str.regexp "pauli_frame_update +table") l 0 with
    | exception Not_found -> false
    | _ -> true
  in
  let n = Array.length lines in
  let bad = ref [] in
  Array.iteri
    (fun i l ->
      if String.starts_with ~prefix:"when " (String.trim l) && i + 1 < n then begin
        let k = indent l in
        let rec body_end j =
          if j < n && (indent lines.(j) > k || String.trim lines.(j) = "") && lines.(j) <> "" then
            body_end (j + 1)
          else j
        in
        let e = body_end (i + 1) in
        match time lines.(i + 1) with
        | None -> ()
        | Some t ->
            Array.iteri
              (fun j u ->
                if (j <= i || j >= e) && is_table u then
                  match time u with Some s when s <= t && s + 25 > t -> bad := (s, t) :: !bad | _ -> ())
              lines
      end)
    lines;
  !bad

(* a loop of guarded updates: with `frame-layers`, its trips must not start a guard's read while an update is in flight *)
let guarded_loop =
  String.concat "\n"
    [
      "gadget g():";
      "  for 0 <= k < 8:";
      "    measure Z q[k] -> c[k]";
      "  for 0 <= k < 4:";
      "    when c[k]:";
      "      when c[k+4]:";
      "        frame X q[k]";
      "program[q: 8, c: 10]:";
      "  g()";
      "";
    ]

(* the period of each `for` loop whose body holds a guard, from the listing *)
let guard_loop_periods text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  let out = ref [] in
  Array.iteri
    (fun i l ->
      match Str.search_forward (Str.regexp "for 0 <= [a-zA-Z0-9_]+ < [0-9]+ every \\([0-9]+\\) ns:") l 0 with
      | exception Not_found -> ()
      | _ ->
          let p = int_of_string (Str.matched_group 1 l) in
          if
            i + 2 < Array.length lines
            && List.exists
                 (fun j -> String.starts_with ~prefix:"when " (String.trim lines.(j)))
                 [ i + 1; i + 2 ]
          then out := p :: !out)
    lines;
  !out

let () =
  let c = lowered chain in
  let off = listing ~on:false c and on = listing ~on:true c in
  Printf.printf "a chain of updates: %d ns, software frames %d ns\n" (runtime off) (runtime on);
  check "an update no longer holds the next surgery" (runtime on < runtime off);
  let o = lowered ordered in
  let text = listing ~on:true o in
  (match frames text with
  | [] -> check "the listing has frame operations" false
  | (_, first, _) :: _ as l ->
      let of_band b = List.filter (fun (_, x, _) -> x = b) l in
      let others = List.filter (fun (_, x, _) -> x <> first) l in
      let last_first = List.fold_left (fun a (t, _, _) -> max a t) 0 (of_band first) in
      let first_other = List.fold_left (fun a (t, _, _) -> min a t) max_int others in
      check "two outcomes are read" (others <> []);
      Printf.printf "the update of c[0] at %d ns, the first read of c[1] at %d ns\n" last_first first_other;
      check "a guard's read of a later outcome waits for the earlier update" (first_other >= last_first + 25));
  check "the listing's update is a table update naming its target"
    (List.exists
       (fun (_, _, rest) ->
         let r = String.trim rest in
         String.length r > 6 && String.sub r 0 6 = "table ")
       (frames text));
  check "a guard's selection names no target"
    (List.exists (fun (_, _, rest) -> String.trim rest = "") (frames text));
  check "off, the update names its qubit"
    (List.exists (fun (_, _, rest) -> String.trim rest <> "") (frames (listing ~on:false o)));
  (* The VM reads the whole table at a guard's start (VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md), so an update of another
     item, a pipelined trip's among them, issued by then must be complete by then: a guard's footprint writes the
     ledger, and an update's reads it.  Found on Jacinto2026's `jcUnaryInit` at a small point: the next trip's first
     update was issued at the instant the last guard of the trip before began (RECORD_NOT_READY). *)
  let ledger (fps : Footprints.fp list option) =
    List.filter_map
      (fun (f : Footprints.fp) ->
        if f.Footprints.fspace = Service_demand.ledger_space then Some f.Footprints.fwrite else None)
      (Option.value ~default:[] fps)
  in
  let guard =
    Sysc_ir.Guard
      ( [ Sysc_ir.BA (Sysc_ir.Rec, Gexpr.Lit 0, Gexpr.Lit 1) ],
        Sysc_ir.Op
          (Sysc_ir.Frame
             ( [ Sysc_ir.BA (Sysc_ir.Rec, Gexpr.Lit 1, Gexpr.Lit 1) ],
               [ (Sysc_ir.QD (Gexpr.Lit 2), Sys_ast.PaX) ] )) )
  in
  let formals = Hashtbl.create 1 in
  Service_demand.software_frames := true;
  check "a guard writes the frame ledger, its body's update reads it"
    (List.sort compare (ledger (Footprints.summarize formals guard)) = [ false; true ]);
  Sysc_schedule.reset ();
  check "off, no ledger in a guard's footprint" (ledger (Footprints.summarize formals guard) = []);
  (* `frame-layers` overlaps the trips of a loop that only updates frames; a guard waits for earlier updates under the
     table rule, so with `software-frames` a loop holding one is not such a loop (Jacinto2026's record fan-out guards) *)
  check "off, a guarded targeted update is not a frames-only body: the update holds its qubit"
    (not (Service_load.only_frames guard));
  Service_demand.software_frames := true;
  check "software-frames: a guard is not a frames-only body" (not (Service_load.only_frames guard));
  check "software-frames: a table update still is"
    (Service_load.only_frames
       (Sysc_ir.Op
          (Sysc_ir.Frame
             ( [ Sysc_ir.BA (Sysc_ir.Rec, Gexpr.Lit 1, Gexpr.Lit 1) ],
               [ (Sysc_ir.QD (Gexpr.Lit 2), Sys_ast.PaX) ] ))));
  check "software-frames: a guard's decision read is not"
    (not
       (Service_load.only_frames
          (Sysc_ir.Op (Sysc_ir.Frame ([ Sysc_ir.BA (Sysc_ir.Rec, Gexpr.Lit 1, Gexpr.Lit 1) ], [])))));
  Sysc_schedule.reset ();
  let tied_text = listing ~on:true (lowered tied) in
  let ties = guard_ties tied_text in
  List.iter
    (fun (s, t) -> Printf.printf "a table update at %d ns is in flight at a guard's read at %d ns\n" s t)
    ties;
  check "no table update is in flight when a guard reads the table" (ties = []);
  let layered = listing_with ~extra:[ "frame-layers" ] (lowered guarded_loop) in
  let periods = guard_loop_periods layered in
  List.iter (Printf.printf "frame-layers: a loop of guarded updates every %d ns\n") periods;
  check "frame-layers: trips that read the table do not overlap an update in flight"
    (periods <> [] && List.for_all (fun p -> p >= 2 * 25) periods);
  (* #34: a guard reads the table up to its last read inclusive, and the VM takes an update issued at that instant as
     issued by the read; found at CainXu2026's and GidneyEkera2021's paper points, where a packed call's first update
     was issued at the instant the call before it made its last guard's read (RECORD_NOT_READY) *)
  Sysc_schedule.reset ();
  Service_demand.software_frames := true;
  let cell write =
    { Dependences.space = Service_demand.ledger_space; sp = Linear_terms.point (Gexpr.Lit 0); write }
  in
  Dependences.record (cell true) 1000;
  check "an update after a guard's last read starts one ns after it" (Dependences.ready (cell false) = 1001);
  Dependences.record (cell false) 2000;
  check "a guard after an update may read at the update's end" (Dependences.ready (cell true) = 2000);
  Dependences.record (cell true) 3000;
  check "a packed call holding guards (a ledger write) starts one ns after an earlier guard's read"
    (Dependences.ready (cell true) = 3001);
  (* a unit that writes the ledger (a guard, or a call of such a unit) declares its span one ns past its last
     operation, so the statement after its call never starts at its last guard's read *)
  let update =
    Sysc_ir.Op
      (Sysc_ir.Frame
         ([ Sysc_ir.BA (Sysc_ir.Rec, Gexpr.Lit 1, Gexpr.Lit 1) ], [ (Sysc_ir.QD (Gexpr.Lit 2), Sys_ast.PaX) ]))
  in
  check "a guard writes the ledger" (Footprints.writes_ledger guard);
  check "a table update alone does not" (not (Footprints.writes_ledger update));
  check "a call of a unit not known to write it does not"
    (not (Footprints.writes_ledger (Sysc_ir.Call ("g", []))));
  Hashtbl.replace Footprints.ledger_writers "g" ();
  check "a call of a unit that writes it does" (Footprints.writes_ledger (Sysc_ir.Call ("g", [])));
  Sysc_schedule.reset ();
  check "reset forgets the writers" (not (Footprints.writes_ledger (Sysc_ir.Call ("g", []))));
  (* a readout trip whose loops of guards on earlier outcomes run no trip in the first trip starts its first
     operation two ns into the trip; the ns after a loop of such trips grow by that lead *)
  let guards = Sysc_ir.For ("d", Gexpr.Lit 1, Gexpr.Var "i", guard) in
  let readout = Sysc_ir.Seq (guards, Sysc_ir.Seq (guards, update)) in
  check "a trip that starts with two loops of guards may start its first operation two ns late"
    (Footprints.ledger_lead readout = 2);
  check "a trip that starts with a guard starts it on time"
    (Footprints.ledger_lead (Sysc_ir.Seq (guard, guards)) = 0);
  check "the lead of a leading loop's own trips adds"
    (Footprints.ledger_lead (Sysc_ir.For ("i", Gexpr.Lit 0, Gexpr.Lit 3, readout)) = 3);
  (* those ns make a case's arms that were equal differ (CainXu2026's maskedPhaseParity: 2^kL trips of 2^kH, or 2^kH
     of 2^kL); the case is their coefficient-wise maximum, not their sum *)
  Service_demand.software_frames := true;
  let grid = Gexpr.Mul (Gexpr.Pow (Gexpr.Lit 2, Gexpr.Var "kH"), Gexpr.Pow (Gexpr.Lit 2, Gexpr.Var "kL")) in
  let arm extra =
    Gexpr.Add
      ( Gexpr.Add (Gexpr.Mul (Gexpr.Lit 961252005, grid), Gexpr.Pow (Gexpr.Lit 2, Gexpr.Var extra)),
        Gexpr.Lit 2 )
  in
  let both = Footprints.case_max (arm "kL") (arm "kH") in
  let text = Gexpr.pp both in
  Printf.printf "a case of arms %s and %s spans %s\n" (Gexpr.pp (arm "kL")) (Gexpr.pp (arm "kH")) text;
  check "the case bounds both arms"
    (Polynomial_forms.geq both (arm "kL") && Polynomial_forms.geq both (arm "kH"));
  check "the case is not the arms' sum"
    (not
       (List.exists
          (fun i -> String.sub text i 10 = "1922504010")
          (List.init (max 0 (String.length text - 9)) Fun.id)));
  Service_demand.software_frames := false;
  check "without software-frames a case's span is unchanged"
    (Gexpr.pp (Footprints.case_max (arm "kL") (arm "kH")) = Gexpr.pp (Sysc_alloc.wmax (arm "kL") (arm "kH")));
  (match Sys.getenv_opt "SF_OUT" with
  | Some d ->
      write (d ^ "/off.sysprog") off;
      write (d ^ "/on.sysprog") on;
      write (d ^ "/ordered.sysprog") text;
      write (d ^ "/m.machine") machine_text;
      write (d ^ "/layered.sysprog") layered
  | None -> ());
  if !fails > 0 then exit 1;
  print_endline "software frames: updates off the qubits, guards in order"
