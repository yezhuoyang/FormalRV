(* The staged compiler's lowering of high-rate surgery windows (Sysc_expand `open_window`,
   `extract_window`, `decode_window`, `split_window`).
   Windows from the generator (one block, and bridged systems over several blocks) are compiled end to end
   in the one-gadget form; the listing must carry one outcome parity per product, one Z readout per window
   ancilla qubit, one frame update per `by` row, and the program's record register must cover the readout
   band.  Refusal controls: a split whose syndrome band was never decoded, a decode over other rounds (admission's A-T4
   refuses both first since ff410c38; P2 refuses them too).  Every window is compiled again with `layered-windows`,
   `route-rounds` and `parallel-decode` (its round units as layered rounds, C2 reading the rows from the emitted body; a
   window of several slots with its syndrome slot by slot and one decode per slot); C2 refuses a body whose rows'
   non-commuting gates cross. *)
open Formalrv_compile

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* the lines holding one of [subs], each counted as often as it runs: times the trips of the literal loops
   around it in its gadget (P2 emits a run of rows, readouts or frame rows as one loop).  The frame helpers'
   alternatives (`gadget logicalFrame...`) are not counted: their calls are. *)
let count_runs text subs =
  let indent l =
    let rec go i = if i < String.length l && l.[i] = ' ' then go (i + 1) else i in
    go 0
  in
  let trips l =
    match String.split_on_char ' ' (String.trim l) with
    | "for" :: _ :: "<=" :: _ :: "<" :: n :: _ ->
        Some (Option.value ~default:1 (int_of_string_opt (String.concat "" (String.split_on_char ':' n))))
    | _ -> None
  in
  let loops = ref [] and helper = ref false and total = ref 0 in
  List.iter
    (fun l ->
      let i = indent l in
      if String.trim l <> "" then begin
        loops := List.filter (fun (j, _) -> j < i) !loops;
        if i = 0 then helper := has l "gadget logicalFrame";
        if (not !helper) && List.exists (has l) subs then
          total := !total + List.fold_left (fun a (_, n) -> a * n) 1 !loops;
        match trips l with Some n -> loops := (i, n) :: !loops | None -> ()
      end)
    (String.split_on_char '\n' text);
  !total

let code_text =
  String.concat "\n"
    [
      "codes:";
      "  FourTwoTwo [[4,2,2]]:";
      "    stab    X[0]X[1]X[2]X[3]";
      "    stab    Z[0]Z[1]Z[2]Z[3]";
      "    logX[0] X[0]X[1]";
      "    logX[1] X[0]X[2]";
      "    logZ[0] Z[0]Z[2]";
      "    logZ[1] Z[0]Z[1]";
      "  Steane [[7,1,3]]:";
      "    stab    X[3]X[4]X[5]X[6]";
      "    stab    X[1]X[2]X[5]X[6]";
      "    stab    X[0]X[2]X[4]X[6]";
      "    stab    Z[3]Z[4]Z[5]Z[6]";
      "    stab    Z[1]Z[2]Z[5]Z[6]";
      "    stab    Z[0]Z[2]Z[4]Z[6]";
      "    logX[0] X[0]X[1]X[2]";
      "    logZ[0] Z[0]Z[1]Z[2]";
    ]

let codes =
  (Qec_text_input.parse
     (code_text ^ "\n\nprogram[LogicData: 1, c: 0, ancilla: 0] (FourTwoTwo[1] LogicData):\n  skip\n"))
    .Qec_ast.codes

let code name = List.find (fun (c : Code.block) -> c.Code.name = name) codes

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 64 total, ";
      "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
      "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text =
  String.concat ""
    [
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 \
       ns }\n";
      "spec surgeryWindow:\n\
      \  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 64 total, factories: 1 total, \
       decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, \
       ancilla_bandwidth: 64 qubits/us }\n";
    ]

(* a window as one gadget the program calls: `decode` false leaves the syndrome band undecoded; `drounds`
   the rounds its decode states *)
let window_file ?(decode = true) ?(drounds = 2) ?syn_rows ?(between = []) ?(wname = "W") ~cn ~ns ~decl ~sys
    ~prods ~a ~t ~rows () =
  let syn_rows = Option.value ~default:rows syn_rows in
  let body =
    [
      Printf.sprintf "alloc ancilla[0,%d)" a;
      Printf.sprintf "%s %s = surgery %s on %s with ancilla[0,%d) -> c[0,%d) commuting=proved distinct=proved"
        sys wname prods
        (String.concat ", " (List.init ns (fun s -> Printf.sprintf "LogicData[%d]" s)))
        a t;
      Printf.sprintf "extract surgery %s rounds=2 using ancilla[%d,%d) -> syndrome[0,%d)" wname a (a + rows)
        (2 * syn_rows);
    ]
    @ (if decode then
         [
           Printf.sprintf "decode rounds=%d syndrome[0,%d)" drounds (2 * syn_rows);
           Printf.sprintf "decode rounds=2 c[0,%d)" t;
         ]
       else [])
    @ between
    @ [ Printf.sprintf "%s = split %s -> c[%d,%d)" prods wname t (t + a) ]
  in
  let frame = Printf.sprintf "[LogicData: %d, c: %d, ancilla: %d]" ns (t + a) (a + rows) in
  String.concat "\n"
    ([ code_text; decl; "" ]
    @ [
        Printf.sprintf
          "gadget surgeryWindow%s(rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, \
           rv_recbase, %s[%d] LogicData):"
          frame cn ns;
      ]
    @ List.map (fun l -> "  " ^ l) body
    @ [
        "";
        Printf.sprintf "program%s (%s[%d] LogicData):" frame cn ns;
        "  surgeryWindow(0, 0, 0, 0, 0, LogicData)";
        "";
      ])

let compile ?(opts = []) text =
  match
    Sysc.compile ~maintain:true ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
      (Qec_text_input.parse text)
  with
  | out -> Ok (Sys_render.render out.Compile_output.file, out.Compile_output.report)
  | exception e -> Error (match e with Failure m -> m | e -> Printexc.to_string e)

let rows_of (parts : Qec_ast.surgery_part list) =
  List.fold_left
    (fun acc (p : Qec_ast.surgery_part) ->
      acc
      + List.length (code p.Qec_ast.pcode).Code.stabs
      + List.length (List.filter (function Qec_ast.PrNew _ -> true | _ -> false) p.Qec_ast.prows))
    0 parts

(* the frame rows whose readout bits do not cancel: one parity each, one frame update per logical row *)
let odd l = List.filter (fun k -> List.length (List.filter (( = ) k) l) mod 2 = 1) (List.sort_uniq compare l)

let by_rows (parts : Qec_ast.surgery_part list) (s : Qec_ast.surgery_system) : Qppm_ast.pkind list list =
  let slot_parts =
    List.concat_map
      (function Qec_ast.SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> p) | _ -> [])
      s.Qec_ast.srows
  in
  List.concat_map
    (fun pn ->
      let p = List.find (fun (p : Qec_ast.surgery_part) -> p.Qec_ast.pname = pn) parts in
      List.filter_map
        (function
          | Qec_ast.PrBy (ops, ks) when ops <> [] && odd ks <> [] -> Some (List.map fst ops) | _ -> None)
        p.Qec_ast.prows)
    slot_parts
  @ List.filter_map
      (function
        | Qec_ast.SrBy (ops, ks)
          when ops <> []
               && odd
                    (List.map
                       (function Qec_ast.SbAnc (s, k) -> (1000 * s) + k | Qec_ast.SbBridge b -> -1 - b)
                       ks)
                  <> [] ->
            Some (List.map (fun (_, l, _) -> l) ops)
        | _ -> None)
      s.Qec_ast.srows

(* parts with equal code and rows are one part: each slot binds the first of its class *)
let merge_parts (parts : Qec_ast.surgery_part list) (s : Qec_ast.surgery_system) =
  let rep (p : Qec_ast.surgery_part) =
    List.find
      (fun (q : Qec_ast.surgery_part) ->
        q.Qec_ast.pcode = p.Qec_ast.pcode && q.Qec_ast.prows = p.Qec_ast.prows)
      parts
  in
  let name_of n =
    (rep (List.find (fun (q : Qec_ast.surgery_part) -> q.Qec_ast.pname = n) parts)).Qec_ast.pname
  in
  let srows =
    List.map
      (function Qec_ast.SrSlot (lo, hi, n) -> Qec_ast.SrSlot (lo, hi, name_of n) | r -> r)
      s.Qec_ast.srows
  in
  let used =
    List.sort_uniq compare (List.filter_map (function Qec_ast.SrSlot (_, _, n) -> Some n | _ -> None) srows)
  in
  ( List.filter (fun (p : Qec_ast.surgery_part) -> List.mem p.Qec_ast.pname used) parts,
    { s with Qec_ast.srows } )

let one ?(opts = []) label ~cn ~ns (parts : Qec_ast.surgery_part list) (s : Qec_ast.surgery_system) prods t =
  let decl =
    String.concat "\n"
      (List.concat_map (fun p -> Qec_print.surgery_decl_lines (Qec_ast.SPart p)) parts
      @ Qec_print.surgery_decl_lines (Qec_ast.SSystem s))
  in
  let pmap = List.map (fun (p : Qec_ast.surgery_part) -> (p.Qec_ast.pname, p)) parts in
  let a =
    s.Qec_ast.sbridges
    + List.fold_left
        (fun acc r ->
          match r with
          | Qec_ast.SrSlot (lo, hi, p) -> acc + ((hi - lo) * (List.assoc p pmap).Qec_ast.pancilla)
          | _ -> acc)
        0 s.Qec_ast.srows
  in
  let slot_parts =
    List.concat_map
      (function Qec_ast.SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> List.assoc p pmap) | _ -> [])
      s.Qec_ast.srows
  in
  let rows = rows_of slot_parts in
  let file = window_file ~cn ~ns ~decl ~sys:s.Qec_ast.sname ~prods ~a ~t ~rows in
  match compile ~opts (file ()) with
  | Error m -> check (label ^ ": compiled (" ^ m ^ ")") false
  | Ok (listing, report) ->
      (match Sys.getenv_opt "STAGED_SURGERY_DUMP" with
      | Some d ->
          let stem = Filename.concat d (String.map (fun c -> if c = ' ' then '_' else c) label) in
          Out_channel.with_open_bin (stem ^ ".sysprog") (fun oc -> output_string oc listing);
          Out_channel.with_open_bin (stem ^ ".qec") (fun oc -> output_string oc (file ()))
      | None -> ());
      check
        (label ^ ": compiled; C4 and C6 hold")
        (List.exists (fun l -> has l "C4 system calls:") report
        && List.exists (fun l -> has l "C6 capacity:") report);
      (* one round unit per slot shape: a single block's window has one, with all its rows *)
      check
        (Printf.sprintf "%s: C2 simulated the emitted rows of its round units" label)
        (List.exists
           (fun l ->
             has l
               (if ns = 1 then Printf.sprintf "C2 surgery windows: %d emitted rows of 1 round units" rows
                else "round units measure their signed merged rows"))
           report);
      let frames = by_rows parts s in
      check
        (Printf.sprintf "%s: %d outcome parities and %d frame-row parities" label t (List.length frames))
        (count_runs listing [ "-> parity" ] = t + List.length frames);
      check
        (Printf.sprintf "%s: %d Z readouts of the window ancilla" label a)
        (count_runs listing [ "measure  basis=Z  ancilla[" ] >= a);
      (* a frame update is a call of the logical frame helper (Sysc_expand `window_frame_calls`) *)
      let updates = List.length (List.concat frames) in
      check
        (Printf.sprintf "%s: %d frame updates" label updates)
        (count_runs listing [ "-> pauli_frame_update"; "call logicalFrame" ] = updates);
      let program_c =
        List.find_map
          (fun l ->
            if has l "program[data:" then
              match String.split_on_char ',' l with
              | _ :: _ :: c :: _ -> int_of_string_opt (String.trim (List.nth (String.split_on_char ':' c) 1))
              | _ -> None
            else None)
          (String.split_on_char '\n' listing)
      in
      check
        (label ^ ": the program's record register covers the readout band")
        (match program_c with Some c -> c >= t + a | None -> false);
      (* a window over a symbolic count of rounds is refused (slot-major layout multiplies by it) *)
      if label = "bridged 0 layered" then begin
        let text = file () and pat = "extract surgery W rounds=2" in
        let i =
          let rec find k = if String.sub text k (String.length pat) = pat then k else find (k + 1) in
          find 0
        in
        let symbolic =
          String.sub text 0 i ^ "extract surgery W rounds=rv_database + 2"
          ^ String.sub text (i + String.length pat) (String.length text - i - String.length pat)
        in
        match compile ~opts symbolic with
        | Error _ ->
            check "a window over symbolic rounds is refused under layered-windows and parallel-decode" true
        | Ok _ ->
            check "a window over symbolic rounds is refused under layered-windows and parallel-decode" false
      end;
      if label = "one block 1" && opts = [] then begin
        (match compile (file ~decode:false ()) with
        | Error m ->
            check "a split whose syndrome band is never decoded is refused"
              (has m "is not decoded before its split" || has m "before the decode of its syndrome band")
        | Ok _ -> check "a split whose syndrome band is never decoded is refused" false);
        match compile (file ~drounds:1 ()) with
        | Error m ->
            check "a decode over other rounds than the extraction is refused"
              (has m "is decoded over" || has m "rounds, the extraction has")
        | Ok _ -> check "a decode over other rounds than the extraction is refused" false
      end

(* `layered-windows`: two rows sharing two qubits, X X and Z Z, whose gates on those qubits cross (row 0 first on
   d0, row 1 first on d1) interleave in no order of the rows; the same gates with row 0 first on both are accepted *)
let crossing () =
  let open Sysc_ir in
  let d i = QD (Gexpr.Lit i) and a j = QG ("sw", Gexpr.Lit j) in
  let row j (h : Code.oper) = (Skip, a j, List.map (fun (i, p) -> (d i, p)) h.Code.sites, false) in
  let xx = { Code.negative = false; sites = [ (0, Code.PX); (1, Code.PX) ] }
  and zz = { Code.negative = false; sites = [ (0, Code.PZ); (1, Code.PZ) ] } in
  let c =
    {
      Expand_windows.wc_unit = "crossing";
      wc_name = "W";
      wc_rows = [ row 0 xx; row 1 zz ];
      wc_layered = true;
    }
  in
  let body gates =
    seq_all
      ((Def ("sw", Gexpr.Lit 2, GPhys) :: Op (G1 ("H", a 0)) :: List.map (fun g -> Op g) gates)
      @ [
          Op (Meas (Sys_ast.BX, a 0, BQ (Syn, Gexpr.Lit 0, Gexpr.Lit 1)));
          Op (Meas (Sys_ast.BZ, a 1, BQ (Syn, Gexpr.Lit 1, Gexpr.Lit 1)));
        ])
  in
  let x0 i = G2 ("CNOT", a 0, d i) and z1 i = G2 ("CNOT", d i, a 1) in
  (match Window_templates.check_window ~body:(body [ x0 0; z1 0; z1 1; x0 1 ]) c with
  | _ -> check "a layered window whose rows' gates cross is refused" false
  | exception Fragment_simulation.Mismatch m ->
      check "a layered window whose rows' gates cross is refused" (has m "interleave in no order"));
  match Window_templates.check_window ~body:(body [ x0 0; x0 1; z1 0; z1 1 ]) c with
  | n -> check "a layered window whose rows keep one order is accepted" (n = 2)
  | exception Fragment_simulation.Mismatch m ->
      check ("a layered window whose rows keep one order is accepted (" ^ m ^ ")") false

let layered = [ "layered-windows"; "route-rounds"; "parallel-decode" ]

(* Add one parallel ancillary edge to the existing Steane support graph, without changing
   its parent deformations.  This valid redundant edge creates a cycle.  The explicit larger
   extraction band selects graph rows and physical recovery through the ordinary compiler. *)
let graph_window () =
  let open Gexpr in
  let open Sysc_ir in
  let w = Surgery_generator.generate ~name:"GraphSteane" (code "Steane") [ [ (Qppm_ast.X, 0) ] ] in
  let a = w.part.Qec_ast.pancilla in
  let prows =
    List.map
      (function
        | Qec_ast.PrInit (lo, hi) when hi = a -> Qec_ast.PrInit (lo, hi + 1)
        | Qec_ast.PrRead (lo, hi) when hi = a -> Qec_ast.PrRead (lo, hi + 1)
        | Qec_ast.PrNew (neg, site, anc) when List.mem 0 anc -> Qec_ast.PrNew (neg, site, anc @ [ a ])
        | row -> row)
      w.part.Qec_ast.prows
  in
  let w =
    {
      w with
      Surgery_generator.part =
        { w.part with Qec_ast.pancilla = a + 1; pcokernel = w.part.Qec_ast.pcokernel + 1; prows };
    }
  in
  let g =
    match Qec_surgery_certificate.graph_of_part codes w.part with
    | Some g -> g
    | None -> failwith "the generated Steane support is a connected graph"
  in
  let cycles = Array.length g.Qec_surgery_certificate.gd_cycles in
  let baseline = Array.length g.gd_base + Array.length g.gd_new in
  let rows = baseline + cycles in
  check "graph fixture has a nonzero cycle space" (cycles > 0);
  let decl =
    String.concat "\n"
      (Qec_print.surgery_decl_lines (Qec_ast.SPart w.part)
      @ Qec_print.surgery_decl_lines (Qec_ast.SSystem w.system))
  in
  let file =
    window_file ~cn:"Steane" ~ns:1 ~decl ~sys:w.system.Qec_ast.sname ~prods:"X[LogicData[0][0]]"
      ~a:w.part.Qec_ast.pancilla ~t:1
  in
  List.iter
    (fun opts ->
      match compile ~opts (file ~rows ()) with
      | Error m -> check ("explicit graph window compiled: " ^ m) false
      | Ok (listing, report) ->
          check "C2 checks the appended cycle rows in the emitted graph unit"
            (List.exists
               (fun l -> has l (Printf.sprintf "C2 surgery windows: %d emitted rows of 1 round units" rows))
               report);
          check "graph split does not also emit logical by-row corrections"
            ((not (has listing "call logicalFrame")) && count_runs listing [ "-> parity" ] = 1);
          check "graph window keeps its full ancilla Z readout band"
            (count_runs listing [ "measure  basis=Z  ancilla[" ] >= w.part.Qec_ast.pancilla))
    [ []; layered ];
  (* Read the actual P2 output through the existing IR fold, including every correction's
     record and physical support, not only the count of generated frame statements. *)
  Sysc.reset_pass_state ();
  let parsed = Qec_text_input.parse (file ~rows ()) in
  let expanded =
    Sysc_expand.expand_file ~code:(code "Steane") ~machine:(Sysc_machine.of_text machine_text)
      ~data_family:"LogicData" ~data_blocks:(Lit 1) parsed
  in
  let body = (List.find (fun u -> u.uname = "surgeryWindow") expanded.Sysc_expand.units).ubody in
  let frames =
    List.filter_map (function Frame (reads, sites) -> Some (reads, sites) | _ -> None) (ops_of body)
  in
  let want =
    Array.to_list
      (Array.mapi
         (fun edge (row : Code.oper) ->
           let sites = List.map (fun (q, p) -> (QD (Lit q), Expand_operands.paxis_of p)) row.Code.sites in
           if sites = [] then None else Some ([ BQ (Rec, Lit (1 + edge), Lit 1) ], sites))
         g.gd_recovery)
    |> List.filter_map Fun.id
  in
  check "split emits exactly the certified edge-conditioned physical recoveries" (frames = want);
  let decodes =
    List.filter_map (function Decode (rounds, bands, _) -> Some (rounds, bands) | _ -> None) (ops_of body)
  in
  check "graph split jointly decodes extraction history and new edge readouts before recovery"
    (decodes
     = [
         (Lit 2, [ BQ (Syn, Lit 0, Lit (2 * rows)); BQ (Rec, Lit 1, Lit w.part.Qec_ast.pancilla) ]);
         (Lit 2, [ BQ (Rec, Lit 0, Lit 1) ]);
       ]
    &&
    match List.rev (ops_of body) |> List.filter (function Frame _ -> false | _ -> true) with
    | Decode (_, [ BQ (Rec, Lit 0, Lit 1) ], _)
      :: Parity _
      :: Decode (_, [ BQ (Syn, _, _); BQ (Rec, _, _) ], _)
      :: _ ->
        true
    | _ -> false);
  let strides =
    fold_prog
      (fun acc -> function
        | For (v, Lit 0, Lit 2, b) ->
            fold_prog
              (fun acc -> function
                | Call (name, _ :: _ :: base :: _) when has name "_graph" ->
                    List.for_all
                      (fun r ->
                        fold (subst_idx [ (v, Lit r); (Expand_env.qec_syn_frame, Lit 0) ] base)
                        = Lit (r * rows))
                      [ 0; 1 ]
                    :: acc
                | _ -> acc)
              acc b
        | _ -> acc)
      [] body
  in
  check "every graph extraction round uses the full row stride" (strides = [ true ]);
  let refused label text =
    match compile text with Error _ -> check label true | Ok _ -> check label false
  in
  refused "graph extraction refuses a non-protocol check-band width" (file ~rows:(rows + 1) ());
  refused "graph extraction refuses a syndrome band with the old row stride"
    (file ~rows ~syn_rows:baseline ());
  (match compile (file ~rows ~between:[ "frame on c[0,1) X[LogicData[0][0]]" ] ()) with
  | Error m ->
      check ("graph joint decode refuses an intervening outcome observation: " ^ m) (has m "adjacent")
  | Ok _ -> check "graph joint decode refuses an intervening outcome observation" false);
  (* The exact legacy width remains the old protocol, even for a graph-shaped part. *)
  match compile (file ~rows:baseline ()) with
  | Error m -> check ("legacy graph-shaped window retained: " ^ m) false
  | Ok (_, report) ->
      check "baseline width keeps the legacy row count"
        (List.exists
           (fun l -> has l (Printf.sprintf "C2 surgery windows: %d emitted rows of 1 round units" baseline))
           report)

let residue_dispatch () =
  let open Gexpr in
  let open Qec_ast in
  let selector = Mod (Var "residue", Lit 2) in
  let files =
    List.init 2 (fun j ->
        let w =
          Surgery_generator.generate
            ~name:("Residue" ^ string_of_int j)
            (code "FourTwoTwo")
            [ [ (Qppm_ast.Z, j) ] ]
        in
        let decl =
          String.concat "\n"
            (Qec_print.surgery_decl_lines (SPart w.part) @ Qec_print.surgery_decl_lines (SSystem w.system))
        in
        Qec_text_input.parse
          (window_file ~cn:"FourTwoTwo" ~ns:1 ~decl ~sys:w.system.sname
             ~wname:("ResidueWindow" ^ string_of_int j)
             ~prods:(Printf.sprintf "Z[LogicData[0][%d]]" j)
             ~a:w.part.pancilla ~t:1 ~rows:(rows_of [ w.part ]) ()))
  in
  let seq xs = List.fold_left (fun p q -> match p with Skip -> q | _ -> Seq (p, q)) Skip xs in
  let bodies =
    List.map
      (fun f ->
        seq
          (List.concat_map
             (function
               | Stmt (ExtractSurgery (_, _, using, _)) as p -> [ Stmt (Alloc (APhys, using)); p ]
               | p -> [ p ])
             (Qec_magic_in.flatten (List.hd f.gadgets).gbody)))
      files
  in
  let choice j body = ForRange ("residueChoice" ^ string_of_int j, Lit 0, idx_equal selector (Lit j), body) in
  let arms = List.mapi choice bodies in
  let file body =
    let f = List.hd files in
    {
      f with
      params = [ "residue"; "other" ];
      fsurgery = List.concat_map (fun f -> f.fsurgery) files;
      gadgets = [ { (List.hd f.gadgets) with gbody = body } ];
    }
  in
  let expanded body =
    Sysc.reset_pass_state ();
    let out =
      Sysc_expand.expand_file ~code:(code "FourTwoTwo") ~machine:(Sysc_machine.of_text machine_text)
        ~data_family:"LogicData" ~data_blocks:(Lit 1) (file body)
    in
    (List.find (fun u -> u.Sysc_ir.uname = "surgeryWindow") out.units).ubody
  in
  let alternatives body =
    Sysc_ir.fold_prog
      (fun acc -> function Sysc_ir.Cases (s, alts) when s = selector -> alts :: acc | _ -> acc)
      [] body
  in
  let result = expanded (seq arms) in
  check "complete surgery residues become one existing finite dispatch"
    (List.map (List.map fst) (alternatives result) = [ [ 0; 1 ] ]);
  (* A no-op between the arms deliberately leaves the old lowering in use.
     Compare every emitted primitive, call, record and group declaration of
     each arm, not just a row count or a sampled outcome. *)
  let baseline = expanded (seq [ List.nth arms 0; Stmt (Frame []); List.nth arms 1 ]) in
  let old =
    Sysc_ir.fold_prog
      (fun acc -> function
        | Sysc_ir.For (v, _, _, b) when String.starts_with ~prefix:"residueChoice" v -> acc @ [ b ] | _ -> acc)
      [] baseline
  in
  check "dispatch preserves both complete emitted arm bodies exactly"
    (match alternatives result with [ alts ] -> List.map snd alts = old | _ -> false);
  let kept label body = check label (alternatives (expanded body) = []) in
  kept "missing residue keeps the original presence loop" (List.hd arms);
  kept "duplicate residue is not treated as a partition" (seq [ List.hd arms; List.hd arms ]);
  kept "nonadjacent residue arms keep their original sequence"
    (seq [ List.hd arms; Stmt (Frame []); List.nth arms 1 ]);
  kept "different residue selectors are not combined"
    (seq
       [
         List.hd arms;
         ForRange ("otherChoice", Lit 0, idx_equal (Mod (Var "other", Lit 2)) (Lit 1), List.nth bodies 1);
       ]);
  kept "a used presence binder is retained"
    (seq
       [
         choice 0
           (seq
              [
                List.hd bodies;
                Stmt
                  (StoreSrc (Qppm_ast.C, Var "residueChoice0", SelBits (CRec, { lo = Lit 0; hi = Lit 1 }, 0)));
              ]);
         List.nth arms 1;
       ]);
  let unbalanced =
    seq
      (List.filter
         (function Stmt (SplitSurgery _) -> false | _ -> true)
         (Qec_magic_in.flatten (List.hd bodies)))
  in
  (match compile (Qec_print.render (file (seq [ choice 0 unbalanced; List.nth arms 1 ]))) with
  | Error _ -> check "unclosed surgery window remains refused" true
  | Ok _ -> check "unclosed surgery window remains refused" false);
  match compile (Qec_print.render (file (seq arms))) with
  | Error m -> check ("residue dispatch reaches the standard System compiler: " ^ m) false
  | Ok (_, report) ->
      check "finite surgery dispatch has no C5 allocation obligation"
        (List.exists
           (fun l -> String.starts_with ~prefix:"C5 allocation:" l && has l ", 0 not proved")
           report)

let () =
  crossing ();
  graph_window ();
  residue_dispatch ();
  let target ops =
    String.concat " "
      (List.map (fun (l, i) -> Printf.sprintf "%s[LogicData[0][%d]]" (Qppm_ast.pkind_pretty l) i) ops)
  in
  List.iteri
    (fun i (cn, products) ->
      let w = Surgery_generator.generate ~name:(Printf.sprintf "Gen%d" i) (code cn) products in
      List.iter
        (fun opts ->
          one ~opts
            (Printf.sprintf "one block %d%s" i (if opts = [] then "" else " layered"))
            ~cn ~ns:1 [ w.part ] w.system
            (String.concat " & " (List.map target products))
            (List.length products))
        [ []; layered ])
    [
      ("FourTwoTwo", [ [ (Qppm_ast.Z, 0) ] ]);
      ("FourTwoTwo", [ [ (Qppm_ast.Z, 0) ]; [ (Qppm_ast.Z, 1) ] ]);
      ("FourTwoTwo", [ [ (Qppm_ast.X, 0) ]; [ (Qppm_ast.X, 1) ] ]);
      ("Steane", [ [ (Qppm_ast.X, 0) ] ]);
    ];
  let starget ops =
    String.concat " "
      (List.map (fun (s, l, i) -> Printf.sprintf "%s[LogicData[%d][%d]]" (Qppm_ast.pkind_pretty l) s i) ops)
  in
  List.iteri
    (fun i (cn, ns, products) ->
      let w =
        Surgery_generator.generate_system ~name:(Printf.sprintf "Br%d" i)
          (List.init ns (fun _ -> code cn))
          products
      in
      List.iter
        (fun opts ->
          one ~opts
            (Printf.sprintf "bridged %d%s" i (if opts = [] then "" else " layered"))
            ~cn ~ns w.parts w.bsystem
            (String.concat " & " (List.map starget products))
            (List.length products))
        [ []; layered ];
      (* the same window with parts of equal rows merged: slots that bind one part share a round
         unit, and a run of them is one loop a round (the certificate checks the merged window) *)
      let parts, sys = merge_parts w.parts w.bsystem in
      if List.length parts < List.length w.parts then
        one
          (Printf.sprintf "bridged %d merged" i)
          ~cn ~ns parts sys
          (String.concat " & " (List.map starget products))
          (List.length products))
    [
      ("FourTwoTwo", 2, [ [ (0, Qppm_ast.Z, 0); (1, Qppm_ast.Z, 0) ] ]);
      ( "FourTwoTwo",
        2,
        [ [ (0, Qppm_ast.Z, 0); (1, Qppm_ast.Z, 0) ]; [ (0, Qppm_ast.Z, 1); (1, Qppm_ast.Z, 1) ] ] );
      ( "FourTwoTwo",
        3,
        [ [ (0, Qppm_ast.Z, 0); (1, Qppm_ast.Z, 0) ]; [ (1, Qppm_ast.Z, 0); (2, Qppm_ast.Z, 0) ] ] );
      ("Steane", 2, [ [ (0, Qppm_ast.X, 0); (1, Qppm_ast.X, 0) ] ]);
      (* a star: slot 0 with each of slots 1..4, whose shapes agree (one loop over them a round) *)
      ("FourTwoTwo", 5, List.init 4 (fun k -> [ (0, Qppm_ast.Z, 0); (k + 1, Qppm_ast.Z, 0) ]));
    ];
  if !fails > 0 then exit 1
