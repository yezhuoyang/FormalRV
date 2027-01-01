(* Whole-orbit windows of an affine progression (Surgery_windows.windows): equal to a brute-force oracle that
   enumerates the trips (the module itself never does), on the LP24 orbit shape and on small shapes, over
   strides, offsets, block crossings and partial blocks. *)
open Formalrv_compile

let check label value =
  if not value then (
    Printf.printf "FAIL surgery windows: %s\n" label;
    exit 1)

(* oracle: the products of the progression whose orbit (in its block) is hit at every label *)
let oracle (o : Surgery_windows.orbits) ~c ~a ~lo ~hi =
  let hit = Hashtbl.create 64 in
  for r = lo to hi - 1 do
    Hashtbl.replace hit (c + (a * r)) ()
  done;
  let free = o.nfree * o.ell and total = ref 0 in
  let blocks = Hashtbl.create 8 in
  Hashtbl.iter (fun w () -> Hashtbl.replace blocks (w / o.k) ()) hit;
  Hashtbl.iter
    (fun b () ->
      for orbit = 0 to o.nfree - 1 do
        let whole = ref true in
        for s = 0 to o.ell - 1 do
          if not (Hashtbl.mem hit ((o.k * b) + orbit + (o.nfree * s))) then whole := false
        done;
        if !whole then total := !total + o.ell
      done;
      ignore free)
    blocks;
  !total

(* `surgery_windows.exe PROGRAM.qppm PAPER_POINT.inputs [RUNBASE ...]`: the census of one addition
   qclaRunwayAddC(bits, gSep, pieceLen, lgPiece, RUNBASE, ancZone) per run base, at the paper point *)
let census_mode () =
  let read p = Artifact_io.read_file p in
  let file = Qppm_parse.parse_file (read Sys.argv.(1)) in
  let pp =
    List.filter_map
      (fun ln ->
        match String.split_on_char '=' ln with
        | [ k; v ] -> (
            match int_of_string_opt (String.trim v) with Some n -> Some (String.trim k, n) | None -> None)
        | _ -> None)
      (String.split_on_char '\n' (String.concat "\n" (String.split_on_char ',' (read Sys.argv.(2)))))
  in
  let get k = match List.assoc_opt k pp with Some v -> v | None -> failwith ("paper point: no " ^ k) in
  let o = { Surgery_windows.k = 1480; ell = 91; nfree = 16 } in
  let bases =
    match Array.to_list Sys.argv with
    | _ :: _ :: _ :: rest when rest <> [] -> List.map int_of_string rest
    | _ -> [ get "wBase"; get "pBase" ]
  in
  let t0 = Sys.time () in
  let complete = Sys.getenv_opt "SURGERY_COMPLETE" <> None in
  if complete then print_endline "complete orbit sets only (the window's trips are contiguous)";
  let total =
    List.fold_left
      (fun acc base ->
        let c =
          Surgery_windows.census ~complete
            ~on_unresolved:(fun w -> Printf.printf "  unresolved: %s\n" w)
            ~globals:pp o file "qclaRunwayAddC"
            [
              ("bits", get "bits");
              ("gSep", get "gSep");
              ("pieceLen", get "pieceLen");
              ("lg", get "lgPiece");
              ("runBase", base);
              ("ancBase", get "ancZone");
            ]
        in
        Printf.printf "run base %d: %d products, %d in whole-orbit windows (%.1f %%), %d unresolved\n" base
          c.products c.in_windows
          (100. *. float c.in_windows /. float (max 1 c.products))
          c.unresolved;
        Surgery_windows.add acc c)
      Surgery_windows.zero bases
  in
  let shapes = List.sort_uniq compare total.shapes in
  Printf.printf
    "addition (all run bases): %d products, %d in whole-orbit windows (%.1f %%); %d distinct window shapes \
     (letter, first orbit, stride, orbits); %.2f s\n"
    total.products total.in_windows
    (100. *. float total.in_windows /. float (max 1 total.products))
    (List.length shapes)
    (Sys.time () -. t0)

let () =
  if Array.length Sys.argv > 2 then (
    census_mode ();
    exit 0)

(* The pass (Surgery_windows_pass) on R1's output for `for r < 12: measure Z q[r]` then `for r < 12: when c[r]: frame
   X q[r]` on Il422 (k = 6, a shift of order 3 over 2 free orbits, declared `symmetry tau of Il422 shift=3 labels=2`):
   two windows, one per block, of one shape generated once; the frame loop reads the windows' record bits; the
   result prints, reads back, and is admitted (operand families, scalar scope, the surgery certificate). *)
let pass_test () =
  let toy =
    String.concat "\n"
      [
        "params  n";
        "";
        "codes:";
        "  Il422 [[12,6,2]]:";
        "    stab    X[0]X[3]X[6]X[9]";
        "    stab    X[1]X[4]X[7]X[10]";
        "    stab    X[2]X[5]X[8]X[11]";
        "    stab    Z[0]Z[3]Z[6]Z[9]";
        "    stab    Z[1]Z[4]Z[7]Z[10]";
        "    stab    Z[2]Z[5]Z[8]Z[11]";
        "    logX[0] X[0]X[3]";
        "    logX[1] X[0]X[6]";
        "    logX[2] X[1]X[4]";
        "    logX[3] X[1]X[7]";
        "    logX[4] X[2]X[5]";
        "    logX[5] X[2]X[8]";
        "    logZ[0] Z[0]Z[6]";
        "    logZ[1] Z[0]Z[3]";
        "    logZ[2] Z[1]Z[7]";
        "    logZ[3] Z[1]Z[4]";
        "    logZ[4] Z[2]Z[8]";
        "    logZ[5] Z[2]Z[5]";
        "  merged1 = canonical_product base=Il422 factors=1 requires=commuting_factors(P) \
         blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
         ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
         check_prepare=|+> check_read=X split=Z";
        "";
        "program[LogicData: 2, c: 144, ancilla: 204] (Il422[2] LogicData, Il422[0] LogicalAncilla):";
        "  for 0 <= r < 12:";
        "    alloc ancilla[r*17,r*17 + 1)";
        "    prepare |+> -> ancilla[r*17,r*17 + 1)";
        "    alloc ancilla[r*17 + 1,r*17 + 5)";
        "    merged1 LogicDataMerged0 = merge Z[LogicData[r/6][r%6]] with ancilla[r*17,r*17 + 1) checks \
         ancilla[r*17 + 1,r*17 + 5) -> c[r*4,r*4 + 4) commuting=proved";
        "    extract LogicDataMerged0[0][0] rounds=2 using ancilla[r*17 + 5,r*17 + 17) -> syndrome[r*12,r*12 \
         + 12)";
        "    decode rounds=2 syndrome[r*12,r*12 + 12)";
        "    decode rounds=2 c[r*4,r*4 + 4)";
        "    Z[LogicData[r/6][r%6]] = split LogicDataMerged0";
        "  for 0 <= r < 12:";
        "    frame on c[r*4 + 2,r*4 + 4) X[LogicData[r/6][r%6]]";
      ]
  in
  let sym =
    String.concat "\n"
      (Qec_print.surgery_decl_lines
         (Qec_ast.SSym { Qec_ast.yname = "tau"; ycode = "Il422"; yorder = 3; ystride = 2 }))
  in
  let cut =
    let rec find i = if String.sub toy i 9 = "\nprogram[" then i else find (i + 1) in
    find 0
  in
  let text = String.sub toy 0 cut ^ "\n" ^ sym ^ String.sub toy cut (String.length toy - cut) in
  let admit (f : Qec_ast.qec_file) =
    match Qec_operand_families.validate f with
    | Error m -> Error ("operand families: " ^ m)
    | Ok () -> (
        match Qec_scalar_scope.validate f with
        | Error m -> Error ("scalar scope: " ^ m)
        | Ok () -> Qec_surgery_certificate.validate f)
  in
  let f = Qec_text_input.parse text in
  (match admit f with Ok () -> () | Error m -> check ("the toy as R1 wrote it is admitted: " ^ m) false);
  Unix.putenv "FORMALRV_WINDOW_CAP" "6";
  let g, log = Surgery_windows_pass.apply f in
  List.iter (fun l -> Printf.printf "  %s\n" l) log;
  let out = Qec_print.render g in
  let contains sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length out && (String.sub out i n = sub || go (i + 1)) in
    go 0
  in
  if not (List.exists (fun l -> l = "surgery-windows: 2 windows of 1 shapes") log) then print_endline out;
  check "two windows of one shape" (List.exists (fun l -> l = "surgery-windows: 2 windows of 1 shapes") log);
  check "a window is a product family"
    (contains "= surgery ALL r from 0 to 6 . Z[LogicData[0][r]] on LogicData[0]");
  check "the frames read the windows' record bits" (not (contains "frame on c[r*4 + 2,r*4 + 4)"));
  if Sys.getenv_opt "SURGERY_PRINT" <> None then print_string out;
  let back = Qec_text_input.parse out in
  (match admit back with
  | Ok () -> ()
  | Error m ->
      print_endline out;
      check ("the windowed program is admitted: " ^ m) false);
  print_endline
    "surgery windows pass: toy loop windowed per block (one shape, generated once), frames read the window \
     records, admitted"

(* Two operand forms a1 v + b1, a2 v' + b2 meet at two different trips of [lo, hi): the pass decides it by the
   extended gcd; the oracle enumerates the trip pairs. *)
(* `x / m` and `x mod m` are affine where x stays within one multiple of m over the loop (the unlookup's address) *)
let divmod_test () =
  let open Gexpr in
  let e = Add (Add (Mod (Var "i", Lit 2086), Mul (Div (Var "i", Lit 2086), Lit 2087)), Lit 2086) in
  check "i mod 2086 + 2087 (i / 2086) + 2086 over [0, 2048) is i + 2086"
    (Window_affine.affine ~range:(0, 2048) "i" e = Some (1, 2086));
  check "over [2086, 4000) it is i + 2087" (Window_affine.affine ~range:(2086, 4000) "i" e = Some (1, 2087));
  check "across 2086 it is not affine" (Window_affine.affine ~range:(2000, 2100) "i" e = None);
  print_endline "surgery windows pass: mod and div within one multiple are affine"

let conflict_test () =
  let cases = ref 0 in
  for a1 = -3 to 4 do
    for a2 = -3 to 4 do
      for b1 = 0 to 6 do
        for b2 = 0 to 6 do
          List.iter
            (fun (lo, hi) ->
              let want = ref false in
              for v = lo to hi - 1 do
                for v' = lo to hi - 1 do
                  if v <> v' && (a1 * v) + b1 = (a2 * v') + b2 then want := true
                done
              done;
              incr cases;
              check
                (Printf.sprintf "conflict (%d v + %d) (%d v' + %d) on [%d,%d)" a1 b1 a2 b2 lo hi)
                (Window_affine.conflict (a1, b1) (a2, b2) lo hi = !want))
            [ (0, 1); (0, 2); (0, 5); (3, 9); (2, 12) ]
        done
      done
    done
  done;
  Printf.printf "surgery windows: %d operand-form pairs decided as the trip enumeration does\n" !cases;
  (* a frame on the block the next trip prepares: split, the frame of trip 1 would act on block 2 before trip 2's
     magic prepares it. The block is held to its trip's cell of LogicalAncilla. *)
  let la e =
    {
      Qec_ast.lfam = "LogicalAncilla";
      patch = e;
      logical = Gexpr.Lit 0;
      lkind = Qppm_ast.X;
      bound_depth = 0;
      lsel = None;
    }
  in
  let v = Gexpr.Var "v" in
  let items =
    [
      Qec_ast.Stmt (Qec_ast.Frame [ la (Gexpr.Add (v, Gexpr.Lit 1)) ]);
      Qec_ast.Stmt
        (Qec_ast.Magic (Qec_ast.MTState, Gexpr.Lit 1, Some { Qec_ast.lo = v; hi = Gexpr.Add (v, Gexpr.Lit 1) }));
    ]
  in
  check "a trip acting on the block another trip prepares is not independent"
    (Window_groups.independence ~wire:(fun _ -> None) "v" 1 3 items <> None);
  let own =
    [
      Qec_ast.Stmt
        (Qec_ast.Magic (Qec_ast.MTState, Gexpr.Lit 1, Some { Qec_ast.lo = v; hi = Gexpr.Add (v, Gexpr.Lit 1) }));
      Qec_ast.Stmt (Qec_ast.Frame [ la v ]);
    ]
  in
  check "a trip acting on its own block is independent"
    (Window_groups.independence ~wire:(fun _ -> None) "v" 1 3 own = None)

(* Two-body windows end to end, in process: a gadget of 12 CCZ-style teleports, `measure Z q[k] Z anc[3k]` and
   `measure Z q[12 + k] Z anc[3k + 1]`, X readouts of the ports, frames on the outcomes; Il422 with its shift
   symmetry. R1 lowers it twice (the second time with the gadget's tail reserved), the pass places four star
   windows (one shape) in the tail and hoists the CCZ ports; the result is admitted (operand families, scalar
   scope, the surgery certificate) and compiled by the staged compiler like the serial program. *)
let two_body_test letter =
  let il =
    String.concat "\n"
      [
        "codes:";
        "  Il422 [[12,6,2]]:";
        "    stab    X[0]X[3]X[6]X[9]";
        "    stab    X[1]X[4]X[7]X[10]";
        "    stab    X[2]X[5]X[8]X[11]";
        "    stab    Z[0]Z[3]Z[6]Z[9]";
        "    stab    Z[1]Z[4]Z[7]Z[10]";
        "    stab    Z[2]Z[5]Z[8]Z[11]";
        "    logX[0] X[0]X[3]";
        "    logX[1] X[0]X[6]";
        "    logX[2] X[1]X[4]";
        "    logX[3] X[1]X[7]";
        "    logX[4] X[2]X[5]";
        "    logX[5] X[2]X[8]";
        "    logZ[0] Z[0]Z[6]";
        "    logZ[1] Z[0]Z[3]";
        "    logZ[2] Z[1]Z[7]";
        "    logZ[3] Z[1]Z[4]";
        "    logZ[4] Z[2]Z[8]";
        "    logZ[5] Z[2]Z[5]";
        "  symmetry tau of Il422 shift=3 labels=2";
        "";
        "program[LogicData: 1, c: 0, ancilla: 0] (Il422[1] LogicData):";
        "  skip";
        "";
      ]
  in
  let qppm =
    String.concat "\n"
      [
        "gadget toyAdd():";
        "  for 0 <= k < 12:";
        "    prepare |CCZ> -> anc[3·k]";
        "    measure " ^ letter ^ " q[k] Z anc[3·k] -> m[6·k]";
        "    measure " ^ letter ^ " q[12+k] Z anc[3·k+1] -> m[6·k+1]";
        "    measure X anc[3·k] -> m[6·k+2]";
        "    measure X anc[3·k+1] -> m[6·k+3]";
        "    when m[6·k+2]:";
        "      frame Z q[k]";
        "    when m[6·k]:";
        "      frame X q[12+k]";
        "";
        "program[q: 24, c: 1]:";
        "  toyAdd()";
        "";
      ]
  in
  let catalog = Qec_text_input.parse il in
  let source = Qppm_parse.parse_file qppm in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let code = Code.resolve ~declared:source.Qppm_ast.codes_decl "Il422" 2 in
  let syms = List.filter (function Qec_ast.SSym _ -> true | _ -> false) catalog.Qec_ast.fsurgery in
  let lower ~quiet:_ = Qec_lowering.compile_with (Qec_lowering.R1 "test") code source in
  let serial = Qec_print.render (lower ~quiet:false).Rules1.file in
  Optional_passes.surgery_windows.cell := true;
  let r, log =
    Fun.protect
      ~finally:(fun () -> Optional_passes.surgery_windows.cell := false)
      (fun () -> Surgery_windows_pass.lower_with_windows ~lower ~syms)
  in
  List.iter (fun l -> Printf.printf "  %s\n" l) log;
  let out = Qec_print.render r.Rules1.file in
  let contains sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length out && (String.sub out i n = sub || go (i + 1)) in
    go 0
  in
  check "four two-body windows of one shape" (List.mem "surgery-windows: 4 windows of 1 shapes" log);
  check "the gadget reserved its tail"
    (List.exists
       (fun l -> String.length l > 34 && String.sub l 0 34 = "surgery-windows: gadget toyAdd res")
       log);
  check "a window measures data and port products"
    (contains
       (letter
      ^ "[LogicData[0][k]] Z[LogicalAncilla[k*3 + 36][0]] on LogicData[0], ALL k from 0 to 6 . \
         LogicalAncilla[k*3 + 36]"));
  check "the CCZ ports are allocated once, in the tail" (contains "  alloc LogicalAncilla[36,72)\n");
  check "the frames read the windows' record bits" (contains "frame on c[k + 192,k + 193)");
  check "no empty loop is left" (not (contains "skip"));
  let admit text =
    let f = Qec_text_input.parse text in
    match Qec_operand_families.validate f with
    | Error m -> Error ("operand families: " ^ m)
    | Ok () -> (
        match Qec_scalar_scope.validate f with
        | Error m -> Error ("scalar scope: " ^ m)
        | Ok () -> Qec_surgery_certificate.validate f)
  in
  (match admit out with
  | Ok () -> ()
  | Error m ->
      print_endline out;
      check ("the windowed program is admitted: " ^ m) false);
  let machine =
    String.concat ""
      [
        "machine { qubits: 1000000000 total, factories: 4 total, max_parallel_gates: 1000000000 total, \
         decoders: 1000000000 total, ";
        "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
         ancilla_bandwidth: 1000000000 qubits/us, ";
        "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 \
         ns, decoder_latency_ns: 10000 ns, ";
        "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n\n";
        "spec factory:\n\
        \  resource { output_qubits: 12 total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n\n";
        "spec factory_ccz:\n\
        \  resource { output_qubits: 36 total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n";
      ]
  in
  let spec_text =
    String.concat ""
      [
        "spec program:\n\
        \  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: \
         100000000000000 ns }\n";
        "spec toyAdd:\n\
        \  resource { qubits: 1000000000 total, runtime: 100000000000 ns, gates: 999990000 total, factories: \
         4 total, decoders: 999990000 total, ";
        "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
         ancilla_bandwidth: 1000000000 qubits/us }\n";
      ]
  in
  let staged label text =
    match
      Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine) ~spec_text
        (Qec_text_input.parse text)
    with
    | out -> out.Compile_output.report
    | exception e ->
        check (label ^ " compiles: " ^ match e with Failure m -> m | e -> Printexc.to_string e) false;
        []
  in
  ignore (staged "the serial program" serial);
  let report = staged "the windowed program" out in
  let has l sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length l && (String.sub l i n = sub || go (i + 1)) in
    go 0
  in
  check "the staged compiler lowered the windows into round units"
    (List.exists (fun l -> has l "C2 surgery windows:") report);
  Printf.printf
    "surgery windows pass: two-body windows (%s on the data, Z on the CCZ port) through R1's reserved tail, \
     admitted and compiled\n"
    letter

(* A Toffoli layer as CainXu's source writes it: a CCZ teleport and its fix-up CX, guarded by the first teleport's
   outcome (the seventeen-statement pattern R1 fuses). With `--opt uniform-fixups` the fix-up's data measurements
   run on both outcomes, so they get windows of their own beside the teleports'. *)
let fixup_test ?(trips = 12) ?(complete = false) () =
  let il =
    String.concat "\n"
      [
        "codes:";
        "  Il422 [[12,6,2]]:";
        "    stab    X[0]X[3]X[6]X[9]";
        "    stab    X[1]X[4]X[7]X[10]";
        "    stab    X[2]X[5]X[8]X[11]";
        "    stab    Z[0]Z[3]Z[6]Z[9]";
        "    stab    Z[1]Z[4]Z[7]Z[10]";
        "    stab    Z[2]Z[5]Z[8]Z[11]";
        "    logX[0] X[0]X[3]";
        "    logX[1] X[0]X[6]";
        "    logX[2] X[1]X[4]";
        "    logX[3] X[1]X[7]";
        "    logX[4] X[2]X[5]";
        "    logX[5] X[2]X[8]";
        "    logZ[0] Z[0]Z[6]";
        "    logZ[1] Z[0]Z[3]";
        "    logZ[2] Z[1]Z[7]";
        "    logZ[3] Z[1]Z[4]";
        "    logZ[4] Z[2]Z[8]";
        "    logZ[5] Z[2]Z[5]";
        "  symmetry tau of Il422 shift=3 labels=2";
        "";
        "program[LogicData: 1, c: 0, ancilla: 0] (Il422[1] LogicData):";
        "  skip";
        "";
      ]
  in
  let quarter a fs r =
    [
      "      prepare |Y+> -> anc[" ^ a ^ "]";
      "      measure " ^ fs ^ " Z anc[" ^ a ^ "] -> m[" ^ r ^ "]";
      "      measure X anc[" ^ a ^ "] -> m[" ^ r ^ "+1]";
      "      when m[" ^ r ^ "]:";
      "        frame " ^ fs;
      "      when m[" ^ r ^ "+1]:";
      "        frame " ^ fs;
    ]
  in
  let qppm =
    String.concat "\n"
      ([
         "gadget toyTof():";
         Printf.sprintf "  for 0 <= k < %d:" trips;
         "    prepare |CCZ> -> anc[8·k]";
         "    measure Z q[k] Z anc[8·k] -> m[16·k]";
         "    measure Z q[12+k] Z anc[8·k+1] -> m[16·k+1]";
         "    measure X q[24+k] Z anc[8·k+2] -> m[16·k+2]";
         "    measure X anc[8·k] -> m[16·k+3]";
         "    measure X anc[8·k+1] -> m[16·k+4]";
         "    measure X anc[8·k+2] -> m[16·k+5]";
         "    when m[16·k+3]:";
         "      frame Z q[k]";
         "    when m[16·k+4]:";
         "      frame Z q[12+k]";
         "    when m[16·k+5]:";
         "      frame X q[24+k]";
         "    when m[16·k]:";
       ]
      @ quarter "8·k+3" "Z q[12+k] X q[24+k]" "16·k+6"
      @ quarter "8·k+4" "Z q[12+k]" "16·k+8"
      @ [ "      frame Z q[12+k]" ]
      @ quarter "8·k+5" "X q[24+k]" "16·k+10"
      @ [ "      frame X q[24+k]"; ""; "program[q: 36, c: 1]:"; "  toyTof()"; "" ])
  in
  let catalog = Qec_text_input.parse il in
  let source = Qppm_parse.parse_file qppm in
  let source = { source with Qppm_ast.codes_decl = source.Qppm_ast.codes_decl @ catalog.Qec_ast.codes } in
  let code = Code.resolve ~declared:source.Qppm_ast.codes_decl "Il422" 2 in
  let syms = List.filter (function Qec_ast.SSym _ -> true | _ -> false) catalog.Qec_ast.fsurgery in
  let lower ~quiet:_ = Qec_lowering.compile_with (Qec_lowering.R1 "test") code source in
  let run uniform =
    Optional_passes.fuse_cx.cell := true;
    Optional_passes.uniform_fixups.cell := uniform;
    Optional_passes.surgery_windows.cell := true;
    Optional_passes.window_completion.cell := complete;
    Fun.protect
      ~finally:(fun () ->
        Optional_passes.fuse_cx.cell := false;
        Optional_passes.uniform_fixups.cell := false;
        Optional_passes.surgery_windows.cell := false;
        Optional_passes.window_completion.cell := false)
      (fun () ->
        let r, log = Surgery_windows_pass.lower_with_windows ~lower ~syms in
        (Qec_print.render r.Rules1.file, log))
  in
  let windows log =
    List.find_map
      (fun l ->
        try Some (Scanf.sscanf l "surgery-windows: %d windows of %d shapes" (fun w _ -> w)) with _ -> None)
      log
  in
  let plain, plain_log = run false and out, log = run true in
  let contains text sub =
    let n = String.length sub in
    let rec go i = i + n <= String.length text && (String.sub text i n = sub || go (i + 1)) in
    go 0
  in
  check "without uniform fix-ups the fix-up stays guarded"
    (contains plain "when c[" && not (contains plain "when ¬"));
  check "with them, the readouts of the fresh block are guarded by the negated outcome"
    (contains out "when ¬");
  (* 12 trips cover whole orbits (two blocks of six labels); 4 trips cover two thirds of each orbit, which only
     completion windows, with two dummy products per window *)
  let want_plain, want =
    if trips = 12 then (Some 6, Some 10) else if complete then (Some 3, Some 5) else (Some 0, Some 0)
  in
  check "the teleports' windows" (windows plain_log = want_plain);
  check "the teleports' and the fix-ups' windows" (windows log = want);
  if complete then
    check "completed windows measure dummy products"
      (List.exists
         (fun l ->
           let n = String.length "completed by 2 dummy products" in
           String.length l >= n && String.sub l (String.length l - n) n = "completed by 2 dummy products")
         log);
  let admit text =
    let f = Qec_text_input.parse text in
    match Qec_operand_families.validate f with
    | Error m -> Error ("operand families: " ^ m)
    | Ok () -> (
        match Qec_scalar_scope.validate f with
        | Error m -> Error ("scalar scope: " ^ m)
        | Ok () -> Qec_surgery_certificate.validate f)
  in
  (match admit out with Ok () -> () | Error m -> check ("the windowed fix-ups are admitted: " ^ m) false);
  let machine =
    String.concat ""
      [
        "machine { qubits: 1000000000 total, factories: 4 total, max_parallel_gates: 1000000000 total, \
         decoders: 1000000000 total, ";
        "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
         ancilla_bandwidth: 1000000000 qubits/us, ";
        "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 1000 \
         ns, decoder_latency_ns: 10000 ns, ";
        "magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n\n";
        "spec factory:\n\
        \  resource { output_qubits: 12 total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n\n";
        "spec factory_ccz:\n\
        \  resource { output_qubits: 36 total, workspace_qubits: 10 total, latency: 100000 ns, gates: 1 \
         total, decoders: 1 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us \
         }\n";
      ]
  in
  let spec_text =
    String.concat ""
      [
        "spec program:\n\
        \  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: \
         100000000000000 ns }\n";
        "spec toyTof:\n\
        \  resource { qubits: 1000000000 total, runtime: 100000000000 ns, gates: 999990000 total, factories: \
         4 total, decoders: 999990000 total, ";
        "classical_data_bandwidth: 1000000000 bits/us, qubit_routing_bandwidth: 1000000000 qubits/us, \
         ancilla_bandwidth: 1000000000 qubits/us }\n";
      ]
  in
  (match
     Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine) ~spec_text
       (Qec_text_input.parse out)
   with
  | _ -> ()
  | exception e ->
      check
        ("the windowed fix-ups compile: " ^ match e with Failure m -> m | e -> Printexc.to_string e)
        false);
  Printf.printf
    "surgery windows pass: uniform fix-ups give the fix-up's data measurements windows (%d trips%s); \
     admitted and compiled\n"
    trips
    (if complete then ", orbits completed by dummy products" else "")

(* An authored cyclic support graph, imported without any workload. The extra
   Steane check is the product of two declared Z checks, so it preserves the
   code and closes the triangle on the logical X support {0,1,2}. *)
let authored_graph_test () =
  let open Qec_ast in
  let open Qec_shift in
  let code =
    {
      Code.steane with
      name = "CycleSteane";
      stabs = Code.steane.stabs @ [ Code.uniform Code.PZ [ 0; 1; 4; 5 ] ];
    }
  in
  let w = Surgery_generator.generate ~name:"AuthoredCycle" code [ [ (Qppm_ast.X, 0) ] ] in
  let decls = [ SPart w.part; SSystem w.system ] in
  let text =
    String.concat "\n"
      (("codes:" :: Qec_print.code_lines code) @ List.concat_map Qec_print.surgery_decl_lines decls)
    ^ "\n"
  in
  let codes, imported = Qec_text_input.parse_catalog text in
  check "declarations-only catalog preserves code and graph rows" (codes = [ code ] && imported = decls);
  let refuse_catalog label suffix =
    match Qec_text_input.parse_catalog (text ^ suffix) with
    | _ -> check label false
    | exception Qec_text_input.Error _ -> ()
  in
  refuse_catalog "catalog rejects extraneous top-level content" "params hidden\n";
  refuse_catalog "catalog does not drop canonical templates"
    "  dropped = canonical_product base=CycleSteane factors=1 requires=unused\n";
  let source ~in_gadget code letter =
    let body = [ "  measure " ^ letter ^ " q[0] -> m[0]"; "  when m[0]:"; "    frame X q[0]" ] in
    let lines =
      if in_gadget then [ "gadget readOne():" ] @ body @ [ "program[q: 1, c: 1]:"; "  readOne()"; "" ]
      else [ "program[q: 1, c: 1]:" ] @ body @ [ "" ]
    in
    let f = Qppm_parse.parse_file (String.concat "\n" lines) in
    { f with Qppm_ast.codes_decl = [ code ] }
  in
  let run ?(in_gadget = true) code imported letter =
    let lower ~quiet:_ =
      Qec_lowering.compile_with (Qec_lowering.R1 "authored graph test") code (source ~in_gadget code letter)
    in
    let old = !(Optional_passes.merge_windows.cell) in
    Optional_passes.merge_windows.cell := true;
    Fun.protect
      ~finally:(fun () -> Optional_passes.merge_windows.cell := old)
      (fun () -> Surgery_windows_pass.lower_with_windows ~lower ~syms:imported)
  in
  let result, log = run code imported "X" in
  let f = Qec_text_input.parse (Qec_print.render result.Rules1.file) in
  check "authored provider survives complete QEC readback" (f.fsurgery = decls);
  check "the exact authored product replaces its serial merge" ((Qec_print.count_file f).merges = 0);
  let has text part =
    let n = String.length part in
    let rec go i = i + n <= String.length text && (String.sub text i n = part || go (i + 1)) in
    go 0
  in
  check "coverage reports one exact authored graph site"
    (List.exists (fun s -> has s "1 exact authored graph sites; 0 serial") log);
  (match
     (Qec_operand_families.validate f, Qec_scalar_scope.validate f, Qec_surgery_certificate.validate f)
   with
  | Ok (), Ok (), Ok () -> ()
  | a, b, c ->
      List.iter
        (function Error why -> Printf.printf "authored graph admission: %s\n" why | Ok () -> ())
        [ a; b; c ];
      check "full authored graph QEC is admitted" false);
  let graph = Option.get (Qec_surgery_certificate.graph_of_part codes w.part) in
  let shape = Merge_group_windows.gshape (Merge_group_windows.genv f) [ (code, [ (Qppm_ast.X, 0) ]) ] in
  check "provider reserves cycle rows in addition to base and vertex rows"
    (Array.length graph.gd_cycles = 1
    && shape.sys = w.system.sname
    && shape.rows = Array.length graph.gd_base + Array.length graph.gd_new + Array.length graph.gd_cycles);
  let unmatched, log = run code imported "Z" in
  check "uncovered catalog product stays serial with an explicit refusal"
    ((Qec_print.count_file unmatched.file).merges = 1
    && List.exists (fun s -> has s "generic replacement refused") log);
  let generic, _ = run code [] "Z" in
  check "codes without authored graph providers retain generic lowering"
    ((Qec_print.count_file generic.file).merges = 0);
  (* Two interleaved copies supply a real order-two symmetry as well as an
     authored graph. That symmetry must not bypass exact-provider selection. *)
  let copy bit (row : Code.oper) =
    { row with sites = List.map (fun (q, p) -> ((2 * q) + bit, p)) row.sites }
  in
  let paired =
    {
      code with
      name = "CyclePairs";
      n = 2 * code.n;
      k = 2 * code.k;
      stabs = List.concat_map (fun row -> [ copy 0 row; copy 1 row ]) code.stabs;
      log_x = List.concat_map (fun row -> [ copy 0 row; copy 1 row ]) code.log_x;
      log_z = List.concat_map (fun row -> [ copy 0 row; copy 1 row ]) code.log_z;
    }
  in
  let paired_w = Surgery_generator.generate ~name:"AuthoredPairs" paired [ [ (Qppm_ast.X, 0) ] ] in
  let sym = { yname = "exchange"; ycode = paired.name; yorder = 2; ystride = 1 } in
  Qec_surgery_certificate.check_symmetry [ paired ] sym;
  let paired_result, paired_log =
    run ~in_gadget:false paired [ SSym sym; SPart paired_w.part; SSystem paired_w.system ] "X"
  in
  check
    ("an admitted symmetry cannot bypass an authored graph provider: " ^ String.concat "; " paired_log)
    ((Qec_print.count_file paired_result.file).merges = 0
    && List.exists (fun s -> has s "1 exact authored graph sites; 0 serial") paired_log);
  (match Qec_surgery_certificate.validate paired_result.file with
  | Ok () -> ()
  | Error m -> check ("combined symmetry/provider output is admitted: " ^ m) false);
  (match Window_shapes.append_declarations decls [ SPart { w.part with psites = w.part.psites + 1 } ] with
  | _ -> check "conflicting catalog declarations are refused" false
  | exception Failure m ->
      check "conflicting catalog declarations name the conflict" (has m "conflicting surgery part"));
  (* Native symbolic readout: the real loop stays parameterized; only its finite
     logical residue chooses a declared provider. A later gadget reads the
     source cell, so both lowerers must preserve the source-register interface. *)
  let paired_other = Surgery_generator.generate ~name:"AuthoredPairs1" paired [ [ (Qppm_ast.X, 1) ] ] in
  let native_decls =
    [ SPart paired_w.part; SSystem paired_w.system; SPart paired_other.part; SSystem paired_other.system ]
  in
  let native_source =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "gadget readMany(n,base,cb):";
           "  for 0 <= i < n:";
           "    measure X q[base+i] -> c[cb+i]";
           "    when c[cb+i]:";
           "      frame Z q[base+i]";
           "gadget readLater(cb):";
           "  when c[cb]:";
           "    frame Z q[0]";
           "program[q: 4, c: 10]:";
           "  readMany(3,1,7)";
           "  readLater(7)";
           "";
         ])
  in
  let native_source = { native_source with Qppm_ast.codes_decl = [ paired ] } in
  let native_run ?(source = native_source) lowering declarations transform =
    let lower ~quiet:_ =
      let result = Qec_lowering.compile_with lowering paired source in
      transform { result with Rules1.file = { result.file with fsurgery = declarations } }
    in
    let old = !(Optional_passes.merge_windows.cell) in
    Optional_passes.merge_windows.cell := true;
    Fun.protect
      ~finally:(fun () -> Optional_passes.merge_windows.cell := old)
      (fun () ->
        Surgery_windows_pass.lower_with_native_windows ~catalog:([ paired ], declarations) ~lower
          ~syms:declarations)
  in
  List.iter
    (fun lowering ->
      let result, log = native_run lowering native_decls Fun.id in
      let file = Qec_text_input.parse (Qec_print.render result.Rules1.file) in
      check "native symbolic readout emits every exact residue arm"
        (List.exists (fun s -> has s "1 source measurements, 2 exact residue arms") log
        && (Qec_print.count_file file).merges = 0);
      check "native symbolic readout retains source store and reset"
        (has (Qec_print.render file) "source c[" && has (Qec_print.render file) "frame on source c[");
      match
        ( Qec_operand_families.validate file,
          Qec_scalar_scope.validate file,
          Qec_surgery_certificate.validate file )
      with
      | Ok (), Ok (), Ok () -> ()
      | a, b, c ->
          List.iter
            (function Error why -> Printf.printf "native graph admission: %s\n" why | Ok () -> ())
            [ a; b; c ];
          check "native symbolic readout is admitted after readback" false)
    [ Qec_lowering.R1 "native readout test"; Qec_lowering.Chain ];
  let selected_source =
    let open Qppm_ast in
    let selected =
      { qubit = Gexpr.Lit 0; kind = Z; reg = Q; sel = Some { creg = C; cidx = Gexpr.Var "cb" } }
    in
    let readers =
      seq_all
        [
          FrameP [ selected ];
          ParityC
            ( "j",
              Gexpr.Lit 1,
              { creg = C; cidx = Gexpr.Add (Gexpr.Var "cb", Gexpr.Var "j") },
              Gexpr.PIsZero (Gexpr.Lit 0),
              { creg = M; cidx = Gexpr.Lit 0 } );
          Cond ({ creg = M; cidx = Gexpr.Lit 0 }, FrameP [ { selected with sel = None } ]);
        ]
    in
    {
      native_source with
      gadgets =
        List.map
          (fun g -> if g.gname = "readLater" then { g with gbody = App (g.gbody, readers) } else g)
          native_source.gadgets;
    }
  in
  List.iter
    (fun lowering ->
      let result, log = native_run ~source:selected_source lowering native_decls Fun.id in
      let reader = List.find (fun (g : gadget) -> g.gname = "readLater") result.file.gadgets in
      let rec statements = function
        | Stmt s -> [ s ]
        | Seq (a, b) -> statements a @ statements b
        | ForRange (_, _, _, b) | Guard (_, b) -> statements b
        | _ -> []
      in
      let ss = statements reader.gbody in
      check "selected Pauli reads the kept source cell across a graph producer call"
        (List.exists
           (fun s ->
             List.exists
               (fun f -> match f.lsel with Some (SelSrc (Qppm_ast.C, _)) -> true | _ -> false)
               (Qec_operand_families.factors s))
           ss);
      check "parity family reads source cells rather than stale graph private exports"
        (List.exists (function ParityRec (_, _, _, [ SelSrc (Qppm_ast.C, _) ], _) -> true | _ -> false) ss
        && List.exists (fun s -> has s "1 source measurements, 2 exact residue arms") log))
    [ Qec_lowering.R1 "native source selector test"; Qec_lowering.Chain ];
  let inherited_calls = ref 0 in
  Local_plan.with_measurement_provider
    (fun _ _ _ ~source_store:_ ->
      incr inherited_calls;
      None)
    (fun () ->
      (match native_run Qec_lowering.Chain [ SPart paired_w.part; SSystem paired_w.system ] Fun.id with
      | _ -> check "symbolic dispatch refuses an incomplete residue catalog" false
      | exception Surgery_generator.Refused why ->
          check "incomplete catalog refusal names exact-provider boundary"
            (has why "generic replacement refused"));
      ignore (Qec_lowering.compile_with Qec_lowering.Chain paired native_source);
      check "native provider hook is restored after refusal" (!inherited_calls > 0));
  check "native source-binding policy is restored after lowering" (not (Local_plan.uses_source_bindings ()));
  (* Actual private source leaves have a decoded-band binding, unlike anonymous
     compiler measurements. Their logical ports and outcomes follow loop pitch. *)
  let private_source =
    Qppm_parse.parse_file
      (String.concat "\n"
         [
           "gadget privateRead(n):";
           "  for 0 <= i < n:";
           "    prepare |Y+> -> anc[i]";
           "    measure X anc[i] -> m[i]";
           "    when m[i]:";
           "      frame Z q[0]";
           "program[q: 4, c: 0]:";
           "  privateRead(2)";
           "";
         ])
  in
  let private_source = { private_source with Qppm_ast.codes_decl = [ paired ] } in
  List.iter
    (fun lowering ->
      let result, log = native_run ~source:private_source lowering native_decls Fun.id in
      let file = result.Rules1.file in
      let rec statements = function
        | Stmt s -> [ s ]
        | Seq (a, b) -> statements a @ statements b
        | ForRange (_, _, _, b) | Guard (_, b) -> statements b
        | _ -> []
      in
      let ss = List.concat_map (fun (g : gadget) -> statements g.gbody) file.gadgets in
      check "private logical-port readout selects one fixed graph without residue dispatch"
        (List.exists
           (fun s -> has s "1 source measurements, 0 exact residue arms, 1 fixed singleton sites")
           log
        && (Qec_print.count_file file).merges = 0);
      check "private readout correction consumes the one-bit decoded outcome"
        (List.exists
           (function
             | CondFrame ([ SelBits (CRec, b, _) ], _) -> Gexpr.fold (Gexpr.Sub (b.hi, b.lo)) = Gexpr.Lit 1
             | _ -> false)
           ss
        && not (List.exists (function StoreSrc _ -> true | _ -> false) ss));
      check "loop relocation keeps the private graph target and slot together"
        (List.exists
           (function
             | Surgery { products = [ [ x ] ]; blocks = [ (fam, patch) ]; _ } ->
                 fam = "LogicalAncilla" && x.lfam = fam
                 && Gexpr.fold x.patch = Gexpr.fold patch
                 && List.exists
                      (fun v -> String.starts_with ~prefix:"i" v || String.starts_with ~prefix:"map" v)
                      (Code_layout.free_vars [] patch)
             | _ -> false)
           ss);
      let roundtrip = Qec_text_input.parse (Qec_print.render file) in
      match
        ( Qec_operand_families.validate roundtrip,
          Qec_scalar_scope.validate roundtrip,
          Qec_surgery_certificate.validate roundtrip )
      with
      | Ok (), Ok (), Ok () -> ()
      | a, b, c ->
          List.iter
            (function Error why -> Printf.printf "private graph admission: %s\n" why | Ok () -> ())
            [ a; b; c ];
          check "private graph passes existing admissions after readback" false)
    [ Qec_lowering.R1 "native private readout test"; Qec_lowering.Chain ];
  (* A source measurement at an explicit kept destination may use a provider;
     the anonymous internal M[0] measurement manifest must never invoke it. *)
  let f =
    {
      lfam = "LogicData";
      patch = Gexpr.Lit 0;
      logical = Gexpr.Mod (Gexpr.Var "q", Gexpr.Lit 2);
      lkind = Qppm_ast.X;
      bound_depth = 0;
      lsel = None;
    }
  in
  let p = Local_plan.measurement_protocol ~code:paired ~commuting:true [ f ] in
  let invoked = ref 0 in
  Local_plan.with_measurement_provider
    (fun _ _ _ ~source_store:_ ->
      incr invoked;
      None)
    (fun () ->
      ignore
        (Local_plan.place_measurement
           ~start:
             {
               syndrome = Gexpr.Lit 0;
               physical = Gexpr.Lit 0;
               records = Gexpr.Lit 0;
               logical = Gexpr.Lit 0;
               source = Gexpr.Lit 0;
             }
           ~block_name:"internal"
           ~destination:{ Qppm_ast.creg = Qppm_ast.M; cidx = Gexpr.Lit 0 }
           p));
  check "synthetic internal measurement cannot select the source provider" (!invoked = 0);
  (* All three private coordinate spaces relocate together, while the source
     result and subsequent source-cell continuation keep absolute indices. *)
  let one = { lo = Gexpr.Lit 2; hi = Gexpr.Lit 3 } and checks = { lo = Gexpr.Lit 3; hi = Gexpr.Lit 6 } in
  let syn = { lo = Gexpr.Lit 4; hi = Gexpr.Lit 13 } and rd = { lo = Gexpr.Lit 3; hi = Gexpr.Lit 5 } in
  let shape =
    Merge_group_windows.gshape
      (Merge_group_windows.genv_catalog [ paired ] native_decls)
      [ (paired, [ (Qppm_ast.X, 0) ]) ]
  in
  let target = [ { f with logical = Gexpr.Lit 0 } ] in
  let body =
    seq_all
      (Merge_group_windows.gwindow_body ~shape ~wname:"Relocated" ~target
         ~blocks:[ ("LogicData", Gexpr.Lit 0) ]
         ~rounds:(Gexpr.Lit 3) ~sanc:one ~chk:checks ~syn ~sout:one ~rd
      @ [
          Stmt (StoreSrc (Qppm_ast.C, Gexpr.Lit 7, SelBits (CRec, one, 2)));
          Stmt (CondFrame ([ SelSrc (Qppm_ast.C, Gexpr.Lit 7) ], target));
        ])
  in
  let shifted = shift_rec (Gexpr.Lit 30) 1 (shift_syn (Gexpr.Lit 20) 1 (shift_anc (Gexpr.Lit 10) body)) in
  let bshift n (b : band) = { lo = Gexpr.Add (Gexpr.Lit n, b.lo); hi = Gexpr.Add (Gexpr.Lit n, b.hi) } in
  let items = Window_operands.flatten shifted in
  check "graph allocation and decoder bands relocate in their own namespaces"
    (List.exists
       (function Stmt (Surgery s) -> s.sanc = bshift 10 one && s.sout = bshift 30 one | _ -> false)
       items
    && List.exists
         (function
           | Stmt (ExtractSurgery (_, _, a, s)) -> a = bshift 10 checks && s = bshift 20 syn | _ -> false)
         items
    && List.exists (function Stmt (SplitSurgery (_, _, _, r)) -> r = bshift 30 rd | _ -> false) items);
  check "source store moves its measured selector but not its source destination"
    (List.exists
       (function
         | Stmt (StoreSrc (Qppm_ast.C, Gexpr.Lit 7, SelBits (CRec, b, 2))) -> b = bshift 30 one | _ -> false)
       items
    && List.exists
         (function Stmt (CondFrame ([ SelSrc (Qppm_ast.C, Gexpr.Lit 7) ], _)) -> true | _ -> false)
         items);
  check "native graph record census includes syndrome and split outcomes"
    ((Qec_totals.totals_env [] shifted).t_bits = Gexpr.Lit 35);
  let port depth =
    { (List.hd target) with lfam = "LogicalAncilla"; patch = Gexpr.Lit 3; bound_depth = depth }
  in
  let port_body depth =
    seq_all
      (Merge_group_windows.gwindow_body ~shape ~wname:"PortRelocated"
         ~target:[ port depth ]
         ~blocks:[ ("LogicalAncilla", Gexpr.Lit 3) ]
         ~rounds:(Gexpr.Lit 3) ~sanc:one ~chk:checks ~syn ~sout:one ~rd)
  in
  List.iter
    (fun depth ->
      let moved = shift_lanc (Gexpr.Lit 10) 1 (port_body depth) in
      let expected = if depth > 1 then Gexpr.Add (Gexpr.Lit 10, Gexpr.Lit 3) else Gexpr.Lit 3 in
      let ss = Window_operands.flatten moved in
      check "logical-port surgery target, slot and split share the producer depth"
        (List.exists
           (function
             | Stmt (Surgery { products = [ [ x ] ]; blocks = [ (_, patch) ]; _ }) ->
                 x.patch = expected && patch = expected
             | _ -> false)
           ss
        && List.exists
             (function Stmt (SplitSurgery ([ [ x ] ], _, _, _)) -> x.patch = expected | _ -> false)
             ss))
    [ 0; 2 ];
  let old = { lo = Gexpr.Lit 4; hi = Gexpr.Lit 6 } and moved = { lo = Gexpr.Lit 20; hi = Gexpr.Lit 21 } in
  let untouched = { lo = Gexpr.Lit 30; hi = Gexpr.Lit 31 } in
  let factor =
    {
      lfam = "LogicData";
      patch = Gexpr.Lit 0;
      logical = Gexpr.Lit 0;
      lkind = Qppm_ast.X;
      bound_depth = 0;
      lsel = Some (SelNot (SelBits (CRec, old, 0)));
    }
  in
  let readers =
    Seq
      ( Stmt (Frame [ factor ]),
        Stmt
          (ParityRec
             ( "parityIndex",
               Gexpr.Lit 1,
               Gexpr.Lit 1,
               [ SelBits (CRec, old, 0); SelBits (CRec, untouched, 2) ],
               untouched )) )
  in
  (match Window_operands.rewrite_reads (Window_operands.same_band old) moved 3 readers with
  | Seq
      ( Stmt (Frame [ { lsel = Some (SelNot (SelBits (CRec, b, 3))); _ } ]),
        Stmt (ParityRec (_, _, _, [ SelBits (CRec, c, 3); SelBits (CRec, keep, 2) ], dest)) ) ->
      check "selected-factor and parity readers move together without changing unrelated bands"
        (b = moved && c = moved && keep = untouched && dest = untouched)
  | _ -> check "selected-factor and parity reader rewrite keeps guards and writer depth" false);
  let rotation =
    Stmt
      (PpmRot
         {
           rneg = false;
           rcommuting = true;
           raxis = [ factor ];
           rexp = Gexpr.Lit 3;
           rmagic = Gexpr.Lit 1;
           ranc = untouched;
           rbits = untouched;
           rrounds = Gexpr.Lit 3;
         })
  in
  (match Window_operands.rewrite_reads (Window_operands.same_band old) moved 3 rotation with
  | Stmt (PpmRot { raxis = [ { lsel = Some (SelNot (SelBits (CRec, b, 3))); _ } ]; ranc; rbits; _ }) ->
      check "rotation selector moves while its allocated bands stay fixed"
        (b = moved && ranc = untouched && rbits = untouched)
  | _ -> check "rotation selector participates in the shared factor mapper" false);
  Printf.printf
    "surgery windows: declarations-only graph catalog, exact provider and full row reservation, readback \
     admission, unmatched-product refusal and generic fallback passed\n"

let () =
  let shapes =
    [
      { Surgery_windows.k = 1480; ell = 91; nfree = 16 };
      { k = 37; ell = 4; nfree = 8 };
      { k = 20; ell = 3; nfree = 4 };
    ]
  in
  let cases = ref 0 in
  List.iter
    (fun (o : Surgery_windows.orbits) ->
      let reach = 3 * o.k in
      List.iter
        (fun a ->
          let step = max 1 (o.k / 7) in
          let c = ref 0 in
          while !c < reach do
            List.iter
              (fun (lo, len) ->
                let hi = lo + len in
                let got = Surgery_windows.window_products o ~c:!c ~a ~lo ~hi
                and want = if o.nfree mod a = 0 then oracle o ~c:!c ~a ~lo ~hi else 0 in
                incr cases;
                check
                  (Printf.sprintf "k=%d c=%d a=%d [%d,%d): %d against oracle %d" o.k !c a lo hi got want)
                  (got = want))
              [
                (0, 0);
                (0, 1);
                (0, o.k / a);
                (1, (o.k / a) + 3);
                (0, 2 * o.k / a);
                (2, 3 * o.k / a);
                (0, o.nfree * o.ell / a);
              ];
            c := !c + step
          done)
        [ 1; 2; 3; 4; 8; 16 ])
    shapes;
  (* the orbit sets are literal progressions: in a block covered whole by a stride-2 progression, 8 orbits *)
  let lp = { Surgery_windows.k = 1480; ell = 91; nfree = 16 } in
  (match Surgery_windows.windows lp ~c:1481 ~a:2 ~lo:0 ~hi:1000 with
  | [ w ] ->
      check "stride 2 over block 1 from label 1: orbits 1, 3, .., 15"
        (w.block = 1 && w.first_orbit = 1 && w.stride = 2 && w.count = 8)
  | ws -> check (Printf.sprintf "stride 2: one window, got %d" (List.length ws)) false);
  Printf.printf "surgery windows: %d progressions equal to the brute-force oracle; orbit sets literal\n"
    !cases;
  pass_test ();
  divmod_test ();
  conflict_test ();
  two_body_test "Z";
  two_body_test "X";
  fixup_test ();
  fixup_test ~trips:4 ~complete:true ();
  authored_graph_test ()
