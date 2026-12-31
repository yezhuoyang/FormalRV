(* Per-phase maintenance (YOKED_COLD_STORAGE_PROPOSAL.md, P3, compiler side).

   Background: a phased code's `spec maintenance` is its first period-1 phase and every other
   phase has a `spec maintenance.<phase>`, each derived from that phase's compiled round
   helper; the all-checks helper is never what maintenance charges.  A program that calls no
   round helper still compiles (the maintenance-only helper goes through C2, P4, C4, P5, P6).
   Explicit: idle blocks get each phase with its own helper and decode jobs, a period-1 phase
   every round, a period-P phase ceil(rounds / P) times.  Both on a phased Steane code and on the
   yoked fixture (scripts/generators/make_yoked_code.py 3 4). *)
open Formalrv_compile
open Gexpr

let check label ok = if not ok then failwith ("phased maintenance: " ^ label)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

(* the text after the first [needle], up to the end of its line *)
let line_after text needle =
  let n = String.length needle in
  let rec go i =
    if i + n > String.length text then failwith ("phased maintenance: no " ^ needle)
    else if String.sub text i n = needle then
      let j = try String.index_from text (i + n) '\n' with Not_found -> String.length text in
      String.sub text (i + n) (j - i - n)
    else go (i + 1)
  in
  go 0

(* the integer after `key: ` in a resource line *)
let field line key =
  let v = line_after line (key ^ ": ") in
  int_of_string (List.hd (String.split_on_char ' ' v))

(* the literal span of an emitted gadget *)
let gadget_span sys name =
  let l = line_after sys ("gadget " ^ name ^ "[") in
  let v = line_after l ") spans " in
  int_of_string (List.hd (String.split_on_char ' ' v))

let contract sys name = line_after sys ("spec " ^ name ^ ":\n  resource { ")

let machine_text qubits =
  String.concat ""
    [
      "machine { qubits: ";
      string_of_int qubits;
      " total, factories: 1 total, max_parallel_gates: 64 total, ";
      "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
      "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let spec_text qubits =
  Printf.sprintf
    "spec program:\n\
    \  resource { qubits_min: 1 total, qubits: %d total, runtime_min: 1 ns, runtime: 100000000000 ns }\n"
    qubits

(* mode: `background`, `explicit` or `none`, as `qec_sys_staged --maintenance` *)
let compile ~mode ~qubits text =
  let f = Qec_text_input.parse text in
  Expand_maintenance.explicit_maintenance := mode = `Explicit;
  Fun.protect ~finally:(fun () -> Expand_maintenance.explicit_maintenance := false) @@ fun () ->
  let out =
    Sysc.compile ~maintain:(mode = `Background) ~keep_ir:true ~opts:[]
      ~machine:(Sysc_machine.of_text (machine_text qubits))
      ~spec_text:(spec_text qubits) f
  in
  (f, out, Sys_render.render out.Compile_output.file)

(* calls of [name] the program unit makes at its witness, loops multiplied out (P4 program) *)
let calls (f : Qec_ast.qec_file) (out : Compile_output.output) name =
  let env = List.map (fun (k, v) -> (k, Lit v)) f.Qec_ast.witness in
  let ev e =
    match fold (subst_idx env e) with Lit v -> v | e -> failwith ("phased maintenance: symbolic " ^ pp e)
  in
  let rec go (p : Sysc_ir.prog) =
    match p with
    | Sysc_ir.Skip | Op _ | Def _ | IDef _ -> 0
    | Seq (a, b) -> go a + go b
    | For (_, lo, hi, b) -> max 0 (ev hi - ev lo) * go b
    | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (_, alts) -> List.fold_left (fun m (_, b) -> max m (go b)) 0 alts
    | Call (n, _) -> if n = name then 1 else 0
  in
  let prog = List.find (fun (u : Sysc_ir.unit_) -> u.Sysc_ir.uprogram) out.Compile_output.vsc in
  go prog.Sysc_ir.ubody

(* Steane: its three X checks every round, its three Z checks every [zs] rounds. *)
let phase pname period lo hi = { Code.pname; period; lo; hi }

let steane zs =
  { Code.steane with Code.name = "PhasedSteane"; phases = [ phase "xs" (Lit 1) 0 3; phase "zs" zs 3 6 ] }

let prog ~params ~code ~blocks ~anc lines =
  String.concat "\n"
    ([
       "params " ^ String.concat " " (List.map fst params);
       "witness " ^ String.concat " " (List.map (fun (k, v) -> k ^ "=" ^ v) params);
       "";
       "codes:";
     ]
    @ Qec_print.code_lines code
    @ [
        "";
        Printf.sprintf "program[LogicData: %d, c: 0, ancilla: %s] (%s[%d] LogicData):" blocks anc
          code.Code.name blocks;
      ]
    @ lines @ [ "" ])

let report_has (out : Compile_output.output) needle =
  List.exists (fun l -> has l needle) out.Compile_output.report

let () =
  (* ---- Steane, background ---- *)
  let code = steane (Lit 3) in
  let both =
    prog
      ~params:[ ("rounds", "2") ]
      ~code ~blocks:1 ~anc:"6*rounds"
      [
        "  extract LogicData[0][0] phase=xs rounds=rounds using ancilla[0,3*rounds) -> syndrome[0,3*rounds)";
        "  decode rounds=rounds syndrome[0,3*rounds)";
        "  extract LogicData[0][0] phase=zs rounds=rounds using ancilla[3*rounds,6*rounds) -> \
         syndrome[3*rounds,6*rounds)";
        "  decode rounds=rounds syndrome[3*rounds,6*rounds)";
      ]
  in
  (* the helpers' spans, from a listing that emits both *)
  let _, _, none = compile ~mode:`None ~qubits:100 both in
  let rx = gadget_span none "surfaceRound__xs" and rz = gadget_span none "surfaceRound__zs" in
  check "no maintenance contract without maintenance" (not (has none "spec maintenance"));
  let _, out, bg = compile ~mode:`Background ~qubits:100 both in
  let m = contract bg "maintenance" and mz = contract bg "maintenance.zs" in
  Printf.printf "phased Steane, background:\n  spec maintenance: %s\n  spec maintenance.zs: %s\n" m mz;
  check "the base contract is the period-1 phase's round" (field m "round" = rx);
  check "the base contract measures the period-1 phase's 3 checks" (field m "measure_qubits" = 3);
  check "the base contract keeps its block size" (field m "block_qubits" = 7);
  check "the base contract keeps its format"
    (has bg
       (Printf.sprintf
          "spec maintenance:\n\
          \  resource { block_qubits: 7 total, measure_qubits: 3 total, gates: %d total, decoders: 1 total, \
           classical_data_bandwidth: %d bits/us, ancilla_bandwidth: %d qubits/us, round: %d ns }\n"
          (field m "gates") (field m "classical_data_bandwidth") (field m "ancilla_bandwidth") rx));
  check "the phase contract is the zs helper's round" (field mz "round" = rz);
  check "the phase contract measures 3 checks" (field mz "measure_qubits" = 3 && field mz "syndrome_bits" = 3);
  check "the phase period is 3 base rounds" (field mz "period" = 3 * rx);
  check "the phase's syndrome rate is at least its checks over its own round"
    (field mz "classical_data_bandwidth" >= Sysc_machine.rate 3 rz);
  check "the phase contract has no block size (the block is the base contract's)"
    (not (has mz "block_qubits"));
  check "the all-checks helper is never charged"
    ((not (has bg "surfaceRound[")) && not (has bg "spec surfaceRound:"));
  check "no all-checks contract is added" (not (has bg "spec maintenance.xs"));
  check "C2 and C6 accept the background compile"
    (report_has out "C2 templates: 6 helper checks" && report_has out "C6 capacity");
  (* a symbolic period stays symbolic *)
  let sym = steane (Add (Mul (Lit 2, Var "r"), Lit 1)) in
  let _, _, bgs =
    compile ~mode:`Background ~qubits:100
      (prog
         ~params:[ ("r", "1") ]
         ~code:sym ~blocks:1 ~anc:"3"
         [
           "  extract LogicData[0][0] phase=xs rounds=1 using ancilla[0,3) -> syndrome[0,3)";
           "  decode rounds=1 syndrome[0,3)";
         ])
  in
  let ps = line_after (contract bgs "maintenance.zs") "period: " in
  Printf.printf "  symbolic period 2*r + 1: period: %s\n" ps;
  check "a symbolic period is printed as an expression" (has ps "r" && has ps " ns");
  (* the defect: a program calling only one phase's helper used to be refused; one with no
     extraction at all compiles too, its two helpers compiled only for the contracts *)
  let only = prog ~params:[ ("rounds", "1") ] ~code ~blocks:1 ~anc:"0" [ "  skip" ] in
  (match compile ~mode:`Background ~qubits:100 only with
  | _, out, bgo ->
      check "a program with no extraction gets both contracts"
        (has bgo "spec maintenance:\n" && has bgo "spec maintenance.zs:\n");
      check "the maintenance-only helpers are not emitted" (not (has bgo "gadget surfaceRound"));
      check "they have the same rounds as the emitted ones"
        (field (contract bgo "maintenance") "round" = rx && field (contract bgo "maintenance.zs") "round" = rz);
      check "C2 checked the maintenance-only helpers" (report_has out "C2 maintenance: 6 checks")
  | exception e -> failwith ("phased maintenance: a program with no extraction: " ^ Printexc.to_string e));
  (* the same defect on an unphased code: no extraction, background maintenance *)
  let plain = prog ~params:[ ("rounds", "1") ] ~code:Code.steane ~blocks:1 ~anc:"0" [ "  skip" ] in
  let _, out, bgp = compile ~mode:`Background ~qubits:100 plain in
  let _, _, ref_ =
    compile ~mode:`Background ~qubits:100
      (prog
         ~params:[ ("rounds", "1") ]
         ~code:Code.steane ~blocks:1 ~anc:"6"
         [
           "  extract LogicData[0][0] rounds=1 using ancilla[0,6) -> syndrome[0,6)";
           "  decode rounds=1 syndrome[0,6)";
         ])
  in
  check "an unphased program with no extraction gets the contract of the emitted helper"
    (contract bgp "maintenance" = contract ref_ "maintenance");
  check "C2 checked its maintenance-only helper" (report_has out "C2 maintenance: 6 checks");
  (* ---- Steane, explicit: 3 blocks, period 3 ---- *)
  let three phase rounds =
    prog
      ~params:[ ("rounds", string_of_int rounds) ]
      ~code ~blocks:3 ~anc:"3*rounds"
      [
        Printf.sprintf
          "  extract LogicData[0][0] phase=%s rounds=rounds using ancilla[0,3*rounds) -> syndrome[0,3*rounds)"
          phase;
        "  decode rounds=rounds syndrome[0,3*rounds)";
      ]
  in
  List.iter
    (fun (ph, rounds, xs, zs) ->
      let f, out, ex = compile ~mode:`Explicit ~qubits:200 (three ph rounds) in
      let cx = calls f out "surfaceRound__xs" and cz = calls f out "surfaceRound__zs" in
      Printf.printf "phased Steane, explicit, phase=%s rounds=%d: %d xs rounds, %d zs rounds\n" ph rounds cx
        cz;
      check (Printf.sprintf "explicit %s %d: xs every round" ph rounds) (cx = xs);
      check (Printf.sprintf "explicit %s %d: zs once every 3 rounds" ph rounds) (cz = zs);
      check "explicit mode never calls the all-checks helper"
        (calls f out "surfaceRound" = 0 && not (has ex "gadget surfaceRound["));
      check "explicit mode has no background contract" (not (has ex "spec maintenance"));
      check "C2/C6 accept the explicit compile"
        (report_has out "helper checks" && report_has out "C6 capacity"))
    [
      (* extraction xs on block 0: xs on blocks 1, 2 (+ the extraction's own), zs on all three *)
      ("xs", 7, 7 + (2 * 7), 3 * 3);
      ("xs", 1, 1 + (2 * 1), 3 * 1);
      ("xs", 6, 6 + (2 * 6), 3 * 2)
      (* extraction zs on block 0: xs on all three, zs on blocks 1, 2 (+ the extraction's own) *);
      ("zs", 7, 3 * 7, 7 + (2 * 3));
    ];
  (* its decode jobs: one per phase group per block (a round of 3 checks fits a job) *)
  let f, out, _ = compile ~mode:`Explicit ~qubits:200 (three "xs" 7) in
  ignore f;
  let decodes =
    List.length
      (List.filter
         (fun l -> has l "decode")
         (String.split_on_char '\n' (Sys_render.render out.Compile_output.file)))
  in
  check "explicit mode decodes its phase groups" (decodes >= 2);
  (* ---- the yoked fixture ---- *)
  (match Sys.argv with
  | [| _; fixture |] ->
      let text = Artifact_io.read_file fixture in
      let fx = Qec_text_input.parse text in
      let yoked =
        match fx.Qec_ast.codes with [ c ] -> c | _ -> failwith "phased maintenance: one fixture code"
      in
      let period =
        match yoked.Code.phases with
        | [ { Code.pname = "inner"; period = Lit 1; _ }; { Code.pname = "outer"; period = Lit p; _ } ] -> p
        | _ -> failwith "phased maintenance: the fixture's phases"
      in
      let _, _, none = compile ~mode:`None ~qubits:102000 text in
      let ri = gadget_span none "surfaceRound__inner" and ro = gadget_span none "surfaceRound__outer" in
      let _, out, bg = compile ~mode:`Background ~qubits:102000 text in
      let m = contract bg "maintenance" and mo = contract bg "maintenance.outer" in
      Printf.printf "yoked d=3 w=4, background:\n  spec maintenance: %s\n  spec maintenance.outer: %s\n" m mo;
      check "yoked: the base contract is the inner phase"
        (field m "round" = ri && field m "measure_qubits" = 128 && field m "block_qubits" = 144);
      check "yoked: the outer contract is the outer helper"
        (field mo "round" = ro && field mo "measure_qubits" = 14 && field mo "syndrome_bits" = 14);
      check "yoked: the outer period is 312 inner rounds" (field mo "period" = period * ri);
      check "yoked: C2 checked 142 checks" (report_has out "C2 templates: 142 helper checks");
      (* explicit: two blocks, block 0's inner phase extracted for one round *)
      let two =
        String.concat "\n"
          (List.filter
             (fun l -> (not (has l "outer rounds=rounds")) && not (has l "syndrome[128*rounds"))
             (String.split_on_char '\n' text))
        |> fun s ->
        List.fold_left
          (fun s (a, b) ->
            let la = String.length a in
            let rec go i =
              if i + la > String.length s then s
              else if String.sub s i la = a then
                String.sub s 0 i ^ b ^ String.sub s (i + la) (String.length s - i - la)
              else go (i + 1)
            in
            go 0)
          s
          [
            ("LogicData: 1, c: 0, ancilla: 142*rounds", "LogicData: 2, c: 0, ancilla: 128*rounds");
            ("YokedSurface2D_d3_w4[1] LogicData", "YokedSurface2D_d3_w4[2] LogicData");
          ]
      in
      let f, out, _ = compile ~mode:`Explicit ~qubits:102000 two in
      let ci = calls f out "surfaceRound__inner" and co = calls f out "surfaceRound__outer" in
      Printf.printf
        "yoked d=3 w=4, explicit, 2 blocks, inner on block 0 for 1 round: %d inner rounds, %d outer rounds\n"
        ci co;
      check "yoked explicit: inner on the extracted block and the idle one" (ci = 2);
      check "yoked explicit: one outer round on each block (ceil(1/312))" (co = 2);
      check "yoked explicit: C2 checked both helpers" (report_has out "C2 templates: 142 helper checks")
  | _ -> failwith "usage: phased_maintenance FIXTURE.qec");
  print_endline
    "phased maintenance: background contracts, the maintenance-only helper, explicit cadence and the yoked \
     fixture passed"
