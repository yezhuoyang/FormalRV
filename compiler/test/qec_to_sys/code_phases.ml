(* Check phases of a code block and `phase=` extractions (YOKED_COLD_STORAGE_PROPOSAL.md, P1):
   the well-formedness gate, the text round trip, the per-phase round helper and C2's match of
   it against exactly its phase's checks, and a staged compile of a phased extraction. *)
open Formalrv_compile
open Gexpr

let check label ok = if not ok then failwith ("code phases: " ^ label)
let raises f = match f () with _ -> false | exception _ -> true

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

(* Steane's three X checks every round and its three Z checks every 2r + 1 rounds. *)
let phase pname period lo hi = { Code.pname; period; lo; hi }

let phased =
  {
    Code.steane with
    Code.name = "PhasedSteane";
    phases = [ phase "xs" (Lit 1) 0 3; phase "zs" (Add (Mul (Lit 2, Var "r"), Lit 1)) 3 6 ];
  }

let wf_ok (b : Code.block) = (Code.check_wf b).Code.wf_ok

let wf_says (b : Code.block) needle =
  let r = Code.check_wf b in
  (not r.Code.wf_ok) && List.exists (fun n -> has n needle) r.Code.wf_notes

let () =
  (* the gate *)
  check "a tiling is well formed" (wf_ok phased);
  check "no phases is well formed" (wf_ok Code.steane);
  let with_phases ps = { phased with Code.phases = ps } in
  check "a gap is refused"
    (wf_says (with_phases [ phase "xs" (Lit 1) 0 2; phase "zs" (Lit 1) 3 6 ]) "starts at check 3");
  check "an overlap is refused"
    (wf_says (with_phases [ phase "xs" (Lit 1) 0 4; phase "zs" (Lit 1) 3 6 ]) "starts at check 3");
  check "a short cover is refused"
    (wf_says (with_phases [ phase "xs" (Lit 1) 0 3; phase "zs" (Lit 1) 3 5 ]) "cover [0,5)");
  check "an empty phase is refused"
    (wf_says (with_phases [ phase "xs" (Lit 1) 0 0; phase "zs" (Lit 1) 0 6 ]) "empty range");
  check "a duplicate name is refused"
    (wf_says (with_phases [ phase "xs" (Lit 1) 0 3; phase "xs" (Lit 1) 3 6 ]) "not unique");
  check "a non-identifier is refused"
    (wf_says (with_phases [ phase "x-s" (Lit 1) 0 3; phase "zs" (Lit 1) 3 6 ]) "not an identifier");
  check "a zero period is refused"
    (wf_says (with_phases [ phase "xs" (Lit 0) 0 3; phase "zs" (Lit 1) 3 6 ]) "period 0");
  check "a symbolic period is accepted"
    (wf_ok (with_phases [ phase "xs" (Var "r") 0 3; phase "zs" (Lit 1) 3 6 ]));
  (* the checks of a phase *)
  check "no phase is every check" (Code.phase_checks phased None = phased.Code.stabs);
  check "a phase is its declared range, in order"
    (Code.phase_checks phased (Some "zs") = List.filteri (fun i _ -> i >= 3) phased.Code.stabs);
  check "an undeclared phase is refused" (raises (fun () -> Code.phase_checks phased (Some "outer")));
  (* the printer is unchanged without phases, and prints them after the logical rows *)
  check "an unphased code prints no phase row"
    (not (List.exists (fun l -> has l "phase") (Qec_print.code_lines Code.steane)));
  let lines = Qec_print.code_lines phased in
  check "phase rows close the entry"
    (List.filteri (fun i _ -> i >= List.length lines - 2) lines
    = [ "    phase xs every 1 checks [0,3)"; "    phase zs every 2*r + 1 checks [3,6)" ]);
  (* the text round trip: codes block, `phase=` extraction *)
  let text =
    String.concat "\n"
      ([ "params r"; "witness r=1"; ""; "codes:" ]
      @ lines
      @ [
          "";
          "program[LogicData: 1, c: 0, ancilla: 3] (PhasedSteane[1] LogicData):";
          "  extract LogicData[0][0] phase=zs rounds=1 using ancilla[0,3) -> syndrome[0,3)";
          "  decode rounds=1 syndrome[0,3)";
          "";
        ])
  in
  let f = Qec_text_input.parse text in
  check "the codes block reads back" (f.Qec_ast.codes = [ phased ]);
  let printed = Qec_print.render f in
  check "the extraction prints its phase"
    (has printed "extract LogicData[0][0] phase=zs rounds=1 using ancilla[0,3) -> syndrome[0,3)");
  check "print-parse-print is the identity" (Qec_print.render (Qec_text_input.parse printed) = printed);
  let refused needle t =
    match Qec_text_input.parse t with _ -> false | exception Qec_text_operands.Error m -> has m needle
  in
  let replace a b s =
    let la = String.length a in
    let rec go i =
      if i + la > String.length s then s
      else if String.sub s i la = a then
        String.sub s 0 i ^ b ^ String.sub s (i + la) (String.length s - i - la)
      else go (i + 1)
    in
    go 0
  in
  check "an undeclared phase name is refused"
    (refused "declares no check phase `ys`" (replace "phase=zs" "phase=ys" text));
  check "a phase of an unphased code is refused"
    (refused "declares no check phase"
       (replace "    phase xs every 1 checks [0,3)\n    phase zs every 2*r + 1 checks [3,6)\n" "" text));
  (* the per-phase round helper and C2 *)
  check "phase helper names"
    (Expand_env.is_round_helper "surfaceRound__zs"
    && Expand_env.round_helper_kind "surfaceRoundLogicalAncilla__zs" = Some (true, Some "zs")
    && Expand_env.round_helper_kind "surfaceRound" = Some (false, None)
    && not (Expand_env.is_round_helper "surfaceRoundX"));
  let u = Round_helpers.round_helper ~phase:"zs" phased ~port:false in
  check "the phase helper's name" (u.Sysc_ir.uname = "surfaceRound__zs");
  check "C2 matches the phase helper against its 3 checks" (Round_templates.check_helper phased u = 3);
  check "C2 refuses it as another phase's helper"
    (raises (fun () -> Round_templates.check_helper phased { u with Sysc_ir.uname = "surfaceRound__xs" }));
  check "C2 refuses it as the all-checks helper"
    (raises (fun () -> Round_templates.check_helper phased { u with Sysc_ir.uname = "surfaceRound" }));
  check "the all-checks helper still has 6 checks"
    (Round_templates.check_helper phased (Round_helpers.round_helper phased ~port:false) = 6);
  (* a staged compile of the phased extraction *)
  let machine =
    Sysc_machine.of_text
      "machine { qubits: 100 total, factories: 1 total, max_parallel_gates: 8 total, decoders: 4 total, \
       classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ancilla_bandwidth: 64 \
       qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, \
       route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, \
       pauli_frame_update_ns: 25 ns }\n"
  in
  let spec_text =
    "spec program:\n\
    \  resource { qubits_min: 1 total, qubits: 100 total, runtime_min: 1 ns, runtime: 100000000 ns }\n"
  in
  let out = Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine ~spec_text f in
  let sys = Sys_render.render out.Compile_output.file in
  check "the listing holds the phase helper" (has sys "gadget surfaceRound__zs[");
  check "the program calls only the phase helper"
    (has sys "call surfaceRound__zs(" && not (has sys "call surfaceRound("));
  check "the phase helper's derived contract is n + |phase| qubits"
    (has sys "spec surfaceRound__zs:\n  resource { qubits: 10 total");
  check "C2 checked the phase's 3 checks"
    (List.exists (fun l -> has l "C2 templates: 3 helper checks") out.Compile_output.report);
  (* The yoked fixture (scripts/generators/make_yoked_code.py 3 4): a declared, well-formed phased code;
     `prepare_qec --codes-from` carries its phases; its program's two phase extractions
     compile through the staged compiler, C2 checking 128 inner and 14 outer checks. *)
  (match Sys.argv with
  | [| _; fixture; prepared |] ->
      let fx = Qec_text_input.parse (Artifact_io.read_file fixture) in
      let yoked = match fx.Qec_ast.codes with [ c ] -> c | _ -> failwith "code phases: one fixture code" in
      check "the fixture code is well formed" (wf_ok yoked);
      check "the fixture declares the inner and outer phases"
        (List.map (fun (p : Code.phase) -> (p.Code.pname, p.Code.lo, p.Code.hi)) yoked.Code.phases
        = [ ("inner", 0, 128); ("outer", 128, 142) ]);
      let px = Qec_text_input.parse (Artifact_io.read_file prepared) in
      check "--codes-from keeps the phases" (px.Qec_ast.codes = [ yoked ]);
      let out =
        Sysc.compile ~maintain:false ~keep_ir:false ~opts:[]
          ~machine:
            (Sysc_machine.of_text
               (String.concat ""
                  [
                    "machine { qubits: 1000 total, factories: 1 total, max_parallel_gates: 64 total, \
                     decoders: 64 total, ";
                    "classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, \
                     ancilla_bandwidth: 64 qubits/us, ";
                    "gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, \
                     route_latency_ns: 1000 ns, ";
                    "decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: \
                     25 ns }\n";
                  ]))
            (* the fixture's data register is 144 qubits: the program's limit is the machine's 1000 *)
          ~spec_text:
            "spec program:\n\
            \  resource { qubits_min: 1 total, qubits: 1000 total, runtime_min: 1 ns, runtime: 100000000 ns }\n"
          fx
      in
      let sys = Sys_render.render out.Compile_output.file in
      check "the yoked listing holds both phase helpers"
        (has sys "gadget surfaceRound__inner[" && has sys "gadget surfaceRound__outer[");
      check "C2 checked 142 yoked checks"
        (List.exists (fun l -> has l "C2 templates: 142 helper checks") out.Compile_output.report)
  | _ -> failwith "usage: code_phases FIXTURE.qec PREPARED.qec");
  print_endline
    "code phases: gate, text round trip, phase helpers, C2 match, staged compile and the yoked fixture passed"
