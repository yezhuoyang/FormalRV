(* `local-rounds` read per round helper on tiles (Expand_checks.local_round) and the background
   routing share `maintenance-routing=K` (Service_load.background_caps), on the yoked fixture
   (scripts/generators/make_yoked_code.py 3 4: sixteen rotated d = 3 patches laid out patch by
   patch, the inner phase their faces, the outer phase checks that join patches).

   Checked:
   - a rotated surface code is one planar patch, and its round helper is local; Steane's is not;
   - the yoked inner phase is local (faces of 3 x 3 tiles), its outer phase and its all-checks
     helper are not; an inner check moved by one qubit (across a tile's edge) is not a face;
   - under background maintenance with `derive-contracts`, `local-rounds` and
     `reserve-maintenance`: without a routing share the block's routed outer round leaves the
     program too little routing; with `maintenance-routing=K` the inner contract declares no
     routing, the outer one at most K, and a narrower share gives a round no shorter; with
     `maintenance-classical=K` the unrouted inner round's classical load is at most K and its
     round longer; the shares are refused without background maintenance. *)
open Formalrv_compile

let check label ok = if not ok then failwith ("local round tiles: " ^ label)

let has text needle =
  let n = String.length needle in
  let rec go i = i + n <= String.length text && (String.sub text i n = needle || go (i + 1)) in
  go 0

let line_after text needle =
  let n = String.length needle in
  let rec go i =
    if i + n > String.length text then failwith ("local round tiles: no " ^ needle)
    else if String.sub text i n = needle then
      let j = try String.index_from text (i + n) '\n' with Not_found -> String.length text in
      String.sub text (i + n) (j - i - n)
    else go (i + 1)
  in
  go 0

let field line key =
  let v = line_after line (key ^ ": ") in
  int_of_string (List.hd (String.split_on_char ' ' v))

let contract sys name = line_after sys ("spec " ^ name ^ ":\n  resource { ")

let machine_of ~routing =
  String.concat ""
    [
      "machine { qubits: 102000 total, decoders: 64 total, factories: 1 total, classical_data_bandwidth: \
       8192 bits/us, ";
      Printf.sprintf
        "qubit_routing_bandwidth: %d qubits/us, ancilla_bandwidth: 8192 qubits/us, max_parallel_gates: 512 \
         total, "
        routing;
      "decoder_window_rounds: 10 total, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n";
    ]

let machine_text = machine_of ~routing:16

let compile ?(maintain = true) opts text =
  Parameter_point.point := Some [ ("rounds", 1) ];
  let machine = Sysc_machine.of_text machine_text in
  let out =
    Sysc.compile ~maintain ~keep_ir:false ~opts
      ~machine_inputs:(Machine_text.machine_inputs machine_text)
      ~machine ~spec_text:"" (Qec_text_input.parse text)
  in
  Sys_render.render ?layout:out.Compile_output.layout out.Compile_output.file

let () =
  let s3 = Code.rotated_surface 3 in
  check "a rotated surface code is one planar patch" (Expand_checks.planar_patch s3);
  check "its round helper is local" (Expand_checks.local_round s3 "surfaceRound");
  check "Steane's round helper is not" (not (Expand_checks.local_round Code.steane "surfaceRound"));
  match Sys.argv with
  | [| _; fixture |] ->
      let text = Artifact_io.read_file fixture in
      let yoked =
        match (Qec_text_input.parse text).Qec_ast.codes with
        | [ c ] -> c
        | _ -> failwith "local round tiles: one fixture code"
      in
      check "the yoked block is not one planar patch" (not (Expand_checks.planar_patch yoked));
      check "the inner phase is local" (Expand_checks.local_round yoked "surfaceRound__inner");
      check "the outer phase is not" (not (Expand_checks.local_round yoked "surfaceRound__outer"));
      check "the all-checks helper is not" (not (Expand_checks.local_round yoked "surfaceRound"));
      let inner = Code.phase_checks yoked (Some "inner") in
      check "the inner checks are faces of 3 x 3 tiles" (Code.faces_of_tiles ~n:yoked.Code.n ~w:3 inner);
      check "but not of 6 x 6 ones" (not (Code.faces_of_tiles ~n:yoked.Code.n ~w:6 inner));
      let moved =
        List.mapi
          (fun i (s : Code.oper) ->
            if i <> 1 then s else { s with Code.sites = List.map (fun (q, p) -> (q + 1, p)) s.Code.sites })
          inner
      in
      check "an inner check moved across a tile's edge is not a face"
        (not (Code.faces_of_tiles ~n:yoked.Code.n ~w:3 moved));
      let base = [ "derive-contracts"; "local-rounds"; "reserve-maintenance" ] in
      (* without a share the outer round, compiled alone on the whole machine, takes the routing the
         program's own outer extraction then lacks *)
      check "without a share the block's background routing leaves the program too little"
        (match compile base text with
        | _ -> false
        | exception Sysc_ir.Refused m -> has m "qubit_routing_bandwidth");
      let wide = compile (base @ [ "maintenance-routing=8" ]) text in
      let narrow = compile (base @ [ "maintenance-routing=4" ]) text in
      let mi = contract narrow "maintenance" and mo = contract narrow "maintenance.outer" in
      let wo = contract wide "maintenance.outer" in
      Printf.printf
        "yoked d=3 w=4, derived, background, maintenance-routing=4:\n\
        \  spec maintenance: %s\n\
        \  spec maintenance.outer: %s\n"
        mi mo;
      Printf.printf "  with maintenance-routing=8: spec maintenance.outer: %s\n" wo;
      check "the inner contract declares no routing" (not (has mi "qubit_routing_bandwidth"));
      check "the outer contract declares its routing, at most the share"
        (field mo "qubit_routing_bandwidth" >= 1
        && field mo "qubit_routing_bandwidth" <= 4
        && field wo "qubit_routing_bandwidth" <= 8);
      check "the narrower share's outer round is no shorter" (field mo "round" >= field wo "round");
      check "the derived outer contract carries the decode batch its decoders are recomputed from"
        (field mo "decode_batch_rounds" >= 1 && field mo "decoders" >= 1);
      check "the inner contract does not depend on the routing share" (contract wide "maintenance" = mi);
      (* a classical share spreads the unrouted inner round's measurements *)
      let spread = compile (base @ [ "maintenance-routing=4"; "maintenance-classical=128" ]) text in
      let si = contract spread "maintenance" in
      Printf.printf "  with maintenance-classical=128: spec maintenance: %s\n" si;
      check "the inner round's classical load was above the share" (field mi "classical_data_bandwidth" > 128);
      check "the classical share caps the inner contract" (field si "classical_data_bandwidth" <= 128);
      check "and lengthens its round" (field si "round" > field mi "round");
      check "the option needs background maintenance"
        (match compile ~maintain:false [ "derive-contracts"; "maintenance-routing=2" ] text with
        | _ -> false
        | exception Sysc_ir.Refused m -> has m "maintenance-routing");
      (* A multi-code file (Hot surface d = 3, Cold the yoked fixture, as multicode_sys lays them
         out): the helpers carry their code, `surfaceRound__YokedSurface2D_d3_w4__outer`, and the
         shares are set before P2 names them, so the Cold contracts are capped too. *)
      let yoked_codes = (Qec_text_input.parse text).Qec_ast.codes in
      let src =
        {
          (Qppm_parse.parse_file
             "code surface d=3\n\
              gadget coldpair():\n\
             \  measure Z data[0] Z data[1] -> c[0]\n\
              program[q: 6, c: 2]:\n\
             \  measure Z data[0] Z data[1] -> c[0]\n\
             \  measure X data[1] Z data[2] -> c[1]\n\
             \  for 0 <= j < 2:\n\
             \    coldpair() @ shift(2 + 2*j)\n")
          with
          Qppm_ast.codes_decl = yoked_codes;
        }
      in
      let layout =
        Code_layout.parse ~declared:yoked_codes
          "Hot surface d=3 wires=[0, 2)\nCold YokedSurface2D_d3_w4 d=12 wires=[2, 6)\n"
      in
      let lowered =
        Qec_lowering.compile_with Qec_lowering.Chain ~layout
          (Code.resolve ~declared:yoked_codes "surface" 3)
          src
      in
      let multi = Qec_print.render lowered.Rules1.file in
      let multi =
        String.concat "\n"
          (List.filter
             (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
             (String.split_on_char '\n' multi))
      in
      Parameter_point.point := Some [];
      (* the program's cross-family merge routes 13 qubits at once: a machine with room for it
         beside two Cold blocks' shares *)
      let wide_machine = machine_of ~routing:32 in
      let mout =
        Sysc.compile ~maintain:true ~keep_ir:false ~opts:(base @ [ "maintenance-routing=4" ])
          ~machine_inputs:(Machine_text.machine_inputs wide_machine)
          ~machine:(Sysc_machine.of_text wide_machine) ~spec_text:"" (Qec_text_input.parse multi)
      in
      let msys = Sys_render.render ?layout:mout.Compile_output.layout mout.Compile_output.file in
      let mo = contract msys "maintenance@YokedSurface2D_d3_w4.outer" in
      Printf.printf "  multi-code, maintenance-routing=4: spec maintenance@YokedSurface2D_d3_w4.outer: %s\n"
        mo;
      check "multi-code: the Cold outer contract routes at most the share"
        (field mo "qubit_routing_bandwidth" >= 1 && field mo "qubit_routing_bandwidth" <= 4);
      check "multi-code: the Cold inner contract declares no routing"
        (not (has (contract msys "maintenance@YokedSurface2D_d3_w4") "qubit_routing_bandwidth"));
      print_endline
        "local round tiles: one patch, yoked tiles, a moved check, the derived inner and outer contracts, \
         the shares and a multi-code file passed"
  | _ -> failwith "usage: local_round_tiles FIXTURE.qec"
