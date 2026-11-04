(* A destructive logical readout reads the whole block (Sysc_expand.expand_measure, owner decision
   2026-11-04; docs/design/STIM_LER_EXPORT.md, "What to simulate").

   The program merges Z of a data block with Z of a |+> logical ancilla, splits, reads the ancilla's
   X logical and applies Z to the data block on the outcome, on the d = 3 rotated surface code. Reading
   only the logical's three qubits left one readout error undetectable (Stim's shortest graph-like error
   of the X-basis experiment was that one measurement); with all nine read, the checks of the readout's
   type are rebuilt from the data. Checked: the readout measures every qubit of the ancilla block in X,
   the declared band gets the logical's support in order, the other six go to an invented band, and
   C2 accepts the listing. *)
open Formalrv_compile

let check label ok = if not ok then (Printf.printf "FAIL logical readout: %s\n" label; exit 1)

let d = 3
let code = Code.rotated_surface d
let row (o : Code.oper) =
  String.concat "" (List.map (fun (i, p) -> Printf.sprintf "%s[%d]" (Code.pauli_pretty p) i) o.Code.sites)
let qec = String.concat "\n" (
  [ "params  a"; "witness a=0"; ""; "codes:"; Printf.sprintf "  Surface [[%d,1,%d]]:" (d * d) d ]
  @ List.map (fun o -> "    stab    " ^ row o) code.Code.stabs
  @ [ "    logX[0] " ^ row (List.hd code.Code.log_x); "    logZ[0] " ^ row (List.hd code.Code.log_z);
      "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) \
       n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) \
       check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z"; "";
      "program[LogicData: 2, c: 200, ancilla: 300] (Surface[2] LogicData, Surface[1] LogicalAncilla):";
      "  alloc LogicalAncilla[0,1)"; "  prepare |+> -> LogicalAncilla[0,1)";
      "  alloc ancilla[0,1)"; "  prepare |+> -> ancilla[0,1)"; "  alloc ancilla[1,7)";
      "  merged2 LogicDataMerged0 = merge Z[LogicData[a][0]] Z[LogicalAncilla[0][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved";
      "  extract LogicDataMerged0[0][0] rounds=3 using ancilla[7,55) -> syndrome[0,48)";
      "  decode rounds=3 syndrome[0,48)"; "  decode rounds=3 c[0,6)";
      "  Z[LogicData[a][0]] Z[LogicalAncilla[0][0]] = split LogicDataMerged0";
      "  measure X[LogicalAncilla[0][0]] -> c[6,9)"; "  decode rounds=1 c[6,9)";
      "  frame on c[6,9) Z[LogicData[a][0]]"; "" ])

let machine = Sysc_machine.of_text
    ("machine { qubits: 100000 total, factories: 1 total, max_parallel_gates: 100000 total, decoders: 64 total, \
      classical_data_bandwidth: 100000 bits/us, qubit_routing_bandwidth: 100000 qubits/us, ancilla_bandwidth: 10000 qubits/us, \
      gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, route_latency_ns: 100 ns, \
      decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, pauli_frame_update_ns: 25 ns }\n")
let spec_text = "spec program:\n  resource { qubits_min: 1 total, qubits: 100000 total, runtime_min: 1 ns, runtime: 100000000000 ns }\n"

let rec ops : Sys_ast.prog -> Sys_ast.op list = function
  | Sys_ast.Skip | Sys_ast.Call _ -> []
  | Sys_ast.Op o -> [ o ]
  | Sys_ast.Seq (a, b) -> ops a @ ops b
  | Sys_ast.ForRange (_, _, _, _, b) | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> ops b
  | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> ops b) arms

let () =
  let out = Sysc.compile ~maintain:false ~keep_ir:false ~opts:[] ~machine ~spec_text (Qec_text_input.parse qec) in
  (* X measurements of the logical-ancilla block outside the merge's check qubits: the readout *)
  let body = ops out.Sysc.file.Sys_ast.body in
  let readout = List.filter (fun (o : Sys_ast.op) ->
      o.Sys_ast.kind = Sys_ast.Measure Sys_ast.BX
      && List.exists (fun (s : Sys_ast.site) -> s.Sys_ast.sreg = Sys_ast.RAncPatch || s.Sys_ast.sreg = Sys_ast.RAnc) o.Sys_ast.sites
      && List.for_all (fun (b : Sys_ast.rec_band) -> b.Sys_ast.rreg <> Sys_ast.CSyn) o.Sys_ast.writes) body in
  let into_band = List.filter (fun (o : Sys_ast.op) -> List.exists (fun (b : Sys_ast.rec_band) ->
      match Gexpr.fold b.Sys_ast.rbase with Gexpr.Lit i -> i >= 6 && i < 9 | _ -> false) o.Sys_ast.writes) readout in
  check (Printf.sprintf "the declared band gets the logical's three qubits (%d)" (List.length into_band)) (List.length into_band = d);
  check (Printf.sprintf "every qubit of the ancilla block is read in X (%d readout measurements)" (List.length readout))
    (List.length readout >= d * d);
  check "C2 accepts the listing" (List.exists (fun l -> String.length l > 12 && String.sub l 0 12 = "C2 templates") out.Sysc.report);
  print_endline (Printf.sprintf "logical readout: the d = %d ancilla block is read whole (%d measurements, %d into the declared band)"
                   d (List.length readout) (List.length into_band))
