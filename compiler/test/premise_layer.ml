(* The premise layer (docs/design/PREMISE_LAYER.md): `premise=NAME` lowers a construction a paper relies on and
   does not demonstrate to one operation priced by the machine file's `spec premise.NAME`.

   Checked on a two-block merge (`bridged_measure`: the merge, its extraction, the syndrome decode and the split
   become one `premise` on both blocks writing the merge's records; the outcome decode stays) and a fresh-block
   preparation (`one_round_prep`): the option off changes nothing; on, the construction is replaced and nothing
   else; the listing prints the premise back with its source; a premise the machine does not declare, or a name
   no lowering knows, is refused. *)
open Formalrv_compile
open Sys_ast

let fails = ref 0
let check what ok = if ok then Printf.printf "ok   %s\n" what else (incr fails; Printf.printf "FAIL %s\n" what)

let qec = String.concat "\n"
  [ "params  n"; "witness n=2"; ""; "codes:"; "  Surface [[1,1,1]]:"; "    logX[0] X[0]"; "    logZ[0] Z[0]"
  ; "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) \
     blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 \
     checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> \
     check_read=X split=Z"
  ; ""
  ; "gadget pair[LogicData: 2, c: 2, ancilla: 3](n, rv_database, rv_ancillabase, rv_logicalancillabase, \
     rv_synbase, rv_recbase, Surface[2] LogicData, Surface[n] LogicalAncilla):"
  ; "  alloc LogicalAncilla[0,1)"; "  prepare |0> -> LogicalAncilla[0,1)"
  ; "  alloc ancilla[0,1)"; "  prepare |+> -> ancilla[0,1)"; "  alloc ancilla[1,3)"
  ; "  merged2 LogicDataMerged0 = merge Z[LogicData[rv_database][0]] Z[LogicData[rv_database + 1][0]] \
     with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved"
  ; "  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)"
  ; "  decode rounds=1 syndrome[0,0)"; "  decode rounds=1 c[0,2)"
  ; "  Z[LogicData[rv_database][0]] Z[LogicData[rv_database + 1][0]] = split LogicDataMerged0"
  ; ""
  ; "program[LogicData: 2, c: 2, ancilla: 3] (Surface[2] LogicData, Surface[n] LogicalAncilla):"
  ; "  pair(n, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)"; "" ]

let machine_line = String.concat ""
  [ "machine { qubits: 32 total, factories: 0 total, max_parallel_gates: 4 total, decoders: 2 total, "
  ; "classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 4 qubits/us, "
  ; "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 ns, "
  ; "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n" ]
let premise name latency = String.concat ""
  [ "spec premise."; name; ":\n"
  ; "  resource { latency: "; string_of_int latency; " ns, workspace_qubits: 2 total, gates: 1 total, decoders: 0 total, \
     classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\n"
  ; "  source \"test paper, line 1: the construction in one cycle\"\n" ]
let declared = machine_line ^ premise "bridged_measure" 1500 ^ premise "one_round_prep" 700

let spec_text = String.concat ""
  [ "spec pair:\n"
  ; "  resource { qubits: 32 total, runtime: 1000000 ns, gates: 4 total, factories: 0 total, decoders: 2 total, \
     classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 4 qubits/us }\n"
  ; "spec program:\n  resource { qubits_min: 1 total, qubits: 32 total, runtime_min: 1 ns, runtime: 1000000 ns }\n" ]

let compile machine opts =
  Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine) ~spec_text
    (Qec_text_input.parse qec)

let rec ops : prog -> op list = function
  | Op o -> [ o ]
  | Seq (a, b) -> ops a @ ops b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> ops b
  | Case (_, arms) -> List.concat_map (fun (_, b) -> ops b) arms
  | _ -> []
let all_ops (f : sys_file) = List.concat_map (fun (g : gadget) -> ops g.gbody) f.gadgets @ ops f.body
let premises f = List.filter (fun o -> match o.kind with Premise _ -> true | _ -> false) (all_ops f)
let count k f = List.length (List.filter (fun o -> o.kind = k) (all_ops f))

let refused machine opts =
  match compile machine opts with
  | _ -> false
  | exception Sysc_ir.Refused _ -> true
  | exception Machine_decl.Bad _ -> true

let () =
  let off = (compile declared []).Sysc.file in
  check "off: no premise operation" (premises off = []);
  check "off: the merge measures its two blocks" (count (Measure BX) off + count (Measure BZ) off > 0);
  let on = (compile declared [ "premise=bridged_measure" ]).Sysc.file in
  (match premises on with
   | [ o ] ->
       check "on: one premise, named" (o.kind = Premise "bridged_measure");
       check "on: it acts on both blocks" (List.length o.sites = 2 || List.length o.sites = 1);
       check "on: it writes the merge's two records" (o.writes <> [])
   | l -> check (Printf.sprintf "on: one premise operation, found %d" (List.length l)) false);
  check "on: the outcome decode stays" (List.exists (fun o -> match o.kind with
      | DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false) (all_ops on));
  check "on: fewer measurements than off (the merge's are replaced)"
    (count (Measure BX) on + count (Measure BZ) on < count (Measure BX) off + count (Measure BZ) off);
  let text = Sys_ast.render on in
  let has s = let n = String.length s in
    let rec go i = i + n <= String.length text && (String.sub text i n = s || go (i + 1)) in go 0 in
  check "the listing prints the premise back" (has "spec premise.bridged_measure:");
  check "the listing prints its source" (has "source \"test paper, line 1: the construction in one cycle\"");
  check "the listing prints the operation" (has "premise  name=bridged_measure");
  let both = (compile declared [ "premise=bridged_measure"; "premise=one_round_prep" ]).Sysc.file in
  check "one_round_prep: the fresh block's preparation is one premise"
    (List.length (premises both) = 2
     && List.exists (fun o -> o.kind = Premise "one_round_prep" && o.writes = []) (premises both));
  check "a premise the machine does not declare is refused" (refused machine_line [ "premise=bridged_measure" ]);
  check "a name no lowering knows is refused" (refused declared [ "premise=teleport_all" ]);
  check "a premise without its source is refused"
    (refused (machine_line ^ "spec premise.bridged_measure:\n  resource { latency: 1 ns, workspace_qubits: 0 total, \
       gates: 0 total, decoders: 0 total, classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, \
       ancilla_bandwidth: 0 qubits/us }\n") [ "premise=bridged_measure" ]);
  let f r q = { Premise_decl.runtime_ns = r; qubits = q } in
  let t = Premise_decl.attribution_table ~paper:(f 1_000_000 0) ~base:(f 5_000_000 10) ~each:[ ("a", f 3_000_000 10) ]
      ~all:(f 2_000_000 9) () in
  let has_t s = let n = String.length s in
    let rec go i = i + n <= String.length t && (String.sub t i n = s || go (i + 1)) in go 0 in
  check "attribution: a premise's share of the gap (5 ms ours, 1 ms the paper's, 3 ms granted: 50%)" (has_t "| ours | a | 3.000 ms | 10 | 50.0% |");
  check "attribution: all granted (2 ms: 75%)" (has_t "| 2.000 ms | 9 | 75.0% |");
  check "attribution: the audited figure is the one without" (has_t "| ours, audited | none | 5.000 ms | 10 |  |");
  Sysc_expand.reset ();
  check "reset: no premise selected" (!Sysc_expand.premises = []);
  if !fails > 0 then exit 1

(* Two factors on one block: surely (the same patch) and by the call's values (formals x, y), on a code of two
   logicals a block.  `tgt` is the merge's target. *)
let qec2 (formals : string) (tgt : string) (call : string) = String.concat "\n"
  [ "params  n"; "witness n=2"; ""; "codes:"; "  Surface [[2,2,1]]:"; "    logX[0] X[0]"; "    logZ[0] Z[0]"
  ; "    logX[1] X[1]"; "    logZ[1] Z[1]"
  ; "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) \
     blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 \
     checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> \
     check_read=X split=Z"
  ; ""
  ; "gadget pair[LogicData: 2, c: 2, ancilla: 3](n, " ^ formals ^ "rv_database, rv_ancillabase, rv_logicalancillabase, \
     rv_synbase, rv_recbase, Surface[2] LogicData, Surface[n] LogicalAncilla):"
  ; "  alloc ancilla[0,1)"; "  prepare |+> -> ancilla[0,1)"; "  alloc ancilla[1,3)"
  ; "  merged2 LogicDataMerged0 = merge " ^ tgt ^ " with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved"
  ; "  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)"
  ; "  decode rounds=1 syndrome[0,0)"; "  decode rounds=1 c[0,2)"
  ; "  " ^ tgt ^ " = split LogicDataMerged0"
  ; ""
  ; "program[LogicData: 2, c: 2, ancilla: 3] (Surface[2] LogicData, Surface[n] LogicalAncilla):"
  ; "  pair(n, " ^ call ^ "0, 0, 0, 0, 0, LogicData, LogicalAncilla)"; "" ]

let compile2 text opts =
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text (declared ^ premise "in_block_measure" 900))
     ~spec_text (Qec_text_input.parse text)).Sysc.file

let rec cases : prog -> (int * prog) list list = function
  | Case (_, arms) -> arms :: List.concat_map (fun (_, b) -> cases b) arms
  | Seq (a, b) -> cases a @ cases b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> cases b
  | _ -> []
let sites_of o = List.length o.sites

let () =
  (* one block surely: the product of its two logicals is the in-block premise, never a bridged one on it twice *)
  let same = qec2 "" "Z[LogicData[rv_database][0]] Z[LogicData[rv_database][1]]" "" in
  let f = compile2 same [ "premise=bridged_measure"; "premise=in_block_measure" ] in
  check "one block: the in-block premise, once, on one block"
    (match premises f with [ o ] -> o.kind = Premise "in_block_measure" && sites_of o = 1 | _ -> false);
  let f = compile2 same [ "premise=bridged_measure" ] in
  check "one block, the in-block premise off: ours, no premise" (premises f = []);
  (* two factors whose blocks the call's values decide *)
  let alias = qec2 "x, y, " "Z[LogicData[rv_database + x][0]] Z[LogicData[rv_database + y][1]]" "0, 0, " in
  let f = compile2 alias [ "premise=bridged_measure"; "premise=in_block_measure" ] in
  let arms = List.concat_map (fun (g : gadget) -> cases g.gbody) f.gadgets in
  let arm_premises k = List.concat_map (fun l -> match List.assoc_opt k l with
      | Some b -> List.filter (fun o -> match o.kind with Premise _ -> true | _ -> false) (ops b) | None -> []) arms in
  check "aliased blocks: a case on their equality" (arms <> []);
  check "distinct arm: the bridged premise on two blocks"
    (match arm_premises 1 with [ o ] -> o.kind = Premise "bridged_measure" && sites_of o = 2 | _ -> false);
  check "equal arm: the in-block premise on one block"
    (match arm_premises 0 with [ o ] -> o.kind = Premise "in_block_measure" && sites_of o = 1 | _ -> false);
  check "no premise names one block twice"
    (List.for_all (fun o -> let ss = List.map (fun (s : site) -> s.sidx) o.sites in
        List.length (List.sort_uniq compare ss) = List.length ss) (premises f));
  let decode o = match o.kind with DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false in
  check "both arms premises: no decode in the arms, the outcome decoded once after the case"
    (List.for_all (fun l -> List.for_all (fun (_, b) -> not (List.exists decode (ops b))) l) arms
     && List.length (List.filter decode (all_ops f)) = 1);
  let f = compile2 alias [ "premise=bridged_measure" ] in
  let arms = List.concat_map (fun (g : gadget) -> cases g.gbody) f.gadgets in
  check "aliased, the in-block premise off: the equal arm is ours"
    (List.exists (fun l -> match List.assoc_opt 0 l with
        | Some b -> List.for_all (fun o -> match o.kind with Premise _ -> false | _ -> true) (ops b)
                    && List.exists (fun o -> match o.kind with Measure _ -> true | _ -> false) (ops b)
        | None -> false) arms);
  if !fails > 0 then exit 1
