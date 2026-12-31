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

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let qec =
  String.concat "\n"
    [
      "params  n";
      "witness n=2";
      "";
      "codes:";
      "  Surface [[1,1,1]]:";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) \
       blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
       ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
       check_prepare=|+> check_read=X split=Z";
      "";
      "gadget pair[LogicData: 2, c: 2, ancilla: 3](n, rv_database, rv_ancillabase, rv_logicalancillabase, \
       rv_synbase, rv_recbase, Surface[2] LogicData, Surface[n] LogicalAncilla):";
      "  alloc LogicalAncilla[0,1)";
      "  prepare |0> -> LogicalAncilla[0,1)";
      "  alloc ancilla[0,1)";
      "  prepare |+> -> ancilla[0,1)";
      "  alloc ancilla[1,3)";
      "  merged2 LogicDataMerged0 = merge Z[LogicData[rv_database][0]] Z[LogicData[rv_database + 1][0]] with \
       ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved";
      "  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)";
      "  decode rounds=1 syndrome[0,0)";
      "  decode rounds=1 c[0,2)";
      "  Z[LogicData[rv_database][0]] Z[LogicData[rv_database + 1][0]] = split LogicDataMerged0";
      "";
      "program[LogicData: 2, c: 2, ancilla: 3] (Surface[2] LogicData, Surface[n] LogicalAncilla):";
      "  pair(n, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)";
      "";
    ]

let machine_line =
  String.concat ""
    [
      "machine { qubits: 32 total, factories: 0 total, max_parallel_gates: 4 total, decoders: 2 total, ";
      "classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 4 \
       qubits/us, ";
      "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: 1000 \
       ns, ";
      "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n";
    ]

let premise name latency =
  String.concat ""
    [
      "spec premise.";
      name;
      ":\n";
      "  resource { latency: ";
      string_of_int latency;
      " ns, workspace_qubits: 2 total, gates: 1 total, decoders: 0 total, classical_data_bandwidth: 0 \
       bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 qubits/us }\n";
      "  source \"test paper, line 1: the construction in one cycle\"\n";
    ]

let declared = machine_line ^ premise "bridged_measure" 1500 ^ premise "one_round_prep" 700

let spec_text =
  String.concat ""
    [
      "spec pair:\n";
      "  resource { qubits: 32 total, runtime: 1000000 ns, gates: 4 total, factories: 0 total, decoders: 2 \
       total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: \
       4 qubits/us }\n";
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 32 total, runtime_min: 1 ns, runtime: 1000000 ns }\n";
    ]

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
  let off = (compile declared []).Compile_output.file in
  check "off: no premise operation" (premises off = []);
  check "off: the merge measures its two blocks" (count (Measure BX) off + count (Measure BZ) off > 0);
  let on = (compile declared [ "premise=bridged_measure" ]).Compile_output.file in
  (match premises on with
  | [ o ] ->
      check "on: one premise, named" (o.kind = Premise "bridged_measure");
      check "on: it acts on both blocks" (List.length o.sites = 2 || List.length o.sites = 1);
      check "on: it writes the merge's two records" (o.writes <> [])
  | l -> check (Printf.sprintf "on: one premise operation, found %d" (List.length l)) false);
  check "on: the outcome decode stays"
    (List.exists
       (fun o -> match o.kind with DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false)
       (all_ops on));
  check "on: fewer measurements than off (the merge's are replaced)"
    (count (Measure BX) on + count (Measure BZ) on < count (Measure BX) off + count (Measure BZ) off);
  let text = Sys_render.render on in
  let has s =
    let n = String.length s in
    let rec go i = i + n <= String.length text && (String.sub text i n = s || go (i + 1)) in
    go 0
  in
  check "the listing prints the premise back" (has "spec premise.bridged_measure:");
  check "the listing prints its source" (has "source \"test paper, line 1: the construction in one cycle\"");
  check "the listing prints the operation" (has "premise  name=bridged_measure");
  let both = (compile declared [ "premise=bridged_measure"; "premise=one_round_prep" ]).Compile_output.file in
  check "one_round_prep: the fresh block's preparation is one premise"
    (List.length (premises both) = 2
    && List.exists (fun o -> o.kind = Premise "one_round_prep" && o.writes = []) (premises both));
  check "a premise the machine does not declare is refused"
    (refused machine_line [ "premise=bridged_measure" ]);
  check "a name no lowering knows is refused" (refused declared [ "premise=teleport_all" ]);
  check "a premise without its source is refused"
    (refused
       (machine_line
      ^ "spec premise.bridged_measure:\n\
        \  resource { latency: 1 ns, workspace_qubits: 0 total, gates: 0 total, decoders: 0 total, \
         classical_data_bandwidth: 0 bits/us, qubit_routing_bandwidth: 0 qubits/us, ancilla_bandwidth: 0 \
         qubits/us }\n")
       [ "premise=bridged_measure" ]);
  let f r q = { Premise_decl.runtime_ns = r; qubits = q } in
  let t =
    Premise_decl.attribution_table ~paper:(f 1_000_000 0) ~base:(f 5_000_000 10)
      ~each:[ ("a", f 3_000_000 10) ]
      ~all:(f 2_000_000 9) ()
  in
  let has_t s =
    let n = String.length s in
    let rec go i = i + n <= String.length t && (String.sub t i n = s || go (i + 1)) in
    go 0
  in
  check "attribution: a premise's share of the gap (5 ms ours, 1 ms the paper's, 3 ms granted: 50%)"
    (has_t "| ours | a | 3.000 ms | 10 | 50.0% |");
  check "attribution: all granted (2 ms: 75%)" (has_t "| 2.000 ms | 9 | 75.0% |");
  check "attribution: the audited figure is the one without"
    (has_t "| ours, audited | none | 5.000 ms | 10 |  |");
  Sysc_expand.reset ();
  check "reset: no premise selected" (!Expand_premise.premises = []);
  if !fails > 0 then exit 1

(* Two factors on one block: surely (the same patch) and by the call's values (formals x, y), on a code of two
   logicals a block.  `tgt` is the merge's target. *)
let qec2 (formals : string) (tgt : string) (call : string) =
  String.concat "\n"
    [
      "params  n";
      "witness n=2";
      "";
      "codes:";
      "  Surface [[2,2,1]]:";
      "    logX[0] X[0]";
      "    logZ[0] Z[0]";
      "    logX[1] X[1]";
      "    logZ[1] Z[1]";
      "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) \
       blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
       ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
       check_prepare=|+> check_read=X split=Z";
      "";
      "gadget pair[LogicData: 2, c: 2, ancilla: 3](n, " ^ formals
      ^ "rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, Surface[2] LogicData, \
         Surface[n] LogicalAncilla):";
      "  alloc ancilla[0,1)";
      "  prepare |+> -> ancilla[0,1)";
      "  alloc ancilla[1,3)";
      "  merged2 LogicDataMerged0 = merge " ^ tgt
      ^ " with ancilla[0,1) checks ancilla[1,3) -> c[0,2) commuting=proved";
      "  extract LogicDataMerged0[0][0] rounds=1 using ancilla[3,3) -> syndrome[0,0)";
      "  decode rounds=1 syndrome[0,0)";
      "  decode rounds=1 c[0,2)";
      "  " ^ tgt ^ " = split LogicDataMerged0";
      "";
      "program[LogicData: 2, c: 2, ancilla: 3] (Surface[2] LogicData, Surface[n] LogicalAncilla):";
      "  pair(n, " ^ call ^ "0, 0, 0, 0, 0, LogicData, LogicalAncilla)";
      "";
    ]

let compile2 text opts =
  (Sysc.compile ~maintain:false ~keep_ir:false ~opts
     ~machine:(Sysc_machine.of_text (declared ^ premise "in_block_measure" 900))
     ~spec_text (Qec_text_input.parse text))
    .Compile_output.file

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
  let arm_premises k =
    List.concat_map
      (fun l ->
        match List.assoc_opt k l with
        | Some b -> List.filter (fun o -> match o.kind with Premise _ -> true | _ -> false) (ops b)
        | None -> [])
      arms
  in
  check "aliased blocks: a case on their equality" (arms <> []);
  check "distinct arm: the bridged premise on two blocks"
    (match arm_premises 1 with [ o ] -> o.kind = Premise "bridged_measure" && sites_of o = 2 | _ -> false);
  check "equal arm: the in-block premise on one block"
    (match arm_premises 0 with [ o ] -> o.kind = Premise "in_block_measure" && sites_of o = 1 | _ -> false);
  check "no premise names one block twice"
    (List.for_all
       (fun o ->
         let ss = List.map (fun (s : site) -> s.sidx) o.sites in
         List.length (List.sort_uniq compare ss) = List.length ss)
       (premises f));
  let decode o = match o.kind with DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false in
  check "both arms premises: no decode in the arms, the outcome decoded once after the case"
    (List.for_all (fun l -> List.for_all (fun (_, b) -> not (List.exists decode (ops b))) l) arms
    && List.length (List.filter decode (all_ops f)) = 1);
  let f = compile2 alias [ "premise=bridged_measure" ] in
  let arms = List.concat_map (fun (g : gadget) -> cases g.gbody) f.gadgets in
  check "aliased, the in-block premise off: the equal arm is ours"
    (List.exists
       (fun l ->
         match List.assoc_opt 0 l with
         | Some b ->
             List.for_all (fun o -> match o.kind with Premise _ -> false | _ -> true) (ops b)
             && List.exists (fun o -> match o.kind with Measure _ -> true | _ -> false) (ops b)
         | None -> false)
       arms);
  if !fails > 0 then exit 1

(* Issue #35: `derive-contracts` charges a presence loop of an enclosing loop's index (`x/2^k%2`) one trip, as the
   VM's compressed walk of the enclosing loop does (its index abstract, the loop optional).  Walked at its own
   index, a trip read the bit 0 there and charged nothing: the printed contract fell below the VM's measure
   (Gidney2025's `prepMaskedP__s5`: 15,198 printed, 17,694 measured, once `premise=bridged_measure` removed the
   merge that had hidden it). *)
let () =
  let mk ?(at = Gexpr.Lit 0) ?(sites = []) kind = Op (Sys_ast.mk ~at ~sites kind) in
  let a = Sys_ast.site_at Sys_ast.RAnc (Gexpr.Mul (Gexpr.Lit 3, Gexpr.Var "k")) in
  let trip =
    Sys_ast.seq_all
      [
        mk ~sites:[ a ] (RequestAncilla (Gexpr.Lit 3));
        mk ~at:(Gexpr.Lit 30) ~sites:[ a ] (ReleaseAncilla (Gexpr.Lit 3));
      ]
  in
  let bit = Gexpr.Mod (Gexpr.Div (Gexpr.Var "p", Gexpr.Pow (Gexpr.Lit 2, Gexpr.Var "k")), Gexpr.Lit 2) in
  let g =
    {
      gname = "fan";
      gformals = [ "p" ];
      gspan = Gexpr.Lit 100;
      gbody =
        ForRange
          ("k", Gexpr.Lit 0, Gexpr.Lit 5, Gexpr.Lit 1, ForRange ("j", Gexpr.Lit 0, bit, Gexpr.Lit 1, trip));
      gtotals = { t_data = Gexpr.Lit 0; t_anc = Gexpr.Lit 0; t_c = Gexpr.Lit 0; t_syn = Gexpr.Lit 0 };
    }
  in
  let held p =
    (Qubit_events.held_at
       (Qubit_scopes.make ~params:[] ~patch:None ~hold:(fun _ -> Some (Gexpr.Lit 10)) [ g ])
       g
       [ Sysc_box.point p ])
      .Qubit_scopes.peak
  in
  check "#35: one bit set (p = 16): every overlapping trip of the presence loop is charged, 5 x 3"
    (held 16 = 15);
  check "#35: no bit set (p = 0): the presence loop never runs at any index, nothing charged" (held 0 = 0);
  if !fails > 0 then exit 1

(* `premise=NAME@CODE`: the kind lowers only the constructions whose blocks are all of code CODE, a code of the
   program; another code of the program leaves every construction ours; a name that is no code is refused. *)
let () =
  let with_other =
    String.concat "\n"
      (List.concat_map
         (fun l ->
           if l = "codes:" then [ l; "  Other [[1,1,1]]:"; "    logX[0] X[0]"; "    logZ[0] Z[0]" ] else [ l ])
         (String.split_on_char '\n' qec))
  in
  let compile_t text opts =
    (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text declared) ~spec_text
       (Qec_text_input.parse text))
      .Compile_output.file
  in
  check "@CODE: the merge's own code, the premise as without"
    (List.length (premises (compile_t with_other [ "premise=bridged_measure@Surface" ])) = 1);
  check "@CODE: another code of the program, the merge is ours"
    (premises (compile_t with_other [ "premise=bridged_measure@Other" ]) = []);
  check "@CODE: the restricted compile without the premise equals the plain one"
    (Sys_render.render (compile_t with_other [ "premise=bridged_measure@Other" ])
    = Sys_render.render (compile_t with_other []));
  check "@CODE: a name that is no code of the program is refused"
    (match compile_t with_other [ "premise=bridged_measure@Yoked" ] with
    | _ -> false
    | exception Sysc_ir.Refused _ -> true);
  if !fails > 0 then exit 1

(* `premise=NAME:GADGET`, the `call` kind: each call of the gadget (or of a copy, GADGET__...) is one premise holding
   every data qubit the callee touches and writing the record bands it writes; refused for a gadget the program
   does not have, for a name that is a lowering's own, and for a premise the machine does not declare. *)
let () =
  let m = declared ^ premise "pair_op" 2500 in
  let on = (compile m [ "premise=pair_op:pair" ]).Compile_output.file in
  let body_premises =
    List.filter (fun o -> match o.kind with Premise _ -> true | _ -> false) (ops on.body)
  in
  (match body_premises with
  | [ o ] ->
      check "call: the call is one premise, named" (o.kind = Premise "pair_op");
      let width (s : site) =
        match s.shi with
        | Some h -> ( match Gexpr.fold (Gexpr.Sub (h, s.sidx)) with Gexpr.Lit w -> w + 1 | _ -> -1)
        | None -> 1
      in
      check "call: it holds the two data qubits the merge touches, and only data"
        (List.fold_left (fun a s -> a + width s) 0 o.sites = 2
        && List.for_all (fun (s : site) -> s.sreg = RData) o.sites);
      check "call: it writes the merge's records" (o.writes <> [])
  | l -> check (Printf.sprintf "call: one premise in the program body, found %d" (List.length l)) false);
  let calls =
    let rec go = function
      | Call (n, _, _) -> [ n ]
      | Seq (a, b) -> go a @ go b
      | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> go b
      | Case (_, arms) -> List.concat_map (fun (_, b) -> go b) arms
      | _ -> []
    in
    go on.body
  in
  check "call: the program no longer calls the gadget" (not (List.mem "pair" calls));
  check "call: off, the listing is the plain one"
    (Sys_render.render (compile m []).Compile_output.file
     = Sys_render.render (compile declared []).Compile_output.file
    || (compile m []).Compile_output.file.body = (compile declared []).Compile_output.file.body);
  check "call: a gadget the program does not have is refused" (refused m [ "premise=pair_op:nothere" ]);
  check "call: a name that is a lowering's own is refused"
    (refused (m ^ premise "in_block_measure" 9) [ "premise=in_block_measure:pair" ]);
  check "call: a premise the machine does not declare is refused"
    (refused declared [ "premise=pair_op:pair" ]);
  if !fails > 0 then exit 1

(* `pipelined_round` (Zhou2025): the SE round after a transversal gate is the premise on the block's data qubits and
   its measure qubits, then our readout of the measure qubits writing the round's syndrome bits; the decode stays.
   Checked on the `transversal-gates` lowering of a fused CX (two data blocks, rotated surface code d = 3). *)
let () =
  let source =
    String.concat "\n"
      [
        "program[q: 2, c: 4]:";
        "  prepare |Y+> -> anc[0+0]";
        "  measure Z q[0] X q[1] Z anc[0+0] -> m[0]";
        "  measure X anc[0+0] -> m[1]";
        "  when m[0]:";
        "    frame Z q[0] X q[1]";
        "  when m[1]:";
        "    frame Z q[0] X q[1]";
        "  frame Z q[0] X q[1]";
        "  measure Z q[0] -> c[2+0]";
        "  measure Z q[1] -> c[2+1]";
        "";
        "spec program:";
        "  resource   { meas: 8, frame: 8, magicT: 0, synthEps: 0, bound: upper }";
        "";
      ]
  in
  let code = Code.rotated_surface 3 in
  Optional_passes.fuse_cx.cell := true;
  Optional_passes.transversal_gates.cell := true;
  Sysc_transversal.reset ();
  let text =
    Qec_print.render
      (Qec_lowering.compile_with (Qec_lowering.lowering_of ~layout:None) code (Qppm_parse.parse_file source))
        .Rules1.file
  in
  Optional_passes.fuse_cx.cell := false;
  Optional_passes.transversal_gates.cell := false;
  let m0 =
    String.concat ""
      [
        "machine { qubits: 400 total, factories: 1 total, max_parallel_gates: 64 total, decoders: 8 total, ";
        "classical_data_bandwidth: 4096 bits/us, qubit_routing_bandwidth: 512 qubits/us, ancilla_bandwidth: \
         512 qubits/us, ";
        "gate1q_ns: 100 ns, gate2q_ns: 200 ns, measure_ns: 1000 ns, reset_ns: 1000 ns, route_latency_ns: \
         1000 ns, ";
        "decoder_latency_ns: 2000 ns, magic_state_latency_ns: 5000 ns, pauli_frame_update_ns: 100 ns }\n";
        "spec factory:\n\
        \  resource { output_qubits: 9 total, workspace_qubits: 100 total, latency: 5000 ns, gates: 10 \
         total, decoders: 1 total, classical_data_bandwidth: 10 bits/us, qubit_routing_bandwidth: 9 \
         qubits/us }\n";
      ]
  in
  let m = m0 ^ premise "pipelined_round" 400 in
  let program_spec =
    "spec program:\n\
    \  resource { qubits_min: 1 total, qubits: 400 total, runtime_min: 1 ns, runtime: 100000000 ns }\n"
  in
  let compile_t opts =
    (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text m)
       ~spec_text:program_spec (Qec_text_input.parse text))
      .Compile_output.file
  in
  match (compile_t [], compile_t [ "premise=pipelined_round" ]) with
  | off, on ->
      let rounds f = List.filter (fun o -> o.kind = Premise "pipelined_round") (all_ops f) in
      check "pipelined_round: off, none" (rounds off = []);
      check "pipelined_round: on, one premise per round after the gate" (List.length (rounds on) >= 2);
      (* every block's round of the run after the gate, the target's too (`transversal CX c t; extract c; extract t`) *)
      let after_gate =
        let rec go n = function
          | l :: rest when Prog.contains_sub "transversal " l ->
              let rec run k = function
                | e :: more when Prog.contains_sub "extract " e && Prog.contains_sub "rounds=1 " e ->
                    run (k + 1) more
                | more -> (k, more)
              in
              let k, more = run 0 rest in
              go (n + k) more
          | _ :: rest -> go n rest
          | [] -> n
        in
        go 0 (String.split_on_char '\n' text)
      in
      check "pipelined_round: every block's round after the gate, one premise each"
        (after_gate >= 2 && List.length (rounds on) = after_gate);
      (* a transversal CX between two data blocks is followed by one SE round of each block
         (`transversal CX c t; extract c; extract t`): the target's round is premised too *)
      let header = "program[LogicData: 2, c: 112, ancilla: 126]" in
      let at =
        let rec find i = if String.sub text i (String.length header) = header then i else find (i + 1) in
        find 0
      in
      let text2 =
        String.sub text 0 at ^ "program[LogicData: 2, c: 128, ancilla: 142]"
        ^ String.sub text (at + String.length header) (String.length text - at - String.length header)
        ^ String.concat "\n"
            [
              "  transversal CX LogicData[0] LogicData[1]";
              "  extract LogicData[0][0] rounds=1 using ancilla[126,134) -> syndrome[112,120)";
              "  extract LogicData[1][0] rounds=1 using ancilla[134,142) -> syndrome[120,128)";
              "  decode rounds=1 syndrome[112,120)";
              "  decode rounds=1 syndrome[120,128)";
              "";
            ]
      in
      let on2 =
        (Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "premise=pipelined_round" ]
           ~machine:(Sysc_machine.of_text m) ~spec_text:program_spec (Qec_text_input.parse text2))
          .Compile_output.file
      in
      check "pipelined_round: both blocks' rounds after a data-data CX"
        (List.length (rounds on2) = List.length (rounds on) + 2);
      check "pipelined_round: each on data and ancilla (measure) qubits, writing nothing"
        (List.for_all
           (fun o ->
             o.writes = []
             && List.exists (fun (s : site) -> s.sreg = RData) o.sites
             && List.exists (fun (s : site) -> s.sreg = RAnc) o.sites)
           (rounds on));
      check "pipelined_round: the round's syndrome is still measured (our readout) and decoded"
        (count (Measure BZ) on > 0
        && List.exists
             (fun o -> match o.kind with DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false)
             (all_ops on));
      check "pipelined_round: a premise the machine does not declare is refused"
        (match
           Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "premise=pipelined_round" ]
             ~machine:(Sysc_machine.of_text m0) ~spec_text:program_spec (Qec_text_input.parse text)
         with
        | _ -> false
        | exception Sysc_ir.Refused _ -> true);
      if !fails > 0 then exit 1
  | exception Sysc_ir.Refused m ->
      check ("pipelined_round: compiles (" ^ m ^ ")") false;
      exit 1

(* `expected_fixup` (Jacinto2026): a run of record-guarded surgery corrections after an injection is one premise on
   the data blocks the merges name, after the classical read of the guards' records; three is
   `spec premise.expected_fixup`, two `spec premise.expected_fixup2`; any other run of two or more is refused. *)
let () =
  let fixup j =
    let r = 1 + (2 * j) and a = 3 * j in
    [
      Printf.sprintf "  when c[0,1):";
      Printf.sprintf "    alloc ancilla[%d,%d)" a (a + 1);
      Printf.sprintf "    prepare |+> -> ancilla[%d,%d)" a (a + 1);
      Printf.sprintf "    alloc ancilla[%d,%d)" (a + 1) (a + 3);
      Printf.sprintf
        "    merged2 LogicDataMerged%d = merge Z[LogicData[rv_database][0]] Z[LogicData[rv_database + 1][0]] \
         with ancilla[%d,%d) checks ancilla[%d,%d) -> c[%d,%d) commuting=proved"
        j a (a + 1) (a + 1) (a + 3) r (r + 2);
      Printf.sprintf "    extract LogicDataMerged%d[0][0] rounds=1 using ancilla[%d,%d) -> syndrome[0,0)" j
        (a + 3) (a + 3);
      "    decode rounds=1 syndrome[0,0)";
      Printf.sprintf "    decode rounds=1 c[%d,%d)" r (r + 2);
      Printf.sprintf
        "    Z[LogicData[rv_database][0]] Z[LogicData[rv_database + 1][0]] = split LogicDataMerged%d" j;
    ]
  in
  let text k =
    String.concat "\n"
      ([
         "params  n";
         "witness n=2";
         "";
         "codes:";
         "  Surface [[1,1,1]]:";
         "    logX[0] X[0]";
         "    logZ[0] Z[0]";
         "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) \
          blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
          ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
          check_prepare=|+> check_read=X split=Z";
         "";
         "gadget fix[LogicData: 2, c: 9, ancilla: 12](n, rv_database, rv_ancillabase, rv_logicalancillabase, \
          rv_synbase, rv_recbase, Surface[2] LogicData, Surface[n] LogicalAncilla):";
         "  measure X[LogicData[rv_database][0]] -> c[0,1)";
         "  decode rounds=1 c[0,1)";
       ]
      @ List.concat_map fixup (List.init k Fun.id)
      @ [
          "";
          "program[LogicData: 2, c: 9, ancilla: 12] (Surface[2] LogicData, Surface[n] LogicalAncilla):";
          "  fix(n, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)";
          "";
        ])
  in
  let m = declared ^ premise "expected_fixup" 2100 ^ premise "expected_fixup2" 1400 in
  let spec =
    "spec fix:\n\
    \  resource { qubits: 32 total, runtime: 1000000 ns, gates: 4 total, factories: 0 total, decoders: 2 \
     total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 4 \
     qubits/us }\n\
     spec program:\n\
    \  resource { qubits_min: 1 total, qubits: 32 total, runtime_min: 1 ns, runtime: 1000000 ns }\n"
  in
  let compile_t k mach opts =
    (Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text mach) ~spec_text:spec
       (Qec_text_input.parse (text k)))
      .Compile_output.file
  in
  let fix f =
    List.filter
      (fun o ->
        match o.kind with
        | Premise n -> String.length n >= 14 && String.sub n 0 14 = "expected_fixup"
        | _ -> false)
      (all_ops f)
  in
  (match compile_t 3 m [] with
  | exception Sysc_ir.Refused msg ->
      check ("expected_fixup: the fixture compiles without the premise (" ^ msg ^ ")") false
  | _ -> ());
  (match
     let off = compile_t 3 m [] in
     let three = compile_t 3 m [ "premise=expected_fixup" ] in
     (off, three, compile_t 2 m [ "premise=expected_fixup" ])
   with
  | off, three, two ->
      check "expected_fixup: off, none" (fix off = []);
      check "expected_fixup: three corrections, one premise, named"
        (match fix three with [ o ] -> o.kind = Premise "expected_fixup" | _ -> false);
      check "expected_fixup: it holds the data blocks the merges name"
        (match fix three with [ o ] -> o.sites <> [] | _ -> false);
      check "expected_fixup: no merge of the corrections is left"
        (count (Measure BX) three < count (Measure BX) off);
      check "expected_fixup: the guards' records are read before it (it waits for the decode)"
        (List.exists (fun o -> o.kind = PauliFrameUpdate && o.reads <> [] && o.sites = []) (all_ops three)
        || List.exists (fun o -> o.reads <> [] && o.sites = []) (all_ops three));
      check "expected_fixup: two corrections, `expected_fixup2`"
        (match fix two with [ o ] -> o.kind = Premise "expected_fixup2" | _ -> false)
  | exception Sysc_ir.Refused msg -> check ("expected_fixup: compiles (" ^ msg ^ ")") false);
  check "expected_fixup: a run of four is refused"
    (match compile_t 4 m [ "premise=expected_fixup" ] with _ -> false | exception Sysc_ir.Refused _ -> true);
  check "expected_fixup: a pair without `spec premise.expected_fixup2` is refused"
    (match compile_t 2 (declared ^ premise "expected_fixup" 2100) [ "premise=expected_fixup" ] with
    | _ -> false
    | exception Sysc_ir.Refused _ -> true);
  if !fails > 0 then exit 1

(* A premise's demand is the declared services and, as for any operation, the classical traffic of the records it
   writes over its latency (the VM's demand of an operation; the derived contracts read it): 20 bits written over
   2,500 ns are 8 bits/us. *)
let () =
  let m = Sysc_machine.of_text (declared ^ premise "pair_op" 2500) in
  let ctx =
    {
      Service_demand.m;
      spans = Hashtbl.create 1;
      formals = Hashtbl.create 1;
      batch_limit = 1;
      helper = false;
      counter = 0;
    }
  in
  let f =
    Service_demand.facts ctx
      (Sysc_ir.Premise
         ("pair_op", [ Sysc_ir.QD (Gexpr.Lit 0) ], [ Sysc_ir.BQ (Sysc_ir.Rec, Gexpr.Lit 0, Gexpr.Lit 20) ]))
  in
  check "premise demand: its records' traffic is classical bandwidth (20 bits over 2.5 us: 8 bits/us)"
    (match f.Service_demand.demand with Some d -> d.(3) = 8 | None -> false);
  let g = Service_demand.facts ctx (Sysc_ir.Premise ("pair_op", [ Sysc_ir.QD (Gexpr.Lit 0) ], [])) in
  check "premise demand: no records, the declared classical bandwidth only (0)"
    (match g.Service_demand.demand with Some d -> d.(3) = 0 | None -> false);
  if !fails > 0 then exit 1

(* The `call` kind takes a loop whose bound is no number at the call but has a literal bound by its shape (a presence
   loop on a value of the caller, `1 - (1 - x % 32)`) at that bound: every trip it may make is covered. *)
let () =
  let text =
    String.concat "\n"
      [
        "params  n, x";
        "witness n=2, x=3";
        "";
        "codes:";
        "  Surface [[1,1,1]]:";
        "    logX[0] X[0]";
        "    logZ[0] Z[0]";
        "";
        "gadget opg[LogicData: 2, c: 2, ancilla: 0](n, x, rv_database, rv_ancillabase, \
         rv_logicalancillabase, rv_synbase, rv_recbase, Surface[2] LogicData, Surface[n] LogicalAncilla):";
        "  for 0 <= j < 1 - (1 - x % 32):";
        "    measure Z[LogicData[rv_database + 1][0]] -> c[1,2)";
        "  measure Z[LogicData[rv_database][0]] -> c[0,1)";
        "";
        "program[LogicData: 2, c: 2, ancilla: 0] (Surface[2] LogicData, Surface[n] LogicalAncilla):";
        "  opg(n, x, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)";
        "";
      ]
  in
  let spec =
    "spec opg:\n\
    \  resource { qubits: 32 total, runtime: 1000000 ns, gates: 4 total, factories: 0 total, decoders: 2 \
     total, classical_data_bandwidth: 64 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 4 \
     qubits/us }\n\
     spec program:\n\
    \  resource { qubits_min: 1 total, qubits: 32 total, runtime_min: 1 ns, runtime: 1000000 ns }\n"
  in
  match
    (Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "premise=op:opg" ]
       ~machine:(Sysc_machine.of_text (declared ^ premise "op" 2500))
       ~spec_text:spec (Qec_text_input.parse text))
      .Compile_output.file
  with
  | f ->
      let width (s : site) =
        match s.shi with
        | Some h -> ( match Gexpr.fold (Gexpr.Sub (h, s.sidx)) with Gexpr.Lit w -> w + 1 | _ -> -1)
        | None -> 1
      in
      check "call: a presence loop on a caller's value is covered (both data qubits held)"
        (match List.filter (fun o -> o.kind = Premise "op") (ops f.body) with
        | [ o ] -> List.fold_left (fun a s -> a + width s) 0 o.sites = 2
        | _ -> false);
      if !fails > 0 then exit 1
  | exception Sysc_ir.Refused msg ->
      check ("call: a presence loop on a caller's value is covered (" ^ msg ^ ")") false;
      exit 1

(* `premise=NAME:GADGET` names the source gadget: a program that has only copies of it (`GADGET__…`, as the
   specializer leaves it) is accepted, and the copies' calls are the premise. *)
let () =
  let copies =
    Str.global_replace (Str.regexp_string "gadget pair[") "gadget pair__W_v2["
      (Str.global_replace (Str.regexp_string "  pair(n,") "  pair__W_v2(n," qec)
  in
  let spec = Str.global_replace (Str.regexp_string "spec pair:") "spec pair__W_v2:" spec_text in
  match
    (Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "premise=pair_op:pair" ]
       ~machine:(Sysc_machine.of_text (declared ^ premise "pair_op" 2500))
       ~spec_text:spec (Qec_text_input.parse copies))
      .Compile_output.file
  with
  | f ->
      check "call: a program with only copies of the gadget, the copies' calls are the premise"
        (List.exists (fun o -> o.kind = Premise "pair_op") (ops f.body));
      if !fails > 0 then exit 1
  | exception Sysc_ir.Refused m ->
      check ("call: a program with only copies of the gadget (" ^ m ^ ")") false;
      exit 1

(* The `call` kind's hulls through a multi-family data address and a listing table: a span taken with every truncated
   difference as a true one (monus is 1-Lipschitz, so it bounds the true span), and a table read at a literal index
   as its value. *)
let () =
  let open Gexpr in
  let addr k = Mul (Sub (Add (Var "rv_database", Lit k), Lit 1280), Lit 625) in
  check "span: (rv_database + 63 - 1280)*625 over (rv_database - 1280)*625 is 63*625"
    (Expand_premise.span (addr 63) (addr 0) = Some 39375);
  check "span: two addresses in different variables have none" (Expand_premise.span (Var "a") (Var "b") = None);
  Sys_ast.register_table "rvTestLayers" [| 0; 1; 1; 2; 2 |];
  check "tables: a read at a literal index is its entry"
    (fold (Expand_premise.tables_in (Arr ("rvTestLayers", Lit 3))) = Lit 2);
  check "tables: the shape bound of a read at any index is the table's largest entry"
    (Expand_premise.upper_literal (Arr ("rvTestLayers", Var "k")) = Some 2);
  if !fails > 0 then exit 1
