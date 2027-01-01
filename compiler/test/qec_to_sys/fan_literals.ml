(* `fan-literals` (staged option, with `fan-ladders`): a literal factor of a merge that dispatches a
   symbolic factor is measured by the fan tree inline, on a workspace group of its own.

   Cain-Xu's logical CNOT measures X[LogicalAncilla[i][0]] X[LogicData[sym][sym]]: the data factor is
   dispatched to the fan helper (a fan tree over a workspace), the ancilla factor, named by a literal
   representative, was inlined as one controlled gate after another from the check qubit: on LP24,
   1,670 in series in each of 24 rounds, 824 ms of the CNOT's 985.5 ms.  Sent to the helper of its
   family instead, the tree ran in series as well: inside the helper the workspace and the ancilla
   block are two symbolic offsets of one register, which the scheduler cannot tell apart.  Inline, on
   a group of its own, they are two allocations.

   The program: a code of two logical qubits on 128 qubits whose X representatives have 64 sites each
   (two Z chains), and a gadget that measures X[LogicalAncilla[0][1]] X[LogicData[0][w]] (w a formal),
   on Cain-Xu's machine timings.  Checked, with `fan-ladders`:
   - with the option no helper of the ancilla family is made, the merge's rounds are shorter and so
     is the gadget;
   - C2 checks a merge once per shape; the shape now includes how each factor is measured, so a
     mixed merge measured by the tree and an all-literal merge of the same product are two shapes
     (otherwise the mixed merge could be taken as checked by the other);
   - a merge of literal factors only is the same listing with the option as without it;
   - without `fan-ladders` the option changes nothing (the listing is the same text).
   C2's own judgement is that the compile does not raise. *)
open Formalrv_compile

let test = "fan literals"
let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s: %s\n" test what)

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let code =
  let chain lo = List.init 63 (fun i -> Printf.sprintf "    stab    Z[%d]Z[%d]" (lo + i) (lo + i + 1)) in
  let row p lo = String.concat "" (List.init 64 (fun i -> Printf.sprintf "%s[%d]" p (lo + i))) in
  String.concat "\n"
    ([ "codes:"; "  Toy [[128,2,3]]:" ] @ chain 0 @ chain 64
    @ [
        "    logX[0] " ^ row "X" 0;
        "    logX[1] " ^ row "X" 64;
        "    logZ[0] Z[0]";
        "    logZ[1] Z[64]";
        "  merged2 = canonical_product base=Toy factors=2 requires=commuting_factors(P) \
         blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed \
         ancillas=1 checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
         check_prepare=|+> check_read=X split=Z";
      ])

(* merge i of a gadget: X[LogicalAncilla[0][1]] X[LogicData[0][w]] (mixed: w is a formal) or
   X[LogicalAncilla[0][1]] X[LogicData[0][0]] (literal); two blocks of 126 checks over 3 rounds, 756
   syndrome bits and 756 extraction ancillas each *)
let qec_of (kinds : [ `Mixed | `Literal ] list) : string =
  let n = List.length kinds in
  let merge i kind =
    let a = 763 * i and c = 6 * i and s = 756 * i in
    let data = match kind with `Mixed -> "X[LogicData[0][w]]" | `Literal -> "X[LogicData[0][0]]" in
    [
      Printf.sprintf "  alloc ancilla[%d,%d)" a (a + 1);
      Printf.sprintf "  prepare |+> -> ancilla[%d,%d)" a (a + 1);
      Printf.sprintf "  alloc ancilla[%d,%d)" (a + 1) (a + 7);
      Printf.sprintf
        "  merged2 M%d = merge X[LogicalAncilla[0][1]] %s with ancilla[%d,%d) checks ancilla[%d,%d) -> \
         c[%d,%d) commuting=proved"
        i data a (a + 1) (a + 1) (a + 7) c (c + 6);
      Printf.sprintf "  extract M%d[0][0] rounds=3 using ancilla[%d,%d) -> syndrome[%d,%d)" i (a + 7)
        (a + 763) s (s + 756);
      Printf.sprintf "  decode rounds=3 syndrome[%d,%d)" s (s + 756);
      Printf.sprintf "  decode rounds=3 c[%d,%d)" c (c + 6);
      Printf.sprintf "  X[LogicalAncilla[0][1]] %s = split M%d" data i;
    ]
  in
  String.concat "\n"
    ([
       code;
       "";
       Printf.sprintf
         "gadget g[LogicData: 1, c: %d, ancilla: %d](w, rv_database, rv_ancillabase, rv_logicalancillabase, \
          rv_synbase, rv_recbase, Toy[1] LogicData, Toy[1] LogicalAncilla):"
         (6 * n) (763 * n);
       "  requires w < 2";
       "  alloc LogicalAncilla[0,1)";
       "  prepare |+> -> LogicalAncilla[0,1)";
     ]
    @ List.concat (List.mapi merge kinds)
    @ [
        "";
        Printf.sprintf "program[LogicData: 1, c: %d, ancilla: %d] (Toy[1] LogicData, Toy[1] LogicalAncilla):"
          (6 * n) (763 * n);
        "  g(1, 0, 0, 0, 0, 0, LogicData, LogicalAncilla)";
        "";
      ])

(* Cain-Xu's machine (FormalRV/Audit/CainXu2026/Resource/System/Full/CainXu2026.machine): two-qubit gates of
   20 us, a route of 1 us, services to spare.  Where a route costs twenty gate times and routing is narrow, a
   fan tree costs more than the ladder it replaces; the option is for the other case. *)
let machine =
  String.concat ""
    [
      "machine { qubits: 1000000000 total, factories: 4 total, max_parallel_gates: 1000000000 total, ";
      "decoders: 1000000 total, classical_data_bandwidth: 1000000 bits/us, qubit_routing_bandwidth: 1000000 \
       qubits/us, ";
      "ancilla_bandwidth: 1000000 qubits/us, gate1q_ns: 10000 ns, gate2q_ns: 20000 ns, measure_ns: 400000 \
       ns, ";
      "reset_ns: 100000 ns, route_latency_ns: 1000 ns, decoder_latency_ns: 1000000 ns, \
       magic_state_latency_ns: 1000 ns, ";
      "pauli_frame_update_ns: 1000 ns }\n";
    ]

let spec_text =
  String.concat ""
    [
      "spec program:\n\
      \  resource { qubits_min: 1 total, qubits: 1000000000 total, runtime_min: 1 ns, runtime: \
       100000000000000 ns }\n";
      "spec g:\n\
      \  resource { qubits: 1000000000 total, runtime: 100000000000000 ns, gates: 1000000000 total, \
       factories: 4 total, ";
      "decoders: 1000000 total, classical_data_bandwidth: 1000000 bits/us, qubit_routing_bandwidth: 1000000 \
       qubits/us, ";
      "ancilla_bandwidth: 1000000 qubits/us }\n";
    ]

let compile ?(kinds = [ `Mixed ]) (opts : string list) : (string * string list, string) result =
  let qec = qec_of kinds in
  match
    Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine) ~spec_text
      (Qec_text_input.parse qec)
  with
  | out -> Ok (Sys_render.render out.Compile_output.file, out.Compile_output.report)
  | exception e -> Error (match e with Failure m -> m | e -> Printexc.to_string e)

(* the declared span of gadget g, from its header line *)
let span_of_g (listing : string) : int option =
  List.find_map
    (fun l ->
      if String.length l > 9 && String.sub l 0 9 = "gadget g[" then
        match String.index_opt l ' ' with
        | _ ->
            let key = " spans " in
            let rec find i =
              if i + String.length key > String.length l then None
              else if String.sub l i (String.length key) = key then Some (i + String.length key)
              else find (i + 1)
            in
            Option.bind (find 0) (fun i ->
                let j = ref i in
                while !j < String.length l && l.[!j] >= '0' && l.[!j] <= '9' do
                  incr j
                done;
                int_of_string_opt (String.sub l i (!j - i)))
      else None)
    (String.split_on_char '\n' listing)

(* the period of the merge's rounds in gadget g: its loop over `rv_s...` *)
let round_of_g (listing : string) : int option =
  let lines = String.split_on_char '\n' listing in
  let rec after_g = function
    | [] -> []
    | l :: r -> if String.length l > 9 && String.sub l 0 9 = "gadget g[" then r else after_g r
  in
  List.find_map
    (fun l ->
      let pre = "  for 0 <= rv_s" and key = " every " in
      let np = String.length pre in
      if String.length l > np && String.sub l 0 np = pre && l.[np] >= '0' && l.[np] <= '9' then
        let rec find i =
          if i + String.length key > String.length l then None
          else if String.sub l i (String.length key) = key then Some (i + String.length key)
          else find (i + 1)
        in
        Option.bind (find 0) (fun i ->
            let j = ref i in
            while !j < String.length l && l.[!j] >= '0' && l.[!j] <= '9' do
              incr j
            done;
            int_of_string_opt (String.sub l i (!j - i)))
      else None)
    (after_g lines)

let () =
  match (compile [ "fan-ladders" ], compile [ "fan-ladders"; "fan-literals" ]) with
  | Ok (plain, r0), Ok (fanned, r1) ->
      let port_helper = "fanLadderXLogicalAncilla" in
      check "no helper of the ancilla family is made, with or without the option"
        ((not (has plain port_helper)) && not (has fanned port_helper));
      check "the data factor goes through its own helper in both"
        (has plain "call fanLadderX(" && has fanned "call fanLadderX(");
      (match (round_of_g plain, round_of_g fanned) with
      | Some a, Some b ->
          check (Printf.sprintf "the merge's rounds are shorter (every %d ns without, %d ns with)" a b) (b < a)
      | _ -> check "both listings have the merge's rounds" false);
      (match (span_of_g plain, span_of_g fanned) with
      | Some a, Some b ->
          check (Printf.sprintf "the gadget is shorter (%d ns without, %d ns with)" a b) (b < a)
      | _ -> check "both listings declare g's span" false);
      ignore (r0, r1);
      (* the C2 shapes of a mixed and an all-literal merge of one product, in one compile *)
      (match compile ~kinds:[ `Mixed; `Literal ] [ "fan-ladders"; "fan-literals" ] with
      | Ok _ -> (
          let keys =
            List.filter_map
              (fun (c : Expand_env.merge_cert) ->
                if c.Expand_env.mc_unit = "g" then Some (Merge_templates.merge_shape c, c.Expand_env.mc_build)
                else None)
              !Expand_env.merge_certs
          in
          match keys with
          | [ (k1, b1); (k2, b2) ] ->
              let product k = String.sub k 0 (String.rindex k '|') in
              check
                (Printf.sprintf "the two merges are one product (%s, %s)" (product k1) (product k2))
                (product k1 = product k2);
              check (Printf.sprintf "and two C2 shapes, by how they are measured (%s, %s)" b1 b2) (k1 <> k2)
          | l -> check (Printf.sprintf "two merge certificates for g (found %d)" (List.length l)) false)
      | Error e -> check ("a mixed and a literal merge compile (" ^ e ^ ")") false);
      (* a merge of literal factors only is untouched *)
      (match
         ( compile ~kinds:[ `Literal ] [ "fan-ladders" ],
           compile ~kinds:[ `Literal ] [ "fan-ladders"; "fan-literals" ] )
       with
      | Ok (a, _), Ok (b, _) -> check "a merge of literal factors is the same listing with the option" (a = b)
      | Error e, _ | _, Error e -> check ("a literal merge compiles (" ^ e ^ ")") false);
      (match (compile [], compile [ "fan-literals" ]) with
      | Ok (a, _), Ok (b, _) -> check "without fan-ladders the option changes nothing" (a = b)
      | Error e, _ | _, Error e -> check ("compiles without fan-ladders (" ^ e ^ ")") false);
      let n = function Some x -> string_of_int x | None -> "?" in
      if !fails = 0 then
        Printf.printf
          "fan literals: a literal factor of a merge that dispatches a symbolic one is measured by the fan \
           tree inline; rounds every %s ns where they were every %s ns, the gadget %s ns where it was %s ns; \
           a mixed and a literal merge of one product are two C2 shapes; a literal merge and a compile \
           without fan-ladders are unchanged\n"
          (n (round_of_g fanned))
          (n (round_of_g plain))
          (n (span_of_g fanned))
          (n (span_of_g plain))
  | Error e, _ -> check ("compiles with fan-ladders (" ^ e ^ ")") false
  | _, Error e -> check ("compiles with fan-ladders and fan-literals (" ^ e ^ ")") false

let () = if !fails > 0 then exit 1
