(* `cat-measure` (Cat_measure_pass): the lowering that writes every product measurement as a cat-state
   measurement, on the [[6,2,2]] code with two logical qubits a block.

   1. A product on one block, a product on two blocks and a gadget whose wire depends on its
      argument are lowered: one statement on one block, one stitched statement on two with its
      frame update, and one arm a residue of the wire; no merge is left.
   2. The output declares the rows its statements use, and no other row of the catalog.
   3. Admission accepts the output and the staged compiler lowers it.
   4. A product on three blocks and a product without a declared representative are refused by name. *)
open Formalrv_compile

let fails = ref 0
let check what ok = if not ok then (incr fails; Printf.printf "FAIL %s\n" what) else Printf.printf "ok   %s\n" what
let has s sub = let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in go 0
let count s sub = let n = String.length sub in
  let rec go i acc = if i + n > String.length s then acc else go (i + 1) (if String.sub s i n = sub then acc + 1 else acc) in go 0 0

let catalog_text = String.concat "\n" [
  "codes:";
  "  SixTwoTwo [[6,2,2]]:";
  "    stab    X[0]X[1]X[3]X[4]";
  "    stab    X[1]X[2]X[4]X[5]";
  "    stab    Z[0]Z[1]Z[3]Z[4]";
  "    stab    Z[1]Z[2]Z[4]Z[5]";
  "    logX[0] X[0]X[2]X[4]";
  "    logX[1] X[1]X[3]X[5]";
  "    logZ[0] Z[0]Z[2]Z[4]";
  "    logZ[1] Z[1]Z[3]Z[5]";
  "  cat Six on SixTwoTwo weight=4 verify=2:";
  "    gives[0] X[0] = X[0]X[2]X[4]";
  "    gives[1] Z[1] = Z[1]Z[3]Z[5]";
  "    gives[2] Y[0] = - Y[0]Y[2]Y[4]";
  "    gives[3] Z[0] = Z[0]Z[2]Z[4]";
  "    gives[4] X[1] = X[1]X[3]X[5]";
  "    gives[5] X[0]X[1] = X[2]X[5]";
  "    gives[6] Z[0]Z[1] = Z[2]Z[5]";
  "" ]

let source body = String.concat "\n" ([
  "gadget sweep(n, base):";
  "  for 0 <= k < n:";
  "    measure Z q[base + k] -> c[k]";
  "program[q: 6, c: 8]:" ] @ body @ [ "" ])

let layout_text = "Mem SixTwoTwo d=2 wires=[0, 6)\n"

let lower body =
  let (codes, declarations) = Qec_text_input.parse_catalog catalog_text in
  let code = List.hd codes in
  let src = { (Qppm_parse.parse_file (source body)) with Qppm_ast.codes_decl = codes } in
  let layout = Code_layout.parse ~declared:codes layout_text in
  let chain ~quiet:_ =
    let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout code src in
    { r with Rules1.file = { r.Rules1.file with Qec_ast.fsurgery = declarations } } in
  match Cat_measure_pass.lowerer ~catalog:(codes, declarations) chain ~quiet:true with
  | (r, log) -> Ok (r, log)
  | exception Failure m -> Error m

let machine_text = String.concat "" [
  "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 64 total, ";
  "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
  "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: 250 ns, ";
  "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
  "pauli_frame_update_ns: 25 ns }\n" ]
let spec_text = String.concat "" [
  "spec program:\n  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n";
  "spec sweep:\n  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 64 total, factories: 1 total, \
   decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ancilla_bandwidth: 64 qubits/us }\n" ]

let () =
  (match lower [ "  measure Z q[0] Z q[1] -> c[0]"; "  measure X q[1] X q[2] -> c[1]"; "  sweep(3, 2)" ] with
   | Error m -> check ("the program is lowered (" ^ m ^ ")") false
   | Ok (r, log) ->
       check "nothing is refused or dropped" (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0);
       let file = (Qec_families.carry_obligations r.Rules1.file).Qec_families.file in
       let text = Qec_print.render file in
       (match Sys.getenv_opt "CAT_MEASURE_DUMP" with
        | Some d -> Out_channel.with_open_bin (Filename.concat d "cat_measure_pass.qec") (fun oc -> output_string oc text)
        | None -> ());
       (* 1 *)
       check "a product on one block is one statement on it"
         (has text "= catmeasure Z[Mem[0][0]] Z[Mem[0][1]] on Mem[0] with ancilla");
       check "a product on two blocks is one stitched statement"
         (has text "Six+Six " && has text "= catmeasure X[Mem[0][1]] X[Mem[1][0]] on Mem[0], Mem[1] stitch=4 with ancilla");
       check "its flip is a frame update of the part on the first block" (has text " X[Mem[0][1]]\n" && count text "frame on c[" >= 1);
       check "a wire that depends on the argument has one arm a residue" (count text "rv_catChoice" = 2 && count text "Arm0 = catmeasure" = 1 && count text "Arm1 = catmeasure" = 1);
       check "no merge is left" (not (has text "= merge ") && List.exists (fun l -> has l "0 merges or surgeries left") log);
       (* 2: Z[0]Z[1], X[1], X[0], Z[0], Z[1] *)
       let rows = match List.filter_map (function Qec_ast.SCat d -> Some d | _ -> None) file.Qec_ast.fsurgery with
         | [ d ] -> List.map (fun (r : Qec_ast.cat_row) -> Cat_measure_certificate.product_pretty r.Qec_ast.cglogical) d.Qec_ast.crows
         | _ -> [] in
       check "the rows used are declared, and no other" (rows = [ "X[0]"; "Z[1]"; "Z[0]"; "X[1]"; "Z[0] Z[1]" ]);
       (* 3 *)
       check "the output is admitted"
         (Qec_cat_measure_certificate.validate (Qec_text_input.parse text) = Ok ());
       (match Sysc.compile ~maintain:true ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine_text) ~spec_text
                (Qec_text_input.parse text) with
        | out -> check "the staged compiler lowers the output"
                   (List.exists (fun l -> has l "C4 system calls:") out.Sysc.report)
        | exception e -> check ("the staged compiler lowers the output (" ^ (match e with Failure m -> m | e -> Printexc.to_string e) ^ ")") false));
  (* 4 *)
  (match lower [ "  measure Z q[0] Z q[2] Z q[4] -> c[0]" ] with
   | Error m -> check "a product on three blocks is refused" (has m "is on 3 blocks")
   | Ok _ -> check "a product on three blocks is refused" false);
  (match lower [ "  measure Y q[0] Y q[1] -> c[0]" ] with
   | Error m -> check "a product without a declared representative is refused" (has m "gives no representative of `Y[0] Y[1]`")
   | Ok _ -> check "a product without a declared representative is refused" false);
  if !fails > 0 then (Printf.printf "%d FAILED\n" !fails; exit 1) else print_endline "cat measure pass: all checks hold"
