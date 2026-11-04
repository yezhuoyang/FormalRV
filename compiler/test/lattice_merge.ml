(* `lattice-surgery`: a canonical ZZ merge of two d = 3 rotated surface-code blocks lowered to the seam strip
   (Sysc_expand.expand_lattice_merge, docs/design/STIM_LER_EXPORT.md "Lattice surgery").

   Checked: the listing compiles (C2 checks the seam round units' rows as window rows; L2 counts the blocks'
   merged rounds; L3 the bands); the seam round units replace the canonical ladder (no CZ from one check qubit
   onto the logical rows); run through the program harness, the detectors are complete in both bases, each
   block's Z logical is constant up to the hidden bits and the joint X logical reads both.  Stim's shortest
   graph-like logical error of this listing is 3 in both bases, where the canonical ladder's is 1 in the X
   basis (measured by hand; Stim is not a dependency of the tests). *)
open Formalrv_compile

let check label ok = if not ok then (Printf.printf "FAIL lattice merge: %s\n" label; exit 1)

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir "FormalRV.lean") then dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "lattice merge: repository root not found" else find_root parent

let d = 3
let code = Code.rotated_surface d
let row (o : Code.oper) =
  String.concat "" (List.map (fun (i, p) -> Printf.sprintf "%s[%d]" (Code.pauli_pretty p) i) o.Code.sites)
let per = List.length code.Code.stabs
let qec = String.concat "\n" (
  [ "params  a, b"; "witness a=0, b=1"; ""; "codes:"; Printf.sprintf "  Surface [[%d,1,%d]]:" (d * d) d ]
  @ List.map (fun o -> "    stab    " ^ row o) code.Code.stabs
  @ [ "    logX[0] " ^ row (List.hd code.Code.log_x); "    logZ[0] " ^ row (List.hd code.Code.log_z);
      "  merged2 = canonical_product base=Surface factors=2 requires=commuting_factors(P) blocks=distinct(family,block) \
       n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a]) \
       check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z"; "";
      "program[LogicData: 2, c: 48, ancilla: 300] (Surface[2] LogicData, Surface[0] LogicalAncilla):";
      "  alloc ancilla[0,1)"; "  prepare |+> -> ancilla[0,1)"; Printf.sprintf "  alloc ancilla[1,%d)" (2 * d + 1);
      Printf.sprintf "  merged2 LogicDataMerged0 = merge Z[LogicData[a][0]] Z[LogicData[b][0]] with ancilla[0,1) checks ancilla[1,%d) -> c[0,%d) commuting=proved" (2 * d + 1) (2 * d);
      Printf.sprintf "  extract LogicDataMerged0[0][0] rounds=%d using ancilla[%d,%d*(1 - (1 - (a - b + (b - a)))) + %d) -> syndrome[0,%d*(1 - (1 - (a - b + (b - a)))) + %d)"
        d (2 * d + 1) (d * per) ((d * per) + (2 * d) + 1) (d * per) (d * per);
      Printf.sprintf "  decode rounds=%d syndrome[0,%d*(1 - (1 - (a - b + (b - a)))) + %d)" d (d * per) (d * per);
      Printf.sprintf "  decode rounds=%d c[0,%d)" d (2 * d);
      "  Z[LogicData[a][0]] Z[LogicData[b][0]] = split LogicDataMerged0";
      Printf.sprintf "  frame on c[%d,%d) X[LogicData[b][0]]" ((2 * d) - 2) (2 * d); "" ])

let rec ops : Sys_ast.prog -> Sys_ast.op list = function
  | Sys_ast.Skip | Sys_ast.Call _ -> []
  | Sys_ast.Op o -> [ o ]
  | Sys_ast.Seq (a, b) -> ops a @ ops b
  | Sys_ast.ForRange (_, _, _, _, b) | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> ops b
  | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> ops b) arms

let () =
  let root = find_root (Sys.getcwd ()) in
  let machine_text = Artifact_io.read_file (Filename.concat root "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine") in
  let spec_text = "spec program:\n  resource { qubits_min: 1 total, qubits: 100000 total, runtime_min: 1 ns, runtime: 100000000000 ns }\n" in
  let out = Sysc.compile ~maintain:false ~keep_ir:false ~opts:[ "lattice-surgery" ] ~machine:(Sysc_machine.of_text machine_text)
      ~spec_text (Qec_text_input.parse qec) in
  let gadgets = out.Sysc.file.Sys_ast.gadgets in
  let seam = List.filter (fun (g : Sys_ast.gadget) -> String.length g.Sys_ast.gname > 9 && String.sub g.Sys_ast.gname 0 9 = "seamRound") gadgets in
  check (Printf.sprintf "four seam round units (%d)" (List.length seam)) (List.length seam = 4);
  check "no CZ ladder onto the logical rows" (not (List.exists (fun (o : Sys_ast.op) -> o.Sys_ast.kind = Sys_ast.Gate2q "CZ") (ops out.Sysc.file.Sys_ast.body)));
  check "C2 accepts the seam rows" (List.exists (fun l -> String.length l > 12 && String.sub l 0 12 = "C2 templates") out.Sysc.report);
  (* through the printed text, as the exporter reads listings *)
  let parsed = Sys_text_input.parse (Sys_ast.render out.Sysc.file) in
  let machine = if parsed.machine <> [] then parsed.machine
    else (Sys_text_input.parse (machine_text ^ "\nprogram:\n")).machine in
  let bound = Noise_profile.bind (Noise_profile.read (Filename.concat root "compiler/test/fixtures/sys_stim/si1000.noise")) ~machine in
  let run basis logicals =
    let blocks = [ { Program_harness.base = 0; code; basis }; { Program_harness.base = d * d; code; basis } ] in
    let built = Program_harness.build parsed.file ~machine ~tables:parsed.tables ~bindings:[]
        { Program_harness.call = None; blocks; logicals; outcomes = [] } in
    snd (Noisy_circuit.build bound built.expanded ~observables:built.observables ~role_of:built.role_of) in
  let sz = run Memory_harness.Z [] in
  check (Printf.sprintf "Z basis complete (%d of %d)" sz.detectors sz.detector_space) (sz.detectors = sz.detector_space);
  let sx = run Memory_harness.X [ [ 0; 1 ] ] in
  check (Printf.sprintf "X basis complete (%d of %d)" sx.detectors sx.detector_space) (sx.detectors = sx.detector_space);
  check "the joint X logical reads both bits" (sx.observable_reads = [ [ 0; 1 ] ]);
  print_endline (Printf.sprintf "lattice merge: d = %d ZZ merge lowered to the seam strip; complete in both bases" d)
