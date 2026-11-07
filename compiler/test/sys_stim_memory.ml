(* The Stim exporter end to end (docs/design/STIM_LER_EXPORT.md): the memory experiment of the d=3
   `surfaceRound` of FormalRV/Examples/QParamPPM/ZZmerge.sysprog under the SI1000 preset.

   Checked: the declared detectors are complete (as many as the detector space has) and constant
   without noise, the observable reads exactly the logical, the noise carries its origin tags and
   `drop` removes them, a slower cadence gives strictly more idle noise, the tracker's span detectors complete
   a set the roles leave short, and abstract operations and observables that do not read the logical are
   refused. *)
open Formalrv_compile

let check name ok = if not ok then failwith ("sys_stim_memory: " ^ name)

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir "FormalRV.lean") then dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "sys_stim_memory: repository root not found" else find_root parent

let repo path = Filename.concat (find_root (Sys.getcwd ())) path

let contains text sub =
  let n = String.length text and m = String.length sub in
  let rec go i = i + m <= n && (String.sub text i m = sub || go (i + 1)) in
  go 0

(* The summed probabilities of the noise instructions with a tag. *)
let tag_mass text tag =
  let prefix = "PAULI_CHANNEL_1[" ^ tag ^ "](" in
  List.fold_left (fun acc line ->
    if String.length line > String.length prefix && String.sub line 0 (String.length prefix) = prefix then
      let args = String.sub line (String.length prefix) (String.index line ')' - String.length prefix) in
      List.fold_left (fun a x -> a +. float_of_string (String.trim x)) acc (String.split_on_char ',' args)
    else acc) 0. (String.split_on_char '\n' text)

let () =
  let parsed = Sys_text_input.read (repo "FormalRV/Examples/QParamPPM/ZZmerge.sysprog") in
  let profile = Noise_profile.read (repo "compiler/test/fixtures/sys_stim/si1000.noise") in
  let bound = Noise_profile.bind profile ~machine:parsed.machine in
  let code = Code.of_name "surface" 3 in
  let run ?(drop = []) ?period ?role_of basis =
    let spec = { Memory_harness.gadget = "surfaceRound"; rounds = 3; period_ns = period; code; basis } in
    let built = Memory_harness.build parsed.file ~machine:parsed.machine ~tables:parsed.tables ~bindings:[] spec in
    let role_of = Option.value ~default:built.role_of role_of in
    (built, Noisy_circuit.build ~drop bound built.expanded ~observables:built.observables ~role_of) in

  List.iter (fun basis ->
    let built, (text, s) = run basis in
    check "span" (built.span_ns = 15700);
    check "slots: nine data qubits and one recycled ancilla" (s.qubits = 10);
    check "24 detectors: 4 first-round, 16 between rounds, 4 at the readout" (s.detectors = 24);
    check "the declared detectors span the detector space" (s.detectors = s.detector_space);
    check "the observable reads the logical, which starts at 0" (s.observable_values = [ false ]);
    check "detector and observable lines" (contains text "DETECTOR rec[-9] rec[-1]" && contains text "OBSERVABLE_INCLUDE(0)");
    check "origin tags" (List.for_all (fun t -> contains text ("[" ^ t ^ "]")) [ "idle"; "route"; "spectator"; "gate"; "reset" ]);
    check "most of a live qubit's time is idle in this serialized round" (s.idle_fraction > 0.7))
    [ Memory_harness.Z; Memory_harness.X ];

  let _, (text, s) = run ~drop:[ "route" ] Memory_harness.Z in
  check "drop removes a tag" (not (contains text "[route]") && List.assoc "route" s.channels = 0);
  check "drop keeps the circuit" (s.detectors = 24);

  (* a slower cadence: the same gates, more idle time, strictly more idle noise *)
  let _, (fast, _) = run Memory_harness.Z in
  let _, (slow, s_slow) = run ~period:31400 Memory_harness.Z in
  check "a slower schedule carries more idle noise" (tag_mass slow "idle" > tag_mass fast "idle");
  check "a slower schedule keeps its detectors" (s_slow.detectors = 24);

  (* without roles the tracker's span detectors still complete the set (less local, but constant) *)
  let _, (_, s_norole) = run ~role_of:(fun ~site:_ _ -> None) Memory_harness.Z in
  check "without roles the span detectors complete the set" (s_norole.detectors = s_norole.detector_space);

  (* two ancillas reset and read out together: an idle data qubit sees one reset window and one
     readout window (SI1000: 2p each), not one per ancilla *)
  let anc i = Sys_ast.site_at Sys_ast.RAnc (Gexpr.Add (Gexpr.Var "abase", Gexpr.Lit i)) in
  let syn i = { Sys_ast.rreg = Sys_ast.CSyn; rbase = Gexpr.Add (Gexpr.Var "cbase", Gexpr.Lit i); rlen = Gexpr.Lit 1 } in
  let at t = Gexpr.Lit t in
  let ops = List.concat_map (fun i -> [
      Sys_ast.Op (Sys_ast.mk ~at:(at 0) ~sites:[ anc i ] (Sys_ast.RequestAncilla (Gexpr.Lit 1)));
      Sys_ast.Op (Sys_ast.mk ~at:(at 250) ~sites:[ anc i ] ~writes:[ syn i ] (Sys_ast.Measure Sys_ast.BZ));
      Sys_ast.Op (Sys_ast.mk ~at:(at 800) ~sites:[ anc i ] (Sys_ast.ReleaseAncilla (Gexpr.Lit 1))) ]) [ 0; 1 ] in
  let par = { Sys_ast.gname = "parallelReadout"; gformals = [ "dbase"; "abase"; "cbase" ]; gspan = Gexpr.Lit 800;
              gbody = List.fold_left (fun a b -> Sys_ast.Seq (a, b)) Sys_ast.Skip ops;
              gtotals = { Sys_ast.t_data = Gexpr.Lit 7; t_anc = Gexpr.Lit 2; t_c = Gexpr.Lit 0; t_syn = Gexpr.Lit 2 } } in
  let spec = { Memory_harness.gadget = "parallelReadout"; rounds = 1; period_ns = None; code = Code.steane;
               basis = Memory_harness.Z } in
  let built = Memory_harness.build { parsed.file with gadgets = [ par ] } ~machine:parsed.machine
      ~tables:parsed.tables ~bindings:[] spec in
  let text, s_par = Noisy_circuit.build bound built.expanded ~observables:built.observables ~role_of:built.role_of in
  (* program order releases ancilla 0 before it requests ancilla 1; in time they overlap *)
  check "simultaneous ancillas hold separate slots: seven data qubits and two ancillas" (s_par.qubits = 9);
  let on_qubit0 = String.concat "\n" (List.filter (fun l ->
    String.length l > 2 && String.sub l (String.length l - 2) 2 = " 0") (String.split_on_char '\n' text)) in
  let mass = tag_mass on_qubit0 "spectator" in
  check "simultaneous operations expose a spectator once" (mass > 0.0035 && mass < 0.0045);

  (* abstract operations are refused by name *)
  let magic = Sys_ast.Op (Sys_ast.mk ~sites:[ Sys_ast.site_at Sys_ast.RAnc (Gexpr.Var "abase") ] (Sys_ast.RequestMagic 0)) in
  let g = { Sys_ast.gname = "magicRound"; gformals = [ "dbase"; "abase"; "cbase" ]; gspan = Gexpr.Lit 100; gbody = magic;
            gtotals = { Sys_ast.t_data = Gexpr.Lit 9; t_anc = Gexpr.Lit 1; t_c = Gexpr.Lit 0; t_syn = Gexpr.Lit 0 } } in
  let file = { parsed.file with gadgets = g :: parsed.file.gadgets } in
  let spec = { Memory_harness.gadget = "magicRound"; rounds = 1; period_ns = None; code; basis = Memory_harness.Z } in
  check "request_magic is refused"
    (match Memory_harness.build file ~machine:parsed.machine ~tables:parsed.tables ~bindings:[] spec with
     | _ -> false | exception Sys_expand.Unsupported _ -> true);

  (* the record tracker: a repeated measurement is a detector; an observable must read the logical *)
  let tr = Record_tracker.create 2 in
  let u = Record_tracker.inject tr [ (0, Code.PX) ] in
  let m0 = Record_tracker.measure tr Code.PZ 1 in
  let m1 = Record_tracker.measure tr Code.PZ 1 in
  check "a repeated measurement is a detector" (Record_tracker.constant tr [ m0; m1 ]);
  let m2 = Record_tracker.measure tr Code.PZ 0 in
  check "qubit 0 reads the injected bit" (Record_tracker.observable tr ~logical:u [ m2 ] = false);
  check "qubit 1 does not read it"
    (match Record_tracker.observable tr ~logical:u [ m1 ] with
     | _ -> false | exception Record_tracker.Not_deterministic _ -> true);
  print_endline "sys_stim_memory: ok"
