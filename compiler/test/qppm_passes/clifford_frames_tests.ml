(* `clifford-frames` (Clifford_frames, over Pbc_frame): CainXu2026's own adder cells before and after, on a state
   vector from random product inputs and the same outcomes; and the counts on the stored stage. *)
open Formalrv_compile
open Qppm_ast
module SV = Qppm_statevector

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let () =
  let source = Artifact_io.read_file (Test_support.repo "FormalRV/Audit/CainXu2026/CainXu2026.qppm") in
  let f = Qppm_parse.parse_file source in
  let r = Clifford_frames.apply ~source f in
  check
    (Printf.sprintf "the stored stage: %d quarters absorbed, %d measurements conjugated"
       r.report.Frame_quarters.absorbed r.report.conjugated_measurements)
    (r.report.absorbed > 0 && r.report.conjugated_measurements > 0);
  check "no gadget refused" (r.refused = []);
  let changed name =
    let g a = (List.find (fun (x : Qppm_ast.gadget) -> x.gname = name) a.gadgets).gbody in
    g f <> g r.file
  in
  List.iter
    (fun (name, args) ->
      let run file seed =
        let st = SV.create seed in
        let data = List.init 3 (fun i -> (Q, i)) in
        SV.seed_inputs st data;
        SV.run st file [] (Call (name, List.map (fun a -> Gexpr.Lit a) args, MapId));
        SV.reduced st data
      in
      let agree = List.for_all (fun seed -> SV.close (run f seed) (run r.file seed)) (List.init 16 Fun.id) in
      check
        (Printf.sprintf "state vector: %s%s before and after agree on 16 runs" name
           (if changed name then " (rewritten)" else " (unchanged)"))
        agree)
    [ ("cuccaroMAJ", [ 0; 1; 2 ]); ("cuccaroUMA", [ 0; 1; 2 ]); ("cuccaroMAJ", [ 2; 0; 1 ]) ];
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
