(* `record-frames` (Record_frames): a record-guarded quarter (a CZ fix-up) joins a run-time Clifford frame and
   later measurements are measured conjugated by it.  On CainXu2026's `cuccaroMAJ` and `cuccaroUMA`, and on
   `cuccaroMAJ` with two measurements after its fix-ups that the fix-ups do not commute with: the data state after
   the gadget, run on a state vector from random product inputs, is the same before and after the pass for every
   value of the records the program reads afterwards (the teleport's and the added measurements'). *)
open Formalrv_compile
open Qppm_ast
module SV = Qppm_statevector

let fails = ref 0

let check what ok =
  if ok then Printf.printf "ok   %s\n" what
  else (
    incr fails;
    Printf.printf "FAIL %s\n" what)

let stage_text () = Artifact_io.read_file (Test_support.repo "FormalRV/Audit/CainXu2026/CainXu2026.qppm")

(* cuccaroMAJ with Z q[cin] and X q[a] (or the given reads) measured after the fix-ups, into m[40] .. *)
let find ?(from = 0) text marker =
  let n = String.length marker in
  let rec go i =
    if i + n > String.length text then failwith ("record_frames test: no " ^ marker)
    else if String.sub text i n = marker then i
    else go (i + 1)
  in
  go from

let with_reads ?(reads = "  measure Z q[cin] -> m[40]\n  measure X q[a] -> m[41]\n") text =
  let start = find text "gadget cuccaroMAJ(" in
  let i = find ~from:start text "  when m[8]:\n    when m[9]:\n" in
  let head = String.sub text 0 i and tail = String.sub text i (String.length text - i) in
  let text = head ^ reads ^ tail in
  text

(* the data state for each value of the observed records, over seeds *)
let runs (f : qppm_file) name observed =
  let table = Hashtbl.create 64 in
  for seed = 0 to 299 do
    let st = SV.create seed in
    let data = List.init 3 (fun i -> (Q, i)) in
    SV.seed_inputs st data;
    SV.run st f [] (Call (name, [ Gexpr.Lit 0; Gexpr.Lit 1; Gexpr.Lit 2 ], MapId));
    let key =
      List.map (fun k -> Option.value (Hashtbl.find_opt st.SV.records (M, k)) ~default:false) observed
    in
    if not (Hashtbl.mem table key) then Hashtbl.replace table key (SV.reduced st data)
  done;
  table

let agree a b =
  let shared = ref 0 in
  let ok =
    Hashtbl.fold
      (fun k v acc ->
        match Hashtbl.find_opt b k with
        | Some w ->
            incr shared;
            acc && SV.close v w
        | None -> acc)
      a true
  in
  (ok, !shared)

let () =
  let text = stage_text () in
  let f = Qppm_parse.parse_file text in
  let r = Record_frames.apply ~source:text f in
  check
    (Printf.sprintf
       "the stored stage: %d quarters joined a frame, %d conjugated, %d frames executed at a boundary"
       r.absorbed r.conjugated r.flushed)
    (r.absorbed > 0 && r.refused = []);
  List.iter
    (fun (name, observed) ->
      let ok, shared = agree (runs f name observed) (runs r.file name observed) in
      check (Printf.sprintf "state vector: %s agrees on %d record values" name shared) (ok && shared >= 4))
    [ ("cuccaroMAJ", [ 8; 9; 10; 11; 12; 13 ]); ("cuccaroUMA", [ 0; 1; 2; 3; 4; 5 ]) ];
  (* the fixture: the two reads come after the fix-ups and do not commute with them *)
  let text' = with_reads text in
  let f' = Qppm_parse.parse_file text' in
  let r' = Record_frames.apply ~source:text' f' in
  let body name (x : qppm_file) = (List.find (fun (g : Qppm_ast.gadget) -> g.gname = name) x.gadgets).gbody in
  let rec selected = function
    | App (a, b) -> selected a + selected b
    | Cond (_, b) | CondNot (_, b) -> selected b
    | MeasP (fs, _) -> List.length (List.filter (fun f -> f.sel <> None) fs)
    | _ -> 0
  in
  let rec guarded_reads = function
    | App (a, b) -> guarded_reads a + guarded_reads b
    | Cond (_, b) | CondNot (_, b) -> (
        match items b with MeasP (_, { cidx = Gexpr.Lit (40 | 41); _ }) :: _ -> 1 | _ -> guarded_reads b)
    | _ -> 0
  and items = function App (a, b) -> items a @ items b | Nop -> [] | p -> [ p ] in
  let b = body "cuccaroMAJ" r'.file in
  check
    (Printf.sprintf
       "fixture: the reads after the fix-ups are conjugated (%d record-selected factors, %d guarded reads, \
        %d signed)"
       (selected b) (guarded_reads b) r'.signed)
    (selected b + guarded_reads b > 0 && r'.signed > 0);
  let ok, shared =
    agree
      (runs f' "cuccaroMAJ" [ 8; 9; 10; 11; 12; 13; 40; 41 ])
      (runs r'.file "cuccaroMAJ" [ 8; 9; 10; 11; 12; 13; 40; 41 ])
  in
  check (Printf.sprintf "state vector: the fixture agrees on %d record values" shared) (ok && shared >= 4);
  (* a Y read after the fix-ups: round 4 fenced it off as a defect, which was the state vector's phase normalization
     (a tie between a Y eigenstate's two amplitudes, Qppm_statevector.reduced), not the frame *)
  let text_y = with_reads ~reads:"  measure Z q[cin] -> m[40]\n  measure Y q[b] -> m[42]\n" text in
  let fy = Qppm_parse.parse_file text_y in
  let ry = Record_frames.apply ~source:text_y fy in
  check "a body with a Y read is rewritten" (not (List.mem_assoc "cuccaroMAJ" ry.refused));
  let ok, shared =
    agree
      (runs fy "cuccaroMAJ" [ 8; 9; 10; 11; 12; 13; 40; 42 ])
      (runs ry.file "cuccaroMAJ" [ 8; 9; 10; 11; 12; 13; 40; 42 ])
  in
  check (Printf.sprintf "state vector: the Y fixture agrees on %d record values" shared) (ok && shared >= 4);
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
