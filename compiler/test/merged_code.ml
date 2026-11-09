(* Merged_code: the gauging merged code of one logical (Williamson and Yoder; Cain–Xu 2026's Ref. [86]).
   - on rotated surface codes and on BB18 (`FormalRV/QEC/Codes/BB18.qec`), for an X and a Z logical: the merged
     X and Z checks commute, the Gauss checks multiply to the logical, and one logical qubit is measured away;
   - an operator that is not a logical (it meets a check in an odd set) is refused;
   - the merged code printed as a `.qec` declaration parses, and its logicals pair up and commute with its checks;
   - the distance estimate is an upper bound: on the d = 5 surface code it never reports less than 5, and
     finds a logical of weight at most 7. *)
open Formalrv_compile

let fails = ref 0
let check what ok = if ok then Printf.printf "ok   %s\n" what else (incr fails; Printf.printf "FAIL %s\n" what)

let merged what (b : Code.block) kind i =
  let c = Merged_code.of_block b in
  let l = Merged_code.logical b kind i in
  let m = Merged_code.gauge c kind l in
  let mc = m.Merged_code.code in
  check (what ^ ": the merged checks commute") (Merged_code.commutes mc);
  check (what ^ ": the Gauss checks multiply to the logical") (Merged_code.gauss_product m kind = l);
  check (what ^ ": one logical qubit measured") (Merged_code.logicals mc = Merged_code.logicals c - 1)

let () =
  List.iter (fun d ->
    let b = Code.rotated_surface d in
    merged (Printf.sprintf "surface d=%d, X" d) b Merged_code.KX 0;
    merged (Printf.sprintf "surface d=%d, Z" d) b Merged_code.KZ 0) [ 3; 5 ];
  let s5 = Merged_code.of_block (Code.rotated_surface 5) in
  List.iter (fun (k, name) ->
    match Merged_code.distance_upper ~trials:40 ~seed:3 s5 k with
    | Some w -> check (Printf.sprintf "surface d=5 %s distance estimate %d: not below 5, at most 7" name w) (w >= 5 && w <= 7)
    | None -> check ("surface d=5 " ^ name ^ ": a logical found") false) [ (Merged_code.KX, "X"); (Merged_code.KZ, "Z") ];
  (* not a logical: one qubit of a Z logical's support meets an X check oddly *)
  let b3 = Code.rotated_surface 3 in
  let c3 = Merged_code.of_block b3 in
  let l = Merged_code.logical b3 Merged_code.KZ 0 in
  check "a support that is not a logical is refused"
    (try ignore (Merged_code.gauge c3 Merged_code.KZ (List.tl l)); false with Invalid_argument _ -> true);
  (match Stage_reduce.find_root ~marker:"FormalRV/QEC/Codes/BB18.qec/BB18.qec" (Sys.getcwd ()) with
   | None -> print_endline "skip BB18: the code is not in reach"
   | Some root ->
       let text = Artifact_io.read_file (Filename.concat root "FormalRV/QEC/Codes/BB18.qec") in
       let codes = try (Qec_text_input.parse text).Qec_ast.codes with _ -> fst (Qec_text_input.parse_catalog text) in
       let b = List.find (fun (c : Code.block) -> c.Code.name = "BB18") codes in
       merged "BB18, Z" b Merged_code.KZ 0;
       merged "BB18, X" b Merged_code.KX 3;
       (* the merged code as a declaration: its kept logicals pair up and commute with every merged check *)
       let c = Merged_code.of_block b in
       let m = Merged_code.gauge c Merged_code.KZ (Merged_code.logical b Merged_code.KZ 0) in
       let lo, hi = Merged_code.expansion_bounds m in
       check (Printf.sprintf "BB18, Z: expansion bounds %.3f <= %.3f" lo hi) (lo <= hi +. 1e-9);
       let text = Merged_code.to_qec ~name:"BB18M" ~d:18 ~rounds:12 b m Merged_code.KZ 0 in
       let mb = List.find (fun (c : Code.block) -> c.Code.name = "BB18M") (Qec_text_input.parse text).Qec_ast.codes in
       check "BB18M: 9 logical pairs declared" (List.length mb.Code.log_x = 9 && List.length mb.Code.log_z = 9);
       check "BB18M: every declared logical commutes with every check"
         (List.for_all (fun l -> List.for_all (Code.commutes l) mb.Code.stabs) (mb.Code.log_x @ mb.Code.log_z));
       check "BB18M: the declared logicals pair up"
         (List.for_all (fun (i, lx) -> List.for_all (fun (j, lz) -> Code.commutes lx lz = (i <> j))
            (List.mapi (fun j l -> (j, l)) mb.Code.log_z)) (List.mapi (fun i l -> (i, l)) mb.Code.log_x)));
  if !fails > 0 then exit 1;
  print_endline "merged code: gauging merged codes on surface codes and BB18"
