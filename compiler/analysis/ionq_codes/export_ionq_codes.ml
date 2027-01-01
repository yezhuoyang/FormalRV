(* Writes the declarations of the IonQ device as one declarations-only catalog, for `--codes-from`:
   FormalRV/Audit/IonQ/Resource/Inputs/IonQCodes.codes.

   - The three codes (`Ionq_code`): Q102 with the Walking Cat basis, Q66 with the basis that the names
     of the paper's representative table refer to, C6.
   - The cat declaration of the memory code,

       cat CatQ102 on Q102 weight=30 verify=2:
         gives[g] L[l].. = [-] P[q]..

     with a light representative of every logical product of at most three logical qubits of Q102
     (43,725 of them). The X part and the Z part of a product are searched apart
     (`Ionq_representatives.search`, randomized with a fixed seed), the lightest pairing of the kept
     elements is written, and its sign is the one the certificate accepts. `weight=30` is the bound
     the Walking Cat architecture states (arXiv:2604.19481) and `verify=2` its number of verification
     rounds of a cat state.

   The catalog is read back by the shared reader and every block is checked by `Code.check_wf` before
   it is written; `ionq_code_cases` checks the stored file with the certificate. The file, not the
   search, is the record.

   usage: export_ionq_codes Q66Representatives.txt OUT.codes [ITERATIONS [KEEP SLACK]] *)
open Formalrv_compile
open Ionq_code
module R = Ionq_representatives
module C = Cat_measure_certificate

let () =
  if Array.length Sys.argv < 3 then begin
    prerr_endline "usage: export_ionq_codes Q66Representatives.txt OUT.codes [ITERATIONS [KEEP SLACK]]";
    exit 2
  end;
  let out = Sys.argv.(2) in
  let arg i d = if Array.length Sys.argv > i then int_of_string Sys.argv.(i) else d in
  let iterations = arg 3 10000 and keep = arg 4 64 and slack = arg 5 3 in
  let code = Lazy.force q102 in
  let n = code.Code.n and k = code.Code.k in
  let g = C.group_of code in
  let parts =
    List.map
      (fun (letter, name) ->
        let found = R.search ~iterations ~keep ~slack ~size:3 code letter in
        let heaviest = List.fold_left (fun m (_, ws) -> max m (R.weight (List.hd ws))) 0 found in
        Printf.printf "%s: %d cosets, heaviest lightest element %d\n%!" name (List.length found) heaviest;
        let t = Hashtbl.create 4096 in
        List.iter (fun (set, ws) -> Hashtbl.replace t set ws) found;
        t)
      [ (Code.PX, "X"); (Code.PZ, "Z") ]
  in
  let tx = List.nth parts 0 and tz = List.nth parts 1 in
  let rec words m =
    if m = 0 then [ [] ]
    else List.concat_map (fun t -> [ Qppm_ast.X :: t; Qppm_ast.Y :: t; Qppm_ast.Z :: t ]) (words (m - 1))
  in
  let hist = Hashtbl.create 64 in
  let rows = ref [] in
  List.iter
    (fun set ->
      List.iter
        (fun letters ->
          let product = List.combine letters set in
          let having f = List.filter_map (fun (l, q) -> if f l then Some q else None) product in
          let x, z =
            R.lightest_pair
              (Hashtbl.find tx (having (fun l -> l <> Qppm_ast.Z)))
              (Hashtbl.find tz (having (fun l -> l <> Qppm_ast.X)))
          in
          let physical =
            List.filter_map
              (fun q ->
                match (R.bit x q, R.bit z q) with
                | true, true -> Some (Qppm_ast.Y, q)
                | true, false -> Some (Qppm_ast.X, q)
                | false, true -> Some (Qppm_ast.Z, q)
                | false, false -> None)
              (List.init n Fun.id)
          in
          let sites = List.map (fun (l, q) -> (q, Surgery_algebra.code_pauli l)) physical in
          let accepted negative =
            C.check_gives code g ~weight:n { C.product; physical = { Code.negative; sites } } = Ok ()
          in
          let negative =
            if accepted false then false
            else if accepted true then true
            else failwith ("no sign of the representative of `" ^ C.product_pretty product ^ "` is accepted")
          in
          let w = List.length physical in
          Hashtbl.replace hist w (1 + Option.value ~default:0 (Hashtbl.find_opt hist w));
          rows :=
            {
              Qec_ast.cgindex = List.length !rows;
              cglogical = product;
              cgnegative = negative;
              cgphysical = physical;
            }
            :: !rows)
        (words (List.length set)))
    (List.filter (fun set -> set <> []) (R.subsets ~k ~size:3));
  let heaviest = Hashtbl.fold (fun w _ m -> max w m) hist 0 in
  if heaviest > 30 then
    failwith (Printf.sprintf "a representative of weight %d: above the bound of 30" heaviest);
  let decl =
    { Qec_ast.cname = "CatQ102"; ccode = code.Code.name; cweight = 30; cverify = 2; crows = List.rev !rows }
  in
  let blocks = [ code; q66 (read_table Sys.argv.(1)); Lazy.force c6 ] in
  Artifact_io.write_file out (Pinnacle_code.checked_catalog ~surgery:[ Qec_ast.SCat decl ] blocks);
  List.iter
    (fun (b : Code.block) ->
      Printf.printf "%s [[%d,%d,%d]]: %d checks\n" b.name b.n b.k b.d (List.length b.stabs))
    blocks;
  let ws = List.sort compare (Hashtbl.fold (fun w c acc -> (w, c) :: acc) hist []) in
  Printf.printf "products of at most three logical qubits: %d; heaviest %d\n"
    (List.fold_left (fun a (_, c) -> a + c) 0 ws)
    (fst (List.hd (List.rev ws)));
  Printf.printf "weights: %s\n" (String.concat " " (List.map (fun (w, c) -> Printf.sprintf "%d:%d" w c) ws))
