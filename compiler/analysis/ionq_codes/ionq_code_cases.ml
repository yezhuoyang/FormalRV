(* Checks of the IonQ device's codes and of the paper's table of Q66 representatives.

   1. Q102, Q66 and C6 are well-formed blocks with the printed parameters n and k, and the Walking
      Cat architecture's basis is a symplectic basis of the paper's Q102.
   2. The paper's appendix "Q66 representatives for the Eastinthillation factory" (190 rows,
      transcribed in FormalRV/Audit/IonQ/Resource/Inputs/Q66Representatives.txt): every row commutes
      with the checks, has the printed weight, rows measured together are disjoint, the rows of the
      four cat-mediated layers have weight at most 16, and the names can be the logical operators of
      one basis; with that basis every row is its named product times checks, up to the sign the table
      does not print.
   3. The certificate refuses a wrong letter, a wrong sign, an overlap and a weight above the bound.
   4. The stored catalog (FormalRV/Audit/IonQ/Resource/Inputs/IonQCodes.codes, written by
      `export_ionq_codes`): its three codes are the ones built here, and its cat declaration of Q102
      has one row for each of the 43,725 logical products of at most three logical qubits, each its
      product times checks with its sign, none heavier than 30: the bound the Walking Cat
      architecture states without printing the operators.
   A finite check of declared data; no distance and no fault tolerance is checked. *)
open Formalrv_compile
open Ionq_code
module C = Cat_measure_certificate

let require label ok = if not ok then failwith ("ionq codes: " ^ label)
let inputs = "FormalRV/Audit/IonQ/Resource/Inputs/"

let find name =
  let relative = inputs ^ name in
  let rec go dir =
    let p = Filename.concat dir relative in
    if Sys.file_exists p then p
    else
      let parent = Filename.dirname dir in
      if parent = dir then failwith ("cannot find " ^ relative) else go parent
  in
  go (Sys.getcwd ())

let letters (w : string) = String.fold_left (fun n c -> if c = 'I' then n else n + 1) 0 w

let product_of_label (l : string) : (Qppm_ast.pkind * int) list =
  List.filter_map Fun.id
    (List.init (String.length l) (fun i ->
         match l.[i] with
         | 'X' -> Some (Qppm_ast.X, i)
         | 'Y' -> Some (Qppm_ast.Y, i)
         | 'Z' -> Some (Qppm_ast.Z, i)
         | _ -> None))

let is_ok = function Ok () -> true | Error _ -> false

let fails_with needle = function
  | Ok () -> false
  | Error (m : string) ->
      let n = String.length needle and l = String.length m in
      let rec go i = i + n <= l && (String.sub m i n = needle || go (i + 1)) in
      go 0

let () =
  (* 1. The blocks. *)
  let q102 = Lazy.force q102 and c6 = Lazy.force c6 and q66a = Lazy.force q66_algebraic in
  require "Q102 is [[102, 22]]" (q102.n = 102 && q102.k = 22 && List.length q102.stabs = 102);
  require "Q66 is [[66, 4]]" (q66a.n = 66 && q66a.k = 4);
  require "C6 is [[6, 2]]" (c6.n = 6 && c6.k = 2);
  let wmax rows = List.fold_left (fun m (o : Code.oper) -> max m (List.length o.sites)) 0 rows in
  require "the Walking Cat basis of Q102 has rows of weight at most 12"
    (wmax q102.log_x = 11 && wmax q102.log_z = 12);
  let y_weight i =
    let p = Surgery_algebra.product_of_rows 102 q102 [ (Qppm_ast.Y, i) ] in
    List.length (Surgery_algebra.oper_of_ps 102 p).sites
  in
  let ymax = List.fold_left max 0 (List.init 22 y_weight) in
  (* 2. The paper's table. *)
  let rows = read_table (find "Q66Representatives.txt") in
  require "190 rows" (List.length rows = 190);
  require "printed weights" (List.for_all (fun r -> letters r.word = r.weight) rows);
  let cat_tables = [ "ry"; "acceptance"; "injection"; "singleton" ] in
  require "cat-mediated rows have weight at most 16"
    (List.for_all (fun r -> (not (List.mem r.table cat_tables)) || r.weight <= 16) rows);
  let heaviest = List.fold_left (fun m r -> max m r.weight) 0 rows in
  let report = C.consistent q66a (named rows) in
  require "every row commutes with the checks" (report.outside_normalizer = 0);
  require "rows commute exactly when their names do" (report.commutation_mismatches = 0);
  require "a product of names has the product of rows" (report.product_mismatches = 0);
  require "the names span the logical Pauli operators" (report.label_rank = 8);
  let classes = List.sort_uniq compare (List.map (fun r -> (r.table, r.cls)) rows) in
  List.iter
    (fun (t, c) ->
      let members = List.filter (fun r -> r.table = t && r.cls = c) rows in
      require
        (Printf.sprintf "disjoint rows in %s class %d" t c)
        (is_ok (C.check_disjoint (List.map (fun r -> Code.oper_of_word r.word) members))))
    classes;
  let q66 = q66 rows in
  let g = C.group_of q66 in
  let negated = ref 0 in
  List.iter
    (fun r ->
      let gives negative =
        { C.product = product_of_label r.logical; physical = Code.oper_of_word ~negative r.word }
      in
      let plus = C.check_gives q66 g ~weight:22 (gives false)
      and minus = C.check_gives q66 g ~weight:22 (gives true) in
      require
        (Printf.sprintf "%s class %d %s is its named product times checks" r.table r.cls r.target)
        (is_ok plus <> is_ok minus);
      if is_ok minus then incr negated)
    rows;
  (* 3. Refusals. *)
  let first = List.hd rows in
  let gives ?(negative = false) word =
    { C.product = product_of_label first.logical; physical = Code.oper_of_word ~negative word }
  in
  let sign_ok = is_ok (C.check_gives q66 g ~weight:16 (gives first.word)) in
  require "the wrong sign is refused"
    (fails_with "opposite sign" (C.check_gives q66 g ~weight:16 (gives ~negative:sign_ok first.word)));
  let wrong = Bytes.of_string first.word in
  let q = String.index first.word 'I' in
  Bytes.set wrong q 'X';
  require "a changed letter is refused"
    ((not (is_ok (C.check_gives q66 g ~weight:22 (gives (Bytes.to_string wrong)))))
    && not (is_ok (C.check_gives q66 g ~weight:22 (gives ~negative:true (Bytes.to_string wrong)))));
  require "a weight above the cat weight is refused"
    (fails_with "above the cat weight" (C.check_gives q66 g ~weight:(first.weight - 1) (gives first.word)));
  require "an overlap is refused"
    (fails_with "share data qubit"
       (C.check_disjoint [ Code.oper_of_word first.word; Code.oper_of_word first.word ]));
  (* C6: the four operators the paper prints are the logical ones, and its example pair is disjoint. *)
  let g6 = C.group_of c6 in
  let c6_gives product word =
    C.check_gives c6 g6 ~weight:3 { C.product; physical = Code.oper_of_word word }
  in
  require "C6: X_0, Z_1, Y_0, Y_1 as printed"
    (is_ok (c6_gives [ (Qppm_ast.X, 0) ] "XIXIXI")
    && is_ok (c6_gives [ (Qppm_ast.Z, 1) ] "IZIZIZ")
    && is_ok (c6_gives [ (Qppm_ast.Y, 0) ] "YIYIYI")
    && is_ok (c6_gives [ (Qppm_ast.Y, 1) ] "IYIYIY"));
  require "C6: the negated Y is refused"
    (fails_with "opposite sign"
       (C.check_gives c6 g6 ~weight:3
          { C.product = [ (Qppm_ast.Y, 0) ]; physical = Code.oper_of_word ~negative:true "YIYIYI" }));
  require "C6: X_0 and Z_1 are measured together"
    (is_ok (C.check_disjoint [ Code.oper_of_word "XIXIXI"; Code.oper_of_word "IZIZIZ" ]));
  require "C6: X_0 and Z_0 are not"
    (not (is_ok (C.check_disjoint [ Code.oper_of_word "XIXIXI"; Code.oper_of_word "ZIZIZI" ])));
  (* 4. The stored cat declaration of Q102. *)
  let stored =
    match Qec_text_input.parse_catalog (Artifact_io.read_file (find "IonQCodes.codes")) with
    | blocks, [ Qec_ast.SCat d ] ->
        require "the stored codes are Q102, Q66 and C6 as built" (blocks = [ q102; q66; c6 ]);
        d
    | _ -> failwith "ionq codes: IonQCodes.codes holds three codes and one cat declaration"
  in
  require "Q102: the declaration is on Q102, of weight 30 with two verification rounds"
    (stored.Qec_ast.ccode = "Q102" && stored.Qec_ast.cweight = 30 && stored.Qec_ast.cverify = 2);
  (* numbered rows, one a product, each its product times checks with its sign, within the weight *)
  (match Qec_cat_measure_certificate.check_decl [ q102 ] stored with
  | _ -> ()
  | exception Qec_cat_measure_certificate.Invalid m -> failwith ("ionq codes: Q102: " ^ m));
  let weights = Hashtbl.create 64 in
  List.iter
    (fun (r : Qec_ast.cat_row) ->
      require
        ("Q102: `" ^ C.product_pretty r.cglogical ^ "` is on at most three logical qubits")
        (List.length r.cglogical <= 3);
      let w = List.length r.cgphysical in
      Hashtbl.replace weights w (1 + Option.value ~default:0 (Hashtbl.find_opt weights w)))
    stored.Qec_ast.crows;
  (* 3·22 + 9·C(22,2) + 27·C(22,3) products *)
  require "Q102: every product of at most three logical qubits has a row"
    (List.length stored.Qec_ast.crows = 66 + 2079 + 41580);
  let one = List.hd stored.Qec_ast.crows in
  require "Q102: the other sign of a stored row is refused"
    (fails_with "opposite sign"
       (C.check_gives q102 (C.group_of q102) ~weight:30
          {
            C.product = one.cglogical;
            physical = Qec_cat_measure_certificate.oper_of_row { one with cgnegative = not one.cgnegative };
          }));
  let heaviest102 = Hashtbl.fold (fun w _ m -> max w m) weights 0 in
  Printf.printf
    "ionq codes: Q102 basis weights X %d, Z %d, Y %d; Q66 table %d rows in %d classes, heaviest %d, %d rows \
     negated in the derived basis\n"
    (wmax q102.log_x) (wmax q102.log_z) ymax (List.length rows) (List.length classes) heaviest !negated;
  Printf.printf
    "ionq codes: Q102 representatives of %d products of at most three logical qubits, heaviest %d (%d rows)\n"
    (List.length stored.Qec_ast.crows) heaviest102 (Hashtbl.find weights heaviest102)
