open Formalrv_compile
open Gexpr

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, depth) ], _)) -> [ (band, depth) ]
  | Seq (a, b) -> selectors a @ selectors b
  | _ -> []

let rec guarded_selectors = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, depth) ], _)) -> [ (band, depth) ]
  | Seq (a, b) -> guarded_selectors a @ guarded_selectors b
  | Guard (_, body) | ForRange (_, _, _, body) -> guarded_selectors body
  | _ -> []

let rec deliveries = function
  | Qec_ast.Stmt (Magic (_, _, Some band) | PrepState (_, PFresh band)) -> [ band ]
  | Seq (a, b) -> deliveries a @ deliveries b
  | Guard (_, body) | ForRange (_, _, _, body) -> deliveries body
  | _ -> []

let refusal name text =
  match compile text with
  | _ -> failwith ("accepted invalid record consumer: " ^ name)
  | exception Lowering_context.Refuse1 _ -> ()

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_cell index file =
  List.exists
    (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = index)
    (Qec_ast.file_source_reads file)

let register_read name index text =
  if not (reads_cell index (compile text).file) then
    failwith ("an unestablished record consumer is not read from the source record register: " ^ name)

let program upper read =
  Printf.sprintf
    "code surface d=1\n\
     params n\n\
     program[q: 1, c: 2*n+3]:\n\
     \x20 for 0 <= i < %s:\n\
     \x20   measure Z data[0] -> c[2*i+1]\n\
     \x20 when c[%d]:\n\
     \x20   frame X data[0]\n"
    upper read

(* The examples as LF text: the line filters below match whole lines, which a CRLF checkout ends with '\r'. *)
let read_lf path = String.concat "" (String.split_on_char '\r' (Artifact_io.read_file path))

let () =
  let text = read_lf Sys.argv.(1) in
  (match selectors (compile text).file.body with
  | [ (band, 0) ] when fold band.lo = Lit 0 && fold band.hi = Lit 2 -> ()
  | _ -> failwith "first strided writer did not select cRec[0,2) at the caller");
  register_read "possibly empty producer" "1" (program "n" 1);
  register_read "unproved second trip" "3" (program "n+1" 3);
  register_read "nonexistent even slot" "2" (program "n+1" 2);
  register_read "guarded producer" "1"
    "code surface d=1\n\
     params n\n\
     program[q: 1, c: 2*n+3]:\n\
     \x20 measure Z data[0] -> c[0]\n\
     \x20 for 0 <= i < n+1:\n\
     \x20   when c[0]:\n\
     \x20     measure Z data[0] -> c[2*i+1]\n\
     \x20 when c[1]:\n\
     \x20   frame X data[0]\n";
  let guarded_text = read_lf Sys.argv.(2) in
  (match guarded_selectors (compile guarded_text).file.body with
  | [ (inner, 0); (outer, 0) ]
    when fold inner.lo = Lit 2 && fold inner.hi = Lit 4 && fold outer.lo = Lit 0 && fold outer.hi = Lit 2 ->
      ()
  | _ -> failwith "guard return lost the imported record or selected the wrong loop writer");
  register_read "escaped optional loop writer" "1" (guarded_text ^ "  when c[1]:\n    frame X data[0]\n");
  let choice_text = read_lf Sys.argv.(3) in
  let choice = (compile choice_text).file.body in
  (match deliveries choice with
  | [ left; right; final ]
    when fold left.lo = Lit 0
         && fold left.hi = Lit 1
         && fold right.lo = Lit 1
         && fold right.hi = Lit 2
         && fold final.lo = Lit 2
         && fold final.hi = Lit 3 ->
      ()
  | _ -> failwith "choice arms and continuation did not reserve three distinct delivery bands");
  (match guarded_selectors choice with
  | [ (left, 0); (right, 0); (outer, 0) ] ->
      for n = 0 to 5 do
        let eval = idx_eval (fun _ -> n) in
        if
          eval left.lo <> 2
          || eval left.hi <> 4
          || eval right.lo <> 2 + ((n + 1) * 2)
          || eval right.hi <> 4 + ((n + 1) * 2)
          || eval outer.lo <> 0
          || eval outer.hi <> 2
        then failwith "choice selected an incorrect writer or lost the imported record"
      done
  | _ -> failwith "choice consumer shape changed");
  register_read "escaped optional choice writer" "1" (choice_text ^ "  when c[1]:\n    frame X data[0]\n");
  refusal "unrestored choice preparation"
    (String.concat "\n"
       (List.filter
          (fun line -> line <> "  prepare |T> -> ancilla[0]")
          (String.split_on_char '\n' choice_text)));
  if Array.length Sys.argv > 4 then begin
    let nested_text = read_lf Sys.argv.(4) in
    let nested = (compile nested_text).file.body in
    (match guarded_selectors nested with
    | [ (band, 1) ] ->
        for i = 0 to 7 do
          let eval = idx_eval (fun name -> if name = "i" then i else 8) in
          if eval band.lo <> 4 * i || eval band.hi <> (4 * i) + 2 then
            failwith "nested loop consumer lost the outer iteration's record offset"
        done
    | _ -> failwith "nested loop consumer shape changed");
    match nested with
    | Qec_ast.ForRange ("i", Lit 0, Var "n", body) ->
        let rec has_inner = function
          | Qec_ast.ForRange ("j", Lit 0, Lit 2, _) -> true
          | Seq (a, b) -> has_inner a || has_inner b
          | _ -> false
        in
        if not (has_inner body) then failwith "inner loop was not retained"
    | _ -> failwith "outer loop was not retained"
  end;
  if Array.length Sys.argv > 5 then begin
    let returned_text = read_lf Sys.argv.(5) in
    let returned = (compile returned_text).file.body in
    (match guarded_selectors returned with
    | [ (inner, 1); (caller, 0) ] ->
        for n = 0 to 7 do
          let eval = idx_eval (fun name -> if name = "i" then 1 else n) in
          if
            eval inner.lo <> 4
            || eval inner.hi <> 6
            || eval caller.lo <> 4 * n
            || eval caller.hi <> (4 * n) + 2
          then failwith "returned nested writer did not select the final outer iteration"
        done
    | _ -> failwith "returned nested writer shape changed");
    let replace_line original replacement =
      String.concat "\n"
        (List.map
           (fun line -> if line = original then replacement else line)
           (String.split_on_char '\n' returned_text))
    in
    register_read "possibly empty outer loop" "1" (replace_line "  for 0 <= i < n + 1:" "  for 0 <= i < n:");
    register_read "outer-dependent inner footprint" "1"
      (replace_line "    for 0 <= j < 2:" "    for 0 <= j < i + 1:");
    register_read "optional nested writer" "1"
      (replace_line "      measure Z data[0] -> c[2*j + 1]"
         "      when c[0]:\n        measure Z data[0] -> c[2*j + 1]")
  end;
  (match
     selectors
       (compile
          "code surface d=1\n\
           params n\n\
           program[q: 1, c: 1]:\n\
          \  for 2 <= i < n + 3:\n\
          \    measure Z data[0] -> c[0]\n\
          \  when c[0]:\n\
          \    frame X data[0]\n")
         .file
         .body
   with
  | [ (band, 0) ] ->
      for n = 0 to 7 do
        let eval = idx_eval (fun _ -> n) in
        if eval band.lo <> 2 * n || eval band.hi <> (2 * n) + 2 then
          failwith "constant source slot selected an earlier loop iteration"
      done
  | _ -> failwith "constant-slot return shape changed");
  let bounds =
    [
      Lit 0;
      Lit 1;
      Lit 2;
      Var "n";
      Add (Var "n", Lit 1);
      Sub (Var "n", Lit 1);
      Add (Sub (Var "n", Lit 2), Lit 1);
    ]
  in
  List.iter
    (fun lower ->
      List.iter
        (fun upper ->
          List.iter
            (fun chosen ->
              if Record_exports.idx_in_range [] chosen lower upper then
                for n = 0 to 8 do
                  let eval = idx_eval (fun _ -> n) in
                  if not (eval lower <= eval chosen && eval chosen < eval upper) then
                    failwith "accepted a false natural range inequality"
                done)
            bounds)
        bounds)
    bounds;
  print_endline
    "recursive record context: sequential, guarded, choice and nested caller returns, latest constant-slot \
     writes, nine register reads, a port refusal, and natural-bound controls passed"
