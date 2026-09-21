open Formalrv_compile
open Gexpr

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([SelBits (CRec, band, depth)], _)) -> [band, depth]
  | Seq (a, b) -> selectors a @ selectors b
  | _ -> []

let rec guarded_selectors = function
  | Qec_ast.Stmt (CondFrame ([SelBits (CRec, band, depth)], _)) -> [band, depth]
  | Seq (a, b) -> guarded_selectors a @ guarded_selectors b
  | Guard (_, body) | ForRange (_, _, _, body) -> guarded_selectors body
  | _ -> []

let rec deliveries = function
  | Qec_ast.Stmt (Magic (_, _, Some band) | PrepState (_, band)) -> [band]
  | Seq (a, b) -> deliveries a @ deliveries b
  | Guard (_, body) | ForRange (_, _, _, body) -> deliveries body
  | _ -> []

let refusal name text =
  match compile text with
  | _ -> failwith ("accepted invalid record consumer: " ^ name)
  | exception Rules1.Refuse1 _ -> ()

let program upper read = Printf.sprintf
  "code surface d=1\nparams n\nprogram[q: 1, c: 2*n+3]:\n\
   \x20 for 0 <= i < %s:\n\
   \x20   measure Z data[0] -> c[2*i+1]\n\
   \x20 when c[%d]:\n\x20   frame X data[0]\n" upper read

let () =
  let path = Sys.argv.(1) in
  let channel = open_in_bin path in
  let text = really_input_string channel (in_channel_length channel) in
  close_in channel;
  (match selectors (compile text).file.body with
   | [band, 0] when fold band.lo = Lit 0 && fold band.hi = Lit 2 -> ()
   | _ -> failwith "first strided writer did not select cRec[0,2) at the caller");
  refusal "possibly empty producer" (program "n" 1);
  refusal "unproved second trip" (program "n+1" 3);
  refusal "nonexistent even slot" (program "n+1" 2);
  refusal "guarded producer"
    "code surface d=1\nparams n\nprogram[q: 1, c: 2*n+3]:\n\
     \x20 measure Z data[0] -> c[0]\n\
     \x20 for 0 <= i < n+1:\n\
     \x20   when c[0]:\n\x20     measure Z data[0] -> c[2*i+1]\n\
     \x20 when c[1]:\n\x20   frame X data[0]\n";
  let channel = open_in_bin Sys.argv.(2) in
  let guarded_text = really_input_string channel (in_channel_length channel) in
  close_in channel;
  (match guarded_selectors (compile guarded_text).file.body with
   | [inner, 0; outer, 0]
       when fold inner.lo = Lit 2 && fold inner.hi = Lit 4 &&
            fold outer.lo = Lit 0 && fold outer.hi = Lit 2 -> ()
   | _ -> failwith "guard return lost the imported record or selected the wrong loop writer");
  refusal "escaped optional loop writer"
    (guarded_text ^ "  when c[1]:\n    frame X data[0]\n");
  let channel = open_in_bin Sys.argv.(3) in
  let choice_text = really_input_string channel (in_channel_length channel) in
  close_in channel;
  let choice = (compile choice_text).file.body in
  (match deliveries choice with
   | [left; right; final]
       when fold left.lo = Lit 0 && fold left.hi = Lit 1 &&
            fold right.lo = Lit 1 && fold right.hi = Lit 2 &&
            fold final.lo = Lit 2 && fold final.hi = Lit 3 -> ()
   | _ -> failwith "choice arms and continuation did not reserve three distinct delivery bands");
  (match guarded_selectors choice with
   | [left, 0; right, 0; outer, 0] ->
       for n = 0 to 5 do
         let eval = idx_eval (fun _ -> n) in
         if eval left.lo <> 2 || eval left.hi <> 4 ||
            eval right.lo <> 2 + (n + 1) * 2 || eval right.hi <> 4 + (n + 1) * 2 ||
            eval outer.lo <> 0 || eval outer.hi <> 2 then
           failwith "choice selected an incorrect writer or lost the imported record"
       done
   | _ -> failwith "choice consumer shape changed");
  refusal "escaped optional choice writer"
    (choice_text ^ "  when c[1]:\n    frame X data[0]\n");
  refusal "unrestored choice preparation"
    (String.concat "\n" (List.filter (fun line -> line <> "  prepare |T> -> ancilla[0]")
      (String.split_on_char '\n' choice_text)));
  if Array.length Sys.argv > 4 then begin
    let nested_text = Artifact_io.read_file Sys.argv.(4) in
    let nested = (compile nested_text).file.body in
    (match guarded_selectors nested with
     | [band, 1] ->
         for i = 0 to 7 do
           let eval = idx_eval (fun name -> if name = "i" then i else 8) in
           if eval band.lo <> 4 * i || eval band.hi <> 4 * i + 2 then
             failwith "nested loop consumer lost the outer iteration's record offset"
         done
     | _ -> failwith "nested loop consumer shape changed");
    (match nested with
     | Qec_ast.ForRange ("i", Lit 0, Var "n", body) ->
         let rec has_inner = function
           | Qec_ast.ForRange ("j", Lit 0, Lit 2, _) -> true
           | Seq (a, b) -> has_inner a || has_inner b
           | _ -> false in
         if not (has_inner body) then failwith "inner loop was not retained"
     | _ -> failwith "outer loop was not retained")
  end;
  if Array.length Sys.argv > 5 then begin
    let returned_text = Artifact_io.read_file Sys.argv.(5) in
    let returned = (compile returned_text).file.body in
    (match guarded_selectors returned with
     | [inner, 1; caller, 0] ->
         for n = 0 to 7 do
           let eval = idx_eval (fun name -> if name = "i" then 1 else n) in
           if eval inner.lo <> 4 || eval inner.hi <> 6 ||
              eval caller.lo <> 4 * n || eval caller.hi <> 4 * n + 2 then
             failwith "returned nested writer did not select the final outer iteration"
         done
     | _ -> failwith "returned nested writer shape changed");
    let replace_line original replacement = String.concat "\n"
      (List.map (fun line -> if line = original then replacement else line)
        (String.split_on_char '\n' returned_text)) in
    refusal "possibly empty outer loop"
      (replace_line "  for 0 <= i < n + 1:" "  for 0 <= i < n:");
    refusal "outer-dependent inner footprint"
      (replace_line "    for 0 <= j < 2:" "    for 0 <= j < i + 1:");
    refusal "optional nested writer"
      (replace_line "      measure Z data[0] -> c[2*j + 1]"
        "      when c[0]:\n        measure Z data[0] -> c[2*j + 1]")
  end;
  (match selectors (compile
    "code surface d=1\nparams n\nprogram[q: 1, c: 1]:\n  for 2 <= i < n + 3:\n    measure Z data[0] -> c[0]\n  when c[0]:\n    frame X data[0]\n").file.body with
   | [band, 0] ->
       for n = 0 to 7 do
         let eval = idx_eval (fun _ -> n) in
         if eval band.lo <> 2*n || eval band.hi <> 2*n+2 then
           failwith "constant source slot selected an earlier loop iteration"
       done
   | _ -> failwith "constant-slot return shape changed");
  let bounds = [Lit 0; Lit 1; Lit 2; Var "n"; Add (Var "n", Lit 1);
    Sub (Var "n", Lit 1); Add (Sub (Var "n", Lit 2), Lit 1)] in
  List.iter (fun lower -> List.iter (fun upper -> List.iter (fun chosen ->
    if Rules1.idx_in_range [] chosen lower upper then
      for n = 0 to 8 do
        let eval = idx_eval (fun _ -> n) in
        if not (eval lower <= eval chosen && eval chosen < eval upper) then
          failwith "accepted a false natural range inequality"
      done) bounds) bounds) bounds;
  print_endline "recursive record context: sequential, guarded, choice and nested caller returns, latest constant-slot writes, ten refusals, and natural-bound controls passed"
