open Formalrv_compile
open Gexpr
open Qec_ast

let read path = String.concat "" (String.split_on_char '\r' (Artifact_io.read_file path))

let compile distance text =
  (* This sweep changes the source selection as well as its implementation. *)
  let source = Qppm_parse.parse_file text in
  let source = { source with Qppm_ast.code_decl = Some ("surface", distance) } in
  (Rules1.compile (Code.of_name "surface" distance) source).file

let eval env = idx_eval (fun name -> Option.value ~default:0 (List.assoc_opt name env))

let rec execute env = function
  | Skip -> []
  | Stmt statement -> [ (env, statement) ]
  | Seq (a, b) -> execute env a @ execute env b
  | ForRange (name, lo, hi, body) ->
      let first = eval env lo and last = eval env hi in
      List.concat (List.init (max 0 (last - first)) (fun i -> execute ((name, first + i) :: env) body))
  | _ -> failwith "unexpected call or runtime guard in descending fixture"

let band env b = (eval env b.lo, eval env b.hi)

let consecutive label bands =
  let rec walk last = function
    | [] -> ()
    | (lo, hi) :: rest ->
        if lo < last || hi < lo then failwith ("descending overlap: " ^ label);
        walk hi rest
  in
  walk 0 bands

let check distance text n =
  let file = compile distance text in
  let actions = execute [ ("n", n) ] file.body in
  let magic =
    List.filter_map (function env, Magic (_, _, Some b) -> Some (band env b) | _ -> None) actions
  in
  let expected = List.init (n + 1) (fun i -> (i, i + 1)) in
  if magic <> expected then failwith "descending logical delivery/continuation slot mismatch";
  let frames =
    List.filter_map
      (function
        | env, CondFrame ([ SelBits (CRec, b, _) ], [ factor ]) -> Some (eval env factor.patch, band env b)
        | _ -> None)
      actions
  in
  let expected_frames =
    List.init n (fun i -> (n - 1 - i, ((2 * distance * (i + 1)) - 2, 2 * distance * (i + 1))))
  in
  if frames <> expected_frames then begin
    List.iter (fun (wire, (lo, hi)) -> Printf.eprintf "wire=%d record=[%d,%d)\n" wire lo hi) frames;
    failwith (Printf.sprintf "descending source order or last-writer mismatch d=%d n=%d" distance n)
  end;
  let physical =
    List.filter_map
      (function
        | env, Alloc (APhys, b) -> Some (band env b)
        | env, Extract (_, Some { eanc = Some b; _ }) -> Some (band env b)
        | _ -> None)
      actions
  in
  let syndrome =
    List.filter_map (function env, Extract (_, Some site) -> Some (band env site.edst) | _ -> None) actions
  in
  consecutive "physical" physical;
  consecutive "syndrome" syndrome;
  if distance > 1 && not (List.exists (fun (lo, hi) -> lo < hi) syndrome) then
    failwith "nontrivial code failed to exercise syndrome storage"

let refusal label text =
  match compile 1 text with
  | _ -> failwith ("unexpected descending acceptance: " ^ label)
  | exception Lowering_context.Refuse1 _ -> ()

let () =
  let text = read Sys.argv.(1) in
  List.iter
    (fun d ->
      for n = 0 to 6 do
        check d text n
      done)
    [ 1; 3 ];
  (* The descending writer escapes its loop, so the read names its register cell. *)
  if
    not
      (List.mem (Qppm_ast.C, Gexpr.Lit 0)
         (Qec_ast.file_source_reads (compile 1 (text ^ "  when c[0]:\n    frame X data[0]\n"))))
  then failwith "an escaped descending writer is not read from the source record register";
  refusal "missing body magic"
    (String.concat "\n"
       (List.filter (fun line -> line <> "    prepare |T> -> ancilla[i]") (String.split_on_char '\n' text)));
  print_endline
    "descending resources: order, record selectors, four resource namespaces, empty loops, continuation, a \
     register read and a refusal passed"
