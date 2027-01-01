open Formalrv_compile
open Gexpr

let read path = String.concat "" (String.split_on_char '\r' (Artifact_io.read_file path))
let compile text = (Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)).file

let rec frames = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, depth) ], _)) -> [ (band, depth) ]
  | Seq (a, b) -> frames a @ frames b
  | Guard (_, body) | ForRange (_, _, _, body) -> frames body
  | _ -> []

let rec loops = function
  | Qec_ast.ForRange (_, _, _, body) -> 1 + loops body
  | Seq (a, b) -> loops a + loops b
  | Guard (_, body) -> loops body
  | _ -> 0

let rec deliveries = function
  | Qec_ast.Stmt (Magic (_, _, Some band) | PrepState (_, PFresh band)) -> [ band ]
  | Seq (a, b) -> deliveries a @ deliveries b
  | Guard (_, body) | ForRange (_, _, _, body) -> deliveries body
  | _ -> []

let refusal name text =
  match compile text with
  | _ -> failwith ("accepted an uncertain recursive export: " ^ name)
  | exception Lowering_context.Refuse1 _ -> ()

let () =
  let nested_text = read Sys.argv.(1) in
  let nested = compile nested_text in
  if loops nested.body <> 3 then failwith "recursive dispatch lost a retained loop";
  (match frames nested.body with
  | [ (inner, 2); (middle, 1); (caller, 0) ] ->
      for n = 0 to 5 do
        for h = 0 to n do
          for i = 0 to 1 do
            let eval = idx_eval (function "n" -> n | "h" -> h | "i" -> i | _ -> 0) in
            let band actual lo = eval actual.Qec_ast.lo = lo && eval actual.hi = lo + 2 in
            if not (band inner ((8 * h) + (4 * i)) && band middle ((8 * h) + 4) && band caller ((8 * n) + 4))
            then failwith "recursive return selected an earlier iteration or incorrect nesting level"
          done
        done
      done
  | _ -> failwith "recursive dispatch changed selector origins");
  let joined_text = read Sys.argv.(2) in
  let joined = compile joined_text in
  if loops joined.body <> 6 then failwith "choice/headfirst compilation lost loop structure";
  (match deliveries joined.body with
  | [ left; right; final ] ->
      List.iteri
        (fun i band ->
          if fold band.Qec_ast.lo <> Lit i || fold band.hi <> Lit (i + 1) then
            failwith "arm reservations overlap the continuation's fresh delivery")
        [ left; right; final ]
  | _ -> failwith "recursive joins changed delivery structure");
  (* The guarded write may be missing, so the read names its source record register cell. *)
  if
    not
      (List.mem (Qppm_ast.C, Gexpr.Lit 1)
         (Qec_ast.file_source_reads (compile (joined_text ^ "  when c[1]:\n    frame X data[0]\n"))))
  then failwith "a guarded record escape is not read from the source record register";
  refusal "unprepared continuation port"
    (String.concat "\n"
       (List.filter
          (fun line -> line <> "  prepare |T> -> ancilla[0]")
          (String.split_on_char '\n' joined_text)));
  print_endline
    "recursive dispatch: three loop levels, exact returned writers, six retained choice loops, disjoint \
     deliveries, a register read and a port escape refusal passed"
