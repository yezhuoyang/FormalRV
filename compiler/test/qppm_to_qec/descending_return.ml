open Formalrv_compile
open Gexpr
open Qec_ast

let read path = String.concat "" (String.split_on_char '\r' (Artifact_io.read_file path))

let compile distance text =
  (* This sweep changes the source selection as well as its implementation. *)
  let source = Qppm_parse.parse_file text in
  let source = { source with Qppm_ast.code_decl = Some ("surface", distance) } in
  (Rules1.compile (Code.of_name "surface" distance) source).file

let rec frames = function
  | Stmt (CondFrame ([ SelBits (CRec, b, d) ], _)) -> [ (b, d) ]
  | Seq (a, b) -> frames a @ frames b
  | ForRange (_, _, _, body) | Guard (_, body) -> frames body
  | _ -> []

let assert_frame distance text expected =
  match frames (compile distance text).body with
  | [ (band, 0) ] ->
      for n = 0 to 6 do
        let eval = idx_eval (function "n" -> n | _ -> 0) in
        let lo = expected n distance in
        if eval band.lo <> lo || eval band.hi <> lo + 2 then
          failwith "descending return selected a stale trip, wrong round or wrong inner writer"
      done
  | _ -> failwith "descending return lost its unique caller-depth selector"

let source bound body =
  "code surface d=1\nparams n\nprogram[q: n+2, c: n+3]:\n" ^ "  for " ^ bound ^ " > i >= 0:\n" ^ body
  ^ "  when c[0]:\n    frame X data[0]\n"

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_cell index file =
  List.exists
    (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = index)
    (Qec_ast.file_source_reads file)

let register_read label text =
  if not (reads_cell "0" (compile 1 text)) then
    failwith ("an escaping descending record is not read from the source record register: " ^ label)

let () =
  let fixture = read Sys.argv.(1) in
  List.iter (fun d -> assert_frame d fixture (fun n r -> (2 * r * (n + 1)) - 2)) [ 1; 3 ];
  assert_frame 1 (source "n+1" "    measure Z data[i] -> c[0]\n    measure X data[i] -> c[0]\n") (fun n _ ->
      (4 * n) + 2);
  assert_frame 1 (source "n+1" "    for 0 <= j < 2:\n      measure Z data[i] -> c[j]\n") (fun n _ -> 4 * n);
  List.iter
    (fun d ->
      assert_frame d
        ("code surface d=1\nparams n\nprogram[q: n+2, c: 1]:\n"
       ^ "  for 0 <= k < n+1:\n    for n+1 > i >= 0:\n"
       ^ "      measure Z data[i] -> c[0]\n  when c[0]:\n    frame X data[0]\n")
        (fun n r -> (2 * r * (n + 1) * (n + 1)) - 2))
    [ 1; 3 ];
  assert_frame 1
    ("code surface d=1\nparams n\nprogram[q: n+2, c: 1]:\n"
   ^ "  for n+1 > i >= 0:\n    measure Z data[i] -> c[0]\n"
   ^ "  for n+1 > j >= 0:\n    measure X data[j] -> c[0]\n" ^ "  when c[0]:\n    frame X data[0]\n")
    (fun n _ -> (4 * n) + 2);
  List.iter
    (fun d ->
      let imported dst =
        "code surface d=1\nparams n\nprogram[q: n+2, c: 2]:\n"
        ^ "  measure Z data[0] -> c[0]\n  for n+1 > i >= 0:\n" ^ "    measure X data[i] -> c[" ^ dst ^ "]\n"
        ^ "  when c[0]:\n    frame Z data[0]\n"
      in
      assert_frame d (imported "0") (fun n r -> (2 * r * (n + 2)) - 2);
      assert_frame d (imported "1") (fun _ r -> (2 * r) - 2))
    [ 1; 3 ];
  register_read "possibly empty constant writer" (source "n" "    measure Z data[i] -> c[0]\n");
  register_read "varying footprint" (source "n+1" "    measure Z data[i] -> c[i]\n");
  register_read "mixed footprint"
    (source "n+1" "    measure Z data[i] -> c[i]\n    measure X data[i] -> c[0]\n");
  register_read "inner extent depends on descending binder"
    (source "n+1" "    for 0 <= j < i+1:\n      measure Z data[i] -> c[j]\n");
  register_read "guarded overwrite of imported record"
    ("code surface d=1\nparams n\nprogram[q: n+2, c: 1]:\n"
   ^ "  measure Z data[0] -> c[0]\n  for n+1 > i >= 0:\n"
   ^ "    when c[0]:\n      measure X data[i] -> c[0]\n" ^ "  when c[0]:\n    frame Z data[0]\n");
  print_endline
    "descending return: final trip/round, fixed multiple writes, nested/sibling loops, imported records and \
     five register reads passed"
