open Formalrv_compile

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_cell index file =
  List.exists
    (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = index)
    (Qec_ast.file_source_reads file)

let register_read name text =
  if not (reads_cell "i" (compile text).file) then
    failwith ("a possible newer writer is not read from the source record register: " ^ name)

let program newer reg =
  Printf.sprintf
    "params i, j\n\
     code surface d=1\n\
     program[q: 1, c: i+j+2]:\n\
     \x20 measure Z data[0] -> c[i]\n\
     \x20 measure Z data[0] -> %s[%s]\n\
     \x20 when c[i]:\n\
     \x20   frame X data[0]\n"
    reg newer

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, _) ], _)) -> [ band ]
  | Seq (a, b) -> selectors a @ selectors b
  | ForRange (_, _, _, body) | Guard (_, body) -> selectors body
  | _ -> []

let selects name lo hi text =
  match selectors (compile text).file.body with
  | [ band ] when Gexpr.fold band.lo = Lit lo && Gexpr.fold band.hi = Lit hi -> ()
  | _ -> failwith ("record lookup selected the wrong writer: " ^ name)

let () =
  let text = Artifact_io.read_file "../fixtures/translation/RecordAlias.qppm" in
  register_read "actual two-write counterexample" text;
  register_read "ordinary symbolic alias" (program "j" "c");
  register_read "saturating subtraction aliases at zero" (program "i-1" "c");
  selects "exact newest writer" 2 4 (program "i" "c");
  selects "pointwise separated newer writer" 0 2 (program "i+1" "c");
  selects "separate source register" 0 2 (program "j" "m");
  register_read "callee return aliases an earlier local write"
    "params i, j\n\
     code surface d=1\n\
     gadget write(j):\n\
    \  measure Z data[0] -> c[j]\n\
     program[q: 1, c: i+j+1]:\n\
    \  measure Z data[0] -> c[i]\n\
    \  write(j)\n\
    \  when c[i]:\n\
    \    frame X data[0]\n";
  register_read "guarded newer alias requires old-value selection"
    "params i, j\n\
     code surface d=1\n\
     program[q: 1, c: i+j+1]:\n\
    \  measure Z data[0] -> c[i]\n\
    \  when c[i]:\n\
    \    measure Z data[0] -> c[j]\n\
    \  when c[i]:\n\
    \    frame X data[0]\n";
  selects "empty loop preserves earlier writer" 0 2
    "params i, j\n\
     code surface d=1\n\
     program[q: 1, c: i+j+1]:\n\
    \  measure Z data[0] -> c[i]\n\
    \  for 0 <= k < 0:\n\
    \    measure Z data[0] -> c[j]\n\
    \  when c[i]:\n\
    \    frame X data[0]\n";
  ignore
    (compile
       "params n\n\
        code surface d=1\n\
        program[q: 1, c: n+1]:\n\
       \  for 0 <= i < n:\n\
       \    measure Z data[0] -> c[i]\n\
       \    measure Z data[0] -> c[i+1]\n\
       \    when c[i]:\n\
       \      frame X data[0]\n");
  print_endline "record aliases: 10 alias, call, guard, empty-loop and separation controls passed"
