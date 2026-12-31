open Formalrv_compile

let program destination upper =
  Printf.sprintf
    "params n\n\
     code surface d=1\n\
     program[q: 1, c: 2*n+4]:\n\
    \  for 1 <= i < n+1:\n\
    \    measure Z data[0] -> c[2*i+1]\n\
    \  for 1 <= j < %s:\n\
    \    when c[%s]:\n\
    \      frame X data[0]\n\
    \  measure Z data[0] -> c[0]\n"
    upper destination

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([ SelBits (CRec, band, _) ], _)) -> [ band ]
  | Seq (a, b) -> selectors a @ selectors b
  | ForRange (_, _, _, body) | Guard (_, body) -> selectors body
  | _ -> []

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_cell index file =
  List.exists
    (fun (r, i) -> r = Qppm_ast.C && Gexpr.pp (Qec_print.fold_pr i) = index)
    (Qec_ast.file_source_reads file)

let register_read name index text =
  if not (reads_cell index (compile text).file) then
    failwith ("an unestablished affine-loop candidate is not read from the source record register: " ^ name)

let () =
  let result = compile (program "2*j+1" "n+1") in
  (match selectors result.file.body with
  | [ band ] ->
      for n = 0 to 6 do
        for j = 1 to n do
          let eval e = Gexpr.fold (Gexpr.subst_idx [ ("n", Lit n); ("j", Lit j) ] e) in
          if eval band.lo <> Lit (2 * (j - 1)) || eval band.hi <> Lit (2 * j) then
            failwith "affine loop selected the wrong measurement band"
        done
      done
  | _ -> failwith "affine loop did not retain one symbolic selector");
  register_read "different source index" "j*2 + 2" (program "2*j+2" "n+1");
  register_read "reader exceeds producer range" "j*2 + 1" (program "2*j+1" "n+2");
  register_read "guarded writer family" "j*2 + 1"
    "params n\n\
     code surface d=1\n\
     program[q: 1, c: 2*n+4]:\n\
    \  measure Z data[0] -> m[0]\n\
    \  for 1 <= i < n+1:\n\
    \    when m[0]:\n\
    \      measure Z data[0] -> c[2*i+1]\n\
    \  for 1 <= j < n+1:\n\
    \    when c[2*j+1]:\n\
    \      frame X data[0]\n";
  register_read "uncertain newer scalar blocks family" "j*2 + 1"
    "params n\n\
     code surface d=1\n\
     program[q: 1, c: 2*n+4]:\n\
    \  measure Z data[0] -> m[0]\n\
    \  for 1 <= i < n+1:\n\
    \    measure Z data[0] -> c[2*i+1]\n\
    \  for 1 <= j < n+1:\n\
    \    when m[0]:\n\
    \      measure Z data[0] -> c[2*j+1]\n\
    \    when c[2*j+1]:\n\
    \      frame X data[0]\n";
  register_read "reader starts below writer" "j*2 + 1"
    "params n\n\
     code surface d=1\n\
     program[q: 1, c: 2*n+4]:\n\
    \  for 1 <= i < n+1:\n\
    \    measure Z data[0] -> c[2*i+1]\n\
    \  for 0 <= j < n+1:\n\
    \    when c[2*j+1]:\n\
    \      frame X data[0]\n";
  let empty =
    compile
      "params n\n\
       code surface d=1\n\
       program[q: 1, c: n*n+2]:\n\
      \  measure Z data[0] -> c[0]\n\
      \  for n <= i < n:\n\
      \    measure Z data[0] -> c[i*i]\n\
      \  when c[0]:\n\
      \    frame X data[0]\n"
  in
  (match selectors empty.file.body with
  | [ band ] when Gexpr.fold band.lo = Lit 0 && Gexpr.fold band.hi = Lit 2 -> ()
  | _ -> failwith "empty nonlinear loop hid the previous scalar writer");
  print_endline "affine loop records: strided/empty-loop selectors and five register reads passed"
