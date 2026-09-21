open Formalrv_compile

let program destination upper = Printf.sprintf
  "params n\ncode surface d=1\nprogram[q: 1, c: 2*n+4]:\n  for 1 <= i < n+1:\n    measure Z data[0] -> c[2*i+1]\n  for 1 <= j < %s:\n    when c[%s]:\n      frame X data[0]\n  measure Z data[0] -> c[0]\n"
  upper destination

let compile text = Rules1.compile (Code.of_name "surface" 1) (Qppm_parse.parse_file text)

let rec selectors = function
  | Qec_ast.Stmt (CondFrame ([SelBits (CRec, band, _)], _)) -> [band]
  | Seq (a,b) -> selectors a @ selectors b
  | ForRange (_,_,_,body) | Guard (_,body) -> selectors body
  | _ -> []

let refused name text =
  match compile text with
  | _ -> failwith ("accepted invalid affine-loop candidate: " ^ name)
  | exception Rules1.Refuse1 _ -> ()

let () =
  let result = compile (program "2*j+1" "n+1") in
  (match selectors result.file.body with
   | [band] ->
       for n = 0 to 6 do
         for j = 1 to n do
           let eval e = Gexpr.fold (Gexpr.subst_idx ["n",Lit n; "j",Lit j] e) in
           if eval band.lo <> Lit (2*(j-1)) || eval band.hi <> Lit (2*j) then
             failwith "affine loop selected the wrong measurement band"
         done
       done
   | _ -> failwith "affine loop did not retain one symbolic selector");
  refused "different source index" (program "2*j+2" "n+1");
  refused "reader exceeds producer range" (program "2*j+1" "n+2");
  refused "guarded writer family"
    "params n\ncode surface d=1\nprogram[q: 1, c: 2*n+4]:\n  measure Z data[0] -> m[0]\n  for 1 <= i < n+1:\n    when m[0]:\n      measure Z data[0] -> c[2*i+1]\n  for 1 <= j < n+1:\n    when c[2*j+1]:\n      frame X data[0]\n";
  refused "uncertain newer scalar blocks family"
    "params n\ncode surface d=1\nprogram[q: 1, c: 2*n+4]:\n  measure Z data[0] -> m[0]\n  for 1 <= i < n+1:\n    measure Z data[0] -> c[2*i+1]\n  for 1 <= j < n+1:\n    when m[0]:\n      measure Z data[0] -> c[2*j+1]\n    when c[2*j+1]:\n      frame X data[0]\n";
  refused "reader starts below writer"
    "params n\ncode surface d=1\nprogram[q: 1, c: 2*n+4]:\n  for 1 <= i < n+1:\n    measure Z data[0] -> c[2*i+1]\n  for 0 <= j < n+1:\n    when c[2*j+1]:\n      frame X data[0]\n";
  let empty = compile
    "params n\ncode surface d=1\nprogram[q: 1, c: n*n+2]:\n  measure Z data[0] -> c[0]\n  for n <= i < n:\n    measure Z data[0] -> c[i*i]\n  when c[0]:\n    frame X data[0]\n" in
  (match selectors empty.file.body with
   | [band] when Gexpr.fold band.lo = Lit 0 && Gexpr.fold band.hi = Lit 2 -> ()
   | _ -> failwith "empty nonlinear loop hid the previous scalar writer");
  print_endline
    "affine loop records: strided/empty-loop selectors and five rejected candidates passed"
