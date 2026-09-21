open Formalrv_compile
open Gexpr
open Prog

let check name ok = if not ok then failwith ("loop allocation: " ^ name)
let rec eval env = function
  | GLit n -> n
  | GVar v -> List.assoc v env
  | GAdd (a,b) -> eval env a + eval env b
  | GSub (a,b) -> max 0 (eval env a - eval env b)
  | GMul (a,b) -> eval env a * eval env b
  | GDiv (a,b) -> let d = eval env b in if d = 0 then 0 else eval env a / d
  | e -> failwith ("test evaluator outside arithmetic fixture: " ^ pretty e)

let rec addresses env = function
  | Qppm_ast.PrepMagic (_,a) -> [eval env a], []
  | Qppm_ast.MeasP (_, {creg=Qppm_ast.M; cidx}) -> [], [eval env cidx]
  | Qppm_ast.App (a,b) -> append (addresses env a) (addresses env b)
  | Qppm_ast.Cond (_,b) | Qppm_ast.Embed (_,b) -> addresses env b
  | Qppm_ast.ForRange (v,lo,hi,b) | Qppm_ast.ForRangeH (v,lo,hi,b) ->
      let low = eval env lo in
      List.init (max 0 (eval env hi-low)) (fun k -> addresses ((v,low+k)::env) b)
      |> List.fold_left append ([],[])
  | Qppm_ast.ForRangeDown (v,hi,b) ->
      List.init (eval env hi) (fun k -> addresses ((v,eval env hi-1-k)::env) b)
      |> List.fold_left append ([],[])
  | Qppm_ast.Nop | Qppm_ast.FrameP _ | Qppm_ast.FrameC _ -> [],[]
  | _ -> failwith "test expects only the compiled H fixture"
and append (a,b) (c,d) = a@c,b@d

let range n = List.init n Fun.id
let h = CH (GLit 0)
let followed loop = CSeq (loop,h)
let check_output name env expected source =
  let a,m = addresses env (Ppmc.to_ppm source) in
  check (name ^ " ancilla sites") (a = range (3*expected));
  check (name ^ " SSA records") (m = range (6*expected))

let () =
  check_output "nonzero lower bound" [] 2
    (followed (CForRange ("i",GLit 1,GLit 2,h)));
  check_output "nonzero H-fold lower bound" [] 2
    (followed (CForRangeH ("i",GLit 1,GLit 2,h)));
  check_output "parameterized lower bound" ["lo",7;"hi",9] 3
    (followed (CForRange ("i",GVar "lo",GVar "hi",h)));
  check_output "empty range" [] 1
    (followed (CForRange ("i",GLit 2,GLit 1,h)));
  check_output "nested symbolic footprint" ["n",2] 5
    (followed (CForRange ("i",GLit 1,GLit 3,
      CForRange ("j",GLit 0,GVar "n",h))));
  List.iter (fun loop ->
    match Ppmc.to_ppm (followed loop) with
    | _ -> failwith "loop allocation: captured lower bound was accepted"
    | exception Ppmc.Refuse msg ->
        check "captured lower-bound refusal explains rename"
          (List.length (Prog.split_on "Rename the loop binder" msg) = 2))
    [CForRange ("i",GVar "i",GLit 3,h);
     CForRangeH ("i",GAdd (GVar "i",GLit 1),GLit 4,h)];
  (match Ppmc.to_ppm
      (CSeq (CForRange ("j",GLit 0,GVar "n",h),
        CForRange ("n",GLit 0,GLit 2,h))) with
   | _ -> failwith "loop allocation: captured incoming resource base was accepted"
   | exception Ppmc.Refuse msg ->
       check "incoming-base refusal explains rename"
         (List.length (Prog.split_on "Rename the loop binder" msg) = 2));
  let legacy = [3;4;5;3;4;5] in
  check "legacy overlap witness" (List.length (List.sort_uniq compare legacy) <> List.length legacy);
  let inverse = GDiv (GLit 1, GVar "i") in
  let bounded e = match bound_over_e ~v:"i" ~lo:(GLit 0) ~hi:(GLit 2) e with
    | Some upper -> eval [] upper
    | None -> failwith "loop allocation: division bound unexpectedly refused"
  in
  check "division across zero has a nonzero ceiling" (bounded inverse = 1);
  check "division across zero has zero lower bound"
    (bounded (GSub (GLit 2, inverse)) = 2);
  let a,m = addresses [] (Ppmc.to_ppm
    (followed (CForRange ("i",GLit 0,GLit 2,
      CForRange ("j",GLit 0,inverse,h))))) in
  check "varying division-loop ancillas are distinct"
    (a = List.init 6 (fun k -> k+3));
  check "varying division-loop records are distinct"
    (m = List.init 12 (fun k -> k+6));
  check "bound must eliminate its binder"
    (bound_over_e ~v:"i" ~lo:(GLit 0) ~hi:(GVar "i") inverse = None);
  print_endline "loop allocation: nonzero/symbolic/empty/nested ranges and SSA records passed"
