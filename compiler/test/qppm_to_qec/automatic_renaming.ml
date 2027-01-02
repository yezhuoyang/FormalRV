open Formalrv_compile
open Gexpr
open Qppm_ast

let check label test = if not test then failwith ("automatic renaming: " ^ label)
let parse = Qppm_parse.parse_file
let source text = parse ("params i, qecLoop0\ncode surface d=1\nprogram[q: 8, c: 8]:\n" ^ text)

let rename f =
  let out = Qppm_hygiene.normalize f in
  check "scope repaired" (Qppm_scope.check out = None);
  check "idempotent" (Qppm_hygiene.normalize out = out);
  check "metadata unchanged" ({ out with gadgets = f.gadgets; prog_body = f.prog_body } = f);
  out

let () =
  let f = source "  for i <= i < i+2:\n    frame X data[i]\n  frame X data[i]\n" in
  let out = rename f in
  (match out.prog_body with
  | Some
      (App
         ( ForRange (v, Var "i", Add (Var "i", Lit 2), FrameP [ { qubit = Var used; _ } ]),
           FrameP [ { qubit = Var "i"; _ } ] )) ->
      check "fresh bound name" (v <> "i" && v <> "qecLoop0" && used = v)
  | _ -> failwith "automatic renaming: bounds or post-loop variable changed");
  ignore
    (rename (source "  for 0 <= i < 2:\n    for i <= i < i+2:\n      frame X data[i]\n    frame X data[i]\n"));
  let captured =
    parse
      "params i\n\
       code surface d=1\n\
       gadget leaf():\n\
      \  frame X data[i]\n\
       program[q: 8, c: 8]:\n\
      \  for 0 <= i < 2:\n\
      \    leaf()\n"
  in
  check "original implicit capture remains a refusal" (Option.is_some (Qppm_call_scope.check captured));
  check "and the early renaming does not hide it"
    (Option.is_some (Qppm_call_scope.check (Qppm_hygiene.distinct_variables captured)));
  (match Rules1.compile (Code.of_name "surface" 1) captured with
  | _ -> failwith "automatic renaming hid an implicit call capture"
  | exception Lowering_context.Refuse1 reason ->
      check "capture checked before renaming" (String.starts_with ~prefix:"call scope:" reason));
  let sum = Sum ("qecLoop1", Lit 2, Add (Var "i", Var "qecLoop1")) in
  let summed =
    {
      f with
      prog_body =
        Some (ForRange ("i", Lit 0, Lit 1, FrameP [ { qubit = sum; kind = X; reg = Q; sel = None } ]));
    }
  in
  (match (rename summed).prog_body with
  | Some (ForRange (v, _, _, FrameP [ { qubit = Sum ("qecLoop1", _, Add (Var a, Var "qecLoop1")); _ } ])) ->
      check "sum binder not captured" (a = v && v <> "qecLoop1")
  | _ -> failwith "automatic renaming: sum scope changed");
  if Array.length Sys.argv = 2 then begin
    let paper = parse (Artifact_io.read_file Sys.argv.(1)) in
    let paper' = rename paper in
    check "paper original calls safe" (Qppm_call_scope.check paper = None);
    check "paper renamed calls safe" (Qppm_call_scope.check paper' = None);
    print_endline "paper scope normalized without changing declarations"
  end;
  print_endline
    "automatic renaming: enclosing bounds, post-loop reads, nested shadowing, freshness, sums and \
     idempotence passed"
