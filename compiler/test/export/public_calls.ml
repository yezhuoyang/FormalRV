open Formalrv_compile
open Gexpr
open Sys_ast
open Sys_census

let zero = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }

let gadget name formals body =
  { gname = name; gformals = formals; gspan = Lit 1; gtotals = zero; gbody = body }

let parent call = gadget "parent" [ "rv_pabase"; "rv_synbase"; "rv_recbase" ] call
let failures = ref []
let check name ok = if not ok then failures := name :: !failures

let refuses f =
  try
    ignore (f ());
    false
  with Invalid_argument _ -> true

let export_arguments directory =
  let samples =
    [
      ( "child",
        [ "rv_recbase"; "width"; "rv_pabase"; "rv_synbase" ],
        [ Var "i"; Var "rv_pabase"; Var "j"; Var "k" ] );
      ( "probe",
        [ "rv_synbase"; "unused"; "rv_pabase" ],
        [ Mul (Var "i", Lit 2); Lit 99; Mul (Var "i", Lit 2) ] );
      ("surfaceRound", [ "dbase"; "abase"; "cbase" ], [ Var "d"; Var "a"; Var "c" ]);
      ("surfaceRoundLogicalAncilla", [ "dbase"; "abase"; "cbase" ], [ Var "d"; Var "a"; Var "c" ]);
    ]
  in
  let idx e = Lean_export.render (Lean_export.idx e) in
  let list f xs = "[" ^ String.concat ", " (List.map f xs) ^ "]" in
  let indices xs = "[\n    " ^ String.concat ",\n    " (List.map idx xs) ^ "\n   ]" in
  let entries =
    List.map
      (fun (name, formals, args) ->
        let child = gadget name formals Skip in
        let actual =
          match gadget_body_for_export ~gadgets:[ child ] (parent (Call (name, args, Lit 0))) with
          | Call (_, values, _) -> values
          | _ -> failwith "unexpected public call export"
        in
        "  (" ^ Printf.sprintf "%S" name ^ ", "
        ^ list (Printf.sprintf "%S") formals
        ^ ",\n   " ^ indices args ^ ",\n   " ^ indices actual ^ ")")
      samples
  in
  let text =
    "import FormalRV.Compile.Lowering.Calls.PublicCall\n\nnamespace FormalRV.Examples.PublicCalls\n\n"
    ^ "open FormalRV.QEC.Parametric (IdxExpr)\n\n"
    ^ "-- Actual compiler input/output arguments before installing callee formals.\n"
    ^ "def arguments : List (String × List String × List IdxExpr × List IdxExpr) := [\n"
    ^ String.concat ",\n" entries ^ "]\n\nend FormalRV.Examples.PublicCalls\n"
  in
  let channel = open_out_bin (Filename.concat directory "Arguments.lean") in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let () =
  let extraction = gadget "surfaceRound" [ "dbase"; "abase"; "cbase" ] Skip in
  let ordinary = gadget "child" [ "rv_recbase"; "width"; "rv_pabase"; "rv_synbase" ] Skip in
  let call name args = parent (Call (name, List.map (fun n -> Lit n) args, Lit 77)) in
  let export gadgets g = gadget_body_for_export ~gadgets g in
  check "short intrinsic call is refused"
    (refuses (fun () -> export [ extraction ] (call "surfaceRound" [ 1; 2 ])));
  check "long intrinsic call is refused"
    (refuses (fun () -> export [ extraction ] (call "surfaceRound" [ 1; 2; 3; 4 ])));
  check "intrinsic signature mismatch is refused"
    (refuses (fun () ->
         export
           [ { extraction with gformals = [ "abase"; "dbase"; "cbase" ] } ]
           (call "surfaceRound" [ 1; 2; 3 ])));
  check "ambiguous ordinary declaration is refused"
    (refuses (fun () -> export [ ordinary; ordinary ] (call "child" [ 1; 2; 3; 4 ])));
  check "duplicate child formals are refused"
    (refuses (fun () ->
         export
           [ { ordinary with gformals = [ "rv_recbase"; "width"; "width"; "rv_synbase" ] } ]
           (call "child" [ 1; 2; 3; 4 ])));
  check "unresolved zero-frame call is refused"
    (refuses (fun () -> export [] (gadget "plain" [] (Call ("missing", [], Lit 0)))));
  let env = function "rv_pabase" -> 10 | "rv_synbase" -> 20 | "rv_recbase" -> 30 | _ -> 0 in
  let expected name gadgets args values =
    match export gadgets (call name args) with
    | Call (actual, output, time) ->
        check name (actual = name && time = Lit 77 && List.map (idx_eval env) output = values)
    | _ -> check name false
  in
  let preparation = gadget "prepareYReturn" [ "prep_abase"; "prep_sbase" ] Skip in
  check "preparation signature mismatch is refused"
    (refuses (fun () ->
         export
           [ { preparation with gformals = [ "prep_sbase"; "prep_abase" ] } ]
           (call "prepareYReturn" [ 1; 2 ])));
  expected "prepareYReturn" [ preparation ] [ 1; 2 ] [ 11; 22 ];
  let plain = { preparation with gname = "ordinaryPreparation" } in
  expected "ordinaryPreparation" [ plain ] [ 1; 2 ] [ 1; 2 ];
  expected "child" [ ordinary ] [ 1; 2; 3; 4 ] [ 31; 2; 13; 24 ];
  expected "surfaceRound" [ extraction ] [ 1; 2; 3 ] [ 1; 12; 23 ];
  expected "surfaceRoundLogicalAncilla"
    [ { extraction with gname = "surfaceRoundLogicalAncilla" } ]
    [ 1; 2; 3 ] [ 11; 12; 23 ];
  match List.rev !failures with
  | [] -> (
      print_endline "public calls: seven refusal and five frame-signature controls passed";
      match Array.to_list Sys.argv with
      | [ _ ] -> ()
      | [ _; "--export"; directory ] -> export_arguments directory
      | _ -> failwith "public_calls [--export directory]")
  | errors -> failwith (String.concat "; " errors)
