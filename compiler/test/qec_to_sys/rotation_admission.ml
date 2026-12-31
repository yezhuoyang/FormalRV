open Formalrv_compile
open Gexpr

let source anc bits =
  Qppm_parse.parse_file
    (Printf.sprintf
       "params n\n\
        code surface d=3\n\
        program[q: 1, c: 0]:\n\
       \  ppmrot(pi/2^5) Z q[0] with 5 magic states anc[%s) c[%s)\n"
       anc bits)

let code = Code.of_name "surface" 3
let lower input = (Rules1.compile code input).file
let target = lower (source "0,2" "0,4")

let replace change =
  match target.body with
  | Qec_ast.Stmt (Qec_ast.PpmRot r) ->
      change r.rrounds r.ranc r.rbits (fun rounds anc bits ->
          {
            target with
            body = Qec_ast.Stmt (Qec_ast.PpmRot { r with rrounds = rounds; ranc = anc; rbits = bits });
          })
  | _ -> failwith "expected an actual R1 rotation"

let rounds n = replace (fun _ anc bits rebuild -> rebuild (Lit n) anc bits)
let reversed_anc = replace (fun r anc bits rebuild -> rebuild r { anc with lo = Lit 5 } bits)
let reversed_bits = replace (fun r anc bits rebuild -> rebuild r anc { bits with lo = Lit 7 })

let symbolic_anc =
  replace (fun r _ bits rebuild -> rebuild r { lo = Add (Var "n", Lit 1); hi = Var "n" } bits)

let symbolic_bits = replace (fun r anc _ rebuild -> rebuild r anc { lo = Add (Var "n", Lit 1); hi = Var "n" })
let refused input = match Sysc_admit.admit input with _ -> false | exception Sysc_ir.Refused _ -> true

let bad_sources =
  [
    ("ancilla workspace", source "5,2" "0,4");
    ("record workspace", source "0,2" "7,4");
    ("symbolic ancilla workspace", source "n+1,n" "0,4");
    ("symbolic record workspace", source "0,2" "n+1,n");
  ]

let bad_targets =
  [
    ("rounds 3 -> 1", rounds 1);
    ("rounds 3 -> 0", rounds 0);
    ("reversed ancilla workspace", reversed_anc);
    ("reversed record workspace", reversed_bits);
    ("symbolic reversed ancilla workspace", symbolic_anc);
    ("symbolic reversed record workspace", symbolic_bits);
  ]

let () =
  if refused target then failwith "the rotation as lowered was refused";
  begin
    List.iter
      (fun (name, input) ->
        match lower input with
        | _ -> failwith ("R1 accepted reversed " ^ name)
        | exception Lowering_context.Refuse1 reason ->
            if not (String.ends_with ~suffix:"workspace has reversed endpoints" reason) then
              failwith ("unexpected R1 refusal: " ^ reason))
      bad_sources;
    List.iter
      (fun (name, input) -> if not (refused input) then failwith ("the staged compiler accepted " ^ name))
      bad_targets;
    let contexts =
      [
        ("sequence", fun body -> Qec_ast.Seq (Qec_ast.Skip, body));
        ("guard", fun body -> Qec_ast.Guard ([], body));
        ("loop", fun body -> Qec_ast.ForRange ("i", Lit 0, Lit 2, body));
      ]
    in
    List.iter
      (fun (name, input) ->
        List.iter
          (fun (context, wrap) ->
            let nested = { input with Qec_ast.body = wrap input.Qec_ast.body } in
            (match Qec_rotation_resources.validate ~code nested with
            | Error _ -> ()
            | Ok () -> failwith ("gate accepted " ^ name ^ " in " ^ context));
            if not (refused nested) then failwith ("the staged compiler accepted " ^ name ^ " in " ^ context))
          contexts;
        let gadget =
          {
            Qec_ast.grequires = [];
            gmagic_in = [];
            gname = "badRotation";
            gformals = [];
            gbody = input.Qec_ast.body;
            gtotals = input.Qec_ast.ftotals;
          }
        in
        let nested = { input with Qec_ast.body = Qec_ast.Skip; gadgets = [ gadget ] } in
        (match Qec_rotation_resources.validate ~code nested with
        | Error _ -> ()
        | Ok () -> failwith ("gate accepted " ^ name ^ " in gadget"));
        if not (refused nested) then failwith ("the staged compiler accepted " ^ name ^ " in gadget");
        if not (refused (Qec_text_input.parse (Qec_print.render input))) then
          failwith ("the staged compiler accepted parsed " ^ name))
      bad_targets;
    if refused (Qec_text_input.parse (Qec_print.render target)) then
      failwith "the parsed rotation was refused";
    if refused (replace (fun _ anc bits rebuild -> rebuild (Add (Lit 1, Lit 2)) anc bits)) then
      failwith "a round count written as a sum was refused";
    ignore (lower (source "2,2" "4,4"));
    ignore (lower (source "n,n+1" "n+2,n+3"));
    ignore (lower (source "n,n" "n,n"));
    print_endline "rotation admission: code rounds and ordered workspace enforced"
  end
