open Formalrv_compile
open Gexpr

let require label b = if not b then failwith ("call summary: " ^ label)

let refused f =
  match f () with
  | _ -> failwith "call summary: invalid interface admitted"
  | exception Call_summary.Refused _ -> ()

let () =
  List.iter
    (fun (family, formal) ->
      let text =
        Printf.sprintf "code steane\ngadget use(%s):\n  frame Z q[%s]\nprogram[q: 2, c: 0]:\n  use(1)\n"
          formal formal
      in
      let callbacks = ref 0 in
      match
        Rules1.compile ~plans:(fun _ _ -> incr callbacks) ~fam:family Code.steane (Qppm_parse.parse_file text)
      with
      | _ -> failwith "call summary: family/formal collision emitted"
      | exception Lowering_context.Refuse1 _ -> require "refused before lowering" (!callbacks = 0))
    [ ("LogicData", "LogicData"); ("LogicData", "LogicalAncilla"); ("width", "width") ];
  List.iter
    (fun name ->
      refused (fun () ->
          Call_summary.signature ~parameters:[ name ] ~data_family:"Data" ~logical_family:"Magic"))
    [
      Qec_shift.data_base_formal;
      Qec_shift.anc_base_formal;
      Qec_shift.lanc_base_formal;
      Qec_shift.syn_base_formal;
      Qec_shift.rec_base_formal;
      "Data";
      "Magic";
    ];
  refused (fun () -> Call_summary.signature ~parameters:[] ~data_family:"Same" ~logical_family:"Same");
  refused (fun () ->
      Call_summary.signature ~parameters:[] ~data_family:Qec_shift.data_base_formal ~logical_family:"Magic");
  let signature =
    Call_summary.signature ~parameters:[ "u"; "v" ] ~data_family:"Data" ~logical_family:"Magic"
  in
  let widths : Resource_frame.t =
    {
      syndrome = Mul (Var "u", Lit 2);
      physical = Add (Var "v", Lit 3);
      logical = Add (Var "u", Var "v");
      records = Mul (Var "v", Lit 5);
      source = Lit 0;
    }
  in
  let summary = Call_summary.create signature widths in
  let hidden =
    [
      Qec_shift.data_base_formal;
      Qec_shift.anc_base_formal;
      Qec_shift.lanc_base_formal;
      Qec_shift.syn_base_formal;
      Qec_shift.rec_base_formal;
    ]
  in
  List.iter
    (fun name ->
      List.iter
        (fun expression ->
          List.iter
            (fun resources -> refused (fun () -> Call_summary.create signature resources))
            [
              { widths with syndrome = expression };
              { widths with physical = expression };
              { widths with logical = expression };
              { widths with records = expression; source = Lit 0 };
            ])
        [ Var name; Add (Lit 1, Var name); Arr ("cost", Var name); TableMax ("cost", Var name) ])
    hidden;
  (* Table identifiers are not scalar placement variables. *)
  ignore (Call_summary.create signature { widths with physical = Arr (Qec_shift.anc_base_formal, Var "u") });
  let start : Resource_frame.t =
    { syndrome = Lit 11; physical = Lit 13; logical = Lit 17; records = Lit 19; source = Lit 0 }
  in
  let invoke actuals =
    Call_summary.instantiate ~actuals ~data_base:(Lit 23) ~start ~data_family:"CallerData"
      ~logical_family:"CallerMagic" ~self_rank:None summary
  in
  refused (fun () -> invoke [ Lit 1 ]);
  refused (fun () -> invoke [ Lit 1; Lit 2; Lit 3 ]);
  let invocation = invoke [ Var "v"; Lit 7 ] in
  require "simultaneous source bindings" (Call_summary.bindings invocation = [ ("u", Var "v"); ("v", Lit 7) ]);
  require "one emitted argument list includes all allocation bases"
    (Call_summary.arguments invocation
    = [ Var "v"; Lit 7; Lit 23; Lit 13; Lit 17; Lit 11; Lit 19; Var "CallerData"; Var "CallerMagic" ]);
  let stop = Call_summary.finish invocation in
  let eval e = idx_eval (function "v" -> 5 | _ -> 0) e in
  require "four independent instantiated resource advances"
    (List.map eval [ stop.syndrome; stop.physical; stop.logical; stop.records ] = [ 21; 23; 29; 54 ]);
  let declaration =
    Call_summary.declaration ~code:"Steane" ~data_blocks:(Lit 10) ~logical_blocks:(Lit 4) summary
  in
  require "declaration uses the same signature"
    (List.map (function Qec_ast.FIdx x | FFam (_, _, x) -> x) declaration = Call_summary.formals summary);
  print_endline
    "call summary: 3 public collisions, 9 generated-name controls, 80 placement-dependent widths refused, \
     arity and four-space instantiation passed"
