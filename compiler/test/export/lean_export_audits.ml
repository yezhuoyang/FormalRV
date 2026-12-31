(* Injections and rotations, with their faults. *)

open Formalrv_compile
open Gexpr
open Lean_export_sources
open Lean_export_mutations

let injection_audit_sources =
  [
    ("TRepeated", injection_axis_source false [ z (Lit 0); z (Lit 0); z (Lit 0) ]);
    ("TdgRepeated", injection_axis_source true [ z (Lit 0); z (Lit 0); z (Lit 0) ]);
    ("TCancelled", injection_axis_source false [ z (Lit 0); z (Lit 0) ]);
    ("TdgCancelled", injection_axis_source true [ z (Lit 0); z (Lit 0) ]);
  ]

let injection_audit_mutations =
  [
    ("InjectionMissingPlus", injection_source false, drop_plus);
    ("InjectionWrongFrame", injection_source false, wrong_frame);
    ("InjectionWrongAxis", injection_source false, wrong_axis);
    ( "InjectionWrongXReadout",
      injection_source false,
      change_stmt (function
        | Qec_ast.MergeOp ([ f ], m) when f.Qec_ast.lfam = "LogicalAncilla" ->
            Some (Qec_ast.MergeOp ([ { f with lkind = Qppm_ast.Z } ], m))
        | _ -> None) );
    ( "InjectionLostGuard",
      injection_source false,
      change_first (function Qec_ast.Guard (_, body) -> Some body | _ -> None) );
    ("InjectionLostPreparation", injection_source true, lose_y);
    ( "InjectionLostT",
      injection_source false,
      change_first (function Qec_ast.Stmt (Qec_ast.Magic _) -> Some Qec_ast.Skip | _ -> None) );
    ( "InjectionLostRepair",
      injection_source true,
      change_first (function
        | Qec_ast.Stmt (Qec_ast.PrepState (_, Qec_ast.PFresh b)) when fold b.Qec_ast.lo = Lit 2 ->
            Some Qec_ast.Skip
        | _ -> None) );
    ( "InjectionWrongSign",
      injection_source true,
      change_first (function Qec_ast.Stmt (Qec_ast.Frame _) -> Some Qec_ast.Skip | _ -> None) );
    ( "InjectionWrongSelector",
      injection_source true,
      change_first (function
        | Qec_ast.Guard (_, body) ->
            Some (Qec_ast.Guard ([ Qec_ast.SelBits (Qec_ast.CRec, { lo = Lit 0; hi = Lit 1 }, 0) ], body))
        | _ -> None) );
  ]

let symbolic_rotation_source negative cancel =
  let axis =
    if cancel then [ factor (Lit 0) Qppm_ast.Y; factor (Lit 0) Qppm_ast.Y ]
    else [ factor (Lit 0) Qppm_ast.X; factor (Lit 1) Qppm_ast.Y; z (Lit 2) ]
  in
  file ~params:[ "e" ]
    (Qppm_ast.PpmRot
       {
         pneg = negative;
         paxis = axis;
         pexp = Var "e";
         pmagic = Lit 5;
         anc_lo = Lit 0;
         anc_hi = Lit 2;
         c_lo = Lit 0;
         c_hi = Lit 4;
       })

let rotation_alias_source =
  file ~params:[ "e"; "a"; "b" ]
    (Qppm_ast.PpmRot
       {
         pneg = false;
         paxis = [ factor (Var "a") Qppm_ast.X; factor (Var "b") Qppm_ast.Z ];
         pexp = Var "e";
         pmagic = Lit 5;
         anc_lo = Lit 0;
         anc_hi = Lit 2;
         c_lo = Lit 0;
         c_hi = Lit 4;
       })

let rotation_lp2_source = { (symbolic_rotation_source false false) with code_decl = Some ("lp2", 3) }

let rotation_audit_sources =
  [
    ("RotationPositive", symbolic_rotation_source false false);
    ("RotationNegative", symbolic_rotation_source true false);
    ("RotationIdentity", symbolic_rotation_source false true);
    ("RotationNegativeIdentity", symbolic_rotation_source true true);
    ("RotationSymbolicAlias", rotation_alias_source);
    ("RotationLogicalPorts", rotation_lp2_source);
  ]

let rotation_audit_mutations =
  let source = symbolic_rotation_source true false in
  [
    ( "RotationWrongSign",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rneg = not r.rneg })
        | _ -> None) );
    ( "RotationWrongExponent",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rexp = Add (r.rexp, Lit 1) })
        | _ -> None) );
    ( "RotationWrongMagic",
      source,
      change_stmt (function Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rmagic = Lit 6 }) | _ -> None)
    );
    ( "RotationWrongAncilla",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with ranc = { lo = Lit 1; hi = Lit 3 } })
        | _ -> None) );
    ( "RotationWrongRecords",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rbits = { lo = Lit 1; hi = Lit 6 } })
        | _ -> None) );
    ( "RotationWrongRounds",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rrounds = Lit 1 })
        | _ -> None) );
    ( "RotationWrongAxis",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r ->
            Some
              (Qec_ast.PpmRot
                 { r with raxis = List.map (fun f -> { f with Qec_ast.lkind = Qppm_ast.Z }) r.raxis })
        | _ -> None) );
    ( "RotationWrongLogical",
      source,
      change_stmt (function
        | Qec_ast.PpmRot r ->
            Some
              (Qec_ast.PpmRot
                 { r with raxis = List.map (fun f -> { f with Qec_ast.logical = Lit 1 }) r.raxis })
        | _ -> None) );
    ( "RotationLostOperation",
      source,
      change_first (function Qec_ast.Stmt (Qec_ast.PpmRot _) -> Some Qec_ast.Skip | _ -> None) );
  ]

let parametric_rotation_body =
  Qppm_ast.PpmRot
    {
      pneg = false;
      paxis = [ z (Lit 0) ];
      pexp = Var "e";
      pmagic = Lit 5;
      anc_lo = Lit 0;
      anc_hi = Lit 2;
      c_lo = Lit 0;
      c_hi = Lit 4;
    }

let parametric_rotation_loop =
  file ~params:[ "n"; "e" ] ~width:(Lit 1) ~bits:(Lit 0)
    (Qppm_ast.ForRange ("i", Lit 0, Var "n", parametric_rotation_body))

let parametric_audit_sources =
  [
    ("ParametricRotationLoop", parametric_rotation_loop);
    ( "ParametricRotationNested",
      {
        parametric_rotation_loop with
        params = [ "n"; "m"; "e" ];
        prog_body =
          Some
            (Qppm_ast.ForRange
               ("i", Lit 0, Var "n", Qppm_ast.ForRange ("j", Lit 0, Var "m", parametric_rotation_body)));
      } );
    ( "ParametricRotationCall",
      {
        parametric_rotation_loop with
        gadgets = [ { Qppm_ast.gname = "rotate"; gparams = [ "e" ]; gbody = parametric_rotation_body } ];
        prog_body =
          Some
            (Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Call ("rotate", [ Var "e" ], Qppm_ast.MapId)));
      } );
    ( "ParametricRotationContinuation",
      {
        parametric_rotation_loop with
        gadgets = [ { Qppm_ast.gname = "rotate"; gparams = [ "e" ]; gbody = parametric_rotation_body } ];
        prog_body =
          Some
            (Qppm_ast.App
               ( Qppm_ast.ForRange ("i", Lit 0, Var "n", Qppm_ast.Call ("rotate", [ Var "e" ], Qppm_ast.MapId)),
                 Qppm_ast.FrameP [ z (Lit 0) ] ));
      } );
  ]

let parametric_audit_mutations =
  [
    ( "ParametricRotationOverlap",
      parametric_rotation_loop,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with ranc = { lo = Lit 0; hi = Lit 2 } })
        | _ -> None) );
    ( "ParametricRotationRecordOverlap",
      parametric_rotation_loop,
      change_stmt (function
        | Qec_ast.PpmRot r -> Some (Qec_ast.PpmRot { r with rbits = { lo = Lit 0; hi = Lit 4 } })
        | _ -> None) );
  ]
