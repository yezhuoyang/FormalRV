(* The export of a gadget shifts each register by the base its caller passes. *)
open Formalrv_compile
open Gexpr
open Sys_ast
open Sys_census

let check name ok = if not ok then failwith ("public frames: " ^ name)
let zero = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }

let field_controls () =
  let controls = ref 0 in
  for offset = 0 to 7 do
    for start = 0 to 7 do
      for count = 0 to 8 do
        List.iter
          (fun reg ->
            let source = { (site_block reg (Lit start) (Lit count)) with spauli = Some PaY } in
            let reads = List.map (fun rreg -> { rreg; rbase = Lit start; rlen = Lit count }) [ CSyn; CRec ] in
            let body =
              Op (mk Route ~sites:[ source ] ~work:[ source ] ~consumes:[ source ] ~reads ~writes:reads)
            in
            let gadget =
              {
                gname = "test";
                gformals = [ "rv_pabase"; "rv_synbase"; "rv_recbase" ];
                gspan = Lit 1;
                gtotals = zero;
                gbody = Guard (reads, body);
              }
            in
            let env = function
              | "rv_pabase" -> offset
              | "rv_synbase" -> offset + 3
              | "rv_recbase" -> offset + 7
              | _ -> 0
            in
            match gadget_body_for_export gadget with
            | Guard (guards, Op op) ->
                let translated = List.hd op.sites in
                let delta = match reg with RAnc | RAncPatch -> offset | _ -> 0 in
                check "operand lower endpoint"
                  (idx_eval env translated.sidx = delta + idx_eval env source.sidx);
                check "operand upper endpoint"
                  (Option.map (idx_eval env) translated.shi
                  = Option.map (fun hi -> delta + idx_eval env hi) source.shi);
                check "Pauli and register metadata"
                  (translated.spauli = source.spauli && translated.sreg = source.sreg);
                check "workspace and consumption use identical frames"
                  (op.work = op.sites && op.consumes = op.sites);
                check "guard, read and write record groups agree" (guards = op.reads && guards = op.writes);
                List.iter2
                  (fun before after ->
                    let delta = if before.rreg = CRec then offset + 7 else offset + 3 in
                    check "record relocation preserves register and length"
                      (before.rreg = after.rreg && before.rlen = after.rlen
                      && idx_eval env after.rbase = delta + start))
                  reads guards;
                incr controls
            | _ -> failwith "unexpected frame traversal")
          [ RData; RAnc; RAncPatch; RSyn ]
      done
    done
  done;
  Printf.printf "public frames: %d operand and record frame controls passed\n" !controls

let () =
  field_controls ();
  let read = { rreg = CSyn; rbase = Lit 2; rlen = Lit 1 } in
  let g =
    {
      gname = "surfaceRound";
      gformals = [ "dbase"; "abase"; "cbase" ];
      gspan = Lit 100;
      gtotals = zero;
      gbody =
        Guard
          ( [ read ],
            Op
              (mk PauliFrameUpdate ~reads:[ read ]
                 ~sites:[ { (site_at RData (Var "dbase")) with spauli = Some PaX } ]) );
    }
  in
  (match extraction_body_for_export g with
  | Guard ([ guard ], Op body) ->
      check "the guard and body must read the same relocated syndrome" (guard = List.hd body.reads);
      check "the guard receives the callee's syndrome base"
        (idx_eval (function "cbase" -> 13 | _ -> 0) guard.rbase = 15)
  | _ -> failwith "unexpected framed guard structure");
  print_endline "public frames: guarded extraction relocation passed"
