(* The blocks and records that a synthesis service gets for itself do not overlap those in use. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  (* Actual P6 requests use zero-based service bands. These are service-local
     physical/record demands, not addresses in the helper's Anc/M namespace.
     Inspect emitted intervals, including the live parity record. *)
  let zero_request =
    PpmRot
      {
        pneg = false;
        paxis = [ factor Z 0 ];
        pexp = Lit 4;
        pmagic = Lit 17;
        anc_lo = Lit 0;
        anc_hi = Lit 2;
        c_lo = Lit 0;
        c_hi = Lit 4;
      }
  in
  let source =
    {
      empty_file with
      prog_qubits = Some (Lit 1);
      prog_bits = Some (Lit 0);
      prog_body = Some (Beverland_psspc.external_synthesis zero_request);
    }
  in
  List.iter
    (fun compile ->
      let result = compile (Code.of_name "surface" 3) source in
      check "zero-based external synthesis lowers" (result.Rules1.refusals = []);
      let physical = ref [] and records = ref [] and guards = ref [] and services = ref [] in
      let rec selectors = function
        | Qec_ast.SelBits (Qec_ast.CRec, b, _) -> guards := b :: !guards
        | Qec_ast.SelNot s -> selectors s
        | _ -> ()
      in
      let rec inspect = function
        | Qec_ast.Seq (a, b) ->
            inspect a;
            inspect b
        | Qec_ast.Guard (ss, b) ->
            List.iter selectors ss;
            inspect b
        | Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys, b)) -> physical := b :: !physical
        | Qec_ast.Stmt (Qec_ast.Extract (_, Some e)) ->
            Option.iter (fun b -> physical := b :: !physical) e.eanc
        | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) -> records := m.mout :: !records
        | Qec_ast.Stmt (Qec_ast.CondFrame (ss, _)) -> List.iter selectors ss
        | Qec_ast.Stmt (Qec_ast.PpmRot r) ->
            check "rotation targets the prepared logical synthesis block"
              (List.for_all (fun f -> f.Qec_ast.lfam = "LogicalAncilla" && fold f.patch = Lit 0) r.raxis);
            services := (r.ranc, r.rbits) :: !services
        | _ -> ()
      in
      inspect result.file.body;
      let value e =
        match fold e with Lit n -> n | _ -> failwith "closed synthesis interval remained symbolic"
      in
      let disjoint (a : Qec_ast.band) (b : Qec_ast.band) =
        value a.hi <= value b.lo || value b.hi <= value a.lo
      in
      let safe (a, b) =
        List.for_all (disjoint a) !physical && List.for_all (disjoint b) (!records @ !guards)
      in
      check "both zero-based requests receive actual private service intervals"
        (List.length !services = 2 && List.for_all safe !services);
      List.iter
        (fun ((a : Qec_ast.band), (b : Qec_ast.band)) ->
          check "service rebasing preserves demanded widths"
            (value a.hi - value a.lo = 2 && value b.hi - value b.lo = 4 && value a.lo > 0 && value b.lo > 0))
        !services;
      match !services with
      | [ (a, b); (c, d) ] ->
          check "exclusive branches still reserve separate synthesis scratch" (disjoint a c && disjoint b d);
          check "unrebased physical scratch is rejected by the interval control"
            (not (safe ({ Qec_ast.lo = Lit 0; hi = Lit 2 }, b)));
          let first = min (value b.lo) (value d.lo) in
          let parity = List.find (fun (b : Qec_ast.band) -> value b.hi = first) !guards in
          check "live parity-record overlap is rejected by the interval control" (not (safe (a, parity)))
      | _ -> failwith "symbolic helper lost a service branch")
    [ (fun code source -> Rules1.compile code source); (fun code source -> Lower_passes.compile code source) ]
