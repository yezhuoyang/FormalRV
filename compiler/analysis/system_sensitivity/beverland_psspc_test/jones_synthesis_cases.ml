(* Calls of the Jones Toffoli replaced by the external CCZ, and the calls that must stay. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks
open Ccz_instrument

let source body = source ~qubits:3 ~bits:1 body

let () =
  let jones, _ = Jones_toffoli.helper () in
  let anc = { qubit = Lit 0; reg = Anc; kind = Z; sel = None } in
  let mixed = (quarter [ factor X 0; anc ]).original and private_only = (quarter [ anc ]).original in
  check "mixed-quarter inventory counts data-touching capsules without enabling transport"
    (Pbc_frame.data_quarters mixed = 0
    && Pbc_frame.data_quarters ~include_mixed:true mixed = 1
    && Frame_quarters.take_quarter mixed = None
    && Pbc_frame.data_quarters ~include_mixed:true private_only = 0
    && Pbc_frame.data_quarters ~include_mixed:true (quarter [ factor Z 0 ]).original = 1);
  let jcall args mapping = Call (jones.gname, args, mapping) in
  let jsource body = { (source body) with gadgets = [ jones ] } in
  let js = [ Lit 0; Lit 1; Lit 2 ] in
  let jt = Beverland_psspc.transform ~jones_synthesis:true (jsource (jcall js MapId)) in
  let name, args =
    match Option.map Measurement_lowering.flatten_items jt.transformed.prog_body with
    | Some [ Call (name, args, MapId) ] -> (name, args)
    | _ -> failwith (Printf.sprintf "identity Jones call did not externalize (%d sites)" jt.jones_sites)
  in
  let emitted = List.find (fun g -> g.gname = name) jt.transformed.gadgets in
  let actual = Qppm_ast.map_exprs (Prog.subst_e (List.combine emitted.gparams args)) emitted.gbody in
  let jaxes = [ (false, [ factor Z 0 ]); (false, [ factor Z 1 ]); (false, [ factor X 2 ]) ] in
  check "exact Jones identity call externalizes as Z-control/Z-control/X-target"
    (jt.jones_sites = 1 && name <> jones.gname
    && actual = Psspc_magic_states.external_ccz_axes ~distinct:[] ~bounds:[] jaxes
    && (Ppmc.fold_counts (Ppmc.counts_with [] actual)).magic_t = Lit 4);
  check "Jones externalization is opt-in"
    (Option.map Passes.flat (Beverland_psspc.transform (jsource (jcall js MapId))).transformed.prog_body
    = Some (jcall js MapId));
  let jframed =
    Beverland_psspc.transform ~jones_synthesis:true
      (jsource (seq_all [ core (Ppmc.h_rots_sym (Lit 0)); jcall js MapId; core (Ppmc.h_rots_sym (Lit 0)) ]))
  in
  check "externalized Jones calls retain the existing signed frame transport"
    (jframed.jones_sites = 1 && not (List.mem_assoc "call boundary" jframed.frame_report.boundaries));
  List.iter
    (fun input ->
      let result = Beverland_psspc.transform ~jones_synthesis:true input in
      check "Jones normalization refuses changed helpers, aliases, unresolved wires and placement"
        (result.jones_sites = 0 && Option.map Passes.flat result.transformed.prog_body = input.prog_body))
    [
      {
        (jsource (jcall js MapId)) with
        gadgets = [ { jones with gbody = App (jones.gbody, FrameP [ factor X 0 ]) } ];
      };
      { (jsource (jcall js MapId)) with gadgets = [ jones; jones ] };
      jsource (jcall [ Lit 0; Lit 0; Lit 2 ] MapId);
      jsource (jcall [ Lit 0; Lit 1; Lit 1 ] MapId);
      jsource (jcall [ Var "a"; Var "b"; Var "t" ] MapId);
      jsource (jcall [ Lit 0; Lit 1 ] MapId);
      jsource (jcall js (MapShift (Lit 1)));
    ];
  let _, _, normalize = Psspc_magic_states.transport_ccz ~jones_synthesis:true (jsource Nop) in
  let shadow = ForRange ("a", Lit 0, Lit 2, jcall [ Var "a"; Var "b"; Lit 3 ] MapId) in
  let shadow', n =
    normalize ~distinct:[ (Var "a", Var "b"); (Var "a", Lit 3); (Var "b", Lit 3) ] ~bounds:[] shadow
  in
  check "Jones normalization does not inherit separation for a shadowed loop binder"
    (n = 0 && shadow' = shadow);
  let jexternal = Jones_toffoli.seq [ Prog.CH (Lit 2); exact; Prog.CH (Lit 2) ] in
  let joriginal = Jones_toffoli.body ~a:(Lit 0) ~b:(Lit 1) ~target:(Lit 2) ~scratch:(Lit 3) ~record:(Lit 0) in
  for input = 0 to 7 do
    let output = if input land 3 = 3 then input lxor 4 else input in
    List.iter
      (fun outcome ->
        check "actual Jones source has the external Z/Z/X coherent action"
          (Source_branch.agrees
             (Source_branch.branch ~qubits:4 ~input ~outcome joriginal)
             output
             Complex.{ re = 1. /. Float.sqrt 2.; im = 0. }))
      [ 0; 1 ];
    List.iter
      (fun outcome ->
        check "external Z/Z/X preserves each tested retained branch and clean work rails"
          (Source_branch.agrees
             (Source_branch.branch ~qubits:8 ~input ~outcome jexternal)
             output
             Complex.{ re = 1. /. Float.sqrt 128.; im = 0. }))
      [ 0; 1; 18; 127 ]
  done
