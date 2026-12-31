(* Frames moved through an external CCZ change its axes, signs included. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let source body = source ~qubits:3 ~bits:1 body
let rotations = Ppmc.ccz_rots_sym (Lit 0) (Lit 1) (Lit 2)

let () =
  let signed_axes = [ (true, [ factor X 0 ]); (false, [ factor Z 1 ]); (true, [ factor Z 2 ]) ] in
  let signed_recipe = Psspc_magic_states.external_ccz_axes ~distinct:[] ~bounds:[] signed_axes in
  let signed_items = Measurement_lowering.flatten_items signed_recipe in
  check "negative CCZ axes invert only their corresponding synthesis-copy conditions"
    (List.for_all
       (fun i ->
         match List.nth signed_items (22 + (2 * i)) with
         | CondNot (s, FrameP [ f ]) ->
             i <> 1 && s = Ppmc.m_at (Lit 0) (6 + i) && f.reg = Anc && f.qubit = Lit i && f.kind = X
         | Cond (s, FrameP [ f ]) ->
             i = 1 && s = Ppmc.m_at (Lit 0) (6 + i) && f.reg = Anc && f.qubit = Lit i && f.kind = X
         | _ -> false)
       [ 0; 1; 2 ]);
  List.iter
    (fun axes ->
      check "CCZ transport refuses noncommutation, selectors and unresolved aliases"
        (match Psspc_magic_states.external_ccz_axes ~distinct:[] ~bounds:[] axes with
        | exception Frame_quarters.Refused _ -> true
        | _ -> false))
    [
      [ (false, [ factor X 0 ]); (false, [ factor Z 0 ]); (false, [ factor Z 2 ]) ];
      [
        (false, [ { (factor Z 0) with sel = Some { creg = C; cidx = Lit 0 } } ]);
        (false, [ factor Z 1 ]);
        (false, [ factor Z 2 ]);
      ];
      [
        (false, [ { (factor X 0) with qubit = Var "a" } ]);
        (false, [ { (factor Z 1) with qubit = Var "b" } ]);
        (false, [ factor Z 2 ]);
      ];
    ];
  let framed_cases =
    [
      (Ppmc.h_rots_sym (Lit 0), [ (false, [ factor X 0 ]); (false, [ factor Z 1 ]); (false, [ factor Z 2 ]) ]);
      ( List.map (fun q -> q.Frame_quarters.rotation) [ quarter [ factor X 0 ]; quarter [ factor X 0 ] ],
        [ (true, [ factor Z 0 ]); (false, [ factor Z 1 ]); (false, [ factor Z 2 ]) ] );
      ( Ppmc.cx_rots_sym (Lit 0) (Lit 1),
        [ (false, [ factor Z 0 ]); (false, [ factor Z 0; factor Z 1 ]); (false, [ factor Z 2 ]) ] );
    ]
  in
  List.iteri
    (fun index (frame, axes) ->
      let result =
        Beverland_psspc.transform ~ccz_synthesis:true (source (core (frame @ rotations @ frame)))
      in
      check
        (Printf.sprintf "known CCZ frame case %d: cores=%d quarters=%d boundaries=%s" index result.ccz_sites
           (Beverland_psspc.remaining_quarters result)
           (String.concat ","
              (List.map (fun (why, n) -> why ^ ":" ^ string_of_int n) result.frame_report.boundaries)))
        (result.ccz_sites = 1
        && Beverland_psspc.remaining_quarters result = 0
        && not (List.mem_assoc "call boundary" result.frame_report.boundaries));
      let call =
        match Measurement_lowering.flatten_items (Option.get result.transformed.prog_body) with
        | [ Call (name, args, MapId) ] -> (name, args)
        | _ -> failwith "transported CCZ did not leave exactly one helper call"
      in
      let emitted = List.find (fun g -> g.gname = fst call) result.transformed.gadgets in
      let actual =
        Qppm_ast.map_exprs (Prog.subst_e (List.combine emitted.gparams (snd call))) emitted.gbody
      in
      check "transported CCZ helper preserves each conjugated axis and private Jones body"
        (actual = Psspc_magic_states.external_ccz_axes ~distinct:[] ~bounds:[] axes);
      let costs = Ppmc.fold_counts (Ppmc.counts_with [] actual) in
      check "transported CCZ retains four T states without data quarters"
        (costs.magic_t = Lit 4 && Pbc_frame.data_quarters actual = 0);
      let r1 = Rules1.compile (Code.of_name "surface" 3) result.transformed
      and chain = Lower_passes.compile (Code.of_name "surface" 3) result.transformed in
      check "conjugated CCZ axes lower identically through both scoped allocators"
        (r1.refusals = [] && chain.refusals = [] && Qec_print.render r1.file = Qec_print.render chain.file))
    framed_cases;
  let with_collision =
    source
      (seq_all
         [
           core (Ppmc.h_rots_sym (Lit 0) @ rotations @ Ppmc.h_rots_sym (Lit 0));
           Call ("psspcExternalCCZFrame0", [], MapId);
         ])
  in
  let collision = Beverland_psspc.transform ~ccz_synthesis:true with_collision in
  check "CCZ frame variants cannot capture a previously unresolved call"
    (List.exists (fun g -> g.gname = "psspcExternalCCZFrame1") collision.transformed.gadgets
    && not (List.exists (fun g -> g.gname = "psspcExternalCCZFrame0") collision.transformed.gadgets))
