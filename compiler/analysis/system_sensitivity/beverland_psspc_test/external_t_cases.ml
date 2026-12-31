(* A T gate made on an ancilla: one T state, no quarter on the data, and the exact rotation in every branch. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  let ht =
    Ppmc.rots_to_ppm_from (Lit 0) (Lit 0)
      (Ppmc.h_rots_sym (Lit 0)
      @ [ { rneg = false; rexp = Lit 3; raxis = [ factor Z 0 ] } ]
      @ Ppmc.h_rots_sym (Lit 0))
    |> fun (p, _, _) -> p
  in
  let result = Beverland_psspc.transform { empty_file with prog_body = Some ht } in
  check "frame crosses delegated T and cancels on return"
    (result.delegated_sites = 1 && result.frame_report.cancelled = 6
    && Beverland_psspc.remaining_quarters result = 0);
  let unresolved = Call ("psspcExternalT0", [ Lit 0 ], MapId) in
  let delegated =
    Psspc_synthesis.delegate_t
      {
        empty_file with
        prog_body = Some (seq_all [ ht; unresolved ]);
        gadgets =
          [
            {
              gname = "unrelated";
              gparams = [];
              gbody = Cond ({ creg = C; cidx = Lit 0 }, Call ("psspcExternalT1", [ Lit 0 ], MapId));
            };
          ];
      }
  in
  check "T registry reserves unresolved program and nested gadget call targets"
    (delegated.calls.describe unresolved = None
    && List.map (fun g -> g.gname) (delegated.helpers ()) = [ "psspcExternalT2" ]);
  List.iter
    (fun rneg ->
      let recipe = Psspc_magic_states.external_t { rneg; rexp = Lit 3; raxis = [ factor Z 0 ] } in
      let costs = Ppmc.fold_counts (Ppmc.counts_with [] recipe) in
      check "external synthesis consumes exactly one T state" (costs.magic_t = Lit 1);
      check "external synthesis executes no data quarter" (Pbc_frame.data_quarters recipe = 0);
      let items = Measurement_lowering.flatten_items recipe in
      let take n xs = List.filteri (fun i _ -> i < n) xs in
      let drop n xs = List.filteri (fun i _ -> i >= n) xs in
      let synthesis = { qubit = Lit 0; kind = Z; reg = Anc; sel = None } in
      check "Sdag prepares the synthesis plus state"
        (Fused_ccz.quarter_items [ synthesis ] true (take 6 (drop 1 items)));
      let injected = Fused_ccz.take_injection (seq_all (drop 8 items)) in
      let rest =
        match injected with
        | Some ([ f ], false, rest) when f = synthesis -> Measurement_lowering.flatten_items rest
        | _ -> failwith "external T capsule is absent or has wrong sign"
      in
      let correction_when, has_final_pauli =
        match rest with
        | Cond (site, body) :: MeasP ([ read ], dst) :: [ Cond (site', FrameP [ data ]) ]
          when site = Ppmc.m_at (Lit 0) 2
               && read.reg = Anc && read.kind = X && dst = site'
               && data = factor Z 0
               && Fused_ccz.quarter_items [ synthesis ] true (Measurement_lowering.flatten_items body) ->
            (true, true)
        | CondNot (site, body) :: MeasP ([ read ], dst) :: [ Cond (site', FrameP [ data ]) ]
          when site = Ppmc.m_at (Lit 0) 2
               && read.reg = Anc && read.kind = X && dst = site'
               && data = factor Z 0
               && Fused_ccz.quarter_items [ synthesis ] true (Measurement_lowering.flatten_items body) ->
            (false, true)
        | _ -> failwith "external phase-kickback instrument is malformed"
      in
      let amplitude ~angle_choice ~final_pauli m0 m1 eigen =
        let bit = if eigen = 1 then false else true in
        let anc_bit = bit <> m0 in
        let theta = (Float.pi /. 8.) -. if m0 = angle_choice then Float.pi /. 4. else 0. in
        let anc_sign = if anc_bit then -1. else 1. in
        let sign = (if m1 && anc_bit then -1. else 1.) *. if final_pauli && m1 && bit then -1. else 1. in
        Complex.
          { re = 0.5 *. sign *. cos (-.theta *. anc_sign); im = 0.5 *. sign *. sin (-.theta *. anc_sign) }
      in
      let good = ref true and angle_mutant = ref false and pauli_mutant = ref false in
      List.iter
        (fun m0 ->
          List.iter
            (fun m1 ->
              List.iter
                (fun eigen ->
                  let theta = (if rneg then -1. else 1.) *. Float.pi /. 8. in
                  let sign = if m0 && m1 then -1. else 1. in
                  let expected =
                    Complex.
                      {
                        re = 0.5 *. sign *. cos (-.theta *. float_of_int eigen);
                        im = 0.5 *. sign *. sin (-.theta *. float_of_int eigen);
                      }
                  in
                  let agrees z = Complex.norm (Complex.sub z expected) < 1e-12 in
                  good :=
                    !good
                    && agrees
                         (amplitude ~angle_choice:correction_when ~final_pauli:has_final_pauli m0 m1 eigen);
                  angle_mutant :=
                    !angle_mutant
                    || not
                         (agrees
                            (amplitude ~angle_choice:(not correction_when) ~final_pauli:true m0 m1 eigen));
                  pauli_mutant :=
                    !pauli_mutant
                    || not (agrees (amplitude ~angle_choice:correction_when ~final_pauli:false m0 m1 eigen)))
                [ 1; -1 ])
            [ false; true ])
        [ false; true ];
      check "external synthesis branch Kraus operators match rotation on both eigenspaces" !good;
      check "wrong synthesis sign choice is rejected" !angle_mutant;
      check "missing output Pauli correction is rejected" !pauli_mutant)
    [ false; true ]
