(* A rotation of any angle made on an ancilla: the helper gadget, its branches and its lowering. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let () =
  List.iter
    (fun negative ->
      List.iter
        (fun exponent ->
          let request =
            PpmRot
              {
                pneg = negative;
                paxis = [ factor Z 0 ];
                pexp = Lit exponent;
                pmagic = Lit 17;
                anc_lo = Lit 3;
                anc_hi = Lit 6;
                c_lo = Lit 4;
                c_hi = Lit 9;
              }
          in
          let recipe = Beverland_psspc.external_synthesis request in
          let items = Measurement_lowering.flatten_items recipe in
          let synth = { qubit = Lit 0; kind = Z; reg = Anc; sel = None } in
          let head = List.filteri (fun i _ -> i < 8) items in
          check "symbolic helper prepares plus and measures the data parity"
            (List.hd head = PrepMagic (YPlus, Lit 0)
            && Fused_ccz.quarter_items [ synth ] true (List.filteri (fun i _ -> i > 0 && i < 7) head)
            && List.nth head 7 = MeasP ([ factor Z 0; synth ], Ppmc.m_at (Lit 0) 2));
          let sign0, sign1 =
            match List.filteri (fun i _ -> i >= 8) items with
            | [ CondNot (z, PpmRot a); Cond (o, PpmRot b); MeasP ([ x ], dst); Cond (last, FrameP [ data ]) ]
              when z = o
                   && z = Ppmc.m_at (Lit 0) 2
                   && dst = last
                   && dst = Ppmc.m_at (Lit 0) 3
                   && x = { synth with kind = X }
                   && data = factor Z 0 ->
                let resources r =
                  match r with
                  | PpmRot r -> (r.pexp, r.pmagic, r.anc_lo, r.anc_hi, r.c_lo, r.c_hi)
                  | _ -> assert false
                in
                check "both outcome branches retain every declared synthesis resource field"
                  (resources (PpmRot a) = resources request
                  && resources (PpmRot b) = resources request
                  && a.paxis = [ synth ] && b.paxis = [ synth ]);
                (a.pneg, b.pneg)
            | _ -> failwith "symbolic external synthesis lost its private records or branch correction"
          in
          check "opposite synthesis signs are tied to the parity outcome"
            (sign0 = negative && sign1 <> negative);
          let count_costs = Ppmc.fold_counts (Ppmc.counts_with [] recipe) in
          check "the existing counter conservatively adds exclusive service branches"
            (count_costs.magic_t = Lit 34);
          check "symbolic synthesis executes no data Clifford quarter" (Pbc_frame.data_quarters recipe = 0);
          let theta = Float.pi /. (2. ** float exponent) in
          let amplitude ~flip_sign ~omit_pauli m0 m1 eig =
            let bit = eig = -1 in
            let anc_bit = bit <> m0 in
            let sign = if (if m0 then sign1 else sign0) <> flip_sign then -1. else 1. in
            let theta = theta *. sign in
            let z = if anc_bit then -1. else 1. in
            let read = if m1 && anc_bit then -1. else 1. in
            let correction = if m1 && bit && not omit_pauli then -1. else 1. in
            Complex.
              {
                re = 0.5 *. read *. correction *. cos (-.theta *. z);
                im = 0.5 *. read *. correction *. sin (-.theta *. z);
              }
          in
          let wrong_sign = ref false and missing_pauli = ref false in
          List.iter
            (fun m0 ->
              List.iter
                (fun m1 ->
                  (* One data eigenspace bit and two coherent spectator bits; preserving
         the complex columns also preserves arbitrary entangled inputs. *)
                  let incoming =
                    Array.init 8 (fun i -> { Complex.re = float (i + 1) /. 20.; im = float (7 - i) /. 30. })
                  in
                  Array.iteri
                    (fun i input ->
                      let eig = if i land 1 = 0 then 1 else -1 in
                      let phi = theta *. (if negative then -1. else 1.) *. float eig in
                      let branch_sign = if m0 && m1 then -1. else 1. in
                      let expected =
                        Complex.mul input
                          Complex.
                            { re = 0.5 *. branch_sign *. cos (-.phi); im = 0.5 *. branch_sign *. sin (-.phi) }
                      in
                      let agrees z = Complex.norm (Complex.sub (Complex.mul input z) expected) < 1e-12 in
                      check
                        "symbolic phase kickback preserves coherent data/spectator amplitudes on every branch"
                        (agrees (amplitude ~flip_sign:false ~omit_pauli:false m0 m1 eig));
                      if not (agrees (amplitude ~flip_sign:true ~omit_pauli:false m0 m1 eig)) then
                        wrong_sign := true;
                      if not (agrees (amplitude ~flip_sign:false ~omit_pauli:true m0 m1 eig)) then
                        missing_pauli := true)
                    incoming)
                [ false; true ])
            [ false; true ];
          check "symbolic helper rejects the reversed angle mutation" !wrong_sign;
          check "symbolic helper rejects the omitted data correction mutation" !missing_pauli;
          let source =
            {
              empty_file with
              prog_qubits = Some (Lit 1);
              prog_bits = Some (Lit 0);
              prog_body = Some (seq_all [ request; request ]);
            }
          in
          let transformed, n = Beverland_psspc.delegate_synthesis source in
          check "two symbolic sites share one scoped helper declaration"
            (n = 2 && List.length transformed.gadgets = 1);
          let r1 = Rules1.compile (Code.of_name "surface" 3) transformed in
          let chain = Lower_passes.compile (Code.of_name "surface" 3) transformed in
          check "existing call allocator accepts repeated symbolic helpers"
            (r1.refusals = [] && chain.refusals = []);
          check "helper lowering agrees between existing allocators"
            (Qec_print.render r1.file = Qec_print.render chain.file);
          let control = { creg = C; cidx = Lit 0 } in
          let source =
            {
              source with
              prog_bits = Some (Lit 1);
              prog_body =
                Some
                  (seq_all
                     [ MeasP ([ factor Z 0 ], control); Cond (control, request); CondNot (control, request) ]);
            }
          in
          let translated, _ = Beverland_psspc.delegate_synthesis source in
          check "external source measurement guard retains its C record around private helpers"
            (match Option.map Measurement_lowering.flatten_items translated.prog_body with
            | Some [ MeasP (_, dst); Cond (a, Call _); CondNot (b, Call _) ] ->
                dst = control && a = control && b = control
            | _ -> false);
          let lowered = Qec_lowering.compile (Code.of_name "surface" 3) translated in
          check "guarded repeated helpers lower with private scratch records" (lowered.refusals = []))
        [ 2; 3; 4; 9 ])
    [ false; true ];
  (* `--data-axis-synthesis`: the request stays on its source data axis for the compiler's own
     word walk (`prepare_qec --opt synth-rotations`), with no private kickback helper *)
  let data_request =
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
  let data_source =
    { empty_file with prog_qubits = Some (Lit 1); prog_bits = Some (Lit 0); prog_body = Some data_request }
  in
  let rec data_rot = function
    | PpmRot r -> r.paxis <> [] && List.for_all (fun f -> f.reg = Q) r.paxis
    | App (a, b) -> data_rot a || data_rot b
    | _ -> false
  in
  let kept = Beverland_psspc.transform ~data_axis_synthesis:true data_source in
  check "data-axis synthesis keeps the request on its data axis"
    (kept.Beverland_psspc.synthesis_sites = 0
    && kept.transformed.gadgets = []
    && Option.fold ~none:false ~some:data_rot kept.transformed.prog_body);
  let delegated = Beverland_psspc.transform data_source in
  check "default synthesis still delegates the request to a kickback helper"
    (delegated.Beverland_psspc.synthesis_sites = 1
    && not (Option.fold ~none:false ~some:data_rot delegated.transformed.prog_body))
