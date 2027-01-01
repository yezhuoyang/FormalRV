(* Which seven-T CCZ cores are replaced by the four-T helper, and which are refused. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let source body = source ~qubits:3 ~bits:1 body
let rotations = Ppmc.ccz_rots_sym (Lit 0) (Lit 1) (Lit 2)

let () =
  let translated, sites =
    Psspc_magic_states.delegate_ccz
      (source (seq_all [ core (rotations @ rotations); MeasP ([ factor Z 0 ], { creg = C; cidx = Lit 0 }) ]))
  in
  check "repeated seven-T cores share one external four-T helper"
    (sites = 2 && List.length translated.gadgets = 1);
  let helper = List.hd translated.gadgets in
  check "CCZ delegation preserves the original data record and repeated helper calls"
    (match Option.map Measurement_lowering.flatten_items translated.prog_body with
    | Some [ Call (a, args, MapId); Call (b, args', MapId); MeasP (_, s) ] ->
        a = helper.gname && b = a
        && args = [ Lit 0; Lit 1; Lit 2 ]
        && args = args' && s.creg = C && s.cidx = Lit 0
    | _ -> false);
  let memo =
    Progc.build_memo
      (List.map (fun g -> Progc.{ qname = g.gname; qparams = g.gparams; qbody = g.gbody }) translated.gadgets)
  in
  let costs = Ppmc.fold_counts (Ppmc.counts_with memo (Option.get translated.prog_body)) in
  check "two delegated CCZ calls charge eight T states" (costs.magic_t = Lit 8);
  List.iter
    (fun change ->
      let mutant =
        List.mapi
          (fun i r ->
            if i = 3 then { r with raxis = List.mapi (fun j f -> if j = 0 then change f else f) r.raxis }
            else r)
          rotations
      in
      let result, n = Psspc_magic_states.delegate_ccz (source (core mutant)) in
      check "CCZ recognition refuses changed pair Pauli, register or selector" (n = 0 && result.gadgets = []))
    [
      (fun f -> { f with kind = X });
      (fun f -> { f with kind = Y });
      (fun f -> { f with reg = Anc });
      (fun f -> { f with sel = Some { creg = C; cidx = Lit 0 } });
    ];
  let rec selected_correction = function
    | App (a, b) -> App (selected_correction a, selected_correction b)
    | Cond (s, b) -> Cond (s, selected_correction b)
    | FrameP fs -> FrameP (List.map (fun f -> { f with sel = Some { creg = C; cidx = Lit 0 } }) fs)
    | p -> p
  in
  let rec public_records = function
    | App (a, b) -> App (public_records a, public_records b)
    | Cond (s, b) -> Cond ({ s with creg = C }, public_records b)
    | MeasP (fs, s) -> MeasP (fs, { s with creg = C })
    | p -> p
  in
  List.iter
    (fun mutant ->
      let _, n = Psspc_magic_states.delegate_ccz (source mutant) in
      check "CCZ delegation refuses correction-only selectors and public outcome records" (n = 0))
    [ selected_correction (core rotations); public_records (core rotations) ];
  let _, n = Psspc_magic_states.delegate_ccz (source (core (Ppmc.ccz_rots_sym (Lit 0) (Lit 1) (Lit 1)))) in
  check "CCZ recognizer refuses aliased source operands" (n = 0);
  check "external CCZ helper name collision is refused without replacing user code"
    (match Psspc_magic_states.delegate_ccz translated with
    | exception Invalid_argument _ -> true
    | _ -> false);
  List.iter
    (fun source ->
      check "external CCZ cannot capture an unresolved source call"
        (match Psspc_magic_states.delegate_ccz source with
        | exception Invalid_argument _ -> true
        | _ -> false))
    [
      source (seq_all [ core rotations; Call ("psspcExternalCCZ", [ Lit 0; Lit 1; Lit 2 ], MapId) ]);
      {
        (source (core rotations)) with
        gadgets =
          [
            {
              gname = "unrelated";
              gparams = [];
              gbody = Call ("psspcExternalCCZ", [ Lit 0; Lit 1; Lit 2 ], MapId);
            };
          ];
      };
    ];
  let malformed =
    { translated with gadgets = List.map (fun g -> { g with gbody = Nop }) translated.gadgets }
  in
  let transport, _, _ = Psspc_magic_states.transport_ccz malformed in
  check "CCZ transport requires the exact generated helper body"
    (transport ~distinct:[] ~bounds:[]
       ~conjugate:(fun axis -> (false, axis))
       (Call ("psspcExternalCCZ", [ Lit 0; Lit 1; Lit 2 ], MapId))
    = None);
  let r1 = Rules1.compile (Code.of_name "surface" 3) translated
  and chain = Lower_passes.compile (Code.of_name "surface" 3) translated in
  check "repeated external CCZ helpers lower through both existing scoped allocators"
    (r1.refusals = [] && chain.refusals = []);
  check "external CCZ private placements agree between both allocators"
    (Qec_print.render r1.file = Qec_print.render chain.file)
