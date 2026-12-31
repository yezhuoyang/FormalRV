(* The four-T CCZ on ancillas: its action on every column, and the helper gadget that the transform prints. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks
open Ccz_instrument

let () =
  let mutants =
    [
      ccz_source ~copy_correction:false ~data_correction:true ~jones_correction:true ();
      ccz_source ~copy_correction:true ~data_correction:false ~jones_correction:true ();
      ccz_source ~copy_correction:true ~data_correction:true ~jones_correction:false ();
    ]
  in
  let detected = Array.make 3 false in
  for outcome = 0 to 127 do
    for input = 0 to 7 do
      let scale = Complex.{ re = (if input = 7 then -1. else 1.) /. Float.sqrt 128.; im = 0. } in
      check "four-T external CCZ preserves every coherent column and resets all work rails"
        (Source_branch.agrees (Source_branch.branch ~qubits:8 ~input ~outcome exact) input scale);
      List.iteri
        (fun i mutant ->
          if not detected.(i) then
            detected.(i) <-
              not (Source_branch.agrees (Source_branch.branch ~qubits:8 ~input ~outcome mutant) input scale))
        mutants
    done
  done;
  Array.iter (check "omitted copy, output or Jones correction changes a coherent branch") detected;
  (* Two negative eigenvalue bits, with H on one data wire, exercise a
     non-diagonal coherent channel using the same source/Jones instrument. *)
  let signed =
    Jones_toffoli.seq
      [
        Prog.CH (Lit 0);
        ccz_source ~negative:5 ~copy_correction:true ~data_correction:true ~jones_correction:true ();
        Prog.CH (Lit 0);
      ]
  in
  List.iter
    (fun outcome ->
      for input = 0 to 7 do
        let control = input land 2 <> 0 && input land 4 = 0 in
        let output = if control then input lxor 1 else input in
        let branch_negative = (outcome lsr 4) lxor (outcome lsr 6) land 1 <> 0 in
        let scale =
          Complex.{ re = (if control <> branch_negative then -1. else 1.) /. Float.sqrt 128.; im = 0. }
        in
        check "signed CCZ copy bits preserve coherent H-basis branches"
          (Source_branch.agrees (Source_branch.branch ~qubits:8 ~input ~outcome signed) output scale)
      done)
    [ 0; 1; 18; 127 ];
  let zaxes = List.init 3 (fun i -> [ factor Z i ]) in
  let recipe = Psspc_magic_states.external_ccz zaxes in
  let counts = Ppmc.fold_counts (Ppmc.counts_with [] recipe) in
  check "external CCZ consumes exactly four T states" (counts.magic_t = Lit 4);
  check "external CCZ performs all non-Pauli synthesis off the data" (Pbc_frame.data_quarters recipe = 0);
  let writes = Hashtbl.create 128 and prepared = Hashtbl.create 64 and couplings = ref [] in
  let address e =
    if not (Prog.closed_e e) then failwith "open external CCZ private address" else Prog.eval0 e
  in
  let record s =
    check "CCZ outcomes stay private M records" (s.creg = M);
    address s.cidx
  in
  let factors fs =
    List.iter
      (fun f ->
        match f.reg with
        | Q -> check "CCZ data uses only the original three Z operands" (List.mem f (List.concat zaxes))
        | Anc ->
            check "CCZ synthesis rail was prepared before every use" (Hashtbl.mem prepared (address f.qubit)))
      fs
  in
  let rec inspect = function
    | App (a, b) ->
        inspect a;
        inspect b
    | Cond (s, b) ->
        check "CCZ guards use preceding private outcomes" (Hashtbl.mem writes (record s));
        inspect b
    | PrepMagic (_, a) ->
        let a = address a in
        check "CCZ and Jones private preparation slots never collide" (not (Hashtbl.mem prepared a));
        Hashtbl.add prepared a ()
    | MeasP (fs, s) ->
        factors fs;
        let r = record s in
        check "CCZ private records are each written once" (not (Hashtbl.mem writes r));
        Hashtbl.add writes r ();
        if List.exists (fun f -> f.reg = Q) fs then couplings := (fs, r) :: !couplings
    | FrameP fs -> factors fs
    | Nop -> ()
    | _ -> failwith "unexpected external CCZ helper constructor"
  in
  inspect recipe;
  check "external CCZ uses exactly the three corrected data/synthesis couplings"
    (List.rev !couplings
    = List.init 3 (fun i -> ([ factor Z i; { qubit = Lit i; reg = Anc; kind = Z; sel = None } ], 6 + i)));
  let items = Measurement_lowering.flatten_items recipe in
  let take n xs = List.filteri (fun i _ -> i < n) xs and drop n xs = List.filteri (fun i _ -> i >= n) xs in
  List.iteri
    (fun i axis ->
      let synth = { qubit = Lit i; reg = Anc; kind = Z; sel = None } in
      check "actual CCZ helper prepares each synthesis rail in plus"
        (List.nth items (7 * i) = PrepMagic (YPlus, Lit i)
        && Fused_ccz.quarter_items [ synth ] true (take 6 (drop ((7 * i) + 1) items)));
      check "actual CCZ parity outcome corrects its own copied synthesis bit"
        (take 2 (drop (21 + (2 * i)) items)
        = [
            MeasP (axis @ [ synth ], Ppmc.m_at (Lit 0) (6 + i));
            Cond (Ppmc.m_at (Lit 0) (6 + i), FrameP [ { synth with kind = X } ]);
          ]);
      check "actual CCZ synthesis readout corrects the corresponding data bit"
        (take 2 (drop (List.length items - 6 + (2 * i)) items)
        = [
            MeasP ([ { synth with kind = X } ], Ppmc.m_at (Lit 0) (9 + i));
            Cond (Ppmc.m_at (Lit 0) (9 + i), FrameP axis);
          ]))
    zaxes;
  let text = "program[q: 3, c: 0]:\n" ^ String.concat "\n" (Ppmc.render_body 2 recipe) ^ "\n" in
  check "external CCZ uses existing syntax without losing its private scopes"
    (Option.map Passes.flat (Qppm_parse.parse_file text).prog_body = Some (Passes.flat recipe));
  List.iter
    (fun axes ->
      check "external CCZ rejects unsupported or aliased axes"
        (match Psspc_magic_states.external_ccz axes with exception Invalid_argument _ -> true | _ -> false))
    [
      [ []; [ factor Z 1 ]; [ factor Z 2 ] ];
      [ [ factor X 0 ]; [ factor Z 1 ]; [ factor Z 2 ] ];
      [ [ factor Z 0 ]; [ factor Z 0 ]; [ factor Z 2 ] ];
    ]
