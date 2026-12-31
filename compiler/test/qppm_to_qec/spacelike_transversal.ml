(* `pipeline-carry` past transversal Cliffords (Spacelike, Zhou2025 F14): a deferred frame passing a transversal
   gate is conjugated by it.
   - `conjugate_frame` agrees with the stabilizer simulator's conjugation, Pauli by Pauli, for CX, XCX and CZ on two
     blocks and H, S and Sdg on one, logical by logical, a third block untouched;
   - the rewrite: a frame X on the control, deferred past a transversal CX, corrects a later Z read of the target (and
     of the control); with the CX removed, the target's read is not corrected;
   - a record-selected factor is refused. *)
open Formalrv_compile
open Qec_ast

let fails = ref 0

let check what ok =
  if not ok then (
    incr fails;
    Printf.printf "FAIL %s\n" what)
  else Printf.printf "ok   %s\n" what

let fac ?(logical = 0) patch kind =
  {
    lfam = "LogicData";
    patch = Gexpr.Lit patch;
    logical = Gexpr.Lit logical;
    lkind = kind;
    bound_depth = 0;
    lsel = None;
  }

let block patch = Qec_ast.block_factor "LogicData" (Gexpr.Lit patch)

(* qubit of (patch, logical): patches 0..2, logicals 0..1 *)
let q (f : lfactor) =
  ((match Gexpr.fold f.patch with Gexpr.Lit p -> p | _ -> assert false) * 2)
  + match Gexpr.fold f.logical with Gexpr.Lit l -> l | _ -> assert false

let n = 6

let row_of (tg : ltarget) =
  Sysc_stab.pauli_row n
    (List.map
       (fun f ->
         (q f, match f.lkind with Qppm_ast.X -> Code.PX | Qppm_ast.Y -> Code.PY | Qppm_ast.Z -> Code.PZ))
       tg)

let sites tg = List.sort compare (Sysc_stab.row_sites (row_of tg) n)

let physical gate blocks : Sysc_stab.rgate array =
  let qs b l = q { (block b) with logical = Gexpr.Lit l } in
  Array.of_list
    (List.concat
       (List.init 2 (fun l ->
            match (gate, blocks) with
            | "CX", [ a; b ] -> Sysc_stab.rgates2 "CNOT" (qs a l) (qs b l)
            | "CZ", [ a; b ] -> Sysc_stab.rgates2 "CZ" (qs a l) (qs b l)
            | "XCX", [ a; b ] ->
                Sysc_stab.rgates1 "H" (qs a l)
                @ Sysc_stab.rgates2 "CNOT" (qs a l) (qs b l)
                @ Sysc_stab.rgates1 "H" (qs a l)
            | g, [ a ] -> Sysc_stab.rgates1 g (qs a l)
            | _ -> assert false)))

let paulis = [ None; Some Qppm_ast.X; Some Qppm_ast.Y; Some Qppm_ast.Z ]

let () =
  let total = ref 0 and agree = ref 0 in
  List.iter
    (fun (gate, blocks) ->
      (* every Pauli on (patch 0, 1, 2) x (logical 0, 1) with at most one letter per qubit, sampled on a grid *)
      List.iter
        (fun a ->
          List.iter
            (fun b ->
              List.iter
                (fun c ->
                  List.iter
                    (fun l ->
                      let tg =
                        List.filter_map
                          (fun x -> x)
                          [
                            Option.map (fac ~logical:l 0) a;
                            Option.map (fac ~logical:l 1) b;
                            Option.map (fac ~logical:(1 - l) 2) c;
                          ]
                      in
                      if tg <> [] then begin
                        incr total;
                        let got = Spacelike.conjugate_frame gate (List.map block blocks) tg in
                        let want = Sysc_transversal.conjugate (physical gate blocks) (row_of tg) in
                        if sites got = List.sort compare (Sysc_stab.row_sites want n) then incr agree
                        else
                          Printf.printf "  %s on %s: differs\n" gate
                            (String.concat "," (List.map string_of_int blocks))
                      end)
                    [ 0; 1 ])
                paulis)
            paulis)
        paulis)
    [
      ("CX", [ 0; 1 ]);
      ("CX", [ 1; 0 ]);
      ("XCX", [ 0; 1 ]);
      ("CZ", [ 0; 1 ]);
      ("H", [ 0 ]);
      ("S", [ 1 ]);
      ("Sdg", [ 0 ]);
    ];
  check
    (Printf.sprintf "conjugation agrees with the stabilizer simulator (%d of %d frames)" !agree !total)
    (!agree = !total && !total > 300);
  (* the rewrite *)
  let band lo = { lo = Gexpr.Lit lo; hi = Gexpr.Lit (lo + 1) } in
  let sel lo = SelBits (CRec, band lo, 0) in
  let prog ~with_cx =
    Spacelike.seq_of
      ([ Stmt (MeasLogical (fac 3 Qppm_ast.Z, band 0)); Stmt (CondFrame ([ sel 0 ], [ fac 1 Qppm_ast.X ])) ]
      @ (if with_cx then [ Stmt (Transversal { tgate = "CX"; tblocks = [ block 1; block 2 ] }) ] else [])
      @ [
          Stmt (MeasLogical (fac 2 Qppm_ast.Z, band 1));
          Stmt (MeasLogical (fac 1 Qppm_ast.Z, band 2));
          Stmt (CondFrame ([ sel 1 ], [ fac 4 Qppm_ast.Z ]));
          Stmt (CondFrame ([ sel 2 ], [ fac 5 Qppm_ast.Z ]));
        ])
  in
  let reads_corrected p bit =
    (* a parity onto a fresh bit reads the record of [bit] and of the frame's condition (bit 0) *)
    List.exists
      (function
        | Stmt (ParityRec (_, _, _, [ SelBits (CRec, b, _) ], _)) -> (
            match (Gexpr.fold b.lo, Gexpr.fold b.hi) with
            | lo, hi ->
                let mentions v e = Gexpr.mentions v e in
                (mentions "rv_spacelike" lo || mentions "rv_spacelike" hi)
                &&
                let at0 = Gexpr.fold (Gexpr.subst_idx [ ("rv_spacelike", Gexpr.Lit 0) ] lo)
                and at1 = Gexpr.fold (Gexpr.subst_idx [ ("rv_spacelike", Gexpr.Lit 1) ] lo) in
                List.sort compare [ at0; at1 ] = List.sort compare [ Gexpr.Lit bit; Gexpr.Lit 0 ])
        | _ -> false)
      (Spacelike.flatten p)
  in
  let with_cx =
    Spacelike.rewrite ~hoisted:(fun _ -> false) ~fresh_bits:10 ~defer_frames:true (prog ~with_cx:true)
  in
  let without =
    Spacelike.rewrite ~hoisted:(fun _ -> false) ~fresh_bits:10 ~defer_frames:true (prog ~with_cx:false)
  in
  if Sys.getenv_opt "SPACELIKE_PRINT" = Some "1" then
    List.iter print_endline (Qec_print.prog_lines "LogicData" 0 with_cx);
  check "with the CX: the target's read is corrected by the frame's condition" (reads_corrected with_cx 1);
  check "with the CX: the control's read is corrected too" (reads_corrected with_cx 2);
  check "without the CX: the target's read is not corrected" (not (reads_corrected without 1));
  check "without the CX: the control's read is corrected" (reads_corrected without 2);
  let refused =
    try
      ignore
        (Spacelike.conjugate_frame "CX"
           [ block 0; block 1 ]
           [ { (fac 0 Qppm_ast.X) with lsel = Some (sel 0) } ]);
      false
    with Spacelike.Unsupported _ -> true
  in
  check "a record-selected factor past a transversal gate is refused" refused;
  if !fails > 0 then (
    Printf.printf "%d checks failed\n" !fails;
    exit 1)
