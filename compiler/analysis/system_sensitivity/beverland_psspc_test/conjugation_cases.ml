(* A quarter rotation moved through a Pauli measurement: the signed image, and the quarters that merge or cancel. *)

open Formalrv_compile
open Gexpr
open Qppm_ast
open Psspc_checks

let axis n word =
  List.filter_map
    (fun q ->
      match (word lsr (2 * q)) land 3 with
      | 0 -> None
      | 1 -> Some (factor X q)
      | 2 -> Some (factor Y q)
      | _ -> Some (factor Z q))
    (List.init n Fun.id)

(* Independent Clifford conjugation through the existing stabilizer simulator:
   map the generator to Z with H/S and CNOT, apply S or Sdag, then undo the map.
   This uses tableau gate rules rather than Surgery_algebra's Pauli product. *)
let reference n (q : Frame_quarters.quarter) fs =
  let row =
    Sysc_stab.pauli_row n (List.map (fun f -> (Prog.eval0 f.qubit, Surgery_algebra.code_pauli f.kind)) fs)
  in
  let operations =
    List.concat_map
      (fun f ->
        let i = Prog.eval0 f.qubit in
        match f.kind with X -> [ ("H", i, None) ] | Y -> [ ("Sdg", i, None); ("H", i, None) ] | Z -> [])
      q.rotation.raxis
  in
  let pivot = Prog.eval0 (List.hd q.rotation.raxis).qubit in
  let operations =
    operations
    @ List.filter_map
        (fun f ->
          let i = Prog.eval0 f.qubit in
          if i = pivot then None else Some ("CNOT", i, Some pivot))
        q.rotation.raxis
  in
  let apply (name, a, b) =
    List.iter
      (fun g -> Sysc_stab.apply_row g row)
      (match b with None -> Sysc_stab.rgates1 name a | Some b -> Sysc_stab.rgates2 name a b)
  in
  List.iter apply operations;
  (* Positive IR quarter is S (exp(-i*pi*Z/4)), so U^dag P U uses Sdag. *)
  apply ((if q.rotation.rneg then "S" else "Sdg"), pivot, None);
  List.iter (fun (name, a, b) -> apply ((if name = "Sdg" then "S" else name), a, b)) (List.rev operations);
  ( row.s.c,
    List.map
      (fun (i, p) -> factor (match p with Code.PX -> X | Code.PY -> Y | Code.PZ -> Z) i)
      (Sysc_stab.row_sites row n) )

let () =
  for n = 1 to 3 do
    let words = 1 lsl (2 * n) in
    for a = 1 to words - 1 do
      for p = 0 to words - 1 do
        List.iter
          (fun negative ->
            let q = quarter ~negative (axis n a) and fs = axis n p in
            check "signed conjugation agrees with independent Clifford tableau"
              (Frame_quarters.conjugate [ q ] fs = reference n q fs))
          [ false; true ]
      done
    done
  done;
  let program = seq_all [ h; Meas (Lit 0, Lit 0) ] in
  let transformed, r = Pbc_frame.apply_generated ~discard_final_quantum:true program in
  check "classical-output H measurement becomes X"
    (Passes.flat transformed = MeasP ([ factor X 0 ], { creg = C; cidx = Lit 0 }));
  check "three Hadamard quarters absorbed" (r.absorbed = 3 && r.materialized = 0);
  let retained, r = Pbc_frame.apply_generated program in
  check "quantum output defaults to retaining its frame"
    (r.materialized = 3 && Pbc_frame.data_quarters retained = 3);
  let retained, _ = Pbc_frame.apply_generated h in
  check "noncommuting equal quarters retain distinct original private capsules"
    (Passes.flat retained = Passes.flat h);
  let boundary_program = seq_all [ h; Call ("opaqueFrameBoundary", [], MapId) ] in
  let left =
    List.fold_left (fun a b -> App (a, b)) Nop (Measurement_lowering.flatten_items boundary_program)
  in
  let control = { creg = C; cidx = Lit 9 } in
  List.iter
    (fun wrap ->
      let a, ra = Pbc_frame.apply_generated (wrap boundary_program)
      and b, rb = Pbc_frame.apply_generated (wrap left) in
      check "frame scope normalization preserves left-associated capsules"
        (Passes.flat a = Passes.flat b && ra = rb && ra.absorbed = 3 && ra.materialized = 3);
      check "quarter inventory normalizes each nested scope"
        (Pbc_frame.data_quarters (wrap boundary_program) = 3 && Pbc_frame.data_quarters (wrap left) = 3))
    [
      (fun p -> p);
      (fun p -> Cond (control, p));
      (fun p -> CondNot (control, p));
      (fun p -> Ite (PNonzero (Var "frameGuard"), p, Nop));
      (fun p -> ForRange ("frameI", Lit 0, Var "frameN", p));
      (fun p -> ForRangeH ("frameI", Lit 0, Var "frameN", p));
      (fun p -> ForRangeDown ("frameI", Var "frameN", p));
      (fun p -> Embed (Var "frameOffset", p));
    ];
  let repeated = seq_all (List.init 128 (fun _ -> boundary_program)) in
  let retained, report = Pbc_frame.apply_generated repeated in
  check "long normalized spine retains every opaque boundary and private capsule"
    (Passes.flat retained = Passes.flat repeated
    && report.absorbed = 384 && report.materialized = 384
    && Pbc_frame.data_quarters retained = 384);
  for n = 1 to 3 do
    for a = 1 to (1 lsl (2 * n)) - 1 do
      List.iter
        (fun negative ->
          let r = { rneg = negative; rexp = Lit 2; raxis = axis n a } in
          let emit rs =
            let p, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rs in
            p
          in
          let paired, report = Pbc_frame.apply_generated (emit [ r; r ]) in
          check "two same-sign quarters become the exact Pauli frame"
            (Passes.flat paired = FrameP r.raxis && report.materialized = 0 && report.cancelled = 2);
          let opposite, report = Pbc_frame.apply_generated (emit [ r; { r with rneg = not negative } ]) in
          check "opposite-sign quarters cancel without a quantum-output discard"
            (Passes.flat opposite = Nop && report.cancelled = 2);
          let tripled, report = Pbc_frame.apply_generated (emit [ r; r; r ]) in
          check "three signed quarters retain one original capsule after the Pauli"
            (Passes.flat tripled = Passes.flat (seq_all [ FrameP r.raxis; emit [ r ] ])
            && report.materialized = 1 && report.cancelled = 2))
        [ false; true ]
    done
  done;
  List.iter
    (fun negative ->
      let z = { rneg = negative; rexp = Lit 2; raxis = [ factor Z 0 ] }
      and x = { rneg = not negative; rexp = Lit 2; raxis = [ factor X 1 ] } in
      let body, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) [ z; x; z ] in
      let expected = seq_all [ FrameP z.raxis; Ppmc.quarter_rot (Add (Lit 0, Lit 1)) (Lit 2) x ] in
      let merged, report = Pbc_frame.apply_generated body in
      check "commuting separation permits merging while retaining the middle capsule"
        (Passes.flat merged = Passes.flat expected && report.materialized = 1))
    [ false; true ]

let () =
  let opposite = quarter [ factor Z 0 ] in
  let signed, _ =
    Pbc_frame.apply_generated ~discard_final_quantum:true
      (seq_all [ opposite.original; MeasP ([ factor X 0 ], { creg = C; cidx = Lit 4 }) ])
  in
  check "negative measured axis preserves the output record"
    (Passes.flat signed
    = seq_all
        [ FrameP [ factor X 0 ]; MeasP ([ factor Y 0 ], { creg = C; cidx = Lit 4 }); FrameP [ factor X 0 ] ]);
  let text = "program[q: 1, c: 5]:\n" ^ String.concat "\n" (Ppmc.render_body 2 signed) ^ "\n" in
  check "transformed signs round-trip through existing parser"
    (Option.map Passes.flat (Qppm_parse.parse_file text).prog_body = Some (Passes.flat signed));
  let twice, r = Pbc_frame.apply_generated (seq_all [ h; h ]) in
  check "Clifford identity is cancelled without discarding quantum state"
    (Passes.flat twice = Nop && r.cancelled = 6 && r.materialized = 0)
