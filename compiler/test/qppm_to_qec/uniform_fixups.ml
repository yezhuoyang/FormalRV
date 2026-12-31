(* The uniform fix-up of a CCZ teleport (Fused_ccz.uniform_fused, `--opt uniform-fixups`), checked exactly on the
   stabilizer simulator with symbolic outcomes (Sysc_stab: one run covers every measurement branch).

   A CX or CZ fix-up selected by a record m runs its two data measurements whether or not it is needed, on two fresh
   blocks x in |+> and y in |0>: M(P1 Z_x) -> d1, M(X_y P2) -> d2; when needed, the Bell measurement M(Z_x Z_y) -> b1,
   M(X_x X_y) -> b2; then M(X_x) -> r1, M(Z_y) -> r2 (P1 = Z on the control; P2 = X on the target for CX, Z for CZ).
   Frames: needed, P1 on d2 and b2, P2 on d1 and b1; not needed, P1 on r1, P2 on r2. The needed branch must be the
   gate and the other the identity, for every outcome; R1's one-block gadget (`lower_fused`) is checked too.

   The data qubits b and c are each paired with a reference qubit in a Bell state, so the stabilizer state is the
   channel's Choi state: the channel is the gate U exactly when U(X_b) X_Rb, U(Z_b) Z_Rb, U(X_c) X_Rc, U(Z_c) Z_Rc
   are stabilizers with sign + (a constant, no outcome variable). *)
open Formalrv_compile
open Sysc_stab

let check label ok =
  if not ok then (
    Printf.printf "FAIL uniform fix-ups: %s\n" label;
    exit 1)

let b = 0
and c = 1
and x = 2
and y = 3
and rb = 4
and rc = 5

(* apply the Pauli [sites] when [cond] (an affine form in the outcomes) is 1 *)
let frame (t : t) (cond : aff) (sites : (int * Code.pauli) list) =
  let p = pauli_row t.n sites in
  Array.iter (fun r -> if anticommutes t.n r p then r.s <- axor r.s cond) t.rows

(* b and c Bell-paired with their references; x in |+>, y in |0> *)
let start () =
  let t = create 6 in
  h t b;
  cnot t b rb;
  h t c;
  cnot t c rc;
  h t x;
  t

let holds t sites = match sign_of t sites with Some s -> s = aconst false | None -> false
let is_gate t images = List.for_all (fun (img, r) -> holds t (img @ [ r ])) images

let identity =
  [
    ([ (b, Code.PX) ], (rb, Code.PX));
    ([ (b, Code.PZ) ], (rb, Code.PZ));
    ([ (c, Code.PX) ], (rc, Code.PX));
    ([ (c, Code.PZ) ], (rc, Code.PZ));
  ]

let () =
  List.iter
    (fun (name, p2, gate) ->
      let p1 = [ (b, Code.PZ) ] and p2s = [ (c, p2) ] in
      (* R1's one-block gadget (`lower_fused`) *)
      let t = start () in
      let s1 = measure t [ (b, Code.PZ); (x, Code.PZ) ] in
      let s2 = measure t [ (x, Code.PX); (c, p2) ] in
      let s3 = measure t [ (x, Code.PZ) ] in
      frame t s2 p1;
      frame t s1 p2s;
      frame t s3 p2s;
      check (name ^ ": R1's one-block gadget is the gate for every outcome") (is_gate t gate);
      (* the uniform form *)
      let run needed =
        let t = start () in
        let d1 = measure t [ (b, Code.PZ); (x, Code.PZ) ] in
        let d2 = measure t [ (y, Code.PX); (c, p2) ] in
        let bell =
          if needed then
            Some (measure t [ (x, Code.PZ); (y, Code.PZ) ], measure t [ (x, Code.PX); (y, Code.PX) ])
          else None
        in
        let r1 = measure t [ (x, Code.PX) ] in
        let r2 = measure t [ (y, Code.PZ) ] in
        (match bell with
        | Some (b1, b2) ->
            frame t d2 p1;
            frame t b2 p1;
            frame t d1 p2s;
            frame t b1 p2s
        | None ->
            frame t r1 p1;
            frame t r2 p2s);
        t
      in
      check (name ^ ": the uniform form, needed, is the gate for every outcome") (is_gate (run true) gate);
      check
        (name ^ ": the uniform form, not needed, is the identity for every outcome")
        (is_gate (run false) identity);
      (* the two branches differ: the Bell measurement is what makes the gate *)
      check (name ^ ": the not-needed branch is not the gate") (not (is_gate (run false) gate)))
    [
      ( "CX",
        Code.PX,
        [
          ([ (b, Code.PX); (c, Code.PX) ], (rb, Code.PX));
          ([ (b, Code.PZ) ], (rb, Code.PZ));
          ([ (c, Code.PX) ], (rc, Code.PX));
          ([ (b, Code.PZ); (c, Code.PZ) ], (rc, Code.PZ));
        ] );
      ( "CZ",
        Code.PZ,
        [
          ([ (b, Code.PX); (c, Code.PZ) ], (rb, Code.PX));
          ([ (b, Code.PZ) ], (rb, Code.PZ));
          ([ (b, Code.PZ); (c, Code.PX) ], (rc, Code.PX));
          ([ (c, Code.PZ) ], (rc, Code.PZ));
        ] );
    ];
  (* the dummy product of a completed window (Surgery_windows_pass, `window-completion`): P_d x Z_N with N in |+>,
     then X_N, frame P_d on that readout; and P_d x X_N with N in |0>, then Z_N: the identity on every outcome *)
  List.iter
    (fun (pname, p, port, readout, prepare) ->
      let t = create 6 in
      h t b;
      cnot t b rb;
      h t c;
      cnot t c rc;
      prepare t;
      let _ = measure t ([ (b, p) ] @ [ (x, port) ]) in
      let r = measure t [ (x, readout) ] in
      frame t r [ (b, p) ];
      check ("a dummy product " ^ pname ^ " is the identity for every outcome") (is_gate t identity))
    [
      ("Z_d x Z_N, N in |+>", Code.PZ, Code.PZ, Code.PX, fun t -> h t x);
      ("X_d x Z_N, N in |+>", Code.PX, Code.PZ, Code.PX, fun t -> h t x);
      ("Z_d x X_N, N in |0>", Code.PZ, Code.PX, Code.PZ, fun _ -> ());
      ("X_d x X_N, N in |0>", Code.PX, Code.PX, Code.PZ, fun _ -> ());
    ];
  (* a completed single-body window's real product: P_d x Z_N with N in |0> leaves the state a measurement of P_d
     leaves, with the same outcome (P_d stabilizes it with the outcome's sign; the other Choi stabilizers that
     commute with P_d are kept) *)
  List.iter
    (fun (pname, p) ->
      let t = create 6 in
      h t b;
      cnot t b rb;
      h t c;
      cnot t c rc;
      let s = measure t [ (b, p); (x, Code.PZ) ] in
      check
        ("a real product " ^ pname ^ " x Z_N, N in |0>, measures " ^ pname)
        (sign_of t [ (b, p) ] = Some s
        && holds t [ (c, Code.PX); (rc, Code.PX) ]
        && holds t [ (c, Code.PZ); (rc, Code.PZ) ]
        && holds t [ (b, p); (rb, p) ]))
    [ ("Z_d", Code.PZ); ("X_d", Code.PX) ];
  (* R1's guard rule: a measured uncompute `H a; measure a -> c; when c: H t; CX(s, t); H t; X a` (the decoded
     lookup's cell, GE2019's AND uncompute) is the uniform fix-up then the frame on a: no merge on a data qubit
     stays under a guard.  Without `uniform-fixups` the CZ's data merges are guarded. *)
  let guarded_data uniform =
    let trivial : Code.block =
      {
        name = "Trivial";
        n = 1;
        k = 1;
        d = 1;
        stabs = [];
        log_x = [ Code.uniform Code.PX [ 0 ] ];
        log_z = [ Code.uniform Code.PZ [ 0 ] ];
        phases = [];
        tgates = [];
      }
    in
    let open Gexpr in
    let body =
      Prog.CSeq
        (Prog.CH (Lit 2), Prog.CSeq (Prog.CCXg (Lit 1, Lit 2), Prog.CSeq (Prog.CH (Lit 2), Prog.CX_ (Lit 0))))
    in
    let circ =
      Prog.CSeq (Prog.CH (Lit 0), Prog.CSeq (Prog.CMeasure (Lit 0, Lit 0), Prog.CCif (Lit 0, body)))
    in
    Fused_ccz.uniform_fixups := uniform;
    Fused_two_qubit.fuse_cx_enabled := true;
    Fused_two_qubit.fuse_cz_enabled := true;
    Fused_two_qubit.fuse_hcxh_enabled := true;
    Fused_two_qubit.fused_hcxh_count := 0;
    let qec, _, _ =
      Statement_lowering.lower_in (Lowering_context.ctx_of_code trivial) [] [] 0 (Passes.to_ppm circ)
    in
    Fused_ccz.uniform_fixups := false;
    Fused_two_qubit.fuse_cx_enabled := false;
    Fused_two_qubit.fuse_cz_enabled := false;
    Fused_two_qubit.fuse_hcxh_enabled := false;
    check "the guarded H.CX.H is one fused CZ" (!Fused_two_qubit.fused_hcxh_count = 1);
    let rec count inside = function
      | Qec_ast.Stmt (Qec_ast.MergeOp (t, _)) ->
          if inside && List.exists (fun (f : Qec_ast.lfactor) -> f.lfam <> "LogicalAncilla") t then 1 else 0
      | Qec_ast.Seq (a, b) -> count inside a + count inside b
      | Qec_ast.Guard (_, p) -> count true p
      | Qec_ast.ForRange (_, _, _, p) -> count inside p
      | _ -> 0
    in
    count false qec
  in
  check "a measured uncompute's fix-up is uniform: no data merge under its guard" (guarded_data true = 0);
  check "without uniform-fixups its data merges are guarded" (guarded_data false > 0);
  print_endline
    "uniform fix-ups: R1's gadget and the uniform form, needed, are the CX and CZ gates; not needed, the \
     identity; dummy products are the identity; a |0> port measures the data product (exact, every outcome); \
     a measured uncompute's guarded H.CX.H and flip lower uniformly"
