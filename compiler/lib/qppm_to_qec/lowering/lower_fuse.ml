(* The optional passes `fuse-cx` and `fuse-cz` on VQEC (docs/design/QPPM_TO_QEC_PASSES.md §8.11;
   Lean: FormalRV/Compile/Passes/Fuse/FusionAlgebra.lean for the identities).

   R1's policy (`Fused_toffoli.fusable_cx`, `Fused_two_qubit.match_fused`): at every node, the first seventeen
   items of the node's statement spine (`Fused_two_qubit.spine_take`) are ppmc's CX pattern -- three
   `|Y+>` quarter rotations R(Z_c X_t), R(Z_c), R(X_t), each a preparation, two measurements
   and its frames -- or the CZ pattern, R(Z_a), R(Z_b), R(Z_a Z_b).  The pattern becomes one
   leaf, laid out as the lattice-surgery CNOT or CZ (`Fused_two_qubit.lower_fused`); the rest of the
   spine is visited again.  Otherwise the node's children are visited.  A window never crosses
   into a sibling that follows a left-nested subtree, exactly as R1's walk.

   `block-frames`: first of all, a quarter rotation whose data factors are on one
   block is the leaf `BlockFrame`, laid out as the `.qec` statement `frame clifford` (match_block_frame).

   The fused leaf's source meaning is the seventeen leaves' (on the data, both are `CX`, or
   `CZ`: `FusionAlgebra.injections_cx`, `surgery_cx`).  Its layout binds none of the pattern's
   record slots and ports, as R1's. *)

open Gexpr
open Lower_ir

let enabled_cx () = !(Optional_passes.fuse_cx.cell)
let enabled_pair () = !(Optional_passes.fuse_cx_pair.cell)
let enabled_cz () = !(Optional_passes.fuse_cz.cell)

(** `Fused_two_qubit.spine_take` on VQEC: VQEC's `Seq` and `Skip` are the source's `App` and `Nop`. *)
let rec spine_take k (p : prog) : (prog list * prog) option =
  if k = 0 then Some ([], p)
  else
    match p with
    | Seq (Seq (a, b), rest) -> spine_take k (Seq (a, Seq (b, rest)))
    (* R1 with `fuse-cx-pair`: a nested statement list ends in Nop; it is no item. *)
    | Seq (Skip, rest) when enabled_pair () -> spine_take k rest
    | Skip -> None
    | Seq (x, rest) -> Option.map (fun (xs, r) -> (x :: xs, r)) (spine_take (k - 1) rest)
    | x when k = 1 -> Some ([ x ], Skip)
    | _ -> None

let key (e : idx) : idx = norm (fold e)

(** R1's `same` on the factors selection mapped: family, kind, block and logical index. R1 compares the source
    factors' register, kind and qubit; selection maps equal qubits to equal factors. *)
let same (f : Qec_ast.lfactor) (g : Qec_ast.lfactor) : bool =
  String.equal f.lfam g.lfam && f.lkind = g.lkind
  && key f.patch = key g.patch
  && key f.logical = key g.logical

let data = function Data (f, _) -> Some f | _ -> None
let port kind slot = function Port (e, k, _) -> k = kind && key e = key slot | _ -> false

let record (r : Qppm_ast.csite) (r' : Qppm_ast.csite) : bool =
  r.creg = r'.creg && key (of_gexpr r.cidx) = key (of_gexpr r'.cidx)

(** R1's `separated`: another register, or a nonzero constant difference, or a provably positive difference
    either way. *)
let separated (x : Qppm_ast.csite) (y : Qppm_ast.csite) : bool =
  let positive = function Lit n -> n > 0 | _ -> false in
  let kx = key (of_gexpr x.cidx) and ky = key (of_gexpr y.cidx) in
  x.creg <> y.creg
  || (match Measurement_lowering.const_diff kx ky with Some c -> c <> 0 | None -> false)
  || positive (fold (Sub (kx, ky)))
  || positive (fold (Sub (ky, kx)))

let rec distinct = function [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest

let reads records selectors =
  List.length records = List.length selectors && List.for_all2 record records selectors && distinct records

(** R1's `match_fused` on the seventeen leaves, as VQEC. [None] when an item is not a leaf of the pattern, an
    operand is not mapped, or a condition fails. *)
let match_fused (items : prog list) : (gate * operand * operand * idx list * Qppm_ast.csite list) option =
  let all_same f fs = List.for_all (fun g -> match data g with Some g -> same f g | None -> false) fs in
  match items with
  | [
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a0 });
   Leaf (Measure { operands = [ c1; t1; za0 ]; dst = r0; _ });
   Leaf (Measure { operands = [ xa0 ]; dst = r1; _ });
   Leaf (CondFrame (s0, [ c2; t2 ]));
   Leaf (CondFrame (s1, [ c3; t3 ]));
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a1 });
   Leaf (Measure { operands = [ c4; za1 ]; dst = r2; _ });
   Leaf (Measure { operands = [ xa1 ]; dst = r3; _ });
   Leaf (CondFrame (s2, [ c5 ]));
   Leaf (CondFrame (s3, [ c6 ]));
   Leaf (Frame [ c7 ]);
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a2 });
   Leaf (Measure { operands = [ t4; za2 ]; dst = r4; _ });
   Leaf (Measure { operands = [ xa2 ]; dst = r5; _ });
   Leaf (CondFrame (s4, [ t5 ]));
   Leaf (CondFrame (s5, [ t6 ]));
   Leaf (Frame [ t7 ]);
  ] -> (
      match (data c1, data t1) with
      | Some c, Some t
        when c.lkind = Qppm_ast.Z && t.lkind = Qppm_ast.X
             && all_same c [ c2; c3; c4; c5; c6; c7 ]
             && all_same t [ t2; t3; t4; t5; t6; t7 ]
             && port Qppm_ast.Z a0 za0 && port Qppm_ast.X a0 xa0 && port Qppm_ast.Z a1 za1
             && port Qppm_ast.X a1 xa1 && port Qppm_ast.Z a2 za2 && port Qppm_ast.X a2 xa2
             && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ] ->
          Some (CX, c1, t1, [ a0; a1; a2 ], [ r0; r1; r2; r3; r4; r5 ])
      | _ -> None)
  (* R1 with `fuse-cx-pair`: the same CX with its Z_c quarter first, as the Toffoli fusion leaves
     it; the rotations commute.  The names are the arm's above; ports and records are listed in the
     order of the source. *)
  | [
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a1 });
   Leaf (Measure { operands = [ c4; za1 ]; dst = r2; _ });
   Leaf (Measure { operands = [ xa1 ]; dst = r3; _ });
   Leaf (CondFrame (s2, [ c5 ]));
   Leaf (CondFrame (s3, [ c6 ]));
   Leaf (Frame [ c7 ]);
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a0 });
   Leaf (Measure { operands = [ c1; t1; za0 ]; dst = r0; _ });
   Leaf (Measure { operands = [ xa0 ]; dst = r1; _ });
   Leaf (CondFrame (s0, [ c2; t2 ]));
   Leaf (CondFrame (s1, [ c3; t3 ]));
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a2 });
   Leaf (Measure { operands = [ t4; za2 ]; dst = r4; _ });
   Leaf (Measure { operands = [ xa2 ]; dst = r5; _ });
   Leaf (CondFrame (s4, [ t5 ]));
   Leaf (CondFrame (s5, [ t6 ]));
   Leaf (Frame [ t7 ]);
  ]
    when enabled_pair () -> (
      match (data c1, data t1) with
      | Some c, Some t
        when c.lkind = Qppm_ast.Z && t.lkind = Qppm_ast.X
             && all_same c [ c2; c3; c4; c5; c6; c7 ]
             && all_same t [ t2; t3; t4; t5; t6; t7 ]
             && port Qppm_ast.Z a0 za0 && port Qppm_ast.X a0 xa0 && port Qppm_ast.Z a1 za1
             && port Qppm_ast.X a1 xa1 && port Qppm_ast.Z a2 za2 && port Qppm_ast.X a2 xa2
             && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ] ->
          Some (CX, c1, t1, [ a1; a0; a2 ], [ r2; r3; r0; r1; r4; r5 ])
      | _ -> None)
  | [
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a0 });
   Leaf (Measure { operands = [ z1; za0 ]; dst = r0; _ });
   Leaf (Measure { operands = [ xa0 ]; dst = r1; _ });
   Leaf (CondFrame (s0, [ z2 ]));
   Leaf (CondFrame (s1, [ z3 ]));
   Leaf (Frame [ z4 ]);
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a1 });
   Leaf (Measure { operands = [ w1; za1 ]; dst = r2; _ });
   Leaf (Measure { operands = [ xa1 ]; dst = r3; _ });
   Leaf (CondFrame (s2, [ w2 ]));
   Leaf (CondFrame (s3, [ w3 ]));
   Leaf (Frame [ w4 ]);
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a2 });
   Leaf (Measure { operands = [ z5; w5; za2 ]; dst = r4; _ });
   Leaf (Measure { operands = [ xa2 ]; dst = r5; _ });
   Leaf (CondFrame (s4, [ z6; w6 ]));
   Leaf (CondFrame (s5, [ z7; w7 ]));
  ] -> (
      match (data z1, data w1) with
      | Some z, Some w
        when z.lkind = Qppm_ast.Z && w.lkind = Qppm_ast.Z
             && all_same z [ z2; z3; z4; z5; z6; z7 ]
             && all_same w [ w2; w3; w4; w5; w6; w7 ]
             && port Qppm_ast.Z a0 za0 && port Qppm_ast.X a0 xa0 && port Qppm_ast.Z a1 za1
             && port Qppm_ast.X a1 xa1 && port Qppm_ast.Z a2 za2 && port Qppm_ast.X a2 xa2
             && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ] ->
          Some (CZ, z1, w1, [ a0; a1; a2 ], [ r0; r1; r2; r3; r4; r5 ])
      | _ -> None)
  | _ -> None

let enabled_hcxh () = !(Optional_passes.fuse_hcxh.cell)

(** R1's `separated` in `match_hcxh`: another register, or a provably positive difference. *)
let separated_h (x : Qppm_ast.csite) (y : Qppm_ast.csite) : bool =
  let positive = function Lit n -> n > 0 | _ -> false in
  let kx = key (of_gexpr x.cidx) and ky = key (of_gexpr y.cidx) in
  x.creg <> y.creg || positive (fold (Sub (kx, ky))) || positive (fold (Sub (ky, kx)))

let rec distinct_h = function [] -> true | r :: rest -> List.for_all (separated_h r) rest && distinct_h rest

(** Lean's `sdistinct` (`LayoutRules.pdistinct`): another register, or index polynomials (a monus or other
    non-polynomial subterm an atom) where one lies at least one above the other at every point, `sepPoly`; it
    covers `litDistinct` and `posConst`. `6·(j - 1) + 1` against `6·(j - 1)`, which `separated_h`'s folded
    difference leaves open. *)
let separated_p (x : Qppm_ast.csite) (y : Qppm_ast.csite) : bool =
  x.creg <> y.creg
  ||
  let ctx = new_poly_ctx () in
  let poly e = poly_of ctx (fun _ -> false) (key (of_gexpr e)) in
  match (poly x.cidx, poly y.cidx) with
  | Some p, Some q -> (
      let above d =
        match Mono.find_opt [] d with Some c when c >= 1 -> Mono.for_all (fun _ c -> c >= 0) d | _ -> false
      in
      try
        let d = poly_add p (poly_neg q) in
        above d || above (poly_neg d)
      with Poly_overflow -> false)
  | _ -> false

let rec distinct_p = function [] -> true | r :: rest -> List.for_all (separated_p r) rest && distinct_p rest

(** R1's `h_block`: ppmc's `H` on one qubit, three same-sign quarters `R(Z) R(X) R(Z)`, each a `|Y+>` port,
    two measurements and two conditional frames; its qubit (the first quarter's factor), ports and records. *)
let h_block (items : prog list) : (Qec_ast.lfactor * idx list * Qppm_ast.csite list) option =
  let rot kind = function
    | [
        Leaf (Prepare { species = Qppm_ast.YPlus; slot = a });
        Leaf (Measure { operands = [ p; za ]; dst = r; _ });
        Leaf (Measure { operands = [ xa ]; dst = r'; _ });
        Leaf (CondFrame (s, [ p1 ]));
        Leaf (CondFrame (s', [ p2 ]));
      ] -> (
        match (data p, data p1, data p2) with
        | Some f, Some f1, Some f2
          when f.lkind = kind && f1.lkind = kind && f2.lkind = kind
               && key f1.patch = key f.patch
               && key f1.logical = key f.logical
               && key f2.patch = key f.patch
               && key f2.logical = key f.logical
               && String.equal f1.lfam f.lfam && String.equal f2.lfam f.lfam && port Qppm_ast.Z a za
               && port Qppm_ast.X a xa && record r s && record r' s' ->
            Some (f, a, [ r; r' ])
        | _ -> None)
    | _ -> None
  in
  match items with
  | [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14 ] -> (
      match
        ( rot Qppm_ast.Z [ i0; i1; i2; i3; i4 ],
          rot Qppm_ast.X [ i5; i6; i7; i8; i9 ],
          rot Qppm_ast.Z [ i10; i11; i12; i13; i14 ] )
      with
      | Some (z1, a0, ra), Some (x1, a1, rb), Some (z3, a2, rc)
        when String.equal x1.lfam z1.lfam
             && key x1.patch = key z1.patch
             && key x1.logical = key z1.logical
             && String.equal z3.lfam z1.lfam
             && key z3.patch = key z1.patch
             && key z3.logical = key z1.logical ->
          Some (z1, [ a0; a1; a2 ], ra @ rb @ rc)
      | _ -> None)
  | _ -> None

let enabled_reset () = !(Optional_passes.reset_read.cell)

let same_qubit (f : Qec_ast.lfactor) (g : Qec_ast.lfactor) : bool =
  String.equal f.lfam g.lfam && key f.patch = key g.patch && key f.logical = key g.logical

(** R1's `q_keys` on VQEC: the data qubits a guard body names, or [None] for a node the rule cannot see
    through (the rule is then not applied). *)
let rec body_qubits ?(record_ok = fun (_ : Qppm_ast.csite) -> true) (p : prog) : Qec_ast.lfactor list option =
  let of_ops ops =
    if
      List.for_all
        (function
          | Data (f, s) -> f.Qec_ast.lsel = None && Option.fold ~none:true ~some:record_ok s
          | Port (_, _, s) -> Option.fold ~none:true ~some:record_ok s
          | _ -> false)
        ops
    then Some (List.filter_map data ops)
    else None
  in
  match p with
  | Skip | Leaf (Prepare _) -> Some []
  | Leaf (Measure { operands; dst; _ }) when record_ok dst -> of_ops operands
  | Leaf (Frame operands) -> of_ops operands
  | (Leaf (CondFrame (s, operands)) | Leaf (CondFrameNot (s, operands))) when record_ok s -> of_ops operands
  | Seq (a, b) -> (
      match (body_qubits ~record_ok a, body_qubits ~record_ok b) with
      | Some x, Some y -> Some (x @ y)
      | _ -> None)
  | (When (s, b) | WhenNot (s, b)) when record_ok s -> body_qubits ~record_ok b
  | _ -> None

let rec flatten_spine = function Seq (a, b) -> flatten_spine a @ flatten_spine b | Skip -> [] | x -> [ x ]

(** R1's `match_reset_read` on VQEC: ppmc's `H` on q (`h_block`: fifteen leaves), then `measure Z q -> rc`,
    then `when rc: [body; frame X q]`, the records distinct and the body not naming q. With
    `reset-read-transported`, also its Clifford-transported orientation: `measure X`, guarded Z, then the same
    H. The qubit's Z factor, `rc` and the body without its last frame. *)
let match_reset (items : prog list) : (Qec_ast.lfactor * Qppm_ast.csite * prog) option =
  let transported = !(Optional_passes.reset_read_transported.cell) in
  let guarded = function
    | When (s, body) -> Some (s, body)
    (* `read-frames`: the correction alone, as R1 reads it; a guard with nothing else in it desugars to this. *)
    | Leaf (CondFrame (s, factors)) when transported || !(Optional_passes.read_frames.cell) ->
        Some (s, Leaf (Frame factors))
    | _ -> None
  in
  let orientation =
    match items with
    | [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14; (Leaf (Measure _) as meas); guard ]
      ->
        Option.map
          (fun (sc, body) ->
            ( Qppm_ast.Z,
              Qppm_ast.X,
              [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14 ],
              meas,
              sc,
              body ))
          (guarded guard)
    | meas :: guard :: h when transported ->
        Option.map (fun (sc, body) -> (Qppm_ast.X, Qppm_ast.Z, h, meas, sc, body)) (guarded guard)
    | _ -> None
  in
  let unselected = function
    | Data (f, None) -> f.Qec_ast.lsel = None
    | Port (_, _, None) -> true
    | _ -> false
  in
  let plain = function
    | Leaf (Prepare _) -> true
    | Leaf (Measure { operands; _ }) | Leaf (CondFrame (_, operands)) -> List.for_all unselected operands
    | _ -> false
  in
  match orientation with
  | Some
      ( measured_kind,
        correction_kind,
        h,
        Leaf (Measure { operands = [ (Data (zf, None) as z) ]; dst = rc; _ }),
        sc,
        body )
    when zf.lsel = None && List.for_all plain h -> (
      match (h_block h, data z) with
      | Some (q, _, hrecords), Some zf
        when zf.lkind = measured_kind && same_qubit q zf && record rc sc
             && List.for_all (fun r -> r.Qppm_ast.creg = Qppm_ast.M) hrecords
             && distinct (hrecords @ [ rc ]) -> (
          match List.rev (flatten_spine body) with
          | Leaf (Frame [ (Data (xf, None) as fx) ]) :: rest_rev when xf.lsel = None -> (
              match data fx with
              | Some xf when xf.lkind = correction_kind && same_qubit q xf -> (
                  let body' = List.fold_right (fun x acc -> Seq (x, acc)) (List.rev rest_rev) Skip in
                  match body_qubits ~record_ok:(fun r -> List.for_all (separated r) hrecords) body' with
                  | Some named when not (List.exists (same_qubit q) named) -> Some (q, rc, body')
                  | _ -> None)
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

let rec take_n n l =
  if n = 0 then Some ([], l)
  else match l with [] -> None | x :: r -> Option.map (fun (a, b) -> (x :: a, b)) (take_n (n - 1) r)

(** R1's `match_hcxh`: `H_t`, the CX pattern on `(c, t)`, `H_t` is `CZ(c, t)`; the fused gate is the CZ on the
    control and the target's `Z` factor, with the nine ports and eighteen records. *)
let match_hcxh (items : prog list) : (operand * operand * idx list * Qppm_ast.csite list) option =
  match take_n 15 items with
  | None -> None
  | Some (h1, rest) -> (
      match take_n 17 rest with
      | None -> None
      | Some (cx, h2) -> (
          match (h_block h1, match_fused cx, h_block h2) with
          | Some (t1, p1, r1), Some (CX, ctrl, targ, pc, rc), Some (t3, p3, r3) -> (
              match (data targ, targ) with
              | Some t2, Data (_, src) ->
                  let same_qubit (f : Qec_ast.lfactor) (g : Qec_ast.lfactor) =
                    String.equal f.lfam g.lfam && key f.patch = key g.patch && key f.logical = key g.logical
                  in
                  if same_qubit t2 t1 && same_qubit t3 t1 && distinct_h (r1 @ rc @ r3) then
                    Some (ctrl, Data ({ t1 with lkind = Qppm_ast.Z }, src), p1 @ pc @ p3, r1 @ rc @ r3)
                  else None
              | _ -> None)
          | _ -> None))

let enabled_h () = !(Optional_passes.fuse_h.cell)

(** R1's `quarter_items` on one same-sign quarter, as VQEC: a `|Y+>` port `a`, `M(f Z_a)`, `M(X_a)` and the
    two conditional `f` frames reading the two records. *)
let quarter (f : Qec_ast.lfactor) (items : prog list) : (idx * Qppm_ast.csite list) option =
  match items with
  | [
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a });
   Leaf (Measure { operands = [ p; za ]; dst = r0; _ });
   Leaf (Measure { operands = [ xa ]; dst = r1; _ });
   Leaf (CondFrame (s0, [ p0 ]));
   Leaf (CondFrame (s1, [ p1 ]));
  ] -> (
      match (data p, data p0, data p1) with
      | Some g, Some g0, Some g1
        when same f g && same f g0 && same f g1 && port Qppm_ast.Z a za && port Qppm_ast.X a xa
             && record r0 s0 && record r1 s1 ->
          Some (a, [ r0; r1 ])
      | _ -> None)
  | _ -> None

(* R1's `fusable_h` on fifteen items: ppmc's `H`, the quarters on `P`, `P'`, `P` with
    `{P, P'} = {Z_q, X_q}`; the qubit's `Z` factor, the ports and the records. *)
let match_h (items : prog list) : (operand * idx list * Qppm_ast.csite list) option =
  match items with
  | Leaf (Prepare { species = Qppm_ast.YPlus; _ }) :: Leaf (Measure { operands = f1 :: _; _ }) :: _ -> (
      match (data f1, f1) with
      | Some f, Data (_, src) when f.lkind = Qppm_ast.Z || f.lkind = Qppm_ast.X -> (
          let other = { f with lkind = (if f.lkind = Qppm_ast.Z then Qppm_ast.X else Qppm_ast.Z) } in
          match take_n 5 items with
          | None -> None
          | Some (q0, r) -> (
              match take_n 5 r with
              | None -> None
              | Some (q1, q2) -> (
                  match (quarter f q0, quarter other q1, quarter f q2) with
                  | Some (a0, ra), Some (a1, rb), Some (a2, rc) ->
                      Some (Data ({ f with lkind = Qppm_ast.Z }, src), [ a0; a1; a2 ], ra @ rb @ rc)
                  | _ -> None)))
      | _ -> None)
  | _ -> None

(** R1's `match_fused_pair`: ppmc's `CX(c,t) CX(c,u)` with the two `Z_c` quarters merged into one `Z_c` frame
    -- R(Z_c X_t); frame Z_c; R(X_t) frame X_t; R(Z_c X_u); R(X_u) frame X_u -- the twenty-three records
    pairwise separated (R1's `separated` without the constant difference, as `match_hcxh`). *)
let match_fused_pair (items : prog list) :
    (operand * operand * operand * idx list * Qppm_ast.csite list) option =
  let all_same f fs = List.for_all (fun g -> match data g with Some g -> same f g | None -> false) fs in
  match items with
  | [
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a0 });
   Leaf (Measure { operands = [ c1; t1; za0 ]; dst = r0; _ });
   Leaf (Measure { operands = [ xa0 ]; dst = r1; _ });
   Leaf (CondFrame (s0, [ c2; t2 ]));
   Leaf (CondFrame (s1, [ c3; t3 ]));
   Leaf (Frame [ c4 ]);
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a1 });
   Leaf (Measure { operands = [ t4; za1 ]; dst = r2; _ });
   Leaf (Measure { operands = [ xa1 ]; dst = r3; _ });
   Leaf (CondFrame (s2, [ t5 ]));
   Leaf (CondFrame (s3, [ t6 ]));
   Leaf (Frame [ t7 ]);
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a2 });
   Leaf (Measure { operands = [ c5; u1; za2 ]; dst = r4; _ });
   Leaf (Measure { operands = [ xa2 ]; dst = r5; _ });
   Leaf (CondFrame (s4, [ c6; u2 ]));
   Leaf (CondFrame (s5, [ c7; u3 ]));
   Leaf (Prepare { species = Qppm_ast.YPlus; slot = a3 });
   Leaf (Measure { operands = [ u4; za3 ]; dst = r6; _ });
   Leaf (Measure { operands = [ xa3 ]; dst = r7; _ });
   Leaf (CondFrame (s6, [ u5 ]));
   Leaf (CondFrame (s7, [ u6 ]));
   Leaf (Frame [ u7 ]);
  ] -> (
      let records = [ r0; r1; r2; r3; r4; r5; r6; r7 ] in
      match (data c1, data t1, data u1) with
      | Some c, Some t, Some u
        when c.lkind = Qppm_ast.Z && t.lkind = Qppm_ast.X && u.lkind = Qppm_ast.X
             && all_same c [ c2; c3; c4; c5; c6; c7 ]
             && all_same t [ t2; t3; t4; t5; t6; t7 ]
             && all_same u [ u2; u3; u4; u5; u6; u7 ]
             && port Qppm_ast.Z a0 za0 && port Qppm_ast.X a0 xa0 && port Qppm_ast.Z a1 za1
             && port Qppm_ast.X a1 xa1 && port Qppm_ast.Z a2 za2 && port Qppm_ast.X a2 xa2
             && port Qppm_ast.Z a3 za3 && port Qppm_ast.X a3 xa3
             && List.for_all2 record records [ s0; s1; s2; s3; s4; s5; s6; s7 ]
             && distinct_h records ->
          Some (c1, t1, u1, [ a0; a1; a2; a3 ], records)
      | _ -> None)
  | _ -> None

let enabled_ccz () = !(Optional_passes.fuse_ccz.cell)

let same_op (x : operand) (y : operand) : bool =
  match (data x, data y) with Some f, Some g -> same f g | _ -> false

(** R1's `quarter_items` on VQEC: a `|Y+>` port `a`, `M(P Z_a)`, `M(X_a)`, the two conditional `P` frames
    reading the two records, and for a negative quarter an unconditional `P`. *)
let quarter_on (axis : operand list) (neg : bool) (items : prog list) : (idx * Qppm_ast.csite list) option =
  let axis_eq a b = List.length a = List.length b && List.for_all2 same_op a b in
  match items with
  | Leaf (Prepare { species = Qppm_ast.YPlus; slot = a })
    :: Leaf (Measure { operands = fs; dst = r0; _ })
    :: Leaf (Measure { operands = [ xa ]; dst = r1; _ })
    :: Leaf (CondFrame (s0, p0))
    :: Leaf (CondFrame (s1, p1))
    :: tail ->
      let n = List.length fs in
      if
        n >= 2
        && port Qppm_ast.Z a (List.nth fs (n - 1))
        && axis_eq (List.filteri (fun i _ -> i < n - 1) fs) axis
        && port Qppm_ast.X a xa && record r0 s0 && record r1 s1 && axis_eq p0 axis && axis_eq p1 axis
        && match tail with [] -> not neg | [ Leaf (Frame p2) ] -> neg && axis_eq p2 axis | _ -> false
      then Some (a, [ r0; r1 ])
      else None
  | _ -> None

(** R1's `take_injection` on VQEC: one `pi/8` injection -- a `|T>` port, `M(P Z_port)`, `M(X_port)`, the frame
    `P` on the second outcome, and the quarter on `P` the first outcome guards; a negative one is followed by
    a quarter and its frame. Its axis, sign, ports, records and the rest of the spine. *)
let take_injection (p : prog) : (operand list * bool * idx list * Qppm_ast.csite list * prog) option =
  let axis_eq a b = List.length a = List.length b && List.for_all2 same_op a b in
  match spine_take 5 p with
  | Some
      ( [
          Leaf (Prepare { species = Qppm_ast.TState; slot = a });
          Leaf (Measure { operands = fs; dst = m0; _ });
          Leaf (Measure { operands = [ xa ]; dst = m1; _ });
          Leaf (CondFrame (s1, p1));
          When (s0, body);
        ],
        rest ) -> (
      let n = List.length fs in
      if n < 2 then None
      else
        let axis = List.filteri (fun i _ -> i < n - 1) fs in
        if
          not
            (port Qppm_ast.Z a (List.nth fs (n - 1))
            && port Qppm_ast.X a xa && record m1 s1 && record m0 s0 && axis_eq p1 axis)
        then None
        else
          match spine_take 5 body with
          | Some (items, Skip) -> (
              match quarter_on axis false items with
              | None -> None
              | Some (qa, qr) -> (
                  match spine_take 6 rest with
                  | Some (items2, rest') when quarter_on axis true items2 <> None ->
                      let na, nr = Option.get (quarter_on axis true items2) in
                      Some (axis, true, [ a; qa; na ], [ m0; m1 ] @ qr @ nr, rest')
                  | _ -> Some (axis, false, [ a; qa ], [ m0; m1 ] @ qr, rest)))
          | _ -> None)
  | _ -> None

(** R1's `match_ccz` on VQEC: seven injections on `Z_a`, `Z_b`, `Z_c` (positive), `Z_a Z_b`, `Z_a Z_c`, `Z_b
    Z_c` (negative) and `Z_a Z_b Z_c` (positive), the three qubits distinct. The verified pass also asks every
    axis factor to be a `Z` and the pattern's records to be pairwise separated, which ppmc's patterns are. *)
let match_ccz (p : prog) : (operand * operand * operand * idx list * Qppm_ast.csite list * prog) option =
  let rec take k p acc =
    if k = 0 then Some (List.rev acc, p)
    else
      match take_injection p with
      | Some (axis, neg, ports, records, rest) -> take (k - 1) rest ((axis, neg, ports, records) :: acc)
      | None -> None
  in
  match take 7 p [] with
  | Some
      ( [
          ([ a ], false, p1, r1);
          ([ b ], false, p2, r2);
          ([ c ], false, p3, r3);
          ([ a1; b1 ], true, p4, r4);
          ([ a2; c2 ], true, p5, r5);
          ([ b3; c3 ], true, p6, r6);
          ([ a4; b4; c4 ], false, p7, r7);
        ],
        rest ) -> (
      match (data a, data b, data c) with
      | Some fa, Some fb, Some fc ->
          let z o = match data o with Some f -> f.lkind = Qppm_ast.Z | None -> false in
          let records = r1 @ r2 @ r3 @ r4 @ r5 @ r6 @ r7 in
          if
            List.for_all z [ a; b; c; a1; b1; a2; c2; b3; c3; a4; b4; c4 ]
            && same_op a a1 && same_op b b1 && same_op a a2 && same_op c c2 && same_op b b3 && same_op c c3
            && same_op a a4 && same_op b b4 && same_op c c4
            && (not (same fa fb))
            && (not (same fa fc))
            && (not (same fb fc))
            && distinct_h records
          then Some (a, b, c, p1 @ p2 @ p3 @ p4 @ p5 @ p6 @ p7, records, rest)
          else None
      | _ -> None)
  | _ -> None

let enabled_toffoli () = !(Optional_passes.fuse_toffoli.cell)

(** R1's `take_quarter` on VQEC: a positive quarter on the one factor [f] at the head of the spine, its
    records, and the rest. *)
let take_quarter (f : operand) (p : prog) : (prog list * Qppm_ast.csite list * prog) option =
  match spine_take 5 p with
  | Some (items, rest) -> (
      match quarter_on [ f ] false items with
      | Some (_, records) -> Some (items, records, rest)
      | None -> None)
  | _ -> None

let with_kind (kind : Qppm_ast.pkind) : operand -> operand = function
  | Data (f, sel) -> Data ({ f with lkind = kind }, sel)
  | o -> o

(** R1's `is_mixed_axis` on operands: two factors of different kinds. *)
let mixed_of (ops : operand list) : bool =
  let kind = function Data (f, _) -> Some f.lkind | Port (_, k, _) -> Some k | _ -> None in
  match ops with [] -> false | o :: rest -> List.exists (fun o' -> kind o' <> kind o) rest

(** R1's `negative_quarter` on VQEC: a quarter's items on the axis [f] in place of its own, then the frame
    [f]; a statement list, ended by `Skip` as R1's. *)
let negative_quarter (f : operand) (items : prog list) : prog =
  let item = function
    | Leaf (Measure ({ operands = [ _; port ]; _ } as m)) ->
        Leaf (Measure { m with operands = [ f; port ]; mixed = mixed_of [ f; port ] })
    | Leaf (CondFrame (s, _)) -> Leaf (CondFrame (s, [ f ]))
    | x -> x
  in
  List.fold_right (fun x acc -> Seq (x, acc)) (List.map item items @ [ Leaf (Frame [ f ]) ]) Skip

(** R1's `match_toffoli` on VQEC (`fuse-toffoli`, docs §8.12): ppmc's `CCX(a, b, t)` as `[Q(Z_t)] Q(X_t) Z_t
    CCZ(a, b, t) Q(X_t) [Q(Z_t)]`, where a bracketed quarter may have been absorbed by a neighbouring gate. In
    time order `Q(X_t) Z_t CCZ Q(X_t) = Q(Z_t)^-1 CCX Q(Z_t)^-1`: the pieces are a negative quarter on `Z_t`
    for each absent bracket, on the consumed `Q(X_t)`'s port and records, and the `CCZ` leaf with the target
    factor `X_t`; then the rest of the spine. As in the verified pass (`FusePass.toffAttempt`), the pattern's
    records must be pairwise separated; a trailing bracket that breaks that is left to the rest. *)
let match_toffoli (p : prog) : (prog option * leaf * prog option * prog) option =
  let core (t : operand) p =
    let xt = with_kind Qppm_ast.X t in
    match take_quarter xt p with
    | None -> None
    | Some (first, r1, p) -> (
        match spine_take 1 p with
        | Some ([ Leaf (Frame [ f ]) ], p) when same_op f t -> (
            match match_ccz p with
            | Some (a, b, c, ports, records, p) when same_op c t ->
                Option.map
                  (fun (second, r2, p) -> (a, b, ports, records, r1 @ records @ r2, first, second, p))
                  (take_quarter xt p)
            | _ -> None)
        | _ -> None)
  in
  let finish t pre pre_records (a, b, ports, records, core_records, _, second, p) =
    let fused = Ccz { za = a; zb = b; zc = with_kind Qppm_ast.X t; ports; records } in
    let all = pre_records @ core_records in
    match take_quarter t p with
    | Some (_, r3, rest) when distinct_p (all @ r3) -> Some (pre, fused, None, rest)
    | _ when distinct_p all -> Some (pre, fused, Some (negative_quarter t second), p)
    | _ -> None
  in
  match spine_take 5 p with
  | Some
      ( Leaf (Prepare { species = Qppm_ast.YPlus; _ })
        :: Leaf (Measure { operands = [ (Data (f, _) as o); _ ]; _ })
        :: _,
        _ ) ->
      if f.lkind = Qppm_ast.Z then
        Option.bind (take_quarter o p) (fun (_, r0, rest) -> Option.bind (core o rest) (finish o None r0))
      else if f.lkind = Qppm_ast.X then
        let t = with_kind Qppm_ast.Z o in
        Option.bind (core t p) (fun ((_, _, _, _, _, first, _, _) as m) ->
            finish t (Some (negative_quarter t first)) [] m)
      else None
  | _ -> None

let enabled_fan () = !(Optional_passes.fuse_fanout.cell)
let enabled_cover_fan () = !(Optional_passes.cover_gates.cell) && !(Optional_passes.cover_fanout.cell)

(* R1's `fanout_target` and the rule that calls it, on VQEC: the loop
    `for v in [lo, hi): if g: <ppmc's CX(c, t(v))>` with no else arm ([src] is the loop's source
    body), the control not mentioning [v] and the target mentioning it.  The mask is the folded
    bracket `g`.  The verified pass also asks that neither factor carry a record selector, that
    the bracket be not literally 0 (selection keeps no arm to match then), and [family_ok] of
    the target's family: under a layout the family merge's extraction is sized by the ancilla
    code, so the family must have that code.  A target wire that spans two families is not
    mapped by selection, so the family is one.  [None] when a condition fails; the loop is then
    lowered as with the pass off. *)
(* The 0/1 bracket "some trip of [lo, hi) is selected" for a test-bit mask `X / 2^v % 2`, X free of
   the binder v: `1 - (1 - X / 2^lo % 2^(hi - lo))`.  For the reversed bit `X / 2^(hi - 1 - v) % 2`
   (a table row read from its high bit, as GE2021's QROM writes `W - (j + 1)`): trip v reads bit
   hi - 1 - v, exact under monus since v < hi, so the trips read exactly the bits [0, hi - lo) and
   the bracket is `1 - (1 - X % 2^(hi - lo))`.  [None] for any other mask. *)
let fan_reversed (v : string) (hi : idx) (e : idx) : bool =
  let is_v = function Var v' -> v' = v | _ -> false in
  let is_hi h = fold h = fold hi in
  match e with
  | Sub (Sub (h, Lit 1), w) | Sub (Sub (h, w), Lit 1) | Sub (h, Add (w, Lit 1)) | Sub (h, Add (Lit 1, w)) ->
      is_v w && is_hi h
  | Sub (Lit k, w) -> is_v w && fold hi = Lit (k + 1)
  | _ -> false

let fan_guard (v : string) (lo : idx) (hi : idx) (mask : idx) : idx option =
  match mask with
  | Mod (Div (x, Pow (Lit 2, Var v')), Lit 2) when v' = v && not (mentions v x) ->
      Some (Sub (Lit 1, Sub (Lit 1, Mod (Div (x, Pow (Lit 2, lo)), Pow (Lit 2, Sub (hi, lo))))))
  | Mod (Div (x, Pow (Lit 2, e)), Lit 2) when fan_reversed v hi e && not (mentions v x) ->
      Some (Sub (Lit 1, Sub (Lit 1, Mod (x, Pow (Lit 2, Sub (hi, lo))))))
  | _ -> None

let match_fan ~(family_ok : string -> bool) (v : string) (lo : idx) (hi : idx) (b : prog) (src : Qppm_ast.ast)
    : leaf option =
  match (b, src) with
  | If (g, x, (Skip | Dead)), Qppm_ast.Ite (_, _, Qppm_ast.Nop) when g <> Lit 0 -> (
      match spine_take 17 x with
      | Some (items, Skip) -> (
          match match_fused items with
          | Some (CX, (Data (c, None) as ctrl), (Data (t, None) as targ), _, _)
            when (not (mentions v c.patch))
                 && (not (mentions v c.logical))
                 && (mentions v t.patch || mentions v t.logical)
                 && family_ok t.lfam ->
              Some (Fan { ctrl; binder = v; lo; hi; mask = g; targ })
          | _ -> None)
      | _ -> None)
  | _ -> None

let enabled_row () = !(Optional_passes.record_fanout.cell)

(* R1's `record_row` and the rule that calls it (`record-fanout`), on VQEC: the loop
    `for v in [lo, hi): parity r(v) <- ...; when r(v): <ppmc's CX or CZ(c, t(v))>`, or a row whose
    guard reads an earlier record (`when s: G`, `if p: when s: G`), the control not mentioning [v] and
    the target mentioning it.  R1's predicate decides on the source body [src]; the operands are the
    gate's selected factors, which carry no record selector, and under a layout the target's family
    has the ancilla code, as for `fuse-fanout` ([family_ok]).  [one_logical]: the code has k = 1, R1's
    condition.  [None] when a condition fails, or when selection kept no gate (a literal 0 bracket);
    the loop is then lowered as with the pass off. *)
let match_row ~(family_ok : string -> bool) ~(one_logical : bool) (v : string) (lo : idx) (hi : idx)
    (b : prog) (src : Qppm_ast.ast) : leaf option =
  if not one_logical then None
  else
    match Transversal_rules.record_row v src with
    | None -> None
    | Some (sparity, _, _) -> (
        let rec items = function Seq (x, y) -> items x @ items y | Skip -> [] | x -> [ x ] in
        let free (f : Qec_ast.lfactor) = (not (mentions v f.patch)) && not (mentions v f.logical) in
        let member (f : Qec_ast.lfactor) = not (free f) in
        let operands x =
          match spine_take 17 x with
          | Some (gate, Skip) -> (
              match match_fused gate with
              | Some (CX, (Data (c, None) as ctrl), (Data (t, None) as targ), _, _)
                when free c && member t && family_ok t.lfam ->
                  Some (ctrl, targ)
              | Some (CZ, (Data (a, None) as x), (Data (t, None) as y), _, _)
                when free a && member t && family_ok t.lfam ->
                  Some (x, y)
              | Some (CZ, (Data (t, None) as y), (Data (a, None) as x), _, _)
                when member t && free a && family_ok t.lfam ->
                  Some (x, y)
              | _ -> None)
          | _ -> None
        in
        let row ctrl targ parity copy = Some (RowFan { ctrl; binder = v; lo; hi; targ; parity; copy }) in
        match (sparity, items b) with
        | Qppm_ast.ParityC _, [ (Leaf (Parity _) as par); When (_, x) ] -> (
            match operands x with
            | Some (c, t) -> row c t (Some (For (v, lo, hi, par, sparity))) None
            | None -> None)
        | Qppm_ast.Ite (p, Qppm_ast.Cond (s, _), _), ([ When (_, x) ] | [ If (_, When (_, x), (Skip | Dead)) ])
          -> (
            match operands x with Some (c, t) -> row c t None (Some (s, p)) | None -> None)
        | _ -> None)

let enabled_block_frames () = !(Optional_passes.block_frames.cell)

(** `block-frames`: ppmc's quarter rotation at this node, when its data factors are all on one block of a data
    family: the `|Y+>` port [a], M(P Z_a) -> r0, M(X_a) -> r1, `frame P` under r0 and under r1, and for a
    negative quarter one more `frame P`. Returns the leaf and the rest of the spine. *)
let match_block_frame (p : prog) : (leaf * prog) option =
  if not (enabled_block_frames ()) then None
  else
    let quarter items =
      match items with
      | Leaf (Prepare { species = Qppm_ast.YPlus; slot = a })
        :: Leaf (Measure { operands; dst = r0; _ })
        :: Leaf (Measure { operands = [ xa ]; dst = r1; _ })
        :: Leaf (CondFrame (s0, p0))
        :: Leaf (CondFrame (s1, p1))
        :: tail -> (
          match List.rev operands with
          | za :: rev_axis when port Qppm_ast.Z a za && port Qppm_ast.X a xa -> (
              let axis = List.rev rev_axis in
              let factors = List.filter_map (function Data (f, None) -> Some f | _ -> None) axis in
              let same_axis q =
                List.length q = List.length axis
                && List.for_all2
                     (fun x y -> match (data x, data y) with Some f, Some g -> same f g | _ -> false)
                     q axis
              in
              let neg =
                match tail with
                | [] -> Some false
                | [ Leaf (Frame p2) ] when same_axis p2 -> Some true
                | _ -> None
              in
              match (factors, neg) with
              | f :: rest, Some neg
                when List.length factors = List.length axis
                     && (not (String.equal f.Qec_ast.lfam "LogicalAncilla"))
                     && List.for_all
                          (fun (g : Qec_ast.lfactor) ->
                            String.equal g.Qec_ast.lfam f.Qec_ast.lfam
                            && key g.Qec_ast.patch = key f.Qec_ast.patch)
                          rest
                     && reads [ r0; r1 ] [ s0; s1 ]
                     && same_axis p0 && same_axis p1 ->
                  Some (BlockFrame { neg; axis; ports = [ a ]; records = [ r0; r1 ] })
              | _ -> None)
          | _ -> None)
      | _ -> None
    in
    match spine_take 6 p with
    | Some (items, rest)
      when match quarter items with Some (BlockFrame { neg = true; _ }) -> true | _ -> false ->
        Option.map (fun l -> (l, rest)) (quarter items)
    | _ -> (
        match spine_take 5 p with
        | Some (items, rest) -> Option.map (fun l -> (l, rest)) (quarter items)
        | None -> None)

(** R1's `fusable_cx`, then `fusable_h`: which fused gate, if any, starts at this node. *)
let rec fusable (p : prog) : (leaf * prog) option =
  match fusable_fused p with
  | Some r -> Some r
  | None -> (
      if not (enabled_h ()) then None
      else
        match spine_take 15 p with
        | Some (items, rest) -> (
            match match_h items with
            | Some (targ, ports, records) -> Some (Had { targ; ports; records }, rest)
            | None -> None)
        | None -> None)

and fusable_fused (p : prog) : (leaf * prog) option =
  match if enabled_ccz () then match_ccz p else None with
  | Some (za, zb, zc, ports, records, rest) -> Some (Ccz { za; zb; zc; ports; records }, rest)
  | None -> (
      match if enabled_hcxh () then spine_take 47 p else None with
      | Some (items, rest) when match_hcxh items <> None ->
          let ctrl, targ, ports, records = Option.get (match_hcxh items) in
          Some (Fused { gate = CZ; ctrl; targ; ports; records }, rest)
      | _ -> (
          match if enabled_pair () then spine_take 23 p else None with
          | Some (items, rest) when match_fused_pair items <> None ->
              let ctrl, targ, targ2, ports, records = Option.get (match_fused_pair items) in
              Some (FusedPair { ctrl; targ; targ2; ports; records }, rest)
          | _ -> (
              if not (enabled_cx () || enabled_cz ()) then None
              else
                match spine_take 17 p with
                | None -> None
                | Some (items, rest) -> (
                    match match_fused items with
                    | Some (CX, ctrl, targ, ports, records) when enabled_cx () ->
                        Some (Fused { gate = CX; ctrl; targ; ports; records }, rest)
                    | Some (CZ, a, b, ports, records) when enabled_cz () -> (
                        match (data a, data b) with
                        | Some fa, Some fb when not (same fa fb) ->
                            Some (Fused { gate = CZ; ctrl = a; targ = b; ports; records }, rest)
                        | _ -> None)
                    | _ -> None))))

(* The pass on a body.  `fuse-toffoli` is tried first, as in R1's `Fused_runs.rules`; its pieces
    are not visited again (R1 lowers a trailing negative quarter with the rest of the spine, so
    a fusion reaching from it into the rest is R1's alone). *)

(** Fusions made since [reset_counts], by kind, for the driver's report. *)
let counts : (string * int ref) list =
  [
    ("block-frame", ref 0);
    ("toffoli", ref 0);
    ("ccz", ref 0);
    ("cx", ref 0);
    ("cz", ref 0);
    ("cx-pair", ref 0);
    ("h", ref 0);
    ("fan-out", ref 0);
    ("record-fan-out", ref 0);
    ("reset-read", ref 0);
  ]

(** The applications of `reset-read` since [reset_counts], for the check of its side condition
    (`Reset_read_check`): the unit, the read qubit, the data qubits its guarded body names, and the loops
    around the application, innermost first (index, lower bound, upper bound). The rule itself asks only that
    the body does not NAME the read qubit; that a qubit named otherwise is another qubit is what the check
    proves. *)
let reset_reads : (string * Qec_ast.lfactor * Qec_ast.lfactor list * (string * idx * idx) list) list ref =
  ref []

(* The unit whose body is being rewritten (set by the driver of the passes), and the loops entered. *)
let current_unit = ref ""
let loops_around : (string * idx * idx) list ref = ref []

let reset_counts () =
  List.iter (fun (_, r) -> r := 0) counts;
  reset_reads := [];
  loops_around := []

let count (kind : string) = Option.iter incr (List.assoc_opt kind counts)

let kind_of : leaf -> string = function
  | Ccz _ -> "ccz"
  | Fused { gate = CX; _ } -> "cx"
  | Fused { gate = CZ; _ } -> "cz"
  | FusedPair _ -> "cx-pair"
  | Had _ -> "h"
  | _ -> ""

let rec apply ?(family_ok = fun (_ : string) -> true) ?(one_logical = true)
    ?(reset_code = fun (_ : string) -> (None : Code.block option))
    ?(cover_ok = fun (_ : string) (_ : idx) (_ : idx) (_ : idx) (_ : Qec_ast.lfactor) -> false) (p : prog) :
    prog =
  let apply = apply ~family_ok ~one_logical ~reset_code ~cover_ok in
  (* a loop's body, with the loop among the loops around *)
  let inside v lo hi b =
    let outer = !loops_around in
    loops_around := (v, lo, hi) :: outer;
    Fun.protect ~finally:(fun () -> loops_around := outer) (fun () -> apply b)
  in
  match if enabled_toffoli () then match_toffoli p else None with
  | Some (pre, fused, post, rest) ->
      count "toffoli";
      let v = Seq (Leaf fused, Option.value post ~default:Skip) in
      Seq ((match pre with Some q -> Seq (q, v) | None -> v), apply rest)
  | None -> (
      (* `reset-read` (R1 `Fused_runs.reset_read`, after `fuse-hcxh`, whose pattern also starts with an `H` but
     continues with a preparation where this one has `measure Z q`): the X readout of q's block,
     of its family's code [reset_code], at logical 0 of a k = 1 code. *)
      match if enabled_reset () then spine_take 17 p else None with
      | Some (items, rest)
        when match match_reset items with
             | Some (q, _, _) -> (
                 match reset_code q.lfam with
                 | Some code when code.Code.k = 1 -> Code.logical_row code Code.PX 0 <> None
                 (* `cover-gates`: a qubit of a block with several logical qubits, read through a
                 covering block (`Lower_alloc`, A-Readout) *)
                 | Some code ->
                     !(Optional_passes.cover_gates.cell) && Sysc_transversal.heaviest_row code Code.PX <> None
                 | None -> false)
             | None -> false ->
          let q, rc, body' = Option.get (match_reset items) in
          let code = Option.get (reset_code q.lfam) in
          let row =
            if code.Code.k = 1 then Option.get (Code.logical_row code Code.PX 0)
            else
              Code.uniform Code.PX
                (List.init (Option.get (Sysc_transversal.heaviest_row code Code.PX)) Fun.id)
          in
          let read =
            if Code.uniform_kind row = Some Code.PX && not row.Code.negative then begin
              count "reset-read";
              reset_reads :=
                (!current_unit, q, Option.value ~default:[] (body_qubits body'), !loops_around)
                :: !reset_reads;
              Leaf
                (Readout
                   {
                     operand = Data ({ q with lkind = Qppm_ast.X }, None);
                     dst = rc;
                     width = List.length (Code.support row);
                     reset = true;
                   })
            end
            else Leaf (Refused { message = "reset read needs a positive uniform X logical row"; after = [] })
          in
          Seq (read, apply (if body' = Skip then rest else Seq (When (rc, body'), rest)))
      | _ -> (
          match match_block_frame p with
          | Some (frame, rest) ->
              count "block-frame";
              Seq (Leaf frame, apply rest)
          | None -> (
              match fusable p with
              | Some (fused, rest) ->
                  count (kind_of fused);
                  Seq (Leaf fused, apply rest)
              | None -> (
                  match p with
                  | Seq (a, b) -> Seq (apply a, apply b)
                  (* `record-fanout`, then `fuse-fanout`, at R1's place: before the loop rule. *)
                  | For (v, lo, hi, b, src)
                    when enabled_row () && match_row ~family_ok ~one_logical v lo hi b src <> None ->
                      count "record-fan-out";
                      Leaf (Option.get (match_row ~family_ok ~one_logical v lo hi b src))
                  | For (v, lo, hi, b, src) -> (
                      (* `cover-fanout`: the same loop onto rows of one block a covering block can be laid over
             ([cover_ok]: the binder, the bounds, the mask and the target); `Lower_alloc` lays it out *)
                      let covered () =
                        match match_fan ~family_ok:(fun _ -> true) v lo hi b src with
                        | Some (Fan { mask; targ = Data (t, None); _ }) as fan when cover_ok v lo hi mask t ->
                            fan
                        | _ -> None
                      in
                      match
                        match if enabled_fan () then match_fan ~family_ok v lo hi b src else None with
                        | Some _ as fan -> fan
                        | None -> if enabled_cover_fan () then covered () else None
                      with
                      | Some (Fan f as fan) -> (
                          (* Guarded fan-out: the block runs only when the mask
                 selects a trip.  For the mask `X / 2^v % 2` (X free of v) that is the window
                 `X / 2^lo % 2^(hi - lo) <> 0`, and for the reversed mask `X / 2^(hi - 1 - v) % 2`
                 the window `X % 2^(hi - lo) <> 0` ([fan_guard]), as a 0/1 bracket; the A-If rule lowers it to the
                 parameter branch.  Any other mask: the loop is not fused (the Lean rule
                 `simK_fan` needs a selected trip, and an unguarded empty selection would run the
                 block on no target). *)
                          match fan_guard v lo hi f.mask with
                          | Some g ->
                              count "fan-out";
                              If (g, Leaf fan, Skip)
                          | None -> For (v, lo, hi, inside v lo hi b, src))
                      | Some _ | None -> For (v, lo, hi, inside v lo hi b, src))
                  | ForDown (v, hi, b, src) -> ForDown (v, hi, inside v (Lit 0) hi b, src)
                  | If (g, a, b) -> If (g, apply a, apply b)
                  | When (s, b) -> When (s, apply b)
                  | WhenNot (s, b) -> WhenNot (s, apply b)
                  | Skip | Leaf _ | Dead | Call _ | Stop _ -> p))))
