(* R1, CX and CZ as one surgery or one transversal gate (`fuse-cx`, `fuse-cz`, `fuse-cx-pair`, `fuse-hcxh`). *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Operand_lowering
open Measurement_lowering

(* Opt-in two-qubit Clifford fusion.  ppmc lowers CX(c,t) and the k=0
   controlled phase CZ(a,b) to three quarter rotations, each through its own
   |Y+> port: seventeen statements.  CX is exp(i pi/4 Z_c X_t),
   exp(-i pi/4 Z_c), exp(-i pi/4 X_t); CZ is exp(-i pi/4 Z_a), exp(-i pi/4 Z_b),
   exp(i pi/4 Z_a Z_b).  Both source patterns equal their gate
   on all 64 outcome branches.  The fused image is one lattice-surgery gate
   with target Pauli P (X for CX, Z for CZ):
     |+>_x; M(Z_c Z_x) -> m1; M(X_x P_t) -> m2; destructive M(Z_x) -> m3;
     frames Z_c^m2 and P_t^(m1 xor m3),
   checked equal to the gate on all 8 branches, and end to end down to the listing
   by test/qppm_to_qec/fused_cx.ml.  FORMALRV_FUSE_CX=1 fuses CX, FORMALRV_FUSE_CZ=1 fuses
   CZ.  Only the exact pattern with six distinct records is fused.  Operands
   that are literally equal are never fused (CX refuses exactly as its unfused
   first merge does); an unresolved symbolic separation is counted as an
   obligation, as the unfused CX merge's `commuting=required` kept it.  The
   fused block binds none of the six source record slots and none of the three
   source ports, so a later reader of them is refused, not misread. *)
let fuse_cx_enabled = Optional_passes.fuse_cx.cell
let fuse_cz_enabled = Optional_passes.fuse_cz.cell
let fused_cx_count = ref 0
let fused_cz_count = ref 0
let fused_cx_obligations = ref 0

type fused_gate = FusedCX | FusedCZ

(* Under FORMALRV_FUSE_CX_PAIR=1, see `match_fused_pair`. *)
let fuse_cx_pair_enabled = Optional_passes.fuse_cx_pair.cell

let rec spine_take k p =
  if k = 0 then Some ([], p)
  else
    match p with
    | App (App (a, b), rest) -> spine_take k (App (a, App (b, rest)))
    (* Under FORMALRV_FUSE_CX_PAIR=1: a nested statement list ends in Nop
     (e.g. the Toffoli fusion's re-emitted negative quarter); it is no item. *)
    | App (Nop, rest) when !fuse_cx_pair_enabled -> spine_take k rest
    | Nop -> None
    | App (x, rest) -> Option.map (fun (xs, r) -> (x :: xs, r)) (spine_take (k - 1) rest)
    | x when k = 1 -> Some ([ x ], Nop)
    | _ -> None

let match_fused (items : ast list) : (fused_gate * pfactor * pfactor) option =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let port k a f = f.reg = Anc && f.kind = k && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg
    || (match const_diff (key x.cidx) (key y.cidx) with Some c -> c <> 0 | None -> false)
    || positive (fold (Sub (key x.cidx, key y.cidx)))
    || positive (fold (Sub (key y.cidx, key x.cidx)))
  in
  let rec distinct = function [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  let ports ps = List.for_all (fun (k, a, f) -> port k a f) ps in
  let reads records selectors = List.for_all2 record records selectors && distinct records in
  match items with
  | [
   PrepMagic (YPlus, a0);
   MeasP ([ c1; t1; za0 ], r0);
   MeasP ([ xa0 ], r1);
   Cond (s0, FrameP [ c2; t2 ]);
   Cond (s1, FrameP [ c3; t3 ]);
   PrepMagic (YPlus, a1);
   MeasP ([ c4; za1 ], r2);
   MeasP ([ xa1 ], r3);
   Cond (s2, FrameP [ c5 ]);
   Cond (s3, FrameP [ c6 ]);
   FrameP [ c7 ];
   PrepMagic (YPlus, a2);
   MeasP ([ t4; za2 ], r4);
   MeasP ([ xa2 ], r5);
   Cond (s4, FrameP [ t5 ]);
   Cond (s5, FrameP [ t6 ]);
   FrameP [ t7 ];
  ] ->
      if
        c1.reg = Q && c1.kind = Z && t1.reg = Q && t1.kind = X
        && List.for_all (same c1) [ c2; c3; c4; c5; c6; c7 ]
        && List.for_all (same t1) [ t2; t3; t4; t5; t6; t7 ]
        && ports [ (Z, a0, za0); (X, a0, xa0); (Z, a1, za1); (X, a1, xa1); (Z, a2, za2); (X, a2, xa2) ]
        && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ]
      then Some (FusedCX, c1, t1)
      else None
  | [
   PrepMagic (YPlus, a1);
   MeasP ([ c4; za1 ], r2);
   MeasP ([ xa1 ], r3);
   Cond (s2, FrameP [ c5 ]);
   Cond (s3, FrameP [ c6 ]);
   FrameP [ c7 ];
   PrepMagic (YPlus, a0);
   MeasP ([ c1; t1; za0 ], r0);
   MeasP ([ xa0 ], r1);
   Cond (s0, FrameP [ c2; t2 ]);
   Cond (s1, FrameP [ c3; t3 ]);
   PrepMagic (YPlus, a2);
   MeasP ([ t4; za2 ], r4);
   MeasP ([ xa2 ], r5);
   Cond (s4, FrameP [ t5 ]);
   Cond (s5, FrameP [ t6 ]);
   FrameP [ t7 ];
  ]
    when !fuse_cx_pair_enabled ->
      (* Under FORMALRV_FUSE_CX_PAIR=1: the same CX with its Z_c quarter
         first, as the Toffoli fusion leaves it; the rotations commute. *)
      if
        c1.reg = Q && c1.kind = Z && t1.reg = Q && t1.kind = X
        && List.for_all (same c1) [ c2; c3; c4; c5; c6; c7 ]
        && List.for_all (same t1) [ t2; t3; t4; t5; t6; t7 ]
        && ports [ (Z, a0, za0); (X, a0, xa0); (Z, a1, za1); (X, a1, xa1); (Z, a2, za2); (X, a2, xa2) ]
        && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ]
      then Some (FusedCX, c1, t1)
      else None
  | [
   PrepMagic (YPlus, a0);
   MeasP ([ z1; za0 ], r0);
   MeasP ([ xa0 ], r1);
   Cond (s0, FrameP [ z2 ]);
   Cond (s1, FrameP [ z3 ]);
   FrameP [ z4 ];
   PrepMagic (YPlus, a1);
   MeasP ([ w1; za1 ], r2);
   MeasP ([ xa1 ], r3);
   Cond (s2, FrameP [ w2 ]);
   Cond (s3, FrameP [ w3 ]);
   FrameP [ w4 ];
   PrepMagic (YPlus, a2);
   MeasP ([ z5; w5; za2 ], r4);
   MeasP ([ xa2 ], r5);
   Cond (s4, FrameP [ z6; w6 ]);
   Cond (s5, FrameP [ z7; w7 ]);
  ] ->
      if
        z1.reg = Q && z1.kind = Z && w1.reg = Q && w1.kind = Z
        && List.for_all (same z1) [ z2; z3; z4; z5; z6; z7 ]
        && List.for_all (same w1) [ w2; w3; w4; w5; w6; w7 ]
        && ports [ (Z, a0, za0); (X, a0, xa0); (Z, a1, za1); (X, a1, xa1); (Z, a2, za2); (X, a2, xa2) ]
        && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ]
      then Some (FusedCZ, z1, w1)
      else None
  | _ -> None

(* Under FORMALRV_FUSE_HCXH=1: ppmc's H_t, CX(c,t), H_t, where H is three
   same-sign |Y+> quarters R(Z_t) R(X_t) R(Z_t) (each exactly H up to phase) and
   CX is the seventeen-statement pattern `match_fused` accepts, is CZ(c,t): one
   lattice-surgery CZ (`lower_fused` with a Z target). *)
let fuse_hcxh_enabled = Optional_passes.fuse_hcxh.cell
let fused_hcxh_count = ref 0

let h_block (items : ast list) : (pfactor * csite list) option =
  let key e = norm (fold (of_gexpr e)) in
  let port k a f = f.reg = Anc && f.kind = k && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let rot kind = function
    | [
        PrepMagic (YPlus, a);
        MeasP ([ p; za ], r);
        MeasP ([ xa ], r');
        Cond (s, FrameP [ p1 ]);
        Cond (s', FrameP [ p2 ]);
      ] ->
        if
          p.reg = Q && p.kind = kind
          && List.for_all (fun f -> f.reg = Q && f.kind = kind && key f.qubit = key p.qubit) [ p1; p2 ]
          && port Z a za && port X a xa && record r s && record r' s'
        then Some (p, [ r; r' ])
        else None
    | _ -> None
  in
  match items with
  | [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14 ] -> (
      match
        (rot Z [ i0; i1; i2; i3; i4 ], rot X [ i5; i6; i7; i8; i9 ], rot Z [ i10; i11; i12; i13; i14 ])
      with
      | Some (z1, ra), Some (x1, rb), Some (z3, rc)
        when key x1.qubit = key z1.qubit && key z3.qubit = key z1.qubit ->
          Some (z1, ra @ rb @ rc)
      | _ -> None)
  | _ -> None

let rec take_n n l =
  if n = 0 then Some ([], l)
  else match l with [] -> None | x :: r -> Option.map (fun (a, b) -> (x :: a, b)) (take_n (n - 1) r)

let match_hcxh (items : ast list) : (pfactor * pfactor) option =
  let key e = norm (fold (of_gexpr e)) in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg
    || positive (fold (Sub (key x.cidx, key y.cidx)))
    || positive (fold (Sub (key y.cidx, key x.cidx)))
  in
  let rec distinct = function [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  let cx_records = function
    | [
        _;
        MeasP (_, r0);
        MeasP (_, r1);
        _;
        _;
        _;
        MeasP (_, r2);
        MeasP (_, r3);
        _;
        _;
        _;
        _;
        MeasP (_, r4);
        MeasP (_, r5);
        _;
        _;
        _;
      ] ->
        Some [ r0; r1; r2; r3; r4; r5 ]
    | _ -> None
  in
  match take_n 15 items with
  | None -> None
  | Some (h1, rest) -> (
      match take_n 17 rest with
      | None -> None
      | Some (cx, h2) -> (
          match (h_block h1, match_fused cx, h_block h2, cx_records cx) with
          | Some (t1, r1), Some (FusedCX, ctrl, t2), Some (t3, r3), Some rc
            when key t2.qubit = key t1.qubit && key t3.qubit = key t1.qubit && distinct (r1 @ rc @ r3) ->
              Some (ctrl, { t1 with kind = Z })
          | _ -> None))

(* Under FORMALRV_FUSE_CX_PAIR=1: ppmc's CX(c,t) CX(c,u) whose two -pi/4
   Z_c quarters were merged into one Z_c frame:
     R(Z_c X_t); frame Z_c; R(X_t) frame X_t; R(Z_c X_u); R(X_u) frame X_u,
   R(P) being a |Y+> port, M(P Z_y), M(X_y) and the two conditional P frames.
   The five factors commute and two -pi/4 Z_c quarters are Z_c up to phase, so
   this is CX(c,t) CX(c,u), lowered as one fan-out CNOT by `lower_fused`. *)
let fused_cx_pair_count = ref 0

let match_fused_pair (items : ast list) : (pfactor * pfactor * pfactor) option =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let port k a f = f.reg = Anc && f.kind = k && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg
    || positive (fold (Sub (key x.cidx, key y.cidx)))
    || positive (fold (Sub (key y.cidx, key x.cidx)))
  in
  let rec distinct = function [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  match items with
  | [
   PrepMagic (YPlus, a0);
   MeasP ([ c1; t1; za0 ], r0);
   MeasP ([ xa0 ], r1);
   Cond (s0, FrameP [ c2; t2 ]);
   Cond (s1, FrameP [ c3; t3 ]);
   FrameP [ c4 ];
   PrepMagic (YPlus, a1);
   MeasP ([ t4; za1 ], r2);
   MeasP ([ xa1 ], r3);
   Cond (s2, FrameP [ t5 ]);
   Cond (s3, FrameP [ t6 ]);
   FrameP [ t7 ];
   PrepMagic (YPlus, a2);
   MeasP ([ c5; u1; za2 ], r4);
   MeasP ([ xa2 ], r5);
   Cond (s4, FrameP [ c6; u2 ]);
   Cond (s5, FrameP [ c7; u3 ]);
   PrepMagic (YPlus, a3);
   MeasP ([ u4; za3 ], r6);
   MeasP ([ xa3 ], r7);
   Cond (s6, FrameP [ u5 ]);
   Cond (s7, FrameP [ u6 ]);
   FrameP [ u7 ];
  ] ->
      let records = [ r0; r1; r2; r3; r4; r5; r6; r7 ] in
      if
        c1.reg = Q && c1.kind = Z && t1.reg = Q && t1.kind = X && u1.reg = Q && u1.kind = X
        && List.for_all (same c1) [ c2; c3; c4; c5; c6; c7 ]
        && List.for_all (same t1) [ t2; t3; t4; t5; t6; t7 ]
        && List.for_all (same u1) [ u2; u3; u4; u5; u6; u7 ]
        && List.for_all
             (fun (k, a, f) -> port k a f)
             [
               (Z, a0, za0);
               (X, a0, xa0);
               (Z, a1, za1);
               (X, a1, xa1);
               (Z, a2, za2);
               (X, a2, xa2);
               (Z, a3, za3);
               (X, a3, xa3);
             ]
        && List.for_all2 record records [ s0; s1; s2; s3; s4; s5; s6; s7 ]
        && distinct records
      then Some (c1, t1, u1)
      else None
  | _ -> None

(* `transversal G A B` (docs/design/TRANSVERSAL_GATES.md), then [ra] syndrome rounds of A and [rb]
   of B, each decoded.  A block takes one round per physical layer it sees (Zhou et al. 2025,
   Sec. IV.2): one for a direct gate, three for the block that carries H̄, CX, H̄⁻¹ (`rounds_of`).
   A block given no round is a port read out next: its destructive readout supplies its last
   syndrome.  A `LogicalAncilla` block keeps the depth it was bound at, so the statement moves
   with the block's `alloc` (`Qec_shift.shift_lanc`); it takes no round here, since an `extract`
   names its block by an address that carries no bound depth. *)
let transversal_rounds (c : ctx) (code : Code.block) (gate : string) (fa : lfactor) (fb : lfactor) (ra : int)
    (rb : int) : prog =
  let checks = Code.check_count code in
  let at = resource_cursors c in
  let band base lo w = { lo = fold (Add (base, Lit lo)); hi = fold (Add (base, Lit (lo + w))) } in
  set_resource_cursors c
    {
      at with
      physical = fold (Add (at.physical, Lit ((ra + rb) * checks)));
      syndrome = fold (Add (at.syndrome, Lit ((ra + rb) * checks)));
    };
  let round (f : lfactor) rounds lo =
    if rounds = 0 then Skip
    else begin
      if f.lfam = c.lanc_band.fam then invalid_arg "transversal_rounds: a round of a LogicalAncilla block";
      Stmt
        (Extract
           ( Lit rounds,
             Some
               {
                 eblk = { fam = f.lfam; blk = f.patch; log = Lit 0 };
                 edst = band at.syndrome lo (rounds * checks);
                 eblocks = 1;
                 eanc = Some (band at.physical lo (rounds * checks));
                 eparents = None;
                 ephase = None;
                 erange = None;
               } ))
    end
  in
  let decode rounds lo =
    if rounds = 0 then Skip
    else Stmt (Decode (Lit rounds, Some (CSyn, band at.syndrome lo (rounds * checks))))
  in
  let block (f : lfactor) = Qec_ast.block_factor ~depth:f.bound_depth f.lfam f.patch in
  seq_all
    [
      Stmt (Transversal { tgate = gate; tblocks = [ block fa; block fb ] });
      round fa ra 0;
      round fb rb (ra * checks);
      decode ra 0;
      decode rb (ra * checks);
    ]

(* The rounds the block at [side] (0 = first) takes after a transversal gate realised as [r]. *)
let rounds_of (r : Sysc_transversal.realisation) (side : int) =
  match r with Sysc_transversal.Via_h (s, _) when s = side -> 3 | _ -> 1

(* `transversal-gates`: a fused CX (control Z, target X) or CZ (both Z) between logical 0 of two
   data blocks of one k = 1 code that realises that transversal gate (`Sysc_transversal.realise`)
   is that gate, then the syndrome rounds of each block, all decoded: no helper block, no merge,
   no record.  A fused CX pair (one control, [more] = a second target of the same kind) is one
   such gate per target, in order.  Anything else (a port, another logical, another Pauli, two
   codes, a code without the certificate) is lowered by surgery as before. *)
let transversal_two (c : ctx) (cf : lfactor) (tf : lfactor) (more : pfactor list) : prog option =
  let code_of (f : lfactor) =
    match c.layout with None -> c.code | Some fs -> Code_layout.code_for fs ~ancilla:c.code f.lfam
  in
  let data (f : lfactor) = f.lfam <> c.lanc_band.fam && fold f.logical = Lit 0 && f.lsel = None in
  let targets = tf :: List.map (of_factor c) more in
  let gate =
    match (cf.lkind, tf.lkind) with
    | Qppm_ast.Z, Qppm_ast.X -> Some "CX"
    | Qppm_ast.Z, Qppm_ast.Z -> Some "CZ"
    | _ -> None
  in
  match gate with
  | None -> None
  | Some _
    when (not !(Optional_passes.transversal_gates.cell))
         || (not (List.for_all data (cf :: targets)))
         || List.exists (fun (t : lfactor) -> t.lkind <> tf.lkind) targets ->
      None
  | Some gate ->
      let code = code_of cf in
      let realised =
        if List.exists (fun t -> (code_of t).Code.name <> code.Code.name) targets || code.Code.k <> 1 then
          None
        else match Sysc_transversal.realise code gate with Ok r -> Some r | Error _ -> None
      in
      Option.map
        (fun r ->
          seq_all
            (List.map (fun t -> transversal_rounds c code gate cf t (rounds_of r 0) (rounds_of r 1)) targets))
        realised

let lower_fused ?(more = []) (c : ctx) (ctrl : pfactor) (targ : pfactor) : prog =
  let cf = of_factor c ctrl and tf = of_factor c targ in
  match transversal_two c cf tf more with
  | Some p -> p
  | None ->
      let tfs = tf :: List.map (of_factor c) more in
      let start = resource_cursors c in
      let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
      set_resource_cursors c { start with logical = block.hi };
      let port kind =
        {
          lfam = c.lanc_band.fam;
          patch = block.lo;
          logical = Lit 0;
          lkind = kind;
          bound_depth = c.depth;
          lsel = None;
        }
      in
      let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
      let surgery tgt =
        let protocol =
          match c.layout with
          | None -> Local_plan.measurement_protocol ~code:c.code ~commuting:true tgt
          | Some fs ->
              Local_plan.measurement_protocol_for_families
                ~code_of:(Code_layout.code_for fs ~ancilla:c.code)
                ~commuting:true tgt
        in
        let plan =
          Local_plan.place_measurement ~start:(resource_cursors c)
            ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next)
            ~destination:unbound protocol
        in
        set_resource_cursors c (Local_plan.measurement_finish plan);
        c.blk_next <- c.blk_next + 1;
        let _, sel = Local_plan.measurement_binding ~depth:c.depth plan in
        (Local_plan.measurement_body plan, sel)
      in
      let zz, m1 = surgery [ cf; port Z ] in
      let xp, m2 = surgery (port X :: tfs) in
      let readout, m3 =
        match Code.logical_row c.code Code.PZ 0 with
        | Some row
          when own_block_read c
               && (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
               && Code.uniform_kind row = Some Code.PZ
               && not row.Code.negative ->
            let at = resource_cursors c in
            let width = List.length (Code.support row) in
            let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
            set_resource_cursors c { at with records = bits.hi };
            ( seq_all [ Stmt (MeasLogical (port Z, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
              SelBits (CRec, bits, c.depth) )
        | _ -> surgery [ port Z ]
      in
      seq_all
        [
          Stmt (Alloc (ALogical, block));
          Stmt (PrepState (PSPlus, PFresh block));
          zz;
          xp;
          readout;
          Stmt (CondFrame ([ m2 ], [ cf ]));
          Stmt (CondFrame ([ m1 ], tfs));
          Stmt (CondFrame ([ m3 ], tfs));
        ]
