(* R1, the CCZ state's Toffoli: its idiom, its measurements and its fix-ups (`fuse-ccz`). *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Operand_lowering
open Measurement_lowering
open Fused_two_qubit

(* Opt-in CCZ-state fusion (FORMALRV_FUSE_CCZ=1), the paper's Toffoli method.
   ppmc lowers CCZ(a,b,c) to seven pi/8 injections on Z_a, Z_b, Z_c (positive),
   Z_aZ_b, Z_aZ_c, Z_bZ_c (negative) and Z_aZ_bZ_c (positive), each a |T> port
   with its conditional S correction.  The fused image teleports one CCZ state
   on blocks x, y, z:
     M(Z_a Z_x) -> ma; M(Z_b Z_y) -> mb; M(Z_c Z_z) -> mc; read x, y, z in X;
     Z_a^sx Z_b^sy Z_c^sz; CZ_bc^ma CZ_ac^mb CZ_ab^mc; Z_c^(ma mb) Z_b^(ma mc) Z_a^(mb mc),
   checked equal to CCZ on all 64 outcome branches.  Operands must be pairwise
   distinct; an unresolved symbolic separation is counted as an obligation. *)
let fuse_ccz_enabled = Optional_passes.fuse_ccz.cell
let fused_ccz_count = ref 0

(* One quarter rotation as ppmc emits it: |Y+> port, M(P Z_port), M(X_port), two
   conditional frames, and for a negative rotation an unconditional frame. *)
let quarter_items (axis : pfactor list) (neg : bool) (items : ast list) : bool =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let axis_eq a b = List.length a = List.length b && List.for_all2 same a b in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  match items with
  | PrepMagic (YPlus, a)
    :: MeasP (fs, r0)
    :: MeasP ([ xa ], r1)
    :: Cond (s0, FrameP p0)
    :: Cond (s1, FrameP p1)
    :: tail -> (
      let n = List.length fs in
      n >= 2
      && (let last = List.nth fs (n - 1) in
          last.reg = Anc && last.kind = Z && key last.qubit = key a)
      && axis_eq (List.filteri (fun i _ -> i < n - 1) fs) axis
      && xa.reg = Anc && xa.kind = X
      && key xa.qubit = key a
      && record r0 s0 && record r1 s1 && axis_eq p0 axis && axis_eq p1 axis
      && match tail with [] -> not neg | [ FrameP p2 ] -> neg && axis_eq p2 axis | _ -> false)
  | _ -> false

(* One pi/8 injection as ppmc emits it.  Returns its axis, its sign and the rest. *)
let take_injection (p : ast) : (pfactor list * bool * ast) option =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let axis_eq a b = List.length a = List.length b && List.for_all2 same a b in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  match spine_take 5 p with
  | Some
      ( [ PrepMagic (TState, a); MeasP (fs, m0); MeasP ([ xa ], m1); Cond (s1, FrameP p1); Cond (s0, body) ],
        rest ) -> (
      let n = List.length fs in
      if n < 2 then None
      else
        let axis = List.filteri (fun i _ -> i < n - 1) fs in
        let last = List.nth fs (n - 1) in
        let head_ok =
          last.reg = Anc && last.kind = Z
          && key last.qubit = key a
          && xa.reg = Anc && xa.kind = X
          && key xa.qubit = key a
          && record m1 s1 && record m0 s0 && axis_eq p1 axis
        in
        let correction_ok =
          match spine_take 5 body with Some (items, Nop) -> quarter_items axis false items | _ -> false
        in
        if not (head_ok && correction_ok) then None
        else
          match spine_take 6 rest with
          | Some (items, rest') when quarter_items axis true items -> Some (axis, true, rest')
          | _ -> Some (axis, false, rest))
  | _ -> None

let match_ccz (p : ast) : (pfactor * pfactor * pfactor * ast) option =
  let key f = norm (fold (of_gexpr f.qubit)) in
  let rec take k p acc =
    if k = 0 then Some (List.rev acc, p)
    else
      match take_injection p with
      | Some (axis, neg, rest) -> take (k - 1) rest ((axis, neg) :: acc)
      | None -> None
  in
  match take 7 p [] with
  | Some
      ( [
          ([ a ], false);
          ([ b ], false);
          ([ c ], false);
          ([ a1; b1 ], true);
          ([ a2; c2 ], true);
          ([ b3; c3 ], true);
          ([ a4; b4; c4 ], false);
        ],
        rest ) ->
      let z f = f.reg = Q && f.kind = Z in
      let eq f g = key f = key g in
      if
        List.for_all z [ a; b; c ]
        && eq a a1 && eq b b1 && eq a a2 && eq c c2 && eq b b3 && eq c c3 && eq a a4 && eq b b4 && eq c c4
        && key a <> key b
        && key a <> key c
        && key b <> key c
      then Some (a, b, c, rest)
      else None
  | _ -> None

(* The surgery measurement and the destructive readout, shared by the CCZ fusion. *)
let rv_surgery (c : ctx) (tgt : ltarget) =
  let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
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

(* Under FORMALRV_QEC_BATCH=1; docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B:
   commuting products measured as one `mergebatch`; returns the block and product i's outcome selector. *)
let rv_batch (c : ctx) (products : ltarget list) =
  if c.layout <> None then refuse "a joint measurement batch with a family layout is not implemented";
  let b =
    Local_plan.place_batch ~start:(resource_cursors c)
      ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next)
      ~code:c.code ~commuting:true products
  in
  set_resource_cursors c (Local_plan.batch_finish b);
  c.blk_next <- c.blk_next + 1;
  (Local_plan.batch_body b, List.mapi (fun i _ -> Local_plan.batch_binding ~depth:c.depth b i) products)

let rv_readout (c : ctx) (port : lfactor) =
  let pauli = match port.lkind with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
  match Code.logical_row c.code pauli 0 with
  | Some row
    when own_block_read c
         && (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
         && Code.uniform_kind row = Some pauli
         && not row.Code.negative ->
      let at = resource_cursors c in
      let width = List.length (Code.support row) in
      let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
      set_resource_cursors c { at with records = bits.hi };
      ( seq_all [ Stmt (MeasLogical (port, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
        SelBits (CRec, bits, c.depth) )
  | _ -> rv_surgery c [ port ]

let parallel_toffoli = Optional_passes.parallel_toffoli.cell

let pgroup (members : prog list) : prog =
  if not !parallel_toffoli then seq_all members
  else
    ForRange
      ( "rv_pgroup",
        Lit 0,
        Lit 1,
        seq_all (List.map (fun m -> ForRange ("rv_pmember", Lit 0, Lit 1, m)) members) )

(* The fused CX/CZ of `lower_fused`, as stages: |+>_x and M(Z_c Z_x); M(X_x P_t); readout of x; frames. *)
let fused_stages (c : ctx) (ctrl : pfactor) (targ : pfactor) =
  let cf = of_factor c ctrl and tf = of_factor c targ in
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
  let zz, m1 = rv_surgery c [ cf; port Z ] in
  let xp, m2 = rv_surgery c [ port X; tf ] in
  let ro, m3 = rv_readout c (port Z) in
  ( Stmt (Alloc (ALogical, block)),
    ( seq_all [ Stmt (PrepState (PSPlus, PFresh block)); zz ],
      xp,
      ro,
      seq_all
        [
          Stmt (CondFrame ([ m2 ], [ cf ]));
          Stmt (CondFrame ([ m1 ], [ tf ]));
          Stmt (CondFrame ([ m3 ], [ tf ]));
        ] ) )

let fuse_h_enabled = Optional_passes.fuse_h.cell
let fused_h_count = ref 0

let fusable_h (p : ast) : (pfactor * ast) option =
  if not !fuse_h_enabled then None
  else
    match spine_take 15 p with
    | Some (items, rest) -> (
        let part i = List.filteri (fun j _ -> j >= 5 * i && j < 5 * (i + 1)) items in
        match List.hd items with
        | PrepMagic (YPlus, _) -> (
            match List.nth items 1 with
            | MeasP ([ f; _ ], _) when f.reg = Q && (f.kind = Z || f.kind = X) ->
                let other = { f with kind = (if f.kind = Z then X else Z) } in
                if
                  quarter_items [ f ] false (part 0)
                  && quarter_items [ other ] false (part 1)
                  && quarter_items [ f ] false (part 2)
                then (
                  incr fused_h_count;
                  Some ({ f with kind = Z }, rest))
                else None
            | _ -> None)
        | _ -> None)
    | None -> None

let lower_h (c : ctx) (q : pfactor) : prog =
  let zq = of_factor c { q with kind = Z } and xq = of_factor c { q with kind = X } in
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
  let s1, m1 = rv_surgery c [ xq; port Z ] in
  let s2, m2 = rv_surgery c [ zq ] in
  let fix = Stmt (CondFrame ([ m2 ], [ xq ])) in
  let s3, m3 = rv_surgery c [ port X; xq ] in
  let s4, m4 = rv_readout c (port Z) in
  seq_all
    [
      Stmt (Alloc (ALogical, block));
      Stmt (PrepState (PSPlus, PFresh block));
      s1;
      s2;
      fix;
      s3;
      s4;
      Stmt (CondFrame ([ m1; m4 ], [ xq ]));
      Stmt (CondFrame ([ m2; m3 ], [ zq ]));
    ]

(* `--opt uniform-fixups`: the CX or CZ fix-up selected by [m] (`lower_fused` lays it out on one fresh block x:
   |+>_x, M(P1 Z_x), M(X_x P2), M(Z_x)), with its two data measurements run whether or not it is needed, on two
   fresh blocks: x in |+> and y in |0>; M(P1 Z_x) -> d1 and M(X_y P2) -> d2 (they commute); when needed, the Bell
   measurement M(Z_x Z_y) -> b1, M(X_x X_y) -> b2 joins the two into the gate; then M(X_x) -> r1 and M(Z_y) -> r2.
   Frames: needed, P1 on d2 and b2, P2 on d1 and b1; not needed, P1 on r1, P2 on r2. Only ancilla measurements
   depend on [m], and only through a positive guard (the listing has no negated guard; the frames' negations are
   expanded). The paper runs these fix-ups as layers of parallel ZZ or ZX measurements on up to 3P ancilla logical
   qubits (Cain-Xu main.tex:764); a surgery window measures a fixed set, not one chosen by outcomes. Exact on every
   outcome for CX and CZ: test/qppm_to_qec/uniform_fixups.ml (stabilizer simulation with symbolic outcomes). *)
let uniform_fixups = Optional_passes.uniform_fixups.cell

(* A guarded body that `uniform_fused` takes: one fused CX or CZ (`match_fused`; with `fuse-hcxh` also
   `match_hcxh`'s H_t CX(c,t) H_t, a CZ), then nothing but Pauli frames.  [count] records the fusion as
   `fusable_cx` and the H.CX.H rule do. *)
let guard_fused_frames ?(count = false) (body : ast) : (pfactor * pfactor * pfactor list list) option =
  let key f = norm (fold (of_gexpr f.qubit)) in
  let positive = function Lit n -> n > 0 | _ -> false in
  let rec frames acc = function
    | Nop -> Some (List.rev acc)
    | FrameP pl -> Some (List.rev (pl :: acc))
    | App (App (a, b), rest) -> frames acc (App (a, App (b, rest)))
    | App (Nop, rest) -> frames acc rest
    | App (FrameP pl, rest) -> frames (pl :: acc) rest
    | _ -> None
  in
  let fused =
    match spine_take 17 body with
    | Some (items, rest) -> (
        match match_fused items with
        | Some (FusedCX, ctrl, targ) when !fuse_cx_enabled -> Some (`CX, ctrl, targ, rest)
        | Some (FusedCZ, a, b) when !fuse_cz_enabled && key a <> key b -> Some (`CZ, a, b, rest)
        | _ -> None)
    | None -> None
  in
  let fused =
    match fused with
    | Some _ -> fused
    | None when !fuse_hcxh_enabled -> (
        match spine_take 47 body with
        | Some (items, rest) -> Option.map (fun (ctrl, targ) -> (`HCXH, ctrl, targ, rest)) (match_hcxh items)
        | None -> None)
    | None -> None
  in
  Option.bind fused (fun (kind, ctrl, targ, rest) ->
      Option.map
        (fun fr ->
          if count then begin
            match kind with
            | `CX ->
                if not (check_pauli_factors "fused CX" [ ctrl; targ ]) then incr fused_cx_obligations;
                incr fused_cx_count
            | `CZ ->
                if
                  not
                    (positive (fold (Sub (key ctrl, key targ))) || positive (fold (Sub (key targ, key ctrl))))
                then incr fused_cx_obligations;
                incr fused_cz_count
            | `HCXH ->
                if not (check_pauli_factors "fused CZ" [ ctrl; targ ]) then incr fused_cx_obligations;
                incr fused_hcxh_count
          end;
          (ctrl, targ, fr))
        (frames [] rest))

let uniform_fused (c : ctx) (m : csel) (ctrl : pfactor) (targ : pfactor) : prog =
  let cf = of_factor c ctrl and tf = of_factor c targ in
  let start = resource_cursors c in
  let blocks = { lo = start.logical; hi = fold (Add (start.logical, Lit 2)) } in
  set_resource_cursors c { start with logical = blocks.hi };
  let at k = fold (Add (blocks.lo, Lit k)) in
  let one k = { lo = at k; hi = at (k + 1) } in
  let port k kind =
    {
      lfam = c.lanc_band.fam;
      patch = at k;
      logical = Lit 0;
      lkind = kind;
      bound_depth = c.depth;
      lsel = None;
    }
  in
  let d1, s1 = rv_surgery c [ cf; port 0 Z ] in
  let d2, s2 = rv_surgery c [ port 1 X; tf ] in
  let b1, t1 = rv_surgery c [ port 0 Z; port 1 Z ] in
  let b2, t2 = rv_surgery c [ port 0 X; port 1 X ] in
  let r1, u1 = rv_readout c (port 0 X) in
  let r2, u2 = rv_readout c (port 1 Z) in
  let skip = Qec_ast.negate m in
  let when_ g sel f = Guard ([ g ], Stmt (CondFrame ([ sel ], [ f ]))) in
  seq_all
    [
      Stmt (Alloc (ALogical, blocks));
      Stmt (PrepState (PSPlus, PFresh (one 0)));
      Stmt (PrepState (PSZero, PFresh (one 1)));
      d1;
      d2;
      Guard ([ m ], seq_all [ b1; b2 ]);
      r1;
      r2;
      when_ m s2 cf;
      when_ m t2 cf;
      when_ m s1 tf;
      when_ m t1 tf;
      when_ skip u1 cf;
      when_ skip u2 tf;
    ]
