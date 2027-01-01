(* R1, transversal gates: fan-outs, the CCZ state, |S>, AutoCCZ and measurements. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering
open Measurement_lowering
open Fused_two_qubit
open Fused_ccz

(* `transversal-gates` for the CCZ state (docs/design/TRANSVERSAL_GATES.md): the surgery protocol's
   port pair M(P_a Z_x), then the X readout of x with its frame P_a^sx, is the transversal gate U
   with U (P_a Z_x) U† = Z_x and U X_x U† = X_x, then the Z readout of x: the pair is
   U† M(X_x) M(Z_x) U, and U† on x in an X eigenstate s is P_a^s, which cancels the frame.  For
   P = Z, U is CX(a -> x); for the Toffoli target, P = X, U is XCX(t, x) (H̄ on t, CX, H̄⁻¹).
   Applies when the three operands are logical 0 of data blocks of the ports' k = 1 code and the
   code realises both gates; the corrections are the fused gates of `lower_fused`, transversal
   in turn.  Returns the code and, per port, its gate and realisation. *)
(* Whether [f] is logical 0 of a data block of the ports' code [c.code], unselected: the data side
   of a transversal gate with a port. *)
let port_partner (c : ctx) (f : lfactor) =
  let code =
    match c.layout with None -> c.code | Some fs -> Code_layout.code_for fs ~ancilla:c.code f.lfam
  in
  f.lfam <> c.lanc_band.fam && fold f.logical = Lit 0 && f.lsel = None && code.Code.name = c.code.Code.name

(* `transversal-ghz` (Zhou et al. Sec. III.8): the masked fan-out CX(c -> t_v), v in [lo, hi), through a
   GHZ copy of the control, each member one transversal gate from its target:

     g_v in |+> for every v; ports p_v in |0>;
     CX(c -> p_0), CX(g_0 -> p_0), read Z p_0 -> a_0;  CX(g_(v-1) -> p_v), CX(g_v -> p_v), read Z p_v -> a_v;
     CX(g_v -> t_v) where the mask holds, X_(t_v) when a_0 + ... + a_v is odd;
     read X g_v -> b_v for every v, Z_c when b_0 + ... + b_(hi-lo-1) is odd.

   The checks make g_v = c + a_0 + ... + a_v, and the X readouts erase the copies up to Z_c.  The checks
   run in two layers (even and odd v), so the state takes constant depth.  A prefix's parity is the XOR of
   one record band, so no parity statement is needed.  The ancilla blocks get no rounds between their gates
   (`.qec` has no extraction of a LogicalAncilla block), so this form rests on correlated decoding, as the
   paper's does.  Test on a state vector: compiler/test/qppm_to_qec/transversal_gates.ml. *)
(* `record-fanout` (R1's rule; the chain's is `Lower_fuse.match_row`, the same bytes): a row of CZs or CNOTs from one control, each guarded by its own parity (a phase leaf,
   a phaseup row),

     for v in [lo, hi): parity r(v) <- ...; when r(v): G(ctrl, t(v))

   becomes the parities, then one product over the row whose member v is present when r(v) reads 1 (`lower_fanout`
   with `select`): G^r on every member through one merge, as `Fused fan-out` does for a table known at compile time.
   Its identity is the fan-out's, on the present members; test/qec_to_sys/record_fanout.ml runs it by state vector.
   The record r(v) must have no reader but this row, which the source's shape shows only for the guard here: a later
   read of r(v) finds no slot bound to it and is refused. *)
let record_fanout_enabled = Optional_passes.record_fanout.cell

let record_row (v : string) (body : ast) =
  let rec spine = function App (a, b) -> spine a @ spine b | Nop -> [] | x -> [ x ] in
  let row =
    match spine body with
    | [ (ParityC (_, _, _, _, dst) as parity); Cond (s, gate) ]
      when s.creg = dst.creg && norm (fold (of_gexpr s.cidx)) = norm (fold (of_gexpr dst.cidx)) ->
        Some (parity, gate)
    (* a guard on an earlier record of its own, maybe only for some trips: `Ite` stands for a copy of it into the
       row's band *)
    | [ Cond (s, gate) ] -> Some (Ite (PNonzero (Lit 1), Cond (s, Nop), Nop), gate)
    | [ Ite (p, Cond (s, gate), Nop) ] -> Some (Ite (p, Cond (s, Nop), Nop), gate)
    | _ -> None
  in
  match row with
  | Some (parity, gate) -> (
      match spine_take 17 gate with
      | Some (items, Nop) -> (
          let free (f : pfactor) = not (mentions v (of_gexpr f.qubit))
          and member (f : pfactor) = mentions v (of_gexpr f.qubit) in
          match match_fused items with
          | Some (FusedCX, c, t) when free c && member t -> Some (parity, c, t)
          | Some (FusedCZ, a, b) when free a && member b -> Some (parity, a, b)
          | Some (FusedCZ, a, b) when member a && free b -> Some (parity, b, a)
          | _ -> None)
      | _ -> None)
  | _ -> None

let lower_fanout_ghz (c : ctx) (v : string) (lo : gexpr) (hi : gexpr) (pred : gpred) (ctrl : pfactor)
    (targ : pfactor) : prog option =
  let lo' = of_gexpr lo and hi' = of_gexpr hi in
  let cf = of_factor c ctrl in
  let tf = of_factor { c with c_binders = (v, lo', hi') :: c.c_binders } targ in
  let eligible =
    !(Optional_passes.transversal_ghz.cell)
    && !(Optional_passes.transversal_gates.cell)
    && c.code.Code.k = 1 && ctrl.kind = Z && port_partner c cf && port_partner c tf
  in
  match
    ( eligible,
      Sysc_transversal.realise c.code "CX",
      Code.logical_row c.code Code.PZ 0,
      Code.logical_row c.code Code.PX 0 )
  with
  | true, Ok real, Some zr, Some xr
    when own_block_read c
         && rounds_of real 0 = 1
         && Code.uniform_kind zr = Some Code.PZ
         && Code.uniform_kind xr = Some Code.PX
         && (not zr.Code.negative) && not xr.Code.negative ->
      let n = fold (Sub (hi', lo')) in
      let zw = List.length (Code.support zr) and xw = List.length (Code.support xr) in
      let start = resource_cursors c in
      let g_base = start.logical in
      let p_base = fold (Add (g_base, n)) in
      let top = fold (Add (p_base, n)) in
      let block_at base o kind =
        {
          lfam = c.lanc_band.fam;
          patch = fold (Add (base, o));
          logical = Lit 0;
          lkind = kind;
          bound_depth = c.depth;
          lsel = None;
        }
      in
      let alloc_one base o = { lo = fold (Add (base, o)); hi = fold (Add (base, Add (o, Lit 1))) } in
      let a_base = start.records in
      let b_base = fold (Add (a_base, Mul (n, Lit zw))) in
      let records_top = fold (Add (b_base, Mul (n, Lit xw))) in
      set_resource_cursors c { start with logical = top; records = records_top };
      let band base w o =
        { lo = fold (Add (base, Mul (o, Lit w))); hi = fold (Add (base, Mul (Add (o, Lit 1), Lit w))) }
      in
      let sel b = SelBits (CRec, b, c.depth) in
      let read kind block bits =
        seq_all
          [ Stmt (MeasLogical ({ block with lkind = kind }, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ]
      in
      let plain gate x y =
        Stmt
          (Transversal
             {
               tgate = gate;
               tblocks =
                 [
                   Qec_ast.block_factor ~depth:x.bound_depth x.lfam x.patch;
                   Qec_ast.block_factor ~depth:y.bound_depth y.lfam y.patch;
                 ];
             })
      in
      (* a loop over the trips t in [0, count), each at its own offset o(t) *)
      let fresh_binder =
        let k = c.blk_next in
        c.blk_next <- k + 1;
        fun tag -> Printf.sprintf "rv_ghz%s%d" tag k
      in
      let prep =
        let t = fresh_binder "p" in
        ForRange
          ( t,
            Lit 0,
            n,
            seq_all
              [
                Stmt (PrepState (PSPlus, PFresh (alloc_one g_base (Var t))));
                Stmt (PrepState (PSZero, PFresh (alloc_one p_base (Var t))));
              ] )
      in
      let check o =
        seq_all
          [
            plain "CX" (block_at g_base (Sub (o, Lit 1)) Z) (block_at p_base o Z);
            plain "CX" (block_at g_base o Z) (block_at p_base o Z);
            read Z (block_at p_base o Z) (band a_base zw o);
          ]
      in
      let first =
        seq_all
          [
            transversal_rounds c c.code "CX" cf (block_at p_base (Lit 0) Z) (rounds_of real 0) 0;
            plain "CX" (block_at g_base (Lit 0) Z) (block_at p_base (Lit 0) Z);
            read Z (block_at p_base (Lit 0) Z) (band a_base zw (Lit 0));
          ]
      in
      let even =
        let t = fresh_binder "e" in
        ForRange (t, Lit 1, fold (Div (Add (n, Lit 1), Lit 2)), check (fold (Mul (Var t, Lit 2))))
      in
      let odd =
        let t = fresh_binder "o" in
        ForRange (t, Lit 0, fold (Div (n, Lit 2)), check (fold (Add (Mul (Var t, Lit 2), Lit 1))))
      in
      (* the data layer: each member's gate and the round of its target, each trip its own bands *)
      let checks = Code.check_count c.code in
      let at = resource_cursors c in
      (* the members' loops under their own binder, which the scheduler reads as independent trips *)
      let w = fresh_binder "w" in
      let on_w e = Gexpr.subst_env [ (v, Var w) ] e in
      let tf = { tf with patch = on_w tf.patch; logical = on_w tf.logical } in
      let offset = fold (Sub (Var w, lo')) in
      set_resource_cursors c
        {
          at with
          physical = fold (Add (at.physical, Mul (offset, Lit checks)));
          syndrome = fold (Add (at.syndrome, Mul (offset, Lit checks)));
        };
      let member = transversal_rounds c c.code "CX" (block_at g_base offset Z) tf 0 1 in
      set_resource_cursors c
        {
          at with
          physical = fold (Add (at.physical, Mul (n, Lit checks)));
          syndrome = fold (Add (at.syndrome, Mul (n, Lit checks)));
        };
      let fmask = on_w (fold (of_gpred pred)) in
      let guard = Printf.sprintf "rv_ghz_g%d" c.blk_next in
      c.blk_next <- c.blk_next + 1;
      let writes = ForRange (w, lo', hi', ForRange (guard, Lit 0, fmask, member)) in
      let erase =
        let t = fresh_binder "x" in
        ForRange (t, Lit 0, n, read X (block_at g_base (Var t) X) (band b_base xw (Var t)))
      in
      let all_b = sel { lo = b_base; hi = records_top } in
      let prefix = sel { lo = a_base; hi = fold (Add (a_base, Mul (Add (offset, Lit 1), Lit zw))) } in
      Some
        (seq_all
           [
             Stmt (Alloc (ALogical, { lo = g_base; hi = top }));
             prep;
             first;
             even;
             odd;
             writes;
             erase;
             Stmt (CondFrame ([ all_b ], [ cf ]));
             ForRange (w, lo', hi', ForRange (guard, Lit 0, fmask, Stmt (CondFrame ([ prefix ], [ tf ]))));
           ])
  | _ -> None

let transversal_ccz (c : ctx) ~(toffoli : bool) (fa : lfactor) (fb : lfactor) (fc : lfactor) :
    (Code.block * (string * Sysc_transversal.realisation) list) option =
  if
    (not !(Optional_passes.transversal_gates.cell))
    || c.code.Code.k <> 1
    || not (List.for_all (port_partner c) [ fa; fb; fc ])
  then None
  else
    let gates = [ "CX"; "CX"; (if toffoli then "XCX" else "CX") ] in
    let realised =
      List.map
        (fun g -> match Sysc_transversal.realise c.code g with Ok r -> Some (g, r) | Error _ -> None)
        gates
    in
    if List.mem None realised then None else Some (c.code, List.filter_map Fun.id realised)

(* `transversal-gates`: one port coupling of ppmc's injection idioms (a |Y+> quarter rotation, a
   |T> injection, docs/design/TRANSVERSAL_GATES.md): M(P_f Z_x) -> r0, M(X_x) -> r1, and the frame
   P_f^r1 among the frames that follow.  With f logical 0 of a data block and x a port of the
   ports' k = 1 code realising U (CX for P = Z, XCX for P = X), it is U, then the Z readout of x
   into r0: the pair is U† M(X_x) M(Z_x) U, and U† on x in an X eigenstate s is P_f^s, which
   cancels the frame, as for the CCZ state.  r1 is not written, so it must have no writer in this
   unit yet and not be a kept register's: a later read of it is then refused by name (`of_csite`),
   never served another value.  Returns the coupling and the rest, the other frames first. *)
let transversal_port_window (c : ctx) (p : ast) : (prog * ast) option =
  if (not !(Optional_passes.transversal_gates.cell)) || c.code.Code.k <> 1 then None
  else
    let key f = norm (fold (of_gexpr f.qubit)) in
    let same f g = f.reg = g.reg && f.kind = g.kind && f.sel = None && g.sel = None && key f = key g in
    let record (r : csite) (r' : csite) =
      r.creg = r'.creg && norm (fold (of_gexpr r.cidx)) = norm (fold (of_gexpr r'.cidx))
    in
    match spine_take 2 p with
    | Some ([ MeasP ([ f; a ], r0); MeasP ([ xa ], r1) ], rest)
      when f.reg = Q
           && (f.kind = Z || f.kind = X)
           && f.sel = None && a.reg = Anc && a.kind = Z && a.sel = None
           && same xa { a with kind = X } -> (
        let rec frames acc p =
          match spine_take 1 p with
          | Some ([ Cond (s, FrameP [ g ]) ], rest') when record s r1 && same g f -> Some (List.rev acc, rest')
          | Some ([ ((Cond (_, FrameP _) | FrameP _) as item) ], rest') -> frames (item :: acc) rest'
          | _ -> None
        in
        let unwritten =
          (not (List.mem r1.creg !store_regs))
          && List.assoc_opt (slot_key r1) c.c_slots = None
          && List.find_map (fun e -> match_export c r1.creg (fold (of_gexpr r1.cidx)) e) c.c_exports = None
        in
        let gate = if f.kind = Z then "CX" else "XCX" in
        match (frames [] rest, Sysc_transversal.realise c.code gate) with
        | Some (others, rest'), Ok r when unwritten && port_partner c (of_factor c f) -> (
            let data = of_factor c f and port = of_factor c a in
            match port_readout c a r0 with
            | None -> None
            | Some read ->
                let coupling = transversal_rounds c c.code gate data port (rounds_of r 0) 0 in
                Some (mk_seq coupling read, Qppm_ast.seq_all (others @ [ rest' ])))
        | _ -> None)
    | _ -> None

(* `transversal-s` (Zhou2025 F22, on a code that has the gate): the quarter rotation of a Z logical as ppmc writes it,
   |Y+> port, M(Z_f Z_x), M(X_x) and its frames, is exp(-i pi/4 Z) up to phase: S (S-dagger for a negative rotation),
   on a k = 1 code whose declared S has no move, then one round.  Its two records are not written, so the rule applies
   only when neither has a reader yet that a kept register names.  The rotated surface code's S is the mid-round fold
   (docs/design/TRANSVERSAL_GATES.md, "Limits"): its code declares no such gate, and it keeps its surgery. *)
let transversal_s_window (c : ctx) (p : ast) : (prog * ast) option =
  if (not !(Optional_passes.transversal_s.cell)) || c.code.Code.k <> 1 then None
  else
    let unwritten (r : csite) =
      (not (List.mem r.creg !store_regs))
      && List.assoc_opt (slot_key r) c.c_slots = None
      && List.find_map (fun e -> match_export c r.creg (fold (of_gexpr r.cidx)) e) c.c_exports = None
    in
    let take k =
      match spine_take k p with
      | Some ((PrepMagic (YPlus, _) :: MeasP ([ f; _ ], r0) :: MeasP (_, r1) :: _ as items), rest)
        when f.reg = Q && f.kind = Z && f.sel = None
             && quarter_items [ f ] (k = 6) items
             && unwritten r0 && unwritten r1 ->
          Some (f, k = 6, rest)
      | _ -> None
    in
    match match take 6 with Some x -> Some x | None -> take 5 with
    | None -> None
    | Some (f, neg, rest) -> (
        let gate = if neg then "Sdg" else "S" in
        let data = of_factor c f in
        match (c.layout, Sysc_transversal.realise c.code gate) with
        | None, Ok (Sysc_transversal.Declared { Code.trelabel = None; _ }) ->
            let checks = Code.check_count c.code in
            let at = resource_cursors c in
            let band base = { lo = base; hi = fold (Add (base, Lit checks)) } in
            set_resource_cursors c
              {
                at with
                physical = fold (Add (at.physical, Lit checks));
                syndrome = fold (Add (at.syndrome, Lit checks));
              };
            Some
              ( seq_all
                  [
                    Stmt
                      (Transversal
                         {
                           tgate = gate;
                           tblocks = [ Qec_ast.block_factor ~depth:data.bound_depth data.lfam data.patch ];
                         });
                    Stmt
                      (Extract
                         ( Lit 1,
                           Some
                             {
                               eblk = { fam = data.lfam; blk = data.patch; log = Lit 0 };
                               edst = band at.syndrome;
                               eblocks = 1;
                               eanc = Some (band at.physical);
                               eparents = None;
                               ephase = None;
                               erange = None;
                             } ));
                    Stmt (Decode (Lit 1, Some (CSyn, band at.syndrome)));
                  ],
                rest )
        | _ -> None)

(* `transversal-autoccz`: an AutoCCZ consumption as the source writes it (S-ACCX),
     M(P_f Z_x) -> r  for the three state blocks x, then  M(X_x) -> s  for each,
   with the frame P_f^s somewhere among what follows.  Each pair is U† M(X_x) M(Z_x) U as in
   `transversal_port_window`, with U = CX(f -> x) for P = Z and XCX(f, x) for P = X.  M(Z_x) leaves x
   a product with everything else, the routing pairs linked to it included, so M(X_x) only reads a
   fresh bit s and U† is P_f^s, which the frame cancels.  So each block is U and its Z readout into r;
   s is not written, and a later read of it is refused by name.  The routing pairs are read as before.
   Returns the couplings and the rest, without those frames.  Test: compiler/test/qppm_to_qec/transversal_gates.ml. *)
let transversal_autoccz_window (c : ctx) (p : ast) : (prog * ast) option =
  if
    (not !(Optional_passes.transversal_autoccz.cell))
    || (not !(Optional_passes.transversal_gates.cell))
    || c.code.Code.k <> 1
  then None
  else
    let key f = norm (fold (of_gexpr f.qubit)) in
    let same f g = f.reg = g.reg && f.kind = g.kind && f.sel = None && g.sel = None && key f = key g in
    let same_record (r : csite) (r' : csite) =
      r.creg = r'.creg && norm (fold (of_gexpr r.cidx)) = norm (fold (of_gexpr r'.cidx))
    in
    match spine_take 6 p with
    | Some
        ( [
            MeasP ([ f0; a0 ], r0);
            MeasP ([ f1; a1 ], r1);
            MeasP ([ f2; a2 ], r2);
            MeasP ([ x0 ], s0);
            MeasP ([ x1 ], s1);
            MeasP ([ x2 ], s2);
          ],
          rest )
      when List.for_all
             (fun (f, a, x) ->
               f.reg = Q
               && (f.kind = Z || f.kind = X)
               && f.sel = None && a.reg = Anc && a.kind = Z && a.sel = None
               && same x { a with kind = X })
             [ (f0, a0, x0); (f1, a1, x1); (f2, a2, x2) ] -> (
        let trios = [ (f0, a0, r0, s0); (f1, a1, r1, s1); (f2, a2, r2, s2) ] in
        let unwritten (s : csite) =
          (not (List.mem s.creg !store_regs))
          && List.assoc_opt (slot_key s) c.c_slots = None
          && List.find_map (fun e -> match_export c s.creg (fold (of_gexpr s.cidx)) e) c.c_exports = None
        in
        let is_frame item =
          List.exists
            (fun (f, _, _, s) ->
              match item with Cond (s', FrameP [ g ]) -> same_record s' s && same g f | _ -> false)
            trios
        in
        (* the whole spine, without the three frames: None unless exactly three were there *)
        let rec strip kept found p =
          match spine_take 1 p with
          | Some ([ item ], rest') when is_frame item -> strip kept (found + 1) rest'
          | Some ([ item ], rest') when found < 3 -> strip (item :: kept) found rest'
          | _ -> if found = 3 then Some (Qppm_ast.seq_all (List.rev_append kept [ p ])) else None
        in
        let couple (f, a, r, s) =
          let gate = if f.kind = Z then "CX" else "XCX" in
          match Sysc_transversal.realise c.code gate with
          | Ok real when unwritten s && port_partner c (of_factor c f) ->
              (* the port first: its readout consumes it *)
              let data = of_factor c f and port = of_factor c a in
              Option.map (fun read -> (gate, real, data, port, read)) (port_readout c a r)
          | _ -> None
        in
        match strip [] 0 rest with
        | None -> None
        | Some rest' ->
            let plans = List.map couple trios in
            if List.mem None plans then None
            else
              let plans = List.filter_map Fun.id plans in
              let couplings =
                List.map
                  (fun (gate, real, data, port, _) ->
                    transversal_rounds c c.code gate data port (rounds_of real 0) 0)
                  plans
              in
              let reads = List.map (fun (_, _, _, _, read) -> read) plans in
              Some (seq_all (couplings @ reads), rest'))
    | _ -> None

(* `transversal-gates`: a nondestructive measurement of one Z or X factor f, logical 0 of a data
   block of the ports' k = 1 code, is a fresh port x in |0>, U (CX(f -> x) for Z, XCX(f, x) for X)
   and the Z readout of x into [dst].  U is its own inverse and maps Z_x to P_f Z_x, so the readout
   measures P_f Z_x on x in |0>, that is P_f, and leaves f projected, x in the outcome's state (the
   surgery measurement's action). *)
let transversal_measurement (c : ctx) (pl : pfactor list) (dst : csite) : prog option =
  match pl with
  | [ f ]
    when !(Optional_passes.transversal_gates.cell)
         && c.code.Code.k = 1 && f.reg = Q
         && (f.kind = Z || f.kind = X)
         && f.sel = None
         && port_partner c (of_factor c f) -> (
      let gate = if f.kind = Z then "CX" else "XCX" in
      match Sysc_transversal.realise c.code gate with
      | Error _ -> None
      | Ok r ->
          let data = of_factor c f in
          let start = resource_cursors c in
          let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
          set_resource_cursors c { start with logical = block.hi };
          let port =
            {
              lfam = c.lanc_band.fam;
              patch = block.lo;
              logical = Lit 0;
              lkind = Z;
              bound_depth = c.depth;
              lsel = None;
            }
          in
          let coupling = transversal_rounds c c.code gate data port (rounds_of r 0) 0 in
          let read, sel = rv_readout c port in
          bind_slot c dst sel;
          Some
            (store_after dst sel
               (seq_all
                  [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSZero, PFresh block)); coupling; read ]))
      )
  | _ -> None
