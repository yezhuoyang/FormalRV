(* S7 — allocation, VQECᴿ → QEC.  docs/design/QPPM_TO_QEC_PASSES.md §8.4.

   One job: storage.  Every template instance gets fresh bands in four namespaces (syndrome,
   physical ancilla, logical ancilla, records); a loop lays its trips out at a binder-free pitch;
   a call reserves its callee's summary; each template is expanded (`Local_plan`).  Resolution
   has already decided which definition every read and port operand names; allocation gives each
   definition its band or block and prints the read.

     Γ ⊢ Measure@ℓ ō' ⇝ surgery block at the cursors ⊣ cursors advanced, D[ℓ ↦ selector]  [A-Measure]
     Γ ⊢ CondFrame d ō' ⇝ condFrame [D(d)] ō'                                            [A-Read]
     Γ ⊢ CondFrameNot d ō' ⇝ condFrame [¬D(d)] ō'                                        [A-ReadNot]
     Γ ⊢ s ⇝ s'  ⟹  Γ ⊢ WhenNot d s ⇝ guard [¬D(d)] s'                                  [A-WhenNot]
     Γ ⊢ for v∈[lo,hi) b ⇝ trips at cursors + (v − lo)·W                                 [A-For]
     Γ ⊢ call@κ g(ē) ⇝ call g(ē, cursors) ⊣ cursors + W_g[ē]                              [A-Call]

   `band_of` interprets a definition by replaying, on bands, the operations R1 applies to an
   outcome's band as it moves (a loop's base, a trip substitution, a binder renaming, a call's
   record base and actuals), in R1's order and with R1's folding, so the printed program is
   R1's.  The loop-depth tags R1 needs to shift a trip's selectors are internal to this pass. *)

open Gexpr
open Qec_ast
module L = Lower_ssa
open Alloc_state
open Alloc_blocks
open Alloc_covers

(* The walk *)

(* A loop's body is lowered with the loop's binder and range in `Local_plan.loops_around`. *)
let inside_loop loop run =
  let outer = !Local_plan.loops_around in
  Local_plan.loops_around := loop :: outer;
  Fun.protect ~finally:(fun () -> Local_plan.loops_around := outer) run

let rec lower (st : state) (n : int) (p : L.prog) : prog * Drops.t * int =
  match p with
  | L.Skip | L.Dead -> (Skip, Drops.zero, n)
  | L.Stop e -> raise e
  | L.Seq (a, b) ->
      (* A-Seq *)
      let pa, da, n1 = lower st n a in
      let pb, db, n2 = lower st n1 b in
      (mk_seq pa pb, Drops.add da db, n2)
  | L.For { label; v; lo = lo'; hi = hi'; body } ->
      (* A-For *)
      let sub =
        {
          st with
          syn_next = Lit 0;
          anc_next = Lit 0;
          lanc_next = Lit 0;
          c_next = Lit 0;
          depth = st.depth + 1;
        }
      in
      let pb, db, n1 = inside_loop (v, lo', hi') (fun () -> lower sub n body) in
      let bound = Gadget_table.slot_width ~v ~lo:lo' ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      let off = Sub (Var v, lo') in
      let rw = bound "classical-bit" sub.c_next in
      let pitch =
        { Recursive_contract.syndrome = sw; physical = aw; logical = lw; records = rw; source = Lit 0 }
      in
      let layout =
        Resource_frame.loop ~start:(cursors st) ~pitch ~trip:off ~trips:(Sub (hi', lo')) ~depth:st.depth pb
      in
      Hashtbl.replace st.tables.loops label
        { v; base = layout.at.records; last = fold (Sub (hi', Lit 1)); depth = st.depth };
      set_cursors st layout.finish;
      st.blk_next <- sub.blk_next;
      (ForRange (v, lo', hi', layout.body), db, n1)
  | L.ForDown { label; v; hi = hi'; body } ->
      (* A-ForDown *)
      let sub =
        {
          st with
          syn_next = Lit 0;
          anc_next = Lit 0;
          lanc_next = Lit 0;
          c_next = Lit 0;
          depth = st.depth + 1;
        }
      in
      let pb, db, n1 = inside_loop (v, Lit 0, hi') (fun () -> lower sub (n + 1) body) in
      let k = Printf.sprintf "rv_d%d" n in
      let bound = Gadget_table.slot_width ~v ~lo:(Lit 0) ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      let off = Var k in
      let rw = bound "classical-bit" sub.c_next in
      let pitch =
        { Recursive_contract.syndrome = sw; physical = aw; logical = lw; records = rw; source = Lit 0 }
      in
      let layout = Resource_frame.loop ~start:(cursors st) ~pitch ~trip:off ~trips:hi' ~depth:st.depth pb in
      let reverse_slot = fold (Sub (Sub (hi', Lit 1), Var v)) in
      Hashtbl.replace st.tables.loops label
        { v; base = fold (Add (st.c_next, Mul (reverse_slot, rw))); last = Lit 0; depth = st.depth };
      set_cursors st layout.finish;
      st.blk_next <- sub.blk_next;
      let sx = Sub (Sub (hi', Lit 1), Var k) in
      (ForRange (k, Lit 0, hi', ForRange (v, sx, Add (sx, Lit 1), layout.body)), db, n1)
  | L.If (g, x, y) -> (
      (* A-If *)
      match g with
      | Lit 0 -> lower st n y
      | Lit 1 -> lower st n x
      | _ ->
          let cx = { st with depth = st.depth } in
          let px, dx, n1 = lower cx (n + 1) x in
          let cy =
            {
              st with
              syn_next = cx.syn_next;
              anc_next = cx.anc_next;
              lanc_next = cx.lanc_next;
              c_next = cx.c_next;
              blk_next = cx.blk_next;
            }
          in
          let py, dy, n2 = lower cy n1 y in
          if dx.outcome_slot > 0 || dy.outcome_slot > 0 then
            raise
              (Lowering_context.Refuse1
                 "parameter conditional branch reads an outcome or ancilla without an entry/body producer; \
                  bindings from the other branch are unavailable");
          st.syn_next <- cy.syn_next;
          st.anc_next <- cy.anc_next;
          st.lanc_next <- cy.lanc_next;
          st.c_next <- cy.c_next;
          st.blk_next <- cy.blk_next;
          let gv = Printf.sprintf "rv_g%d" n in
          let ev = Printf.sprintf "rv_e%d" n in
          (mk_seq (ForRange (gv, Lit 0, g, px)) (ForRange (ev, Lit 0, not_i g, py)), Drops.add dx dy, n2))
  | L.When (r, body) ->
      (* A-When *)
      let sel = selector st r in
      let pb, db, n1 = lower st n body in
      (Guard ([ sel ], pb), db, n1)
  | L.WhenNot (r, body) ->
      (* A-WhenNot *)
      let sel = negate (selector st r) in
      let pb, db, n1 = lower st n body in
      (Guard ([ sel ], pb), db, n1)
  | L.Call { label; name; args; data_base } ->
      (* A-Call *)
      let l =
        match st.find name with
        | Some l -> l
        | None -> raise (Lowering_context.Refuse1 (Printf.sprintf "call `%s`: no lowered callee" name))
      in
      let invocation =
        try
          Call_summary.instantiate ~actuals:args ~data_base ~start:(cursors st) ~data_family:st.data_family
            ~logical_family:st.logical_family ~self_rank:l.self_rank l.summary
        with Call_summary.Refused why ->
          raise (Lowering_context.Refuse1 (Printf.sprintf "call `%s`: %s" name why))
      in
      Hashtbl.replace st.tables.calls label
        {
          callee = l;
          cr = st.c_next;
          lab = st.lanc_next;
          cenv = Call_summary.bindings invocation;
          depth = st.depth;
        };
      set_cursors st (Call_summary.finish invocation);
      (Call (name, Call_summary.arguments invocation), l.drops, n + 1)
  | L.Leaf (L.CondFrame (r, ops)) ->
      (* A-Read *)
      let sel = selector st r in
      (Stmt (CondFrame ([ sel ], List.map (operand st) ops)), Drops.zero, n)
  | L.Leaf (L.CondFrameNot (r, ops)) ->
      (* A-ReadNot *)
      let sel = negate (selector st r) in
      (Stmt (CondFrame ([ sel ], List.map (operand st) ops)), Drops.zero, n)
  | L.Leaf (L.RowFan { ctrl; binder = v; lo; hi; targ; parity; copy }) ->
      (* A-RowFan *)
      (* R1's `record-fanout` rule: the parities from the record cursor, one bit a trip, then the
         product whose member v is present when bit v reads 1 *)
      let select = st.c_next in
      let parities, dp, n1 =
        match (parity, copy) with
        | Some p, _ -> lower st n p
        | None, Some (r, pred) ->
            let sel = selector st r in
            let bit = fold (Add (select, Sub (Var v, lo))) in
            st.c_next <- fold (Add (st.c_next, Sub (hi, lo)));
            let pred = match pred with Ok m -> m | Error e -> raise e in
            ( ForRange
                ( v,
                  lo,
                  hi,
                  Stmt
                    (ParityRec ("rv_rowbit", Lit 1, pred, [ sel ], { lo = bit; hi = fold (Add (bit, Lit 1)) }))
                ),
              Drops.zero,
              n )
        | None, None -> assert false
      in
      let width = fold (Sub (st.c_next, select)) in
      if fold (Sub (width, Sub (hi, lo))) <> Lit 0 || fold (Sub (Sub (hi, lo), width)) <> Lit 0 then
        raise
          (Lowering_context.Refuse1
             (Printf.sprintf "record-fanout: the row's parities take %s records for %s trips" (pp width)
                (pp (fold (Sub (hi, lo))))));
      let cf = operand st ctrl in
      let tf = operand st targ in
      (Seq (parities, fan_block ~select st cf v lo hi (fold (of_gpred (PNonzero (Lit 1)))) tf), dp, n1)
  | L.Leaf leaf ->
      let q, d = leaf_rule st leaf in
      (q, d, n)

and leaf_rule (st : state) (leaf : L.leaf) : prog * Drops.t =
  match leaf with
  | L.Refused (e, after) ->
      List.iter (fun o -> ignore (operand st o)) after;
      raise e
  | L.Measure { label; operands; dst; slot; store = keep; commuting = _; mixed = _ }
    when match coverable st (List.map (operand st) operands) with Some _ -> true | None -> false ->
      (* `cover-gates`, L1 *)
      let rows = List.map (operand st) operands in
      let data, cover = Option.get (coverable st rows) in
      let body, bits = cover_measure st data cover rows in
      let slot = slot_or_raise slot in
      Hashtbl.replace st.tables.leaves label (bits, st.depth);
      (store dst keep slot (SelBits (CRec, bits, st.depth)) body, Drops.zero)
  | L.Measure { label; operands; dst; slot; store = keep; commuting; mixed } ->
      (* A-Measure *)
      let tgt = List.map (operand st) operands in
      let dr = if mixed then { Drops.zero with Drops.mixed_axis = 1 } else Drops.zero in
      let protocol =
        match st.layout with
        | None -> Local_plan.measurement_protocol ~code:st.code ~commuting tgt
        | Some _ -> Local_plan.measurement_protocol_for_families ~code_of:(code_of st) ~commuting tgt
      in
      let plan =
        Local_plan.place_measurement ~source_store:keep ~start:(cursors st)
          ~block_name:(Printf.sprintf "LogicDataMerged%d" st.blk_next)
          ~destination:dst protocol
      in
      set_cursors st (Local_plan.measurement_finish plan);
      let _, sel = Local_plan.measurement_binding ~depth:st.depth plan in
      let slot = slot_or_raise slot in
      (match sel with SelBits (_, b, depth) -> Hashtbl.replace st.tables.leaves label (b, depth) | _ -> ());
      st.blk_next <- st.blk_next + 1;
      (store dst keep slot sel (Local_plan.measurement_body ~depth:st.depth plan), dr)
  | L.Prepare { label; species; slot } ->
      (* A-Prepare *)
      let plan = Local_plan.preparation ~start:(cursors st) ~source:slot species in
      Hashtbl.replace st.tables.preps label (Local_plan.preparation_bindings plan, st.depth);
      set_cursors st (Local_plan.preparation_finish plan);
      (Local_plan.preparation_body plan, Drops.zero)
  | L.Rotate r ->
      (* A-Rotate *)
      let axis = List.map (operand st) r.axis in
      let lo = fold (Add (st.anc_next, r.anc_lo)) and hi = fold (Add (st.anc_next, r.anc_hi)) in
      let cl = fold (Add (st.c_next, r.c_lo)) and ch = fold (Add (st.c_next, r.c_hi)) in
      st.anc_next <- hi;
      st.c_next <- ch;
      ( Stmt
          (PpmRot
             {
               rneg = r.neg;
               rcommuting = r.commuting;
               raxis = axis;
               rexp = r.exp;
               rmagic = r.magic;
               ranc = { lo; hi };
               rbits = { lo = cl; hi = ch };
               rrounds = Lit (Code.rounds st.code);
             }),
        Drops.zero )
  | L.Frame ops -> (Stmt (Frame (List.map (operand st) ops)), Drops.zero) (* A-Frame *)
  | L.BlockFrame (neg, ops) ->
      (* A-BlockFrame *)
      (Stmt (CliffordFrame { cfneg = neg; cfaxis = List.map (operand st) ops }), Drops.zero)
  | L.Readout { label; operand = op; dst; slot; store = keep; width = _; reset = true }
    when let f = operand st op in
         f.lkind = Qppm_ast.X
         && (not (is_lanc f.lfam))
         && (code_of st f.lfam).Code.k > 1
         && coverable st [ f ] <> None ->
      (* `cover-gates`: the reset read of a qubit of a block with several logical qubits.  L1 gives
         the X outcome and leaves the qubit in an X eigenstate; its Z measurement and the X frame
         under that outcome return it to |0>. *)
      let f = operand st op in
      let data, cover = Option.get (coverable st [ f ]) in
      let body, bits = cover_measure st data cover [ f ] in
      let mz, z = surgery_block st [ { f with lkind = Qppm_ast.Z } ] in
      let slot = slot_or_raise slot in
      Hashtbl.replace st.tables.leaves label (bits, st.depth);
      ( store dst keep slot
          (SelBits (CRec, bits, st.depth))
          (seq_all [ body; mz; Stmt (CondFrame ([ z ], [ f ])) ]),
        Drops.zero )
  | L.Readout { label; operand = op; dst; slot; store = keep; width; reset } ->
      (* A-Readout *)
      let port = operand st op in
      let bits = { lo = st.c_next; hi = fold (Add (st.c_next, Lit width)) } in
      st.c_next <- bits.hi;
      let slot = slot_or_raise slot in
      Hashtbl.replace st.tables.leaves label (bits, st.depth);
      let sel = SelBits (CRec, bits, st.depth) in
      (* a reset read (R1 `Fused_runs.read_and_reset`): the readout, the block prepared again in |0>, the decode *)
      let again = if reset then [ Stmt (PrepState (PSZero, prep_factor PSZero port)) ] else [] in
      ( store dst keep slot sel
          (seq_all
             ([ Stmt (MeasLogical (port, bits)) ] @ again @ [ Stmt (Decode (Lit 1, Some (CRec, bits))) ])),
        Drops.zero )
  | L.Fused { gate = _; ctrl; targs } -> (
      (* A-Fused *)
      let cf = operand st ctrl and tfs = List.map (operand st) targs in
      match transversal_cx st cf tfs with
      | Some p -> (p, Drops.zero) (* `transversal-cx` *)
      | None -> (
          match if cf.lkind = Qppm_ast.Z && cf.lsel = None then coverable st tfs else None with
          | Some (data, cover) -> (cover_fused st data cover cf tfs, Drops.zero) (* `cover-gates`, L2 *)
          | None -> (fused_block st cf tfs, Drops.zero)))
  | L.Ccz { za; zb; zc } ->
      (* A-Ccz *)
      (* R1 [lower_ccz]: |CCZ> on three fresh logical-ancilla blocks x y z; M(Z_a Z_x) -> ma,
         M(Z_b Z_y) -> mb, M(Z_c Z_z) -> mc; the readouts of X_x X_y X_z -> sx sy sz; frames
         Z_a^sx Z_b^sy Z_c^sz; the fix-ups CZ_bc when ma, CZ_ac when mb, CZ_ab when mc (fused
         CZ blocks, laid out as R1's list evaluates them: the last first); frames Z_c when
         ma, mb, Z_b when ma, mc, Z_a when mb, mc. *)
      let fa = operand st za and fb = operand st zb and fc = operand st zc in
      let start = cursors st in
      let blocks = { lo = start.logical; hi = fold (Add (start.logical, Lit 3)) } in
      set_cursors st { start with logical = blocks.hi };
      let port k kind =
        {
          lfam = st.logical_family;
          patch = fold (Add (blocks.lo, Lit k));
          logical = Lit 0;
          lkind = kind;
          bound_depth = st.depth;
          lsel = None;
        }
      in
      let magic = seq_all [ Stmt (Alloc (ALogical, blocks)); Stmt (Magic (MCczState, Lit 1, Some blocks)) ] in
      let pa, ma = surgery_block st [ fa; port 0 Qppm_ast.Z ] in
      let pb, mb = surgery_block st [ fb; port 1 Qppm_ast.Z ] in
      let pc, mc = surgery_block st [ fc; port 2 Qppm_ast.Z ] in
      let rx, sx = readout_block st (port 0 Qppm_ast.X) in
      let ry, sy = readout_block st (port 1 Qppm_ast.X) in
      let rz, sz = readout_block st (port 2 Qppm_ast.X) in
      let fab = fused_block st fa [ fb ] in
      let fac = fused_block st fa [ fc ] in
      let fbc = fused_block st fb [ fc ] in
      ( seq_all
          [
            magic;
            pa;
            pb;
            pc;
            rx;
            ry;
            rz;
            Stmt (CondFrame ([ sx ], [ fa ]));
            Stmt (CondFrame ([ sy ], [ fb ]));
            Stmt (CondFrame ([ sz ], [ fc ]));
            Guard ([ ma ], fbc);
            Guard ([ mb ], fac);
            Guard ([ mc ], fab);
            Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])));
            Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])));
            Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ])));
          ],
        Drops.zero )
  | L.Fan { ctrl; binder; lo; hi; mask; targ } -> (
      (* A-Fan *)
      let cf = operand st ctrl and tf = operand st targ in
      let fam =
        {
          fbinder = binder;
          flo = lo;
          fhi = hi;
          fmask = mask;
          ffactor = tf;
          finput = false;
          fsrc = None;
          frec = None;
        }
      in
      match
        if cf.lkind = Qppm_ast.Z && cf.lsel = None then fan_cover ~layout:st.layout ~ancilla:st.code fam
        else None
      with
      | Some (first, data, chain) ->
          (cover_fan st data chain first cf fam, Drops.zero) (* `cover-fanout`, D *)
      | None -> (fan_block st cf binder lo hi mask tf, Drops.zero))
  | L.Had { targ } ->
      (* A-Had *)
      (* R1 [lower_h]: |+> on a fresh logical-ancilla block x; M(X_q Z_x) -> m1; M(Z_q) -> m2;
         frame X_q^m2; M(X_x X_q) -> m3; the readout of Z_x -> m4; the corrections X_q^(m1 xor m4)
         and Z_q^(m2 xor m3), each written as two frames: a selector list is a conjunction, so
         R1's `CondFrame ([m1; m4], ...)` would apply X_q only when both are 1. *)
      let zq = operand st targ in
      let xq = { zq with lkind = Qppm_ast.X } in
      let start = cursors st in
      let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
      set_cursors st { start with logical = block.hi };
      let port kind =
        {
          lfam = st.logical_family;
          patch = block.lo;
          logical = Lit 0;
          lkind = kind;
          bound_depth = st.depth;
          lsel = None;
        }
      in
      let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
      let surgery tgt =
        let protocol =
          match st.layout with
          | None -> Local_plan.measurement_protocol ~code:st.code ~commuting:true tgt
          | Some _ -> Local_plan.measurement_protocol_for_families ~code_of:(code_of st) ~commuting:true tgt
        in
        let plan =
          Local_plan.place_measurement ~start:(cursors st)
            ~block_name:(Printf.sprintf "LogicDataMerged%d" st.blk_next)
            ~destination:unbound protocol
        in
        set_cursors st (Local_plan.measurement_finish plan);
        st.blk_next <- st.blk_next + 1;
        let _, sel = Local_plan.measurement_binding ~depth:st.depth plan in
        (Local_plan.measurement_body ~depth:st.depth plan, sel)
      in
      let s1, m1 = surgery [ xq; port Qppm_ast.Z ] in
      let s2, m2 = surgery [ zq ] in
      let s3, m3 = surgery [ port Qppm_ast.X; xq ] in
      let s4, m4 =
        match Code.logical_row st.code Code.PZ 0 with
        | Some row
          when Optional_passes.own_block_read ~layout:st.layout
               && (st.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
               && Code.uniform_kind row = Some Code.PZ
               && not row.Code.negative ->
            let at = cursors st in
            let width = List.length (Code.support row) in
            let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
            set_cursors st { at with records = bits.hi };
            ( seq_all [ Stmt (MeasLogical (port Qppm_ast.Z, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
              SelBits (CRec, bits, st.depth) )
        | _ -> surgery [ port Qppm_ast.Z ]
      in
      ( seq_all
          [
            Stmt (Alloc (ALogical, block));
            Stmt (PrepState (PSPlus, PFresh block));
            s1;
            s2;
            Stmt (CondFrame ([ m2 ], [ xq ]));
            s3;
            s4;
            Stmt (CondFrame ([ m1 ], [ xq ]));
            Stmt (CondFrame ([ m4 ], [ xq ]));
            Stmt (CondFrame ([ m2 ], [ zq ]));
            Stmt (CondFrame ([ m3 ], [ zq ]));
          ],
        Drops.zero )
  | L.Parity { label; binder = v; count = n'; src; src_site; mask; dst; slot; store = keep } ->
      let sel = selector st src in
      (* A-Parity *)
      let fixed = not (mentions v (of_gexpr src_site.cidx)) in
      (* one record, read in every trip *)
      (match sel with
      | SelBits (_, b, _) when fixed || mentions v b.lo -> ()
      (* A family no statement of this unit writes (the caller's records) is read from
          the kept source record register, one cell per trip, as R1 reads it. *)
      | SelSrc (_, i) when fixed || mentions v i -> ()
      | _ ->
          raise
            (Lowering_context.Refuse1
               (Printf.sprintf "record-parity family %s[%s] does not resolve to a per-trip band"
                  (Qppm_ast.creg_pretty src_site.creg)
                  (pp (fold (of_gexpr src_site.cidx))))));
      let bits = { lo = st.c_next; hi = fold (Add (st.c_next, Lit 1)) } in
      st.c_next <- bits.hi;
      let slot = slot_or_raise slot in
      Hashtbl.replace st.tables.leaves label (bits, st.depth);
      let mask = match mask with Ok m -> m | Error e -> raise e in
      let bound = SelBits (CRec, bits, st.depth) in
      (store dst keep slot bound (Stmt (ParityRec (v, n', mask, [ sel ], bits))), Drops.zero)
  | L.CondFrame _ | L.CondFrameNot _ | L.RowFan _ -> assert false (* handled in [lower] *)

(** A unit's start: zero cursors in its own frame. *)
let start ~code ~layout ~data_family ~logical_family ~find : state =
  {
    code;
    layout;
    data_family;
    logical_family;
    syn_next = Lit 0;
    anc_next = Lit 0;
    lanc_next = Lit 0;
    c_next = Lit 0;
    blk_next = 0;
    depth = 0;
    tables =
      {
        leaves = Hashtbl.create 64;
        loops = Hashtbl.create 16;
        calls = Hashtbl.create 16;
        preps = Hashtbl.create 16;
      };
    find;
  }
