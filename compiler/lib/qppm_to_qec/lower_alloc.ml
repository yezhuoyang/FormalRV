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
module R = Rules1

(** What allocation needs from a lowered callee: its summary, and its own definitions' bands
    and blocks in its frame. *)
type callee =
  { summary : Call_summary.t
  ; self_rank : string option
  ; drops : drops
  ; band_of : L.def -> band * int
  ; patch_of : L.pdef -> idx * int }

type loop_info = { v : string; base : idx; last : idx; depth : int }
type call_info = { callee : callee; cr : idx; lab : idx; cenv : (string * idx) list; depth : int }

(** The bands and blocks a unit's labels received, shared by its sub-contexts. *)
type tables =
  { leaves : (int, band * int) Hashtbl.t
  ; loops : (int, loop_info) Hashtbl.t
  ; calls : (int, call_info) Hashtbl.t
  ; preps : (int, (idx * idx) list * int) Hashtbl.t }

type state =
  { code : Code.block
  ; layout : Code_layout.t option
  ; data_family : string
  ; logical_family : string
  ; mutable syn_next : idx
  ; mutable anc_next : idx
  ; mutable lanc_next : idx
  ; mutable c_next : idx
  ; mutable blk_next : int
  ; depth : int
  ; tables : tables
  ; find : string -> callee option }

let cursors (st : state) : Resource_frame.t =
  { syndrome = st.syn_next; physical = st.anc_next; logical = st.lanc_next; records = st.c_next; source = Lit 0 }

let set_cursors (st : state) (r : Resource_frame.t) =
  st.syn_next <- r.syndrome; st.anc_next <- r.physical;
  st.lanc_next <- r.logical; st.c_next <- r.records

(* ── Definitions ─────────────────────────────────────────────────────────────────────────── *)

(** The band a definition names, and the loop depth of its tag: R1's operations, in order. *)
let rec band_of (t : tables) (d : L.def) : band * int =
  match d with
  | L.Leaf l -> Hashtbl.find t.leaves l
  | L.Lift (l, final, d) ->                          (* R1 [lift_exports] *)
      let b, _ = band_of t d in
      let info = Hashtbl.find t.loops l in
      let lifted = { lo = fold (Add (info.base, b.lo)); hi = fold (Add (info.base, b.hi)) } in
      ((if final then R.subst_band [ (info.v, info.last) ] lifted else lifted), info.depth)
  | L.At (sigma, d) | L.Rename (sigma, d) ->         (* R1 [export_selector], [protect_export_binder] *)
      let b, depth = band_of t d in
      (R.subst_band sigma b, depth)
  | L.Via (k, d) ->                                  (* R1's call arm *)
      let info = Hashtbl.find t.calls k in
      let b, _ = info.callee.band_of d in
      let inst (w : idx) : idx = fold (subst_idx info.cenv w) in
      ({ lo = fold (Add (info.cr, inst b.lo)); hi = fold (Add (info.cr, inst b.hi)) }, info.depth)

let rec patch_of (t : tables) (pd : L.pdef) : idx * int =
  match pd with
  | L.PLeaf (l, i) ->
      let bindings, depth = Hashtbl.find t.preps l in
      (snd (List.nth bindings i), depth)
  | L.PVia (k, pd) ->
      let info = Hashtbl.find t.calls k in
      let p, _ = info.callee.patch_of pd in
      (fold (Add (info.lab, fold (subst_idx info.cenv p))), info.depth)

(** A read's selector.  A read that needs a register not kept requests it and refuses, here,
    where R1's walk reaches it. *)
let selector (st : state) : L.read -> csel = function
  | L.Def d -> let b, depth = band_of st.tables d in SelBits (CRec, b, depth)
  | L.Src (reg, i) -> SelSrc (reg, i)
  | L.Need (reg, message) ->
      if not (List.mem reg !R.store_wanted) then R.store_wanted := reg :: !R.store_wanted;
      raise (R.Refuse1 message)
  | L.Fail e -> raise e

let operand (st : state) : L.operand -> lfactor = function
  | L.Data (f, sel) -> { f with lsel = Option.map (selector st) sel }
  | L.Port (pd, kind, sel) ->
      let lsel = Option.map (selector st) sel in
      let patch, bound_depth = patch_of st.tables pd in
      { lfam = st.logical_family; patch; logical = Lit 0; lkind = kind; bound_depth; lsel }
  | L.Bad r -> ignore (selector st r); assert false

let store (dst : Qppm_ast.csite) (store : bool) (slot : idx) (sel : csel) (p : prog) : prog =
  if store then match sel with
    | SelSrc(r,i) when r=dst.creg && i=slot -> p
    | _ -> Seq (p, Stmt (StoreSrc (dst.creg, slot, sel)))
  else p

let slot_or_raise : L.slot -> idx = function Ok i -> i | Error e -> raise e

(* ── The fused templates ───────────────────────────────────────────────────────────────── *)

(** A surgery measurement of [tgt] whose outcome no source slot receives (R1 [rv_surgery]). *)
let surgery_block (st : state) (tgt : lfactor list) : prog * csel =
  let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
  let protocol = match st.layout with
    | None -> Local_plan.measurement_protocol ~code:st.code ~commuting:true tgt
    | Some fs -> Local_plan.measurement_protocol_for_families
        ~code_of:(Code_layout.code_for fs ~ancilla:st.code) ~commuting:true tgt in
  let plan = Local_plan.place_measurement ~start:(cursors st)
    ~block_name:(Printf.sprintf "LogicDataMerged%d" st.blk_next) ~destination:unbound protocol in
  set_cursors st (Local_plan.measurement_finish plan);
  st.blk_next <- st.blk_next + 1;
  let _, sel = Local_plan.measurement_binding ~depth:st.depth plan in
  (Local_plan.measurement_body ~depth:st.depth plan, sel)

(** The destructive readout of a port factor when the code's logical-0 representative of its
    kind is uniform and positive, else a surgery (R1 [rv_readout]). *)
let readout_block (st : state) (port : lfactor) : prog * csel =
  let pauli = match port.lkind with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
  match Code.logical_row st.code pauli 0 with
  | Some row
    when Optional_passes.own_block_read ~layout:st.layout
         && (st.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
         && Code.uniform_kind row = Some pauli && not row.Code.negative ->
      let at = cursors st in
      let width = List.length (Code.support row) in
      let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
      set_cursors st { at with records = bits.hi };
      ( seq_all [ Stmt (MeasLogical (port, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ]
      , SelBits (CRec, bits, st.depth) )
  | _ -> surgery_block st [ port ]

(** R1 [lower_fused ~more]: |+> on a fresh logical-ancilla block x; M(Z_c Z_x) -> m1;
    M(X_x P_t ...) -> m2; the readout of Z_x -> m3; frames Z_c^m2, (P_t ...)^m1,
    (P_t ...)^m3.  One target, or two for `fuse-cx-pair`. *)
let fused_block (st : state) (cf : lfactor) (tfs : lfactor list) : prog =
  let start = cursors st in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_cursors st { start with logical = block.hi };
  let port kind =
    { lfam = st.logical_family; patch = block.lo; logical = Lit 0; lkind = kind
    ; bound_depth = st.depth; lsel = None } in
  let zz, m1 = surgery_block st [ cf; port Qppm_ast.Z ] in
  let xp, m2 = surgery_block st (port Qppm_ast.X :: tfs) in
  let readout, m3 = readout_block st (port Qppm_ast.Z) in
  seq_all
    [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSPlus, PFresh block)); zz; xp
    ; readout; Stmt (CondFrame ([ m2 ], [ cf ])); Stmt (CondFrame ([ m1 ], tfs))
    ; Stmt (CondFrame ([ m3 ], tfs)) ]

(** R1 [lower_fanout]: |+> on a fresh logical-ancilla block x; M(Z_c Z_x) -> m1; one merge of
    X_x and the family X_t(v), v in [lo, hi) where [mask] is 1 -> m2, with one helper, 2*rounds
    checks and outcomes and extraction for 1 + (hi - lo) parents; the readout of Z_x -> m3;
    frames Z_c^m2 and, for every selected v, X_t(v)^m1 and X_t(v)^m3.  The family's code is the
    ancilla code (`Lower_fuse.match_fan` declines otherwise), so every parent has its width. *)
let fan_block ?(select : idx option) (st : state) (cf : lfactor) (v : string) (lo : idx) (hi : idx) (mask : idx)
    (tf : lfactor) : prog =
  let start = cursors st in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_cursors st { start with logical = block.hi };
  let port kind =
    { lfam = st.logical_family; patch = block.lo; logical = Lit 0; lkind = kind
    ; bound_depth = st.depth; lsel = None } in
  let zz, m1 = surgery_block st [ cf; port Qppm_ast.Z ] in
  let rounds = Code.rounds st.code in
  let per_round = Code.check_count st.code in
  let parents = fold (Add (Lit 1, Sub (hi, lo))) in
  let at = cursors st in
  let helper = { lo = at.physical; hi = fold (Add (at.physical, Lit 1)) } in
  let checks = { lo = helper.hi; hi = fold (Add (helper.hi, Lit (2 * rounds))) } in
  let width = fold (Mul (parents, Lit (rounds * per_round))) in
  let workspace = { lo = checks.hi; hi = fold (Add (checks.hi, width)) } in
  let outcome = { lo = at.records; hi = fold (Add (at.records, Lit (2 * rounds))) } in
  let syndrome = { lo = at.syndrome; hi = fold (Add (at.syndrome, width)) } in
  set_cursors st
    { at with syndrome = syndrome.hi; physical = workspace.hi; logical = at.logical; records = outcome.hi };
  (* The verified chain's mask is a parameter expression at the point (the Lean model's `fanGround`);
     host-input selection bits (`finput`, R1's option for array masks) are not proved here. *)
  let fam = { fbinder = v; flo = lo; fhi = hi; fmask = mask; ffactor = tf; finput = false; fsrc = None; frec = select } in
  let fixed = [ port Qppm_ast.X ] in
  let merged =
    { mty = (match st.layout with None -> Code.merged_type_name st.code 1
                                | Some _ -> Qec_families.merged_name 1)
    ; mname = Printf.sprintf "LogicDataMerged%d" st.blk_next
    ; manc = helper; mcheck_anc = checks; mout = outcome; mcommuting = true; mfan = Some fam } in
  st.blk_next <- st.blk_next + 1;
  let extraction =
    { eblk = { fam = merged.mname; blk = Lit 0; log = Lit 0 }; edst = syndrome
    ; eblocks = List.length fixed; eanc = Some workspace; eparents = Some fixed; ephase = None
    ; erange = None } in
  let fanout = seq_all
    [ Stmt (Alloc (APhys, helper)); Stmt (PrepPlus helper); Stmt (Alloc (APhys, checks))
    ; Stmt (MergeOp (fixed, Some merged))
    ; Stmt (Extract (Lit rounds, Some extraction))
    ; Stmt (Decode (Lit rounds, Some (CSyn, syndrome)))
    ; Stmt (Decode (Lit rounds, Some (CRec, outcome)))
    ; Stmt (Split (Some { sblk = merged.mname; yields = fixed })) ] in
  let m2 = SelBits (CRec, { lo = fold (Sub (outcome.hi, Lit 2)); hi = outcome.hi }, st.depth) in
  let readout, m3 = readout_block st (port Qppm_ast.Z) in
  let guard = Printf.sprintf "rv_fan_g%d" st.blk_next in
  seq_all
    [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSPlus, PFresh block)); zz; fanout; readout
    ; Stmt (CondFrame ([ m2 ], [ cf ]))
    ; (let frames = seq_all [ Stmt (CondFrame ([ m1 ], [ tf ])); Stmt (CondFrame ([ m3 ], [ tf ])) ] in
       ForRange (v, lo, hi, match select with
         | None -> ForRange (guard, Lit 0, mask, frames)
         (* `record-fanout`: member v's frames under its parity bit *)
         | Some sel ->
             let bit = fold (Add (sel, Sub (Var v, lo))) in
             Guard ([ SelBits (CRec, { lo = bit; hi = fold (Add (bit, Lit 1)) }, st.depth) ], frames))) ]

(* ── The walk ────────────────────────────────────────────────────────────────────────────── *)

let rec lower (st : state) (n : int) (p : L.prog) : prog * drops * int =
  match p with
  | L.Skip | L.Dead -> (Skip, drops_zero, n)
  | L.Stop e -> raise e
  | L.Seq (a, b) ->                                                          (* A-Seq *)
      let pa, da, n1 = lower st n a in
      let pb, db, n2 = lower st n1 b in
      (mk_seq pa pb, drops_add da db, n2)
  | L.For { label; v; lo = lo'; hi = hi'; body } ->                          (* A-For *)
      let sub = { st with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0
                ; c_next = Lit 0; depth = st.depth + 1 } in
      let pb, db, n1 = lower sub n body in
      let bound = R.slot_width ~v ~lo:lo' ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      let off = Sub (Var v, lo') in
      let rw = bound "classical-bit" sub.c_next in
      let pitch = {Recursive_contract.syndrome=sw;physical=aw;logical=lw;records=rw;source=Lit 0} in
      let layout = Resource_frame.loop ~start:(cursors st)
        ~pitch
        ~trip:off ~trips:(Sub(hi',lo')) ~depth:st.depth pb in
      Hashtbl.replace st.tables.loops label
        { v; base = layout.at.records; last = fold (Sub (hi', Lit 1)); depth = st.depth };
      set_cursors st layout.finish;
      st.blk_next <- sub.blk_next;
      (ForRange (v, lo', hi', layout.body), db, n1)
  | L.ForDown { label; v; hi = hi'; body } ->                                (* A-ForDown *)
      let sub = { st with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0
                ; c_next = Lit 0; depth = st.depth + 1 } in
      let pb, db, n1 = lower sub (n + 1) body in
      let k = Printf.sprintf "rv_d%d" n in
      let bound = R.slot_width ~v ~lo:(Lit 0) ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      let off = Var k in
      let rw = bound "classical-bit" sub.c_next in
      let pitch = {Recursive_contract.syndrome=sw;physical=aw;logical=lw;records=rw;source=Lit 0} in
      let layout = Resource_frame.loop ~start:(cursors st)
        ~pitch
        ~trip:off ~trips:hi' ~depth:st.depth pb in
      let reverse_slot = fold (Sub (Sub (hi', Lit 1), Var v)) in
      Hashtbl.replace st.tables.loops label
        { v; base = fold (Add (st.c_next, Mul (reverse_slot, rw))); last = Lit 0
        ; depth = st.depth };
      set_cursors st layout.finish;
      st.blk_next <- sub.blk_next;
      let sx = Sub (Sub (hi', Lit 1), Var k) in
      (ForRange (k, Lit 0, hi', ForRange (v, sx, Add (sx, Lit 1), layout.body)), db, n1)
  | L.If (g, x, y) -> (                                                      (* A-If *)
      match g with
      | Lit 0 -> lower st n y
      | Lit 1 -> lower st n x
      | _ ->
          let cx = { st with depth = st.depth } in
          let px, dx, n1 = lower cx (n + 1) x in
          let cy = { st with syn_next = cx.syn_next; anc_next = cx.anc_next
            ; lanc_next = cx.lanc_next; c_next = cx.c_next; blk_next = cx.blk_next } in
          let py, dy, n2 = lower cy n1 y in
          if dx.outcome_slot > 0 || dy.outcome_slot > 0 then
            raise (R.Refuse1 "parameter conditional branch reads an outcome or ancilla without an entry/body producer; bindings from the other branch are unavailable");
          st.syn_next <- cy.syn_next; st.anc_next <- cy.anc_next;
          st.lanc_next <- cy.lanc_next; st.c_next <- cy.c_next;
          st.blk_next <- cy.blk_next;
          let gv = Printf.sprintf "rv_g%d" n in
          let ev = Printf.sprintf "rv_e%d" n in
          ( mk_seq
              (ForRange (gv, Lit 0, g, px))
              (ForRange (ev, Lit 0, not_i g, py))
          , drops_add dx dy
          , n2 ))
  | L.When (r, body) ->                                                      (* A-When *)
      let sel = selector st r in
      let pb, db, n1 = lower st n body in
      (Guard ([ sel ], pb), db, n1)
  | L.WhenNot (r, body) ->                                                   (* A-WhenNot *)
      let sel = negate (selector st r) in
      let pb, db, n1 = lower st n body in
      (Guard ([ sel ], pb), db, n1)
  | L.Call { label; name; args; data_base } ->                               (* A-Call *)
      let l = match st.find name with
        | Some l -> l
        | None -> raise (R.Refuse1 (Printf.sprintf "call `%s`: no lowered callee" name)) in
      let invocation = try Call_summary.instantiate ~actuals:args ~data_base
          ~start:(cursors st) ~data_family:st.data_family
          ~logical_family:st.logical_family ~self_rank:l.self_rank l.summary with
        | Call_summary.Refused why -> raise (R.Refuse1 (Printf.sprintf "call `%s`: %s" name why)) in
      Hashtbl.replace st.tables.calls label
        { callee = l; cr = st.c_next; lab = st.lanc_next
        ; cenv = Call_summary.bindings invocation; depth = st.depth };
      set_cursors st (Call_summary.finish invocation);
      (Call (name, Call_summary.arguments invocation), l.drops, n + 1)
  | L.Leaf (L.CondFrame (r, ops)) ->                                         (* A-Read *)
      let sel = selector st r in
      (Stmt (CondFrame ([ sel ], List.map (operand st) ops)), drops_zero, n)
  | L.Leaf (L.CondFrameNot (r, ops)) ->                                      (* A-ReadNot *)
      let sel = negate (selector st r) in
      (Stmt (CondFrame ([ sel ], List.map (operand st) ops)), drops_zero, n)
  | L.Leaf (L.RowFan { ctrl; binder = v; lo; hi; targ; parity; copy }) ->     (* A-RowFan *)
      (* R1's `record-fanout` rule: the parities from the record cursor, one bit a trip, then the
         product whose member v is present when bit v reads 1 *)
      let select = st.c_next in
      let parities, dp, n1 = match parity, copy with
        | Some p, _ -> lower st n p
        | None, Some (r, pred) ->
            let sel = selector st r in
            let bit = fold (Add (select, Sub (Var v, lo))) in
            st.c_next <- fold (Add (st.c_next, Sub (hi, lo)));
            let pred = match pred with Ok m -> m | Error e -> raise e in
            (ForRange (v, lo, hi, Stmt (ParityRec ("rv_rowbit", Lit 1, pred, [ sel ],
                                                   { lo = bit; hi = fold (Add (bit, Lit 1)) }))), drops_zero, n)
        | None, None -> assert false in
      let width = fold (Sub (st.c_next, select)) in
      if fold (Sub (width, Sub (hi, lo))) <> Lit 0 || fold (Sub (Sub (hi, lo), width)) <> Lit 0 then
        raise (R.Refuse1 (Printf.sprintf "record-fanout: the row's parities take %s records for %s trips"
                            (pp width) (pp (fold (Sub (hi, lo))))));
      let cf = operand st ctrl in
      let tf = operand st targ in
      (Seq (parities, fan_block ~select st cf v lo hi (fold (of_gpred (PNonzero (Lit 1)))) tf), dp, n1)
  | L.Leaf leaf -> let q, d = leaf_rule st leaf in (q, d, n)

and leaf_rule (st : state) (leaf : L.leaf) : prog * drops =
  match leaf with
  | L.Refused (e, after) -> List.iter (fun o -> ignore (operand st o)) after; raise e
  | L.Measure { label; operands; dst; slot; store = keep; commuting; mixed } ->  (* A-Measure *)
      let tgt = List.map (operand st) operands in
      let dr = if mixed then { drops_zero with mixed_axis = 1 } else drops_zero in
      let protocol = match st.layout with
        | None -> Local_plan.measurement_protocol ~code:st.code ~commuting tgt
        | Some fs -> Local_plan.measurement_protocol_for_families
            ~code_of:(Code_layout.code_for fs ~ancilla:st.code) ~commuting tgt in
      let plan = Local_plan.place_measurement ~source_store:keep ~start:(cursors st)
        ~block_name:(Printf.sprintf "LogicDataMerged%d" st.blk_next) ~destination:dst protocol in
      set_cursors st (Local_plan.measurement_finish plan);
      let _, sel = Local_plan.measurement_binding ~depth:st.depth plan in
      let slot = slot_or_raise slot in
      (match sel with
       | SelBits (_, b, depth) -> Hashtbl.replace st.tables.leaves label (b, depth)
       | _ -> ());
      st.blk_next <- st.blk_next + 1;
      (store dst keep slot sel (Local_plan.measurement_body ~depth:st.depth plan), dr)
  | L.Prepare { label; species; slot } ->                                   (* A-Prepare *)
      let plan = Local_plan.preparation ~start:(cursors st) ~source:slot species in
      Hashtbl.replace st.tables.preps label (Local_plan.preparation_bindings plan, st.depth);
      set_cursors st (Local_plan.preparation_finish plan);
      (Local_plan.preparation_body plan, drops_zero)
  | L.Rotate r ->                                                            (* A-Rotate *)
      let axis = List.map (operand st) r.axis in
      let lo = fold (Add (st.anc_next, r.anc_lo)) and hi = fold (Add (st.anc_next, r.anc_hi)) in
      let cl = fold (Add (st.c_next, r.c_lo)) and ch = fold (Add (st.c_next, r.c_hi)) in
      st.anc_next <- hi;
      st.c_next <- ch;
      ( Stmt
          (PpmRot
             { rneg = r.neg
             ; rcommuting = r.commuting
             ; raxis = axis
             ; rexp = r.exp
             ; rmagic = r.magic
             ; ranc = { lo; hi }
             ; rbits = { lo = cl; hi = ch }
             ; rrounds = Lit (Code.rounds st.code) })
      , drops_zero )
  | L.Frame ops -> (Stmt (Frame (List.map (operand st) ops)), drops_zero)  (* A-Frame *)
  | L.Readout { label; operand = op; dst; slot; store = keep; width; reset } ->   (* A-Readout *)
      let port = operand st op in
      let bits = { lo = st.c_next; hi = fold (Add (st.c_next, Lit width)) } in
      st.c_next <- bits.hi;
      let slot = slot_or_raise slot in
      Hashtbl.replace st.tables.leaves label (bits, st.depth);
      let sel = SelBits (CRec, bits, st.depth) in
      (* a reset read (R1 `lower_step`): the readout, the block prepared again in |0>, the decode *)
      let again = if reset then [ Stmt (PrepState (PSZero, prep_factor PSZero port)) ] else [] in
      ( store dst keep slot sel
          (seq_all ([ Stmt (MeasLogical (port, bits)) ] @ again @ [ Stmt (Decode (Lit 1, Some (CRec, bits))) ]))
      , drops_zero )
  | L.Fused { gate = _; ctrl; targs } ->                                    (* A-Fused *)
      (fused_block st (operand st ctrl) (List.map (operand st) targs), drops_zero)
  | L.Ccz { za; zb; zc } ->                                                  (* A-Ccz *)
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
        { lfam = st.logical_family; patch = fold (Add (blocks.lo, Lit k)); logical = Lit 0
        ; lkind = kind; bound_depth = st.depth; lsel = None } in
      let magic = seq_all [ Stmt (Alloc (ALogical, blocks));
                            Stmt (Magic (MCczState, Lit 1, Some blocks)) ] in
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
          [ magic; pa; pb; pc; rx; ry; rz
          ; Stmt (CondFrame ([ sx ], [ fa ])); Stmt (CondFrame ([ sy ], [ fb ]))
          ; Stmt (CondFrame ([ sz ], [ fc ]))
          ; Guard ([ ma ], fbc); Guard ([ mb ], fac); Guard ([ mc ], fab)
          ; Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])))
          ; Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])))
          ; Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ]))) ]
      , drops_zero )
  | L.Fan { ctrl; binder; lo; hi; mask; targ } ->                            (* A-Fan *)
      let cf = operand st ctrl in
      (fan_block st cf binder lo hi mask (operand st targ), drops_zero)
  | L.Had { targ } ->                                                        (* A-Had *)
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
        { lfam = st.logical_family; patch = block.lo; logical = Lit 0; lkind = kind
        ; bound_depth = st.depth; lsel = None } in
      let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
      let surgery tgt =
        let protocol = match st.layout with
          | None -> Local_plan.measurement_protocol ~code:st.code ~commuting:true tgt
          | Some fs -> Local_plan.measurement_protocol_for_families
              ~code_of:(Code_layout.code_for fs ~ancilla:st.code) ~commuting:true tgt in
        let plan = Local_plan.place_measurement ~start:(cursors st)
          ~block_name:(Printf.sprintf "LogicDataMerged%d" st.blk_next) ~destination:unbound
          protocol in
        set_cursors st (Local_plan.measurement_finish plan);
        st.blk_next <- st.blk_next + 1;
        let _, sel = Local_plan.measurement_binding ~depth:st.depth plan in
        (Local_plan.measurement_body ~depth:st.depth plan, sel) in
      let s1, m1 = surgery [ xq; port Qppm_ast.Z ] in
      let s2, m2 = surgery [ zq ] in
      let s3, m3 = surgery [ port Qppm_ast.X; xq ] in
      let s4, m4 =
        match Code.logical_row st.code Code.PZ 0 with
        | Some row
          when Optional_passes.own_block_read ~layout:st.layout
               && (st.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
               && Code.uniform_kind row = Some Code.PZ && not row.Code.negative ->
            let at = cursors st in
            let width = List.length (Code.support row) in
            let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
            set_cursors st { at with records = bits.hi };
            ( seq_all [ Stmt (MeasLogical (port Qppm_ast.Z, bits))
                      ; Stmt (Decode (Lit 1, Some (CRec, bits))) ]
            , SelBits (CRec, bits, st.depth) )
        | _ -> surgery [ port Qppm_ast.Z ] in
      ( seq_all
          [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSPlus, PFresh block)); s1; s2
          ; Stmt (CondFrame ([ m2 ], [ xq ])); s3; s4
          ; Stmt (CondFrame ([ m1 ], [ xq ])); Stmt (CondFrame ([ m4 ], [ xq ]))
          ; Stmt (CondFrame ([ m2 ], [ zq ])); Stmt (CondFrame ([ m3 ], [ zq ])) ]
      , drops_zero )
  | L.Parity { label; binder = v; count = n'; src; src_site; mask; dst; slot; store = keep } ->
      let sel = selector st src in                                           (* A-Parity *)
      (match sel with
       | SelBits (_, b, _) when mentions v b.lo -> ()
       (* A family no statement of this unit writes (the caller's records) is read from
          the kept source record register, one cell per trip, as R1 reads it. *)
       | SelSrc (_, i) when mentions v i -> ()
       | _ -> raise (R.Refuse1 (Printf.sprintf
                "record-parity family %s[%s] does not resolve to a per-trip band"
                (Qppm_ast.creg_pretty src_site.creg) (pp (fold (of_gexpr src_site.cidx))))));
      let bits = { lo = st.c_next; hi = fold (Add (st.c_next, Lit 1)) } in
      st.c_next <- bits.hi;
      let slot = slot_or_raise slot in
      Hashtbl.replace st.tables.leaves label (bits, st.depth);
      let mask = match mask with Ok m -> m | Error e -> raise e in
      let bound = SelBits (CRec, bits, st.depth) in
      (store dst keep slot bound (Stmt (ParityRec (v, n', mask, [ sel ], bits))), drops_zero)
  | L.CondFrame _ | L.CondFrameNot _ | L.RowFan _ -> assert false   (* handled in [lower] *)

(** A unit's start: zero cursors in its own frame. *)
let start ~code ~layout ~data_family ~logical_family ~find : state =
  { code; layout; data_family; logical_family
  ; syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0; blk_next = 0
  ; depth = 0
  ; tables = { leaves = Hashtbl.create 64; loops = Hashtbl.create 16
             ; calls = Hashtbl.create 16; preps = Hashtbl.create 16 }
  ; find }
