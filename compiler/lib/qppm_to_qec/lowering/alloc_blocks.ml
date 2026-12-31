(* Allocation: the blocks of a surgery, a readout, a fused group and a fan. *)

open Gexpr
open Qec_ast
open Alloc_state

(** The code of a factor's family: the layout's, the ancilla code for `LogicalAncilla`, a declared covering
    code for `LogicalAncilla@CODE`. *)
let code_of (st : state) (fam : string) : Code.block =
  match (Qec_ast.lanc_code fam, st.layout) with
  | Some name, _ -> (
      match Hashtbl.find_opt covers name with
      | Some c -> c
      | None ->
          if name = st.code.Code.name then st.code
          else
            raise
              (Lowering_context.Refuse1
                 (Printf.sprintf "family `%s` names a code this lowering did not declare" fam)))
  | None, None -> st.code
  | None, Some fs -> Code_layout.code_for fs ~ancilla:st.code fam

(* The fused templates *)

(** A surgery measurement of [tgt] whose outcome no source slot receives (R1 [rv_surgery]). *)
let surgery_block (st : state) (tgt : lfactor list) : prog * csel =
  let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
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

(** The destructive readout of a port factor when the code's logical-0 representative of its kind is uniform
    and positive, else a surgery (R1 [rv_readout]). *)
let readout_block (st : state) (port : lfactor) : prog * csel =
  let pauli = match port.lkind with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
  match Code.logical_row st.code pauli 0 with
  | Some row
    when Optional_passes.own_block_read ~layout:st.layout
         && (st.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
         && Code.uniform_kind row = Some pauli
         && not row.Code.negative ->
      let at = cursors st in
      let width = List.length (Code.support row) in
      let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
      set_cursors st { at with records = bits.hi };
      ( seq_all [ Stmt (MeasLogical (port, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
        SelBits (CRec, bits, st.depth) )
  | _ -> surgery_block st [ port ]

(** R1 [lower_fused ~more]: |+> on a fresh logical-ancilla block x; M(Z_c Z_x) -> m1; M(X_x P_t ...) -> m2;
    the readout of Z_x -> m3; frames Z_c^m2, (P_t ...)^m1, (P_t ...)^m3. One target, or two for
    `fuse-cx-pair`. *)
let fused_block (st : state) (cf : lfactor) (tfs : lfactor list) : prog =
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
  let zz, m1 = surgery_block st [ cf; port Qppm_ast.Z ] in
  let xp, m2 = surgery_block st (port Qppm_ast.X :: tfs) in
  let readout, m3 = readout_block st (port Qppm_ast.Z) in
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

(* R1 [lower_fanout]: |+> on a fresh logical-ancilla block x; M(Z_c Z_x) -> m1; one merge of
    X_x and the family X_t(v), v in [lo, hi) where [mask] is 1 -> m2, with one helper, 2*rounds
    checks and outcomes and extraction for 1 + (hi - lo) parents; the readout of Z_x -> m3;
    frames Z_c^m2 and, for every selected v, X_t(v)^m1 and X_t(v)^m3.  The family's code is the
    ancilla code (`Lower_fuse.match_fan` declines otherwise), so every parent has its width. *)
let fan_block ?(select : idx option) (st : state) (cf : lfactor) (v : string) (lo : idx) (hi : idx)
    (mask : idx) (tf : lfactor) : prog =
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
  let fam =
    {
      fbinder = v;
      flo = lo;
      fhi = hi;
      fmask = mask;
      ffactor = tf;
      finput = false;
      fsrc = None;
      frec = select;
    }
  in
  let fixed = [ port Qppm_ast.X ] in
  let merged =
    {
      mty =
        (match st.layout with
        | None -> Code.merged_type_name st.code 1
        | Some _ -> Qec_families.merged_name 1);
      mname = Printf.sprintf "LogicDataMerged%d" st.blk_next;
      manc = helper;
      mcheck_anc = checks;
      mout = outcome;
      mcommuting = true;
      mfan = Some fam;
    }
  in
  st.blk_next <- st.blk_next + 1;
  let extraction =
    {
      eblk = { fam = merged.mname; blk = Lit 0; log = Lit 0 };
      edst = syndrome;
      eblocks = List.length fixed;
      eanc = Some workspace;
      eparents = Some fixed;
      ephase = None;
      erange = None;
    }
  in
  let fanout =
    seq_all
      [
        Stmt (Alloc (APhys, helper));
        Stmt (PrepPlus helper);
        Stmt (Alloc (APhys, checks));
        Stmt (MergeOp (fixed, Some merged));
        Stmt (Extract (Lit rounds, Some extraction));
        Stmt (Decode (Lit rounds, Some (CSyn, syndrome)));
        Stmt (Decode (Lit rounds, Some (CRec, outcome)));
        Stmt (Split (Some { sblk = merged.mname; yields = fixed }));
      ]
  in
  let m2 = SelBits (CRec, { lo = fold (Sub (outcome.hi, Lit 2)); hi = outcome.hi }, st.depth) in
  let readout, m3 = readout_block st (port Qppm_ast.Z) in
  let guard = Printf.sprintf "rv_fan_g%d" st.blk_next in
  seq_all
    [
      Stmt (Alloc (ALogical, block));
      Stmt (PrepState (PSPlus, PFresh block));
      zz;
      fanout;
      readout;
      Stmt (CondFrame ([ m2 ], [ cf ]));
      (let frames = seq_all [ Stmt (CondFrame ([ m1 ], [ tf ])); Stmt (CondFrame ([ m3 ], [ tf ])) ] in
       ForRange
         ( v,
           lo,
           hi,
           match select with
           | None -> ForRange (guard, Lit 0, mask, frames)
           (* `record-fanout`: member v's frames under its parity bit *)
           | Some sel ->
               let bit = fold (Add (sel, Sub (Var v, lo))) in
               Guard ([ SelBits (CRec, { lo = bit; hi = fold (Add (bit, Lit 1)) }, st.depth) ], frames) ));
    ]

(* Covering blocks (`cover-gates`, docs/design/COVER_ACCESS_PROPOSAL.md) *)

let cover_gates () = !(Optional_passes.cover_gates.cell)
