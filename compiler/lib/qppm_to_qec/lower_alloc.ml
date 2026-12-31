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

(** What allocation needs from a lowered callee: its summary, and its own definitions' bands and blocks in its
    frame. *)
type callee = {
  summary : Call_summary.t;
  self_rank : string option;
  drops : drops;
  band_of : L.def -> band * int;
  patch_of : L.pdef -> idx * int;
}

type loop_info = { v : string; base : idx; last : idx; depth : int }
type call_info = { callee : callee; cr : idx; lab : idx; cenv : (string * idx) list; depth : int }

(** The bands and blocks a unit's labels received, shared by its sub-contexts. *)
type tables = {
  leaves : (int, band * int) Hashtbl.t;
  loops : (int, loop_info) Hashtbl.t;
  calls : (int, call_info) Hashtbl.t;
  preps : (int, (idx * idx) list * int) Hashtbl.t;
}

type state = {
  code : Code.block;
  layout : Code_layout.t option;
  data_family : string;
  logical_family : string;
  mutable syn_next : idx;
  mutable anc_next : idx;
  mutable lanc_next : idx;
  mutable c_next : idx;
  mutable blk_next : int;
  depth : int;
  tables : tables;
  find : string -> callee option;
}

let cursors (st : state) : Resource_frame.t =
  {
    syndrome = st.syn_next;
    physical = st.anc_next;
    logical = st.lanc_next;
    records = st.c_next;
    source = Lit 0;
  }

let set_cursors (st : state) (r : Resource_frame.t) =
  st.syn_next <- r.syndrome;
  st.anc_next <- r.physical;
  st.lanc_next <- r.logical;
  st.c_next <- r.records

(* Definitions *)

(** The band a definition names, and the loop depth of its tag: R1's operations, in order. *)
let rec band_of (t : tables) (d : L.def) : band * int =
  match d with
  | L.Leaf l -> Hashtbl.find t.leaves l
  | L.Lift (l, final, d) ->
      (* R1 [lift_exports] *)
      let b, _ = band_of t d in
      let info = Hashtbl.find t.loops l in
      let lifted = { lo = fold (Add (info.base, b.lo)); hi = fold (Add (info.base, b.hi)) } in
      ((if final then Record_exports.subst_band [ (info.v, info.last) ] lifted else lifted), info.depth)
  | L.At (sigma, d) | L.Rename (sigma, d) ->
      (* R1 [export_selector], [protect_export_binder] *)
      let b, depth = band_of t d in
      (Record_exports.subst_band sigma b, depth)
  | L.Via (k, d) ->
      (* R1's call arm *)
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

(** A read's selector. A read that needs a register not kept requests it and refuses, here, where R1's walk
    reaches it. *)
let selector (st : state) : L.read -> csel = function
  | L.Def d ->
      let b, depth = band_of st.tables d in
      SelBits (CRec, b, depth)
  | L.Src (reg, i) -> SelSrc (reg, i)
  | L.Need (reg, message) ->
      if not (List.mem reg !Record_exports.store_wanted) then
        Record_exports.store_wanted := reg :: !Record_exports.store_wanted;
      raise (Lowering_context.Refuse1 message)
  | L.Fail e -> raise e

let operand (st : state) : L.operand -> lfactor = function
  | L.Data (f, sel) -> { f with lsel = Option.map (selector st) sel }
  | L.Port (pd, kind, sel) ->
      let lsel = Option.map (selector st) sel in
      let patch, bound_depth = patch_of st.tables pd in
      { lfam = st.logical_family; patch; logical = Lit 0; lkind = kind; bound_depth; lsel }
  | L.Bad r ->
      ignore (selector st r);
      assert false

let store (dst : Qppm_ast.csite) (store : bool) (slot : idx) (sel : csel) (p : prog) : prog =
  if store then
    match sel with
    | SelSrc (r, i) when r = dst.creg && i = slot -> p
    | _ -> Seq (p, Stmt (StoreSrc (dst.creg, slot, sel)))
  else p

let slot_or_raise : L.slot -> idx = function Ok i -> i | Error e -> raise e

(* The codes of the blocks *)

(** The covering codes this lowering declared (`cover-gates`), by name: the file's `codes:` holds them beside
    the layout's. *)
let covers : (string, Code.block) Hashtbl.t = Hashtbl.create 4

let reset_covers () = Hashtbl.reset covers
let cover_codes () = List.sort compare (Hashtbl.fold (fun _ c acc -> c :: acc) covers [])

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

(** A covering block for logical X rows of one block: its family, its code, and the statements that bring one
    block of it online and prepare it. *)
type cover = { cfam : string; ccode : Code.block; online : band -> prog }

(* The cover of [width] qubits for X rows of [data]: a block of the file's ancilla code when that
    code has one logical qubit, the width, and passes the certificate on the rows [labels] of
    [data] (the system stage certifies every row it expands); else, under a layout, a block of the
    chain of that width with Z links, declared by the lowering.  The chain is declared at the
    distance of the block it is laid over (`Chain17Zd16`: 17 qubits, the rounds of a block of
    distance 16), so a product that joins it to a control runs the rounds of the block and of the
    control, not the chain's length. *)

(** The chain of [width] qubits with Z links laid over X rows of [data], as the lowering declares it. *)
let chain_for (data : Code.block) (width : int) : Code.block =
  let chain = Sysc_transversal.chain_cover Code.PX width in
  if data.Code.d >= width then chain
  else { chain with Code.d = data.Code.d; name = Printf.sprintf "%sd%d" chain.Code.name data.Code.d }

(** A block of the declared chain [chain] as a cover; the file's `codes:` gains the chain. *)
let chain_cover (chain : Code.block) : cover =
  Hashtbl.replace covers chain.Code.name chain;
  {
    cfam = lanc_of chain.Code.name;
    ccode = chain;
    online =
      (fun b ->
        seq_all
          [
            Stmt (Alloc (ALogicalOf chain.Code.name, b));
            Stmt (PrepState (PSPlus, PFreshOf (chain.Code.name, b)));
          ]);
  }

let cover_of (st : state) (data : Code.block) ~(width : int) ~(labels : int list) : cover option =
  let admits (c : Code.block) =
    match Sysc_transversal.realise_cover c data Code.PX labels with Ok _ -> true | Error _ -> false
  in
  if st.code.Code.k = 1 && st.code.Code.n = width && admits st.code then
    Some
      {
        cfam = lanc;
        ccode = st.code;
        online = (fun b -> seq_all [ Stmt (Alloc (ALogical, b)); Stmt (PrepState (PSPlus, PFresh b)) ]);
      }
  else if st.layout = None then None
  else
    let chain = chain_for data width in
    if not (admits chain) then None else Some (chain_cover chain)

(** `cover-fanout` (D): the family of X rows a covering block can be laid over, under a layout: its rows
    numbers on one block of a code whose X rows are products of X alone, and the chain over the union of the
    rows certified for every row. The family's first member, the block's code and the chain. *)
let fan_cover ~(layout : Code_layout.t option) ~(ancilla : Code.block) (fam : fan) :
    (lfactor * Code.block * Code.block) option =
  if not (cover_gates () && !(Optional_passes.cover_fanout.cell)) then None
  else
    match (layout, Qec_ast.fan_rows fam) with
    | Some fs, Some (first, labels) when not (is_lanc first.lfam) -> (
        match Code_layout.code_for fs ~ancilla first.lfam with
        | exception Code_layout.Invalid _ -> None
        | data -> (
            if Sysc_transversal.heaviest_row data Code.PX = None then None
            else
              match Sysc_transversal.union_support data Code.PX labels with
              | Error _ -> None
              | Ok union -> (
                  let chain = chain_for data (List.length union) in
                  match Sysc_transversal.realise_cover_union chain data Code.PX labels with
                  | Ok _ -> Some (first, data, chain)
                  | Error _ -> None)))
    | _ -> None

(** The rows a covering block can be laid over: X factors without selectors, on one block of a code whose X
    rows are products of X alone; one row, or several named by distinct numbers. Gives the block's code, the
    cover, and the rounds of the block. *)
let coverable (st : state) (rows : lfactor list) : (Code.block * cover) option =
  match rows with
  | [] -> None
  | first :: _ -> (
      let same (f : lfactor) = String.equal f.lfam first.lfam && fold f.patch = fold first.patch in
      if
        (not (cover_gates ()))
        || List.exists
             (fun (f : lfactor) -> f.lkind <> Qppm_ast.X || f.lsel <> None || is_lanc f.lfam || not (same f))
             rows
      then None
      else
        let data = code_of st first.lfam in
        let literal =
          List.filter_map (fun (f : lfactor) -> match fold f.logical with Lit l -> Some l | _ -> None) rows
        in
        match (Sysc_transversal.heaviest_row data Code.PX, rows) with
        | None, _ -> None
        (* one row: a cover of the heaviest row's width serves every row of the code *)
        | Some heaviest, [ _ ] ->
            let label =
              match literal with
              | [ l ] -> l
              | _ ->
                  (* a row of that width, for the certificate *)
                  let rec find i = function
                    | (o : Code.oper) :: rest ->
                        if List.length o.Code.sites = heaviest then i else find (i + 1) rest
                    | [] -> 0
                  in
                  find 0 data.Code.log_x
            in
            Option.map (fun c -> (data, c)) (cover_of st data ~width:heaviest ~labels:[ label ])
        (* several rows: their product's support must be known here *)
        | Some _, _
          when List.length literal = List.length rows
               && List.length (List.sort_uniq compare literal) = List.length rows -> (
            match Sysc_transversal.product_support data Code.PX literal with
            | Ok support ->
                Option.map
                  (fun c -> (data, c))
                  (cover_of st data ~width:(List.length support) ~labels:literal)
            | Error _ -> None)
        | Some _, _ -> None)

(** A fresh covering block laid over [rows]: brought online, prepared, the layer. Its factor of a kind. *)
let lay_cover (st : state) (cover : cover) (rows : lfactor list) : prog * (Qppm_ast.pkind -> lfactor) =
  let start = cursors st in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_cursors st { start with logical = block.hi };
  let factor kind =
    {
      lfam = cover.cfam;
      patch = block.lo;
      logical = Lit 0;
      lkind = kind;
      bound_depth = st.depth;
      lsel = None;
    }
  in
  ( seq_all
      [
        cover.online block;
        Stmt (Transversal { tgate = "CX"; tblocks = cover_operands (factor Qppm_ast.Z) Qppm_ast.X rows });
      ],
    factor )

(** [rounds] rounds of every check of one block, into fresh bands, and their decode. *)
let block_rounds (st : state) ~(rounds : int) (code : Code.block) (f : lfactor) : prog =
  let at = cursors st in
  let width = rounds * Code.check_count code in
  let syndrome = { lo = at.syndrome; hi = fold (Add (at.syndrome, Lit width)) }
  and workspace = { lo = at.physical; hi = fold (Add (at.physical, Lit width)) } in
  set_cursors st { at with syndrome = syndrome.hi; physical = workspace.hi };
  (* an encoded ancilla block is named by its factor as well, which carries its depth: its
     address moves with it (`Qec_shift.shift_lanc`) *)
  let parents = if is_lanc f.lfam then Some [ { f with lkind = Qppm_ast.Z } ] else None in
  seq_all
    [
      Stmt
        (Extract
           ( Lit rounds,
             Some
               {
                 eblk = { fam = f.lfam; blk = f.patch; log = Lit 0 };
                 edst = syndrome;
                 eblocks = 1;
                 eanc = Some workspace;
                 eparents = parents;
                 ephase = None;
                 erange = None;
               } ));
      Stmt (Decode (Lit rounds, Some (CSyn, syndrome)));
    ]

(** The X readout of a covering block: one bit a qubit, decoded; its parity is the outcome. *)
let cover_readout (st : state) (cover : cover) (factor : Qppm_ast.pkind -> lfactor) : prog * band =
  let at = cursors st in
  let bits = { lo = at.records; hi = fold (Add (at.records, Lit cover.ccode.Code.n)) } in
  set_cursors st { at with records = bits.hi };
  (seq_all [ Stmt (MeasLogical (factor Qppm_ast.X, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ], bits)

(** L1: the product of the X rows [rows] measured, the qubits kept. A fresh cover in |+>, the layer, the
    rounds of the cover and of the block, the cover's X readout: the parity of its band is the product's
    value. *)
let cover_measure (st : state) (data : Code.block) (cover : cover) (rows : lfactor list) : prog * band =
  let lay, factor = lay_cover st cover rows in
  let rounds = Code.rounds data in
  let cover_rounds = block_rounds st ~rounds cover.ccode (factor Qppm_ast.Z) in
  let data_rounds = block_rounds st ~rounds data (List.hd rows) in
  let readout, bits = cover_readout st cover factor in
  (seq_all [ lay; cover_rounds; data_rounds; readout ], bits)

(** L2: the CX from [cf] (a Z factor) onto the X rows [rows]. A fresh cover in |+>, the layer, the product
    Z_cover Z_c -> m1 over the rounds of the covered block and of the control's, the block's own rounds, the
    cover's X readout -> m2; frames (X rows)^m1 and Z_c^m2. *)
let cover_fused (st : state) (data : Code.block) (cover : cover) (cf : lfactor) (rows : lfactor list) : prog =
  let lay, factor = lay_cover st cover rows in
  let zz, m1 = surgery_block st [ factor Qppm_ast.Z; cf ] in
  let data_rounds = block_rounds st ~rounds:(Code.rounds data) data (List.hd rows) in
  let readout, bits = cover_readout st cover factor in
  let m2 = SelBits (CRec, bits, st.depth) in
  seq_all
    [ lay; zz; data_rounds; readout; Stmt (CondFrame ([ m1 ], rows)); Stmt (CondFrame ([ m2 ], [ cf ])) ]

(** `transversal-cx`: R1's `transversal_two` for a CX, in the chain. The control (Z) and every target (X) are
    logical 0 of data blocks, with no selector, of one code with one logical qubit whose transversal CX is
    certified (`Sysc_transversal.realise`): the gate on each target in order, then the syndrome rounds of the
    two blocks, one per physical layer each saw, decoded. No helper block, no product, no record. [None]:
    lowered as without the option. *)
let transversal_cx (st : state) (cf : lfactor) (tfs : lfactor list) : prog option =
  let data (f : lfactor) = (not (is_lanc f.lfam)) && fold f.logical = Lit 0 && f.lsel = None in
  if
    (not !(Optional_passes.transversal_cx.cell))
    || tfs = [] || cf.lkind <> Qppm_ast.Z
    || (not (List.for_all data (cf :: tfs)))
    || List.exists (fun (t : lfactor) -> t.lkind <> Qppm_ast.X) tfs
  then None
  else
    match try Some (code_of st cf.lfam) with Code_layout.Invalid _ -> None with
    | None -> None
    | Some code -> (
        let same (t : lfactor) =
          match try Some (code_of st t.lfam) with Code_layout.Invalid _ -> None with
          | Some c -> String.equal c.Code.name code.Code.name
          | None -> false
        in
        if code.Code.k <> 1 || not (List.for_all same tfs) then None
        else
          match Sysc_transversal.realise code "CX" with
          | Error _ -> None
          | Ok r ->
              let block (f : lfactor) = Qec_ast.block_factor ~depth:f.bound_depth f.lfam f.patch in
              let checks = Code.check_count code in
              let ra = Fused_two_qubit.rounds_of r 0 and rb = Fused_two_qubit.rounds_of r 1 in
              (* R1's `transversal_rounds`: the gate, the rounds of the two blocks, their decodes *)
              Some
                (seq_all
                   (List.map
                      (fun (t : lfactor) ->
                        let at = cursors st in
                        let band base lo w =
                          { lo = fold (Add (base, Lit lo)); hi = fold (Add (base, Lit (lo + w))) }
                        in
                        set_cursors st
                          {
                            at with
                            physical = fold (Add (at.physical, Lit ((ra + rb) * checks)));
                            syndrome = fold (Add (at.syndrome, Lit ((ra + rb) * checks)));
                          };
                        let round (f : lfactor) rounds lo =
                          if rounds = 0 then Skip
                          else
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
                        in
                        let decode rounds lo =
                          if rounds = 0 then Skip
                          else Stmt (Decode (Lit rounds, Some (CSyn, band at.syndrome lo (rounds * checks))))
                        in
                        seq_all
                          [
                            Stmt (Transversal { tgate = "CX"; tblocks = [ block cf; block t ] });
                            round cf ra 0;
                            round t rb (ra * checks);
                            decode ra 0;
                            decode rb (ra * checks);
                          ])
                      tfs)))

(** D: the CX from [cf] (a Z factor) onto the rows of the family [fam] whose mask is 1. A fresh chain in |+>
    over the union of the family's rows, the layer under the masks, then as L2: the product Z_cover Z_c -> m1,
    the block's rounds, the cover's X readout -> m2; the frames X_t(v)^m1 for every selected v and Z_c^m2. *)
let cover_fan (st : state) (data : Code.block) (chain : Code.block) (first : lfactor) (cf : lfactor)
    (fam : fan) : prog =
  let cover = chain_cover chain in
  let start = cursors st in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_cursors st { start with logical = block.hi };
  let factor kind =
    {
      lfam = cover.cfam;
      patch = block.lo;
      logical = Lit 0;
      lkind = kind;
      bound_depth = st.depth;
      lsel = None;
    }
  in
  let lay =
    seq_all
      [ cover.online block; Stmt (TransversalFan { ugate = "CX"; ucover = factor Qppm_ast.Z; ufan = fam }) ]
  in
  let zz, m1 = surgery_block st [ factor Qppm_ast.Z; cf ] in
  let data_rounds = block_rounds st ~rounds:(Code.rounds data) data first in
  let readout, bits = cover_readout st cover factor in
  let m2 = SelBits (CRec, bits, st.depth) in
  let guard = Printf.sprintf "rv_fan_g%d" st.blk_next in
  seq_all
    [
      lay;
      zz;
      data_rounds;
      readout;
      ForRange
        ( fam.fbinder,
          fam.flo,
          fam.fhi,
          ForRange (guard, Lit 0, fam.fmask, Stmt (CondFrame ([ m1 ], [ fam.ffactor ]))) );
      Stmt (CondFrame ([ m2 ], [ cf ]));
    ]

(* The walk *)

(* A loop's body is lowered with the loop's binder and range in `Local_plan.loops_around`. *)
let inside_loop loop run =
  let outer = !Local_plan.loops_around in
  Local_plan.loops_around := loop :: outer;
  Fun.protect ~finally:(fun () -> Local_plan.loops_around := outer) run

let rec lower (st : state) (n : int) (p : L.prog) : prog * drops * int =
  match p with
  | L.Skip | L.Dead -> (Skip, drops_zero, n)
  | L.Stop e -> raise e
  | L.Seq (a, b) ->
      (* A-Seq *)
      let pa, da, n1 = lower st n a in
      let pb, db, n2 = lower st n1 b in
      (mk_seq pa pb, drops_add da db, n2)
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
          (mk_seq (ForRange (gv, Lit 0, g, px)) (ForRange (ev, Lit 0, not_i g, py)), drops_add dx dy, n2))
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
      (Stmt (CondFrame ([ sel ], List.map (operand st) ops)), drops_zero, n)
  | L.Leaf (L.CondFrameNot (r, ops)) ->
      (* A-ReadNot *)
      let sel = negate (selector st r) in
      (Stmt (CondFrame ([ sel ], List.map (operand st) ops)), drops_zero, n)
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
              drops_zero,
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

and leaf_rule (st : state) (leaf : L.leaf) : prog * drops =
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
      (store dst keep slot (SelBits (CRec, bits, st.depth)) body, drops_zero)
  | L.Measure { label; operands; dst; slot; store = keep; commuting; mixed } ->
      (* A-Measure *)
      let tgt = List.map (operand st) operands in
      let dr = if mixed then { drops_zero with mixed_axis = 1 } else drops_zero in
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
      (Local_plan.preparation_body plan, drops_zero)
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
        drops_zero )
  | L.Frame ops -> (Stmt (Frame (List.map (operand st) ops)), drops_zero) (* A-Frame *)
  | L.BlockFrame (neg, ops) ->
      (* A-BlockFrame *)
      (Stmt (CliffordFrame { cfneg = neg; cfaxis = List.map (operand st) ops }), drops_zero)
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
        drops_zero )
  | L.Readout { label; operand = op; dst; slot; store = keep; width; reset } ->
      (* A-Readout *)
      let port = operand st op in
      let bits = { lo = st.c_next; hi = fold (Add (st.c_next, Lit width)) } in
      st.c_next <- bits.hi;
      let slot = slot_or_raise slot in
      Hashtbl.replace st.tables.leaves label (bits, st.depth);
      let sel = SelBits (CRec, bits, st.depth) in
      (* a reset read (R1 `lower_step`): the readout, the block prepared again in |0>, the decode *)
      let again = if reset then [ Stmt (PrepState (PSZero, prep_factor PSZero port)) ] else [] in
      ( store dst keep slot sel
          (seq_all
             ([ Stmt (MeasLogical (port, bits)) ] @ again @ [ Stmt (Decode (Lit 1, Some (CRec, bits))) ])),
        drops_zero )
  | L.Fused { gate = _; ctrl; targs } -> (
      (* A-Fused *)
      let cf = operand st ctrl and tfs = List.map (operand st) targs in
      match transversal_cx st cf tfs with
      | Some p -> (p, drops_zero) (* `transversal-cx` *)
      | None -> (
          match if cf.lkind = Qppm_ast.Z && cf.lsel = None then coverable st tfs else None with
          | Some (data, cover) -> (cover_fused st data cover cf tfs, drops_zero) (* `cover-gates`, L2 *)
          | None -> (fused_block st cf tfs, drops_zero)))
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
        drops_zero )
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
          (cover_fan st data chain first cf fam, drops_zero) (* `cover-fanout`, D *)
      | None -> (fan_block st cf binder lo hi mask tf, drops_zero))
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
        drops_zero )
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
      (store dst keep slot bound (Stmt (ParityRec (v, n', mask, [ sel ], bits))), drops_zero)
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
