(* Allocation: covers, the statements that serve several products with one ancilla block. *)

open Gexpr
open Qec_ast
open Alloc_state
open Alloc_blocks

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
