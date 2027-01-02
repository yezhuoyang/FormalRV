(* The index expressions of a .qec body, by what they decide for its units. *)
open Formalrv_compile
open Qec_ast

(* The programs directly inside a statement. *)
let subprograms = function
  | Seq (a, b) -> [ a; b ]
  | ForRange (_, _, _, b) | Guard (_, b) -> [ b ]
  | Skip | Call _ | Stmt _ -> []

(* [own] of each node, a node before the ones inside it. *)
let rec gather own p = own p @ List.concat_map (gather own) (subprograms p)
let of_statements f = gather (function Stmt s -> f s | _ -> [])
let of_option f = function Some x -> f x | None -> []
let of_band (b : band) = [ b.lo; b.hi ]

let rec of_selector = function
  | SelBits (_, b, _) -> of_band b
  | SelSeam -> []
  | SelSrc (_, i) -> [ i ]
  | SelNot s -> of_selector s

(* The products of a surgery that a family of them gives: its bounds and its target. *)
let of_family target = of_option (fun (_, lo, hi, t) -> lo :: hi :: target t)

(* Every index expression of a statement. *)
let statement_exprs s =
  let factor (f : lfactor) = [ f.patch; f.logical ] @ of_option of_selector f.lsel in
  let target = List.concat_map factor and band = of_band in
  let fan (f : fan) = [ f.flo; f.fhi; f.fmask ] @ factor f.ffactor @ Option.to_list f.fsrc in
  match s with
  | Alloc (_, b) | PrepPlus b -> band b
  | Request (RCells cells) -> List.concat_map (fun (a, b) -> [ a; b ]) cells
  | Request (RRect (a, b, c)) -> [ a; b; c ]
  | Release -> []
  | MergeOp (t, m) ->
      target t @ of_option (fun m -> band m.manc @ band m.mcheck_anc @ band m.mout @ of_option fan m.mfan) m
  | Extract (r, site) ->
      r
      :: of_option
           (fun s ->
             [ s.eblk.blk; s.eblk.log ] @ band s.edst @ of_option band s.eanc @ of_option target s.eparents
             @ of_option (fun (_, b) -> band b) s.erange)
           site
  | Split site -> of_option (fun s -> target s.yields) site
  | Decode (r, b) -> r :: of_option (fun (_, b) -> band b) b
  | Magic (_, c, b) -> c :: of_option band b
  | PrepState (_, (PFresh b | PFreshOf (_, b))) -> band b
  | PrepState (_, PLogical f) -> factor f
  | Frame t | CliffordFrame { cfaxis = t; _ } -> target t
  | CondFrame (sels, t) -> List.concat_map of_selector sels @ target t
  | MeasLogical (f, b) -> factor f @ band b
  | ParityRec (_, n, m, sels, b) -> [ n; m ] @ List.concat_map of_selector sels @ band b
  | StoreSrc (_, i, s) -> i :: of_selector s
  | CondMerge (sels, a, b) -> List.concat_map of_selector sels @ target a @ target b
  | MergeBatch (ts, _) -> List.concat_map target ts
  | Transversal { tblocks; _ } -> target tblocks
  | TransversalFan x -> factor x.ucover @ fan x.ufan
  | PpmRot r -> target r.raxis @ [ r.rexp; r.rmagic; r.rrounds ] @ band r.ranc @ band r.rbits
  | Surgery s ->
      List.concat_map target s.products @ of_family target s.pfam @ List.map snd s.blocks
      @ of_option (fun (_, lo, hi, _, e) -> [ lo; hi; e ]) s.bfam
      @ band s.sanc @ band s.sout
  | ExtractSurgery (_, r, a, y) -> (r :: band a) @ band y
  | CatMeasure c ->
      List.concat_map target c.cmproducts @ List.map snd c.cmblocks @ [ c.cmrounds ] @ band c.cmanc
      @ band c.cmout
  | SplitSurgery (ts, pfam, _, b) -> List.concat_map target ts @ of_family target pfam @ band b

let statement_binders = function
  | MergeOp (_, Some { mfan = Some f; _ }) | TransversalFan { ufan = f; _ } -> [ f.fbinder ]
  | ParityRec (v, _, _, _, _) | SplitSurgery (_, Some (v, _, _, _), _, _) -> [ v ]
  | Surgery s ->
      of_option (fun (v, _, _, _) -> [ v ]) s.pfam @ of_option (fun (v, _, _, _, _) -> [ v ]) s.bfam
  | _ -> []

let exprs =
  gather (function
    | Stmt s -> statement_exprs s
    | ForRange (_, lo, hi, _) -> [ lo; hi ]
    | Guard (sels, _) -> List.concat_map of_selector sels
    | Skip | Call _ | Seq _ -> [])

let binders = gather (function Stmt s -> statement_binders s | ForRange (v, _, _, _) -> [ v ] | _ -> [])

(* The fresh blocks of `LogicalAncilla` and of a declared code
   (`LogicalAncilla@CODE`), which the extractor reads as one numbering of
   ancilla wires (Qec_ast.is_lanc), are frame-local: they name no data. A
   surgery and a cat-state measurement name their blocks by family. *)
let data_factor (f : lfactor) = if is_lanc f.lfam then [] else [ f.patch; f.logical ]
let data_block (family, e) = if family = "LogicalAncilla" then [] else [ e ]

(* Expressions that decide timing or data identity: data-block addresses,
   loop and fan-out bounds, masks, rounds and parity counts. Other
   expressions only name records or frame-local ancillas. *)
let statement_data_exprs s =
  let factor = data_factor in
  let target = List.concat_map factor in
  let fan (f : fan) = [ f.flo; f.fhi; f.fmask ] @ factor f.ffactor in
  match s with
  | MergeOp (t, m) -> target t @ of_option (fun m -> of_option fan m.mfan) m
  | Extract (r, site) ->
      r :: (match site with Some s when not (is_lanc s.eblk.fam) -> [ s.eblk.blk; s.eblk.log ] | _ -> [])
  | Split (Some s) -> target s.yields
  | Decode (r, _) -> [ r ]
  | Magic (_, c, _) -> [ c ]
  | PrepState (_, PLogical f) | MeasLogical (f, _) -> factor f
  | Frame t | CondFrame (_, t) | CliffordFrame { cfaxis = t; _ } -> target t
  | ParityRec (_, n, _, _, _) -> [ n ]
  | CondMerge (_, a, b) -> target a @ target b
  | MergeBatch (ts, _) -> List.concat_map target ts
  | Transversal { tblocks; _ } -> target tblocks
  | TransversalFan x -> factor x.ucover @ fan x.ufan
  (* its axis names data; its depth, states and rounds decide its timing *)
  | PpmRot r -> target r.raxis @ [ r.rexp; r.rmagic; r.rrounds ]
  (* a surgery's products and data blocks name data; its rounds decide its timing *)
  | Surgery s ->
      List.concat_map target s.products @ of_family target s.pfam @ List.concat_map data_block s.blocks
      @ of_option (fun (_, lo, hi, family, e) -> lo :: hi :: data_block (family, e)) s.bfam
  | ExtractSurgery (_, r, _, _) -> [ r ]
  | SplitSurgery (ts, pfam, _, _) -> List.concat_map target ts @ of_family target pfam
  (* a cat-state measurement's products and block name data; its cycles decide its timing *)
  | CatMeasure c ->
      List.concat_map target c.cmproducts @ List.concat_map data_block c.cmblocks @ [ c.cmrounds ]
  | _ -> []

let data_exprs =
  gather (function Stmt s -> statement_data_exprs s | ForRange (_, lo, hi, _) -> [ lo; hi ] | _ -> [])

(* The logical factors of a statement whose selectors can name a source cell
   and whose blocks can be data: a fan-out's own factor is among them. *)
let factors s =
  match s with
  | MergeOp (t, m) -> t @ of_option (fun m -> of_option (fun (f : fan) -> [ f.ffactor ]) m.mfan) m
  | Extract (_, Some s) -> Option.value ~default:[] s.eparents
  | Split (Some s) -> s.yields
  | PrepState (_, PLogical f) | MeasLogical (f, _) -> [ f ]
  | Frame t | CondFrame (_, t) | CliffordFrame { cfaxis = t; _ } -> t
  | CondMerge (_, a, b) -> a @ b
  | MergeBatch (ts, _) -> List.concat ts
  | Transversal { tblocks; _ } -> tblocks
  | TransversalFan x -> [ x.ucover; x.ufan.ffactor ]
  | CatMeasure c -> List.concat c.cmproducts
  | PpmRot r -> r.raxis
  | _ -> []

let rec selected_cells = function
  | SelSrc (_, i) -> [ i ]
  | SelNot s -> selected_cells s
  | SelBits _ | SelSeam -> []

(* The indices of the source cells a body names. *)
let cell_exprs =
  let cells = List.concat_map selected_cells in
  let target = List.concat_map (fun (f : lfactor) -> of_option selected_cells f.lsel) in
  let family = of_option (fun (_, _, _, t) -> target t) in
  let statement s =
    (match s with
    | CondFrame (sels, _) | ParityRec (_, _, _, sels, _) | CondMerge (sels, _, _) -> cells sels
    | _ -> [])
    @ target (factors s)
    @
    match s with
    | MergeOp (_, Some { mfan = Some f; _ }) -> Option.to_list f.fsrc
    | StoreSrc (_, i, s) -> i :: selected_cells s
    | Surgery s -> List.concat_map target s.products @ family s.pfam
    | SplitSurgery (ts, pfam, _, _) -> List.concat_map target ts @ family pfam
    | _ -> []
  in
  gather (function Stmt s -> statement s | Guard (sels, _) -> cells sels | _ -> [])

(* The data-block operands of a body: the expressions a relabelling of its unit
   moves (a logical ancilla is the unit's own). *)
let block_exprs =
  of_statements (fun s ->
      List.concat_map (fun (f : lfactor) -> if is_lanc f.lfam then [] else [ f.patch ]) (factors s))

(* An extraction names a merge of its run or a data block; only the first is
   known to the planner, so a run that extracts anything else is not moved. *)
let extracts_own_merges p =
  let merges = of_statements (function MergeOp (_, Some m) -> [ m.mname ] | _ -> []) p in
  List.for_all
    (fun family -> List.mem family merges || is_lanc family)
    (of_statements (function Extract (_, Some s) -> [ s.eblk.fam ] | _ -> []) p)

(* The variables inside a power (its base or its exponent) of [e]. A variable
   that a unit binds to the record base (record-only, frame-local ancilla) must
   not be one: 2^65536 has no value. *)
let power_vars e =
  let rec go under (e : Gexpr.idx) =
    match e with
    | Gexpr.Var v -> if under then [ v ] else []
    | Pow (a, b) -> go true a @ go true b
    | e -> List.concat_map (go under) (Unit_keys.parts e)
  in
  go false e

(* The variables in the index or bound of a read of a known table: bound to the
   record base, `tablemax(synthBits, n + 2)` would read past the table (the
   textbook transform's ancilla offsets). An unknown table's read is withheld
   before its index is evaluated, so its variables stay free. *)
let table_vars unknown_tables e =
  let rec go under (e : Gexpr.idx) =
    match e with
    | Gexpr.Var v -> if under then [ v ] else []
    | Arr (t, a) | TableMax (t, a) -> go (under || not (List.mem t unknown_tables)) a
    | e -> List.concat_map (go under) (Unit_keys.parts e)
  in
  go false e

let roles ~unknown_tables p : Formal_roles.roles =
  let exprs = exprs p and cells = cell_exprs p in
  {
    deciding =
      List.concat_map (Unit_keys.key_vars unknown_tables) (data_exprs p)
      @ List.concat_map power_vars exprs
      @ List.concat_map (table_vars unknown_tables) exprs;
    cells = List.concat_map Sysc_ir.expr_vars cells;
    stiff = List.concat_map Unit_keys.rigid_vars cells;
  }

let body ~unknown_tables p : Unit_variables.body =
  { exprs = exprs p; binders = binders p; roles = roles ~unknown_tables p }

let rec calls ?(scope = []) p : Formal_roles.call list =
  match p with
  | Call (callee, arguments) -> [ { callee; arguments; scope } ]
  | ForRange (v, _, _, b) -> calls ~scope:(v :: scope) b
  | _ -> List.concat_map (calls ~scope) (subprograms p)

let rec has_call = function Call _ -> true | p -> List.exists has_call (subprograms p)
let rec has_loop = function ForRange _ -> true | p -> List.exists has_loop (subprograms p)

let statements p =
  let rec go before = function Seq (a, b) -> go (go before a) b | Skip -> before | p -> p :: before in
  List.rev (go [] p)
