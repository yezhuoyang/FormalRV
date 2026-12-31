(* The whole-program plan of a .qec stage for its longest path, read from the
   installed QEC program itself. A call of a unit gadget (a timed source
   macro, or a gadget with no timed macro inside) is one unit, and so is every
   maximal run of statements between calls and loops in the other bodies;
   Longest_path composes the units by per-wire and per-record marks, so no
   operation of the program is left untimed. A value unavailable at the input
   point (an unavailable table or parameter, or a formal that receives one) is
   passed to a unit as withheld. *)
open Formalrv_compile
open Walk_costs
open Contract_nodes
open Layer_walk
open Unit_keys

let fail s = invalid_arg ("qec plan: " ^ s)

module SS = Set.Make (String)

exception Unit_too_large of string

(* Every index expression a statement mentions, and the binders it introduces. *)
let stmt_exprs (s : Qec_ast.stmt) =
  let open Qec_ast in
  let band (b : band) = [ b.lo; b.hi ] in
  let rec sel = function
    | SelBits (_, b, _) -> band b
    | SelSeam -> []
    | SelSrc (_, i) -> [ i ]
    | SelNot s -> sel s
  in
  let factor (f : lfactor) = [ f.patch; f.logical ] @ match f.lsel with Some s -> sel s | None -> [] in
  let target t = List.concat_map factor t in
  let fan = function
    | None -> ([], [])
    | Some (f : fan) -> ([ f.flo; f.fhi; f.fmask ] @ factor f.ffactor @ Option.to_list f.fsrc, [ f.fbinder ])
  in
  match s with
  | Alloc (_, b) | PrepPlus b -> (band b, [])
  | Request (RCells cells) -> (List.concat_map (fun (a, b) -> [ a; b ]) cells, [])
  | Request (RRect (a, b, c)) -> ([ a; b; c ], [])
  | Release -> ([], [])
  | MergeOp (t, m) ->
      let mexprs, mbind =
        match m with
        | Some m ->
            let e, b = fan m.mfan in
            (band m.manc @ band m.mcheck_anc @ band m.mout @ e, b)
        | None -> ([], [])
      in
      (target t @ mexprs, mbind)
  | Extract (r, site) ->
      ( r
        ::
        (match site with
        | Some s -> (
            [ s.eblk.blk; s.eblk.log ] @ band s.edst
            @ (match s.eanc with Some b -> band b | None -> [])
            @ (match s.eparents with Some t -> target t | None -> [])
            @ match s.erange with Some (_, b) -> band b | None -> [])
        | None -> []),
        [] )
  | Split site -> ((match site with Some s -> target s.yields | None -> []), [])
  | Decode (r, b) -> (r :: (match b with Some (_, b) -> band b | None -> []), [])
  | Magic (_, c, b) -> (c :: (match b with Some b -> band b | None -> []), [])
  | PrepState (_, (PFresh b | PFreshOf (_, b))) -> (band b, [])
  | PrepState (_, PLogical f) -> (factor f, [])
  | Frame t | CliffordFrame { cfaxis = t; _ } -> (target t, [])
  | CondFrame (sels, t) -> (List.concat_map sel sels @ target t, [])
  | MeasLogical (f, b) -> (factor f @ band b, [])
  | ParityRec (v, n, m, sels, b) -> ([ n; m ] @ List.concat_map sel sels @ band b, [ v ])
  | StoreSrc (_, i, s) -> (i :: sel s, [])
  | CondMerge (sels, a, b) -> (List.concat_map sel sels @ target a @ target b, [])
  | MergeBatch (ts, _) -> (List.concat_map target ts, [])
  | Transversal { tblocks; _ } -> (target tblocks, [])
  | TransversalFan x ->
      let e, b = fan (Some x.ufan) in
      (factor x.ucover @ e, b)
  | PpmRot r -> (target r.raxis @ [ r.rexp; r.rmagic; r.rrounds ] @ band r.ranc @ band r.rbits, [])
  | Surgery s ->
      let pf, pb =
        match s.pfam with Some (v, lo, hi, t) -> (lo :: hi :: target t, [ v ]) | None -> ([], [])
      in
      let bf, bb = match s.bfam with Some (v, lo, hi, _, e) -> ([ lo; hi; e ], [ v ]) | None -> ([], []) in
      ( List.concat_map target s.products @ pf @ List.map snd s.blocks @ bf @ band s.sanc @ band s.sout,
        pb @ bb )
  | ExtractSurgery (_, r, a, y) -> ((r :: band a) @ band y, [])
  | CatMeasure c ->
      ( List.concat_map target c.cmproducts @ List.map snd c.cmblocks @ [ c.cmrounds ] @ band c.cmanc
        @ band c.cmout,
        [] )
  | SplitSurgery (ts, pfam, _, b) ->
      let pf, pb =
        match pfam with Some (v, lo, hi, t) -> (lo :: hi :: target t, [ v ]) | None -> ([], [])
      in
      (List.concat_map target ts @ pf @ band b, pb)

let rec prog_exprs (p : Qec_ast.prog) =
  match p with
  | Qec_ast.Skip | Call _ -> ([], [])
  | Stmt s -> stmt_exprs s
  | Seq (a, b) ->
      let ea, ba = prog_exprs a and eb, bb = prog_exprs b in
      (ea @ eb, ba @ bb)
  | ForRange (v, lo, hi, b) ->
      let e, bs = prog_exprs b in
      (lo :: hi :: e, v :: bs)
  | Guard (sels, b) ->
      let rec sel = function
        | Qec_ast.SelBits (_, b, _) -> [ b.Qec_ast.lo; b.hi ]
        | SelSeam -> []
        | SelSrc (_, i) -> [ i ]
        | SelNot s -> sel s
      in
      let e, bs = prog_exprs b in
      (List.concat_map sel sels @ e, bs)

(* Expressions that decide timing or data identity: data-block addresses,
   loop and fan-out bounds, masks, rounds and parity counts. Other
   expressions only name records or frame-local ancillas: the fresh blocks of
   `LogicalAncilla` and of a declared code (`LogicalAncilla@CODE`), which the
   extractor reads as one numbering of ancilla wires (Qec_ast.is_lanc). *)
let stmt_data_exprs (s : Qec_ast.stmt) =
  let open Qec_ast in
  let factor (f : lfactor) = if is_lanc f.lfam then [] else [ f.patch; f.logical ] in
  let target t = List.concat_map factor t in
  match s with
  | MergeOp (t, m) -> (
      target t
      @ match m with Some { mfan = Some f; _ } -> [ f.flo; f.fhi; f.fmask ] @ factor f.ffactor | _ -> [])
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
  | TransversalFan x -> factor x.ucover @ [ x.ufan.flo; x.ufan.fhi; x.ufan.fmask ] @ factor x.ufan.ffactor
  (* its axis names data; its depth, states and rounds decide its timing *)
  | PpmRot r -> target r.raxis @ [ r.rexp; r.rmagic; r.rrounds ]
  (* a surgery's products and data blocks name data; its rounds decide its timing *)
  | Surgery s -> (
      List.concat_map target s.products
      @ (match s.pfam with Some (_, lo, hi, t) -> lo :: hi :: target t | None -> [])
      @ List.concat_map (fun (f, e) -> if f = "LogicalAncilla" then [] else [ e ]) s.blocks
      @
      match s.bfam with
      | Some (_, lo, hi, f, e) -> lo :: hi :: (if f = "LogicalAncilla" then [] else [ e ])
      | None -> [])
  | ExtractSurgery (_, r, _, _) -> [ r ]
  | SplitSurgery (ts, pfam, _, _) -> (
      List.concat_map target ts @ match pfam with Some (_, lo, hi, t) -> lo :: hi :: target t | None -> [])
  (* a cat-state measurement's products and block name data; its cycles decide its timing *)
  | CatMeasure c ->
      List.concat_map target c.cmproducts
      @ List.filter_map (fun (fam, patch) -> if fam = "LogicalAncilla" then None else Some patch) c.cmblocks
      @ [ c.cmrounds ]
  | _ -> []

(* The indices of the source cells a statement names. Their variables place
   the cells: a unit is extracted once at one base for each, and the program's
   cells are named from their values at each call (Layer_runtime). *)
let rec sel_cells = function
  | Qec_ast.SelSrc (_, i) -> [ i ]
  | SelNot s -> sel_cells s
  | SelBits _ | SelSeam -> []

let stmt_cell_exprs (s : Qec_ast.stmt) =
  let open Qec_ast in
  let factor (f : lfactor) = match f.lsel with Some s -> sel_cells s | None -> [] in
  let target t = List.concat_map factor t in
  let family = function Some (_, _, _, t) -> target t | None -> [] in
  match s with
  | MergeOp (t, m) -> (
      target t
      @ match m with Some { mfan = Some f; _ } -> factor f.ffactor @ Option.to_list f.fsrc | _ -> [])
  | Extract (_, Some s) -> ( match s.eparents with Some t -> target t | None -> [])
  | Split (Some s) -> target s.yields
  | PrepState (_, PLogical f) | MeasLogical (f, _) -> factor f
  | Frame t | CliffordFrame { cfaxis = t; _ } -> target t
  | CondFrame (sels, t) -> List.concat_map sel_cells sels @ target t
  | ParityRec (_, _, _, sels, _) -> List.concat_map sel_cells sels
  | StoreSrc (_, i, s) -> i :: sel_cells s
  | CondMerge (sels, a, b) -> List.concat_map sel_cells sels @ target a @ target b
  | MergeBatch (ts, _) -> List.concat_map target ts
  | Transversal { tblocks; _ } -> target tblocks
  | TransversalFan x -> factor x.ucover @ factor x.ufan.ffactor
  | PpmRot r -> target r.raxis
  | Surgery s -> List.concat_map target s.products @ family s.pfam
  | SplitSurgery (ts, pfam, _, _) -> List.concat_map target ts @ family pfam
  | CatMeasure c -> List.concat_map target c.cmproducts
  | _ -> []

let rec prog_cell_exprs (p : Qec_ast.prog) =
  match p with
  | Qec_ast.Skip | Call _ -> []
  | Stmt s -> stmt_cell_exprs s
  | Seq (a, b) -> prog_cell_exprs a @ prog_cell_exprs b
  | ForRange (_, _, _, b) -> prog_cell_exprs b
  | Guard (sels, b) -> List.concat_map sel_cells sels @ prog_cell_exprs b

(* The variables inside a power (its base or its exponent) of [e]. A variable a
   unit binds to the relocation base (record-only, frame-local ancilla) must not
   be one: 2^65536 has no value. *)
let pow_vars (e : Gexpr.idx) =
  let rec go under (e : Gexpr.idx) =
    match e with
    | Gexpr.Var v -> if under then [ v ] else []
    | Lit _ -> []
    | Pow (a, b) -> go true a @ go true b
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> go under a @ go under b
    | Arr (_, a) | TableMax (_, a) -> go under a
    | IfLt (a, b, c, d) -> List.concat_map (go under) [ a; b; c; d ]
    | Sum (_, a, b) -> go under a @ go under b
    | RecBand (a, b, c) -> List.concat_map (go under) [ a; b; c ]
  in
  go false e

(* The variables in the index or bound of a read of a known table: bound to the
   relocation base, `tablemax(synthBits, n + 2)` would read past the table
   (the textbook transform's ancilla offsets). An unknown table's read is
   withheld before its index is evaluated, so its variables stay free. *)
let table_vars unknown_tables (e : Gexpr.idx) =
  let rec go under (e : Gexpr.idx) =
    match e with
    | Gexpr.Var v -> if under then [ v ] else []
    | Lit _ -> []
    | Arr (t, a) | TableMax (t, a) -> go (under || not (List.mem t unknown_tables)) a
    | Pow (a, b) | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> go under a @ go under b
    | IfLt (a, b, c, d) -> List.concat_map (go under) [ a; b; c; d ]
    | Sum (_, a, b) -> go under a @ go under b
    | RecBand (a, b, c) -> List.concat_map (go under) [ a; b; c ]
  in
  go false e

(* The data-block operands of a statement: the expressions a relabelling of
   its unit moves (a logical ancilla is the unit's own). *)
let stmt_block_exprs (s : Qec_ast.stmt) =
  let open Qec_ast in
  let factor (f : lfactor) = if is_lanc f.lfam then [] else [ f.patch ] in
  let target t = List.concat_map factor t in
  match s with
  | MergeOp (t, m) -> ( target t @ match m with Some { mfan = Some f; _ } -> factor f.ffactor | _ -> [])
  | Extract (_, Some s) -> ( match s.eparents with Some t -> target t | None -> [])
  | Split (Some s) -> target s.yields
  | PrepState (_, PLogical f) | MeasLogical (f, _) -> factor f
  | Frame t | CondFrame (_, t) | CliffordFrame { cfaxis = t; _ } -> target t
  | CondMerge (_, a, b) -> target a @ target b
  | MergeBatch (ts, _) -> List.concat_map target ts
  | Transversal { tblocks; _ } -> target tblocks
  | TransversalFan x -> factor x.ucover @ factor x.ufan.ffactor
  | CatMeasure c -> List.concat_map target c.cmproducts
  | PpmRot r -> target r.raxis
  | _ -> []

let rec prog_stmts (p : Qec_ast.prog) =
  match p with
  | Qec_ast.Stmt s -> [ s ]
  | Seq (a, b) -> prog_stmts a @ prog_stmts b
  | ForRange (_, _, _, b) | Guard (_, b) -> prog_stmts b
  | Skip | Call _ -> []

(* An extraction names a merge of its run or a data block; only the first is
   known to the planner, so a run that extracts anything else is not moved. *)
let extracts_own_merges stmts =
  let merges = List.filter_map (function Qec_ast.MergeOp (_, Some m) -> Some m.mname | _ -> None) stmts in
  List.for_all
    (function
      | Qec_ast.Extract (_, Some s) -> List.mem s.eblk.fam merges || Qec_ast.is_lanc s.eblk.fam | _ -> true)
    stmts

let rec prog_data_exprs (p : Qec_ast.prog) =
  match p with
  | Qec_ast.Skip | Call _ -> []
  | Stmt s -> stmt_data_exprs s
  | Seq (a, b) -> prog_data_exprs a @ prog_data_exprs b
  | ForRange (_, lo, hi, b) -> lo :: hi :: prog_data_exprs b
  | Guard (_, b) -> prog_data_exprs b

(* Relocation bases and record-only offsets are bound to one base, above the
   constants that data addresses subtract (the hot register's 1,280) and
   small enough that products of record offsets stay in range. A record
   offset that still truncates can only merge record identities within one
   unit, which adds dependencies and never removes one.

   The data base `rv_database` is not one of them: a data block is
   named by its address, so a unit's blocks must be the program's. Bound to the
   base, a gadget's blocks at data base m and the same gadget's at data base 0
   would be one wire, and a block the program body names directly (an exponent
   qubit's `LogicData[j]`) would not be the block a gadget names as
   `LogicData[rv_database + j]`: their dependencies would be lost. It is keyed by
   its value. *)
let relative_base = 1 lsl 16

type unit_key = Unit_gadget of string | Unit_segment of int

(* A run with [Some (key,low)] is the run of any earlier call with the same key
   on blocks moved by the difference of their lowest data blocks [low]. *)
type relocation_key = int list * Event_index.slot list
type plan = { plan : execution_plan; unit_gadgets : string list; interpreted : Walk_costs.result }

(* [register key values] is called for each evaluated unit and returns the
   charges of that unit: its identifier and its Toffoli requests.

   Source cells. A variable that only places source cells (it occurs in the
   index of a cell and decides no event) is a placement of the unit: the unit
   is extracted once with each placement at the relocation base
   (Event_index.placed), and [register] receives the value of each at the
   call, so that a cell stored in one unit and read in another is one record,
   the program's. A unit named in [fixed_cells] (a unit gadget, or the gadget
   that owns a run) takes the values in its key instead and is extracted for
   each. Every other base is given as Event_index.rebased, which no cell
   index may read.

   Guards. A guard around a call or a walked loop is, in the plan, an envelope
   whose first part is the guard's own unit (a frame on no block under the
   guard, which reads the guard's records), charged as [Unit_keys.guard_tag]:
   everything cut out from under the guard waits for those records, as the
   events of one run under that guard do. *)
let plan ?(decompose = []) ?(loop_runs = false) ?(shared_calls = false) ?(fixed_cells = [])
    ?(no_relocate = []) ~point ~arrays ~unknown_tables ~(timed : string list) (qec : Qec_ast.qec_file)
    ~(register :
       unit_key ->
       Event_index.slot list ->
       (string * (string * Event_index.slot) list * Qec_ast.prog) option ->
       (relocation_key * int) option ->
       Contract_nodes.placement ->
       Walk_costs.charge list) =
  let open Qec_ast in
  let gadgets = Hashtbl.create 64 in
  List.iter (fun (g : gadget) -> Hashtbl.replace gadgets g.gname g) qec.gadgets;
  let rec callees acc = function
    | Skip | Stmt _ -> acc
    | Seq (a, b) -> callees (callees acc a) b
    | ForRange (_, _, _, b) | Guard (_, b) -> callees acc b
    | Call (n, _) -> SS.add n acc
  in
  let contains = Hashtbl.create 64 in
  let rec has_timed name =
    match Hashtbl.find_opt contains name with
    | Some b -> b
    | None ->
        Hashtbl.replace contains name false;
        let b =
          List.mem name timed
          ||
          match Hashtbl.find_opt gadgets name with
          | Some g -> SS.exists has_timed (callees SS.empty g.gbody)
          | None -> false
        in
        Hashtbl.replace contains name b;
        b
  in
  (* A gadget too large for one unit, a timed macro too, is walked
     through its own loops and calls, like a gadget with a timed macro inside. *)
  let ancestor name = (has_timed name && not (List.mem name timed)) || List.mem name decompose in
  (* Unavailable names: program parameters without a value, unavailable
     tables, and (to a fixpoint) formals that receive an unavailable value.
     A walked gadget's formal that is unavailable at one call is unavailable at
     every call, and its units then reserve what it decides, where the gadget
     as one unit is keyed call by call: an over-approximation of the walked
     cut, which only adds events. *)
  let point_names = List.map fst point in
  let unavailable_params = List.filter (fun p -> not (List.mem p point_names)) qec.params in
  let blocked = Hashtbl.create 64 in
  let formals_of name =
    match Hashtbl.find_opt gadgets name with
    | Some g -> g.gformals
    | None -> fail ("unknown QEC gadget " ^ name)
  in
  (* A name the enclosing gadget binds as a formal is that formal, not the program parameter of the
     same name: it is available unless an unavailable value reaches it (blocked). *)
  let available ?(formals = []) ~scope ~formal_blocked e =
    (not (idx_mentions_tables unknown_tables e))
    && List.for_all
         (fun v ->
           if List.mem v scope then true
           else if formal_blocked v then false
           else if List.mem v formals then true
           else not (List.mem v unavailable_params))
         (Sysc_ir.expr_vars e)
  in
  let rec scan_calls ?(formals = []) ~scope ~formal_blocked changed = function
    | Skip | Stmt _ -> ()
    | Seq (a, b) ->
        scan_calls ~formals ~scope ~formal_blocked changed a;
        scan_calls ~formals ~scope ~formal_blocked changed b
    | Guard (_, b) -> scan_calls ~formals ~scope ~formal_blocked changed b
    | ForRange (v, _, _, b) -> scan_calls ~formals ~scope:(v :: scope) ~formal_blocked changed b
    | Call (n, args) when ancestor n ->
        List.iter2
          (fun f a ->
            match f with
            | FIdx x
              when (not (available ~formals ~scope ~formal_blocked a)) && not (Hashtbl.mem blocked (n, x)) ->
                Hashtbl.replace blocked (n, x) ();
                changed := true
            | _ -> ())
          (formals_of n) args
    | Call _ -> ()
  in
  let fixpoint () =
    let changed = ref true in
    while !changed do
      changed := false;
      scan_calls ~scope:[] ~formal_blocked:(fun _ -> false) changed qec.body;
      Hashtbl.iter
        (fun name (g : gadget) ->
          if ancestor name then
            scan_calls ~formals:(formal_names g.gformals) ~scope:[]
              ~formal_blocked:(fun x -> Hashtbl.mem blocked (name, x))
              changed g.gbody)
        gadgets
    done
  in
  fixpoint ();
  (* Formals whose value decides timing or data identity, to a fixpoint
     through call arguments. *)
  let relevant = Hashtbl.create 64 in
  let is_relevant g x = Hashtbl.mem relevant (g, x) in
  let rec arg_flows g = function
    | Skip | Stmt _ -> false
    | Seq (a, b) ->
        let x = arg_flows g a in
        arg_flows g b || x
    | ForRange (_, _, _, b) | Guard (_, b) -> arg_flows g b
    | Call (n, args) ->
        let changed = ref false in
        (match Hashtbl.find_opt gadgets n with
        | Some callee ->
            List.iter2
              (fun f a ->
                match f with
                | FIdx y when is_relevant n y ->
                    List.iter
                      (fun v ->
                        if not (is_relevant g v) then (
                          Hashtbl.replace relevant (g, v) ();
                          changed := true))
                      (key_vars unknown_tables a)
                | _ -> ())
              callee.gformals args
        | None -> ());
        !changed
  in
  Hashtbl.iter
    (fun name (g : gadget) ->
      List.iter
        (fun v -> Hashtbl.replace relevant (name, v) ())
        (List.concat_map (key_vars unknown_tables) (prog_data_exprs g.gbody)
        @ List.concat_map pow_vars (fst (prog_exprs g.gbody))
        @ List.concat_map (table_vars unknown_tables) (fst (prog_exprs g.gbody))))
    gadgets;
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter (fun name (g : gadget) -> if arg_flows name g.gbody then changed := true) gadgets
  done;
  (* Formals that place source cells, to a fixpoint through call arguments. *)
  let placing = Hashtbl.create 64 and rigid = Hashtbl.create 64 in
  let places g x = Hashtbl.mem placing (g, x) and is_rigid g x = Hashtbl.mem rigid (g, x) in
  let mark t g changed v =
    if not (Hashtbl.mem t (g, v)) then (
      Hashtbl.replace t (g, v) ();
      changed := true)
  in
  let rec cell_flows g = function
    | Skip | Stmt _ -> false
    | Seq (a, b) ->
        let x = cell_flows g a in
        cell_flows g b || x
    | ForRange (_, _, _, b) | Guard (_, b) -> cell_flows g b
    | Call (n, args) ->
        let changed = ref false in
        (match Hashtbl.find_opt gadgets n with
        | Some callee ->
            List.iter2
              (fun f a ->
                match f with
                | FIdx y when places n y ->
                    List.iter (mark placing g changed) (Sysc_ir.expr_vars a);
                    List.iter (mark rigid g changed)
                      (if is_rigid n y then Sysc_ir.expr_vars a else rigid_vars a)
                | _ -> ())
              callee.gformals args
        | None -> ());
        !changed
  in
  Hashtbl.iter
    (fun name (g : gadget) ->
      let cells = prog_cell_exprs g.gbody in
      List.iter (fun v -> Hashtbl.replace placing (name, v) ()) (List.concat_map Sysc_ir.expr_vars cells);
      List.iter (fun v -> Hashtbl.replace rigid (name, v) ()) (List.concat_map rigid_vars cells))
    gadgets;
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter (fun name (g : gadget) -> if cell_flows name g.gbody then changed := true) gadgets
  done;
  let relative x = String.starts_with ~prefix:"rv_" x && x <> "rv_database" in
  let base = Event_index.Known (Event_index.rebased relative_base) in
  let cell j = Event_index.Known (Event_index.placed j relative_base) in
  let natural name = function
    | Some n -> n
    | None -> fail ("an input of " ^ name ^ " is unavailable or beyond the machine integers")
  in
  let as_guard cs =
    List.map (fun (c : Walk_costs.charge) -> if c.tag = id_tag then { c with tag = guard_tag } else c) cs
  in
  let segments = Hashtbl.create 64 and unit_names = ref SS.empty in
  let rec convert ~owner ~scope p =
    let formal_blocked x = Hashtbl.mem blocked (owner, x) in
    let avail e =
      available
        ~formals:(match Hashtbl.find_opt gadgets owner with Some g -> formal_names g.gformals | None -> [])
        ~scope ~formal_blocked e
    in
    let rec items acc = function Seq (a, b) -> items (items acc a) b | Skip -> acc | p -> p :: acc in
    (* With [loop_runs] (`walk loop-runs`) a loop whose body makes no call joins
       the run around it, as the PPM planner's runs include loops: a lookup leaf's
       frame updates over the target register are then one unit, not one per bit.
       The run's extraction walks the loop's trips itself, a trip count from an
       unavailable table reserved at its largest value. *)
    let loose = function
      | Stmt _ -> true
      | ForRange (_, _, _, b) when loop_runs -> SS.is_empty (callees SS.empty b)
      | Guard (_, b) ->
          SS.is_empty (callees SS.empty b)
          && (loop_runs
             || not
                  (let rec loops = function
                     | ForRange _ -> true
                     | Seq (a, b) -> loops a || loops b
                     | Guard (_, b) -> loops b
                     | _ -> false
                   in
                   loops b))
      | _ -> false
    in
    let segment ?(guard = false) run =
      let body = List.fold_left (fun a s -> if a = Skip then s else Seq (a, s)) Skip run in
      let exprs, binders = prog_exprs body in
      let vars =
        List.sort_uniq compare (List.concat_map Sysc_ir.expr_vars exprs)
        |> List.filter (fun v -> not (List.mem v binders))
      in
      let data =
        List.concat_map (key_vars unknown_tables) (prog_data_exprs body)
        @ List.concat_map pow_vars exprs
        @ List.concat_map (table_vars unknown_tables) exprs
      in
      (* A program parameter the run names, not shadowed by a formal or a loop
         variable, takes its input value (it names one record either way). *)
      let formals = if owner = "program" then [] else formal_names (formals_of owner) in
      let constant v =
        (not (relative v)) && List.mem v point_names && (not (List.mem v formals)) && not (List.mem v scope)
      in
      let cell_exprs = prog_cell_exprs body in
      let cells = List.concat_map Sysc_ir.expr_vars cell_exprs
      and stiff = List.concat_map rigid_vars cell_exprs in
      let keyed v =
        ((not (relative v)) && (List.mem v data || constant v))
        || List.mem v stiff
        || (List.mem owner fixed_cells && List.mem v cells)
      in
      let known = List.filter (fun v -> keyed v && avail (Gexpr.Var v)) vars
      and hidden = List.filter (fun v -> keyed v && not (avail (Gexpr.Var v))) vars
      and placed = List.filter (fun v -> (not (keyed v)) && List.mem v cells) vars
      and rebased = List.filter (fun v -> (not (keyed v)) && not (List.mem v cells)) vars in
      let id = Hashtbl.length segments + 1 in
      let name = Printf.sprintf "%s#%d" owner id in
      Hashtbl.add segments id ();
      (* A run without binders is the same unit on other blocks wherever its
         expressions agree up to one move of its data blocks: its key is the
         value of every other expression and of the data blocks relative to the
         lowest (Unit_forms.relabel). The textbook transform's controlled
         rotations are then extracted once per distance, not once per pair. *)
      let stmts = prog_stmts body in
      let blocks = List.concat_map stmt_block_exprs stmts in
      let others = List.filter (fun e -> not (List.memq e blocks)) exprs in
      let movable = binders = [] && blocks <> [] && extracts_own_merges stmts in
      Computed_placed
        ( List.map (fun v -> Gexpr.Var v) known,
          List.map (fun v -> Gexpr.Var v) placed,
          fun values placement ->
            let bindings =
              List.map2 (fun v n -> (v, Event_index.Known (Event_index.const (natural name n)))) known values
              @ List.map (fun v -> (v, Event_index.Hidden)) hidden
              @ List.mapi (fun j v -> (v, cell j)) placed
              @ List.map (fun v -> (v, base)) rebased
            in
            let relocation =
              if not movable then None
              else
                try
                  let slot e = Event_index.known_or_hidden ~arrays ~unknown:unknown_tables bindings e in
                  let bs =
                    List.map
                      (fun e ->
                        match slot e with Event_index.Known v when not v.origin -> v.base | _ -> raise Exit)
                      blocks
                  in
                  let low = List.fold_left min max_int bs in
                  Some ((List.map (fun b -> b - low) bs, List.map slot others), low)
                with Exit | Gexpr.Refused _ | Event_index.Withheld _ -> None
            in
            let charges =
              register (Unit_segment id) (List.map snd bindings)
                (Some (name, bindings, body))
                relocation placement
            in
            if guard then as_guard charges else charges )
    in
    let rec go acc run = function
      | [] -> ( match run with [] -> acc | r -> Sequence (acc, segment (List.rev r)))
      | x :: rest when loose x -> go acc (x :: run) rest
      | x :: rest ->
          let acc = match run with [] -> acc | r -> Sequence (acc, segment (List.rev r)) in
          go (Sequence (acc, structural x)) [] rest
    and structural = function
      (* A trip count read from an unavailable table, at most one: the trip is
         reserved as taken, as the walker does for the program body. *)
      | ForRange (v, (Gexpr.Lit 0 as lo), hi, b)
        when idx_mentions_tables unknown_tables hi
             && match Sysc_box.upper [] hi with Some u -> u <= 1 | None -> false ->
          ignore lo;
          Envelope
            ( Zero,
              Loop
                ( v,
                  Gexpr.Lit 0,
                  Gexpr.Lit (Option.get (Sysc_box.upper [] hi)),
                  par_name v,
                  convert ~owner ~scope:(v :: scope) b ) )
      | ForRange (v, lo, hi, b) -> Loop (v, norm lo, norm hi, par_name v, convert ~owner ~scope:(v :: scope) b)
      | Guard (sels, b) ->
          Envelope (segment ~guard:true [ Guard (sels, Stmt (Frame [])) ], convert ~owner ~scope b)
      | Call (n, args) when ancestor n -> Invoke (n, args)
      | Call (n, args) ->
          unit_names := SS.add n !unit_names;
          let formals = formals_of n in
          let pairs = List.combine formals args in
          let keyed = function
            | FIdx y ->
                ((not (relative y)) && is_relevant n y)
                || is_rigid n y
                || (List.mem n fixed_cells && places n y)
            | FFam _ -> false
          in
          let placed = function FIdx y -> places n y | FFam _ -> false in
          (* The call is keyed by the variables of its keyed arguments, and
             evaluates them itself: an argument beyond the machine integers
             (an all-ones mask of 2,048 bits) is an unavailable input, whose
             bits are reserved as taken. *)
          let vars =
            List.concat_map (fun (f, a) -> if keyed f && avail a then Sysc_ir.expr_vars a else []) pairs
            |> List.sort_uniq compare
          in
          let placements =
            List.filter_map (fun (f, a) -> if (not (keyed f)) && placed f then Some a else None) pairs
          in
          Computed_placed
            ( List.map (fun v -> Gexpr.Var v) vars,
              placements,
              fun values placement ->
                let env =
                  List.map2 (fun v x -> (v, Event_index.Known (Event_index.const (natural n x)))) vars values
                in
                let next = ref 0 in
                let slots =
                  List.map
                    (fun (f, a) ->
                      match f with
                      | FFam _ -> Event_index.Hidden
                      | FIdx _ when keyed f && avail a -> (
                          match Event_index.symbolic ~arrays ~unknown:unknown_tables env a with
                          | v -> Event_index.Known (Event_index.const v.base)
                          | exception Gexpr.Refused m when Event_index.beyond_machine m -> Event_index.Hidden)
                      | FIdx _ when keyed f -> Event_index.Hidden
                      | FIdx _ when placed f ->
                          let j = !next in
                          incr next;
                          cell j
                      | FIdx _ -> base)
                    pairs
                in
                register (Unit_gadget n) slots None None placement )
      | _ -> fail "unexpected QEC structural node"
    in
    go Zero [] (List.rev (items [] p))
  in
  let decls = Hashtbl.create 64 in
  Hashtbl.iter
    (fun name (g : gadget) ->
      if ancestor name then
        add_decl decls name (formal_names g.gformals) (convert ~owner:name ~scope:[] g.gbody))
    gadgets;
  let root = convert ~owner:"program" ~scope:[] qec.body in
  let profile : profile =
    {
      name = "QEC program units";
      prices = [ (id_tag, Q.zero); (guard_tag, Q.zero); ("qec_toffoli_requests", Q.zero) ];
      ppm_leaf = (fun _ -> fail "QEC plan has no PPM leaves");
      qec_leaf = (fun _ _ _ -> fail "QEC plan charges only its units");
    }
  in
  let interpreted =
    Layer_walk.run ~capture_plan:true ~share_calls:shared_calls ~trip_limit:200000000 ~unknown_tables
      ~no_relocate ~point ~arrays ~profile decls root
  in
  let plan = match interpreted.plan with Some p -> p | None -> fail "QEC plan missing" in
  { plan; unit_gadgets = SS.elements !unit_names; interpreted }

(* kind, code, phase and rounds of a QEC gate name `kind:CODE[/PHASE]:ROUNDS`. *)
let gate_parts gate =
  match String.split_on_char ':' gate with
  | [ kind; cp; r ] ->
      let code, phase =
        match String.index_opt cp '/' with
        | Some i -> (String.sub cp 0 i, Some (String.sub cp (i + 1) (String.length cp - i - 1)))
        | None -> (cp, None)
      in
      (kind, code, phase, int_of_string r)
  | [ kind; r ] -> (kind, "Surface", None, try int_of_string r with _ -> 0)
  | _ -> (gate, "Surface", None, 0)
