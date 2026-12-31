(* Surgery windows, the bands and the operands of a statement, and substitution in a body. *)

open Gexpr
open Qec_ast
open Qec_shift
open Window_affine

(* Statements: bands, operands, substitution *)

type reg = RAnc | RSyn | RC | RLanc

(* the record bands a selector reads (the moved outcome bands are records); [sel_reads]: every band it reads, with
   its register *)
let rec sel_bands = function SelBits (CRec, b, _) -> [ b ] | SelNot s -> sel_bands s | _ -> []

let rec sel_reads = function
  | SelBits (CRec, b, _) -> [ (RC, b) ]
  | SelBits (CSyn, b, _) -> [ (RSyn, b) ]
  | SelNot s -> sel_reads s
  | SelSrc _ | SelSeam -> []

let rec sel_known = function SelBits _ | SelSrc _ -> true | SelNot s -> sel_known s | SelSeam -> false

(* the bands a statement writes, allocates or reads, and the operands it acts on (family, address: a data wire,
   a LogicalAncilla block); None for a statement this pass does not know *)
let stmt_info ~(wire : lfactor -> idx option) (s : stmt) : ((reg * band) list * (string * idx) list) option =
  (* a factor under a record selector (`lsel`) is known when its selector is (`masked-fixups` writes them; the
     selector's bands are read, [with_]); under any other selector the statement is unknown *)
  let fac (f : lfactor) =
    match (f.lsel, f.lfam) with
    | Some sel, _ when not (sel_known sel) -> None
    | _, "LogicalAncilla" -> Some (f.lfam, f.patch)
    | _ -> Option.map (fun w -> (f.lfam, w)) (wire f)
  in
  let facs t =
    let l = List.map fac t in
    if List.mem None l then None else Some (List.filter_map Fun.id l)
  in
  let selected t =
    List.concat_map (fun (f : lfactor) -> match f.lsel with Some sel -> sel_reads sel | None -> []) t
  in
  (* a LogicalAncilla block a statement acts on is also a one-block band of its register, so that it is held to
     the cell of the trip that allocates or prepares it (else a later group could act on a block an earlier trip's
     group has not prepared yet, once the loop is split) *)
  let with_ bands ops =
    Option.map
      (fun o ->
        ( bands
          @ List.filter_map
              (fun (fam, e) ->
                if fam = "LogicalAncilla" then Some (RLanc, { lo = e; hi = fold_ (Add (e, Lit 1)) }) else None)
              o,
          o ))
      ops
  in
  match s with
  | Alloc (APhys, b) | PrepPlus b -> Some ([ (RAnc, b) ], [])
  | Alloc (ALogical, b) -> Some ([ (RLanc, b) ], [])
  | MergeOp (t, Some m) when m.mfan = None ->
      with_ ([ (RAnc, m.manc); (RAnc, m.mcheck_anc); (RC, m.mout) ] @ selected t) (facs t)
  | Extract (_, Some e) when e.erange = None ->
      with_
        ((match e.eanc with Some b -> [ (RAnc, b) ] | None -> []) @ [ (RSyn, e.edst) ])
        (match e.eparents with Some t -> facs t | None -> Some [])
  | Decode (_, Some (CSyn, b)) -> Some ([ (RSyn, b) ], [])
  | Decode (_, Some (CRec, b)) -> Some ([ (RC, b) ], [])
  | Split (Some sp) -> with_ (selected sp.yields) (facs sp.yields)
  | Magic (_, _, Some b) -> Some ([ (RLanc, b) ], [])
  | PrepState (_, PFresh b) -> Some ([ (RLanc, b) ], [])
  | PrepState (_, PLogical f) -> with_ [] (facs [ f ])
  | Frame t -> with_ [] (facs t)
  | CondFrame (ss, t) when List.for_all sel_known ss -> with_ (List.concat_map sel_reads ss) (facs t)
  | CondMerge (ss, a, b) when List.for_all sel_known ss -> with_ (List.concat_map sel_reads ss) (facs (a @ b))
  | MeasLogical (f, b) -> with_ [ (RC, b) ] (facs [ f ])
  (* a store into the source register reads its selector and writes one cell: an operand, so that two trips never
     write one cell *)
  | StoreSrc (r, i, sel) when sel_known sel ->
      Some (sel_reads sel, [ ("source:" ^ Qppm_ast.creg_pretty r, i) ])
  (* a record parity over source cells writes its band and reads no record: a statement of its trip *)
  | ParityRec (_, _, _, ss, b) when List.for_all (function SelSrc _ -> true | _ -> false) ss ->
      Some ([ (RC, b) ], [])
  | _ -> None

let rec prog_reads (p : prog) : band list =
  match p with
  | Stmt (CondFrame (ss, _)) | Stmt (CondMerge (ss, _, _)) -> List.concat_map sel_bands ss
  | Stmt (StoreSrc (_, _, s)) -> sel_bands s
  | Stmt (MergeOp (t, _)) ->
      List.concat_map (fun (f : lfactor) -> match f.lsel with Some sel -> sel_bands sel | None -> []) t
  | Stmt (Split (Some sp)) ->
      List.concat_map
        (fun (f : lfactor) -> match f.lsel with Some sel -> sel_bands sel | None -> [])
        sp.yields
  | Seq (a, b) -> prog_reads a @ prog_reads b
  | ForRange (_, _, _, b) -> prog_reads b
  | Guard (ss, b) -> List.concat_map sel_bands ss @ prog_reads b
  | _ -> []

let same_band (a : band) (b : band) = same a.lo b.lo && same a.hi b.hi

(* [old]: the bands to rewrite *)
let rec rewrite_sel (old : band -> bool) next depth s =
  match s with
  | SelBits (CRec, b, _) when old b -> SelBits (CRec, next, depth)
  | SelNot t -> SelNot (rewrite_sel old next depth t)
  | s -> s

let rec rewrite_reads (old : band -> bool) next depth (p : prog) : prog =
  match p with
  | Stmt s ->
      let selectors = List.map (rewrite_sel old next depth) in
      let s =
        match s with
        | CondFrame (ss, t) -> CondFrame (selectors ss, t)
        | StoreSrc (r, i, s) -> StoreSrc (r, i, rewrite_sel old next depth s)
        | CondMerge (ss, a, b) -> CondMerge (selectors ss, a, b)
        | ParityRec (v, n, m, ss, b) -> ParityRec (v, n, m, selectors ss, b)
        | s -> s
      in
      Stmt (map_factor_sels selectors s)
  | Seq (a, b) -> Seq (rewrite_reads old next depth a, rewrite_reads old next depth b)
  | ForRange (x, l, h, b) -> ForRange (x, l, h, rewrite_reads old next depth b)
  | Guard (ss, b) -> Guard (List.map (rewrite_sel old next depth) ss, rewrite_reads old next depth b)
  | p -> p

let rec flatten (p : prog) : prog list =
  match p with Seq (a, b) -> flatten a @ flatten b | Skip -> [] | p -> [ p ]

let seq items =
  match List.filter (fun p -> p <> Skip) items with
  | [] -> Skip
  | x :: rest -> List.fold_left (fun a b -> Seq (a, b)) x rest

(* substitution of index variables in a unit body; a statement this pass does not know raises [Unsupported] *)
exception Unsupported

(* `masked-fixups`: a window's product would be under a selector that is not one record bit (the outcome of a merge
   that stays serial is its last two record bits) *)
exception Unselectable

let sb env (b : band) = { lo = fold_ (subst_idx env b.lo); hi = fold_ (subst_idx env b.hi) }
let si env e = fold_ (subst_idx env e)

let rec ssel env = function
  | SelBits (r, b, d) -> SelBits (r, sb env b, d)
  | SelNot s -> SelNot (ssel env s)
  | SelSrc (r, i) -> SelSrc (r, si env i)
  | SelSeam -> SelSeam

let sfac env (f : lfactor) =
  { f with patch = si env f.patch; logical = si env f.logical; lsel = Option.map (ssel env) f.lsel }

let sstmt env (s : stmt) : stmt =
  let t = List.map (sfac env) in
  match s with
  | Alloc (r, b) -> Alloc (r, sb env b)
  | PrepPlus b -> PrepPlus (sb env b)
  | MergeOp (x, m) ->
      MergeOp
        ( t x,
          Option.map
            (fun (m : merged_blk) ->
              if m.mfan <> None then raise Unsupported;
              { m with manc = sb env m.manc; mcheck_anc = sb env m.mcheck_anc; mout = sb env m.mout })
            m )
  | Extract (r, e) ->
      Extract
        ( si env r,
          Option.map
            (fun (e : extract_site) ->
              {
                e with
                eblk = { e.eblk with blk = si env e.eblk.blk; log = si env e.eblk.log };
                edst = sb env e.edst;
                eanc = Option.map (sb env) e.eanc;
                eparents = Option.map t e.eparents;
                erange = Option.map (fun (f, b) -> (f, sb env b)) e.erange;
              })
            e )
  | Split sp -> Split (Option.map (fun (x : split_site) -> { x with yields = t x.yields }) sp)
  | Decode (r, x) -> Decode (si env r, Option.map (fun (c, b) -> (c, sb env b)) x)
  | Magic (k, n, b) -> Magic (k, si env n, Option.map (sb env) b)
  | PrepState (p, PFresh b) -> PrepState (p, PFresh (sb env b))
  | PrepState (p, PLogical f) -> PrepState (p, PLogical (sfac env f))
  | Frame x -> Frame (t x)
  | CondFrame (ss, x) -> CondFrame (List.map (ssel env) ss, t x)
  | CondMerge (ss, a, b) -> CondMerge (List.map (ssel env) ss, t a, t b)
  | MeasLogical (f, b) -> MeasLogical (sfac env f, sb env b)
  | StoreSrc (r, i, sel) -> StoreSrc (r, si env i, ssel env sel)
  | Transversal x -> Transversal { x with tblocks = t x.tblocks }
  | ParityRec (v, n, m, ss, b) ->
      let env' = List.remove_assoc v env in
      ParityRec (v, si env n, si env' m, List.map (ssel env') ss, sb env b)
  | _ -> raise Unsupported

let rec sprog env (p : prog) : prog =
  match p with
  | Skip -> Skip
  | Stmt s -> Stmt (sstmt env s)
  | Seq (a, b) -> Seq (sprog env a, sprog env b)
  | ForRange (v, lo, hi, b) -> ForRange (v, si env lo, si env hi, sprog (List.remove_assoc v env) b)
  | Guard (ss, b) -> Guard (List.map (ssel env) ss, sprog env b)
  | Call (n, args) -> Call (n, List.map (si env) args)
