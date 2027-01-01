(* `defer-frames` (.qec -> .qec, optional): the Pauli frame updates of a loop's trips move to a loop of their own,
   right after it, over the same range.

     for v < n:  B(v)                 for v < n:  B(v) without its frames
                                      for v < n:  B(v)'s frames, with the loops and guards around them

   A frame update is a Pauli on its blocks.  Moving trip v's frame after trips v+1 .. n-1 is the identity when every
   later operation on those blocks commutes with it: a Pauli product (merge, split, measurement, rotation axis, frame)
   whose factor on the block has the same letter, or an operation on another block.  Nothing in the loop may prepare,
   or apply a transversal gate to, a block a frame names, unless that statement comes before the frame in its own
   trip and the block is a different one in every other trip (the block index strictly increases with v, with no
   inner loop of the frame around it).  The frames' records (and those of the guards around them) are read later, so
   no trip may write them again: each record band read and each band the loop writes in that register are a*v + b
   with the same literal stride a, and all of them lie in one window of width a.  A loop with a call, a seam or
   source-cell selector, or an operation this pass does not know, is left as it is.

   Gidney2025's lookup entry (`lookupPP`): its frames wait for the decode of the entry's merges, and they held the
   word's targets for the decoder's latency, so the next entry, whose merge needs the same targets, waited for them;
   deferred, the targets are free when the merge ends.  Not proved in Lean. *)
open Qec_ast
open Gexpr

let enabled () = !(Optional_passes.defer_frames.cell)
let rec flatten = function Seq (a, b) -> flatten a @ flatten b | Skip -> [] | p -> [ p ]
let rebuild = function [] -> Skip | x :: r -> List.fold_left (fun a b -> Seq (a, b)) x r

(* what a statement does to logical blocks: Pauli factors it applies or measures, blocks it may change in any way
   (a `prepare`, a transversal gate), nothing, or something this pass does not read *)
type effect_ = Paulis of lfactor list | Any of lfactor list | Nothing | Unknown

let fan_factors (m : merged_blk option) = match m with Some { mfan = Some f; _ } -> [ f.ffactor ] | _ -> []

let effect_of (s : stmt) : effect_ =
  match s with
  | Alloc _ | PrepPlus _ | Request _ | Release | Decode _ | Magic _ | Extract _ | ExtractSurgery _
  | ParityRec _ ->
      Nothing
  | MergeOp (t, m) -> Paulis (t @ fan_factors m)
  | MergeBatch (ts, m) -> Paulis (List.concat ts @ fan_factors m)
  | CondMerge (_, a, b) -> Paulis (a @ b)
  | Split (Some sp) -> Paulis sp.yields
  | Split None -> Unknown
  | Surgery s -> Paulis (List.concat (surgery_products ~products:s.products ~pfam:s.pfam))
  | SplitSurgery (ps, pf, _, _) ->
      Paulis (List.concat ps @ match pf with Some (_, _, _, t) -> t | None -> [])
  | Frame t | CondFrame (_, t) -> Paulis t
  | MeasLogical (f, _) -> Paulis [ f ]
  | PpmRot r -> Paulis r.raxis
  | PrepState (_, PLogical f) -> Any [ f ]
  | PrepState (_, (PFresh _ | PFreshOf _)) -> Nothing
  | Transversal t -> Any t.tblocks
  (* a member of the family is not a factor of this unit's frame: every frame stays where it is *)
  | TransversalFan _ -> Unknown
  | CatMeasure c -> Paulis (List.concat c.cmproducts)
  (* a run-time Clifford frame changes what a Pauli on its block is: no frame moves past it *)
  | CliffordFrame c -> Any c.cfaxis
  | StoreSrc _ -> Unknown

(* the record bands a statement writes, by register *)
let writes (s : stmt) : (creg * band) list =
  match s with
  | MeasLogical (_, b) -> [ (CRec, b) ]
  | ParityRec (_, _, _, _, b) -> [ (CRec, b) ]
  | SplitSurgery (_, _, _, b) -> [ (CRec, b) ]
  | Surgery s -> [ (CRec, s.sout) ]
  | CatMeasure c -> [ (CRec, c.cmout) ]
  | MergeOp (_, Some m) | MergeBatch (_, Some m) -> [ (CRec, m.mout) ]
  | Extract (_, Some e) -> [ (CSyn, e.edst) ]
  | ExtractSurgery (_, _, _, b) -> [ (CSyn, b) ]
  | Decode (_, Some cb) -> [ cb ]
  | _ -> []

let rec sel_bands (s : csel) : (creg * band) list option =
  match s with SelBits (r, b, _) -> Some [ (r, b) ] | SelNot s -> sel_bands s | SelSeam | SelSrc _ -> None

let sels_bands (l : csel list) : (creg * band) list option =
  List.fold_left
    (fun acc s -> match (acc, sel_bands s) with Some a, Some b -> Some (a @ b) | _ -> None)
    (Some []) l

let frame_parts = function
  | Stmt (Frame t) -> Some ([], t)
  | Stmt (CondFrame (sels, t)) -> Some (sels, t)
  | _ -> None

(* the leaves of a body in program order, each with the guards around it and the inner loops around it (a number
   per loop, and whether it runs at most one trip) *)
type leaf = {
  st : prog;
  guards : csel list;
  loops : (int * bool) list;
  binders : (string * idx * idx) list;
  pos : int;
}

let leaves (body : prog) : leaf list =
  let n = ref 0 and ids = ref 0 in
  let rec go guards loops binders acc = function
    | Skip -> acc
    | Seq (a, b) -> go guards loops binders (go guards loops binders acc a) b
    | ForRange (w, lo, hi, b) ->
        incr ids;
        go guards ((!ids, Sysc_ir.at_most_one lo hi) :: loops) ((w, lo, hi) :: binders) acc b
    | Guard (sels, b) -> go (guards @ sels) loops binders acc b
    | p ->
        incr n;
        { st = p; guards; loops; binders; pos = !n } :: acc
  in
  List.rev (go [] [] [] [] body)

(* [l] runs before [fr] in every trip of the loops around both: it comes first, and every inner loop around both
   runs at most one trip *)
let before (l : leaf) (fr : leaf) =
  l.pos < fr.pos && List.for_all (fun (id, one) -> one || not (List.mem_assoc id fr.loops)) l.loops

let minus (ta, ca) (tb, cb) =
  let names = List.sort_uniq compare (List.map fst ta @ List.map fst tb) in
  let coeff t x = Option.value ~default:0 (List.assoc_opt x t) in
  ( List.filter_map
      (fun x ->
        let k = coeff ta x - coeff tb x in
        if k = 0 then None else Some (x, k))
      names,
    ca - cb )

(* x - base as a (possibly negative) literal, over their linear forms (Exact_forms.exact) *)
let offset base x =
  match minus (Exact_forms.exact (fold x)) (Exact_forms.exact (fold base)) with [], k -> Some k | _ -> None

let same a b = offset a b = Some 0
let next v e = fold (subst_idx [ (v, Add (Var v, Lit 1)) ] e)

(* e(v) differs from e(v') for v <> v': strictly increasing in v *)
let increasing v e = match offset e (next v e) with Some k -> k > 0 | None -> false

(* every band, as a*v + b with one literal stride a > 0, inside one window of width a *)
let trip_private v (bands : band list) : bool =
  match bands with
  | [] -> true
  | b0 :: _ -> (
      let stride b = match offset b.lo (next v b.lo) with Some a when a > 0 -> Some a | _ -> None in
      match stride b0 with
      | None -> false
      | Some a ->
          List.for_all (fun b -> stride b = Some a && stride { lo = b.hi; hi = b.hi } = Some a) bands
          &&
          let offs = List.map (fun b -> (offset b0.lo b.lo, offset b0.lo b.hi)) bands in
          List.for_all (fun (x, y) -> x <> None && y <> None) offs
          &&
          let lo = List.fold_left (fun m (x, _) -> min m (Option.get x)) max_int offs
          and hi = List.fold_left (fun m (_, y) -> max m (Option.get y)) min_int offs in
          hi - lo <= a)

let commute (p : Qppm_ast.pkind) (q : Qppm_ast.pkind) = p = q

(* the least and greatest value of a linear form over binders with literal ranges; [None] when another name has a
   nonzero coefficient or a range is not literal *)
let extent (ranges : (string * idx * idx) list) ((terms, c) : (string * int) list * int) : (int * int) option
    =
  List.fold_left
    (fun acc (x, k) ->
      match acc with
      | None -> None
      | Some (lo, hi) -> (
          if k = 0 then acc
          else
            match
              Option.map
                (fun (_, lo, hi) -> (fold lo, fold hi))
                (List.find_opt (fun (w, _, _) -> w = x) ranges)
            with
            | Some (Lit a, Lit b) when b > a ->
                let p = k * a and q = k * (b - 1) in
                Some (lo + min p q, hi + max p q)
            | _ -> None))
    (Some (c, c))
    terms

(* factor [g] of a leaf in any trip names another block than factor [f] of the frame in any trip: their patches differ
   over every value of the loops around them, the outer binder [v] renamed apart for the other trip *)
let apart (v, vlo, vhi) (fr : leaf) (f : lfactor) (l : leaf) (extra : (string * idx * idx) list) (g : lfactor)
    : bool =
  f.lfam <> g.lfam
  ||
  let rename = List.map (fun (w, lo, hi) -> (w, w ^ "'", lo, hi)) (((v, vlo, vhi) :: l.binders) @ extra) in
  let ranges = ((v, vlo, vhi) :: fr.binders) @ List.map (fun (_, w', lo, hi) -> (w', lo, hi)) rename in
  let gpatch = fold (subst_idx (List.map (fun (w, w', _, _) -> (w, Var w')) rename) g.patch) in
  match extent ranges (minus (Exact_forms.exact gpatch) (Exact_forms.exact f.patch)) with
  | Some (lo, hi) -> lo > 0 || hi < 0
  | None -> false

(* can frame [fr] (a leaf of the body) move after the loop over [v]? *)
let movable (v, vlo, vhi) (all : leaf list) (fr : leaf) : bool =
  match frame_parts fr.st with
  | None -> false
  | Some (sels, t) -> (
      let reads = sels_bands (fr.guards @ sels) in
      (* a LogicalAncilla block may be allocated, prepared or delivered again by a later trip *)
      let blocks_ok =
        List.for_all
          (fun (f : lfactor) ->
            f.lsel = None
            && f.lfam <> areg_pretty ALogical
            && List.for_all
                 (fun (l : leaf) ->
                   if l.pos = fr.pos then true
                   else
                     match l.st with
                     | Stmt s -> (
                         (* a family merge's member factor ranges over its binder *)
                         let extra =
                           match s with
                           | MergeOp (_, Some { mfan = Some fn; _ })
                           | MergeBatch (_, Some { mfan = Some fn; _ }) ->
                               [ (fn.fbinder, fn.flo, fn.fhi) ]
                           | _ -> []
                         in
                         let conflict (g : lfactor) ~pauli =
                           (not (apart (v, vlo, vhi) fr f l extra g))
                           && ((not pauli) || not (commute f.lkind g.lkind))
                         in
                         let ok_when_conflicting (g : lfactor) =
                           (* before the frame in its own trip, and another block in every other trip *)
                           before l fr && same f.patch g.patch && increasing v f.patch
                         in
                         match effect_of s with
                         | Nothing -> true
                         | Unknown -> false
                         | Paulis gs ->
                             List.for_all
                               (fun g -> (not (conflict g ~pauli:true)) || ok_when_conflicting g)
                               gs
                         | Any gs ->
                             List.for_all
                               (fun g -> (not (conflict g ~pauli:false)) || ok_when_conflicting g)
                               gs)
                     | _ -> false)
                 all)
          t
      in
      blocks_ok
      &&
      match reads with
      | None -> false
      | Some rs ->
          List.for_all
            (fun (reg, b) ->
              let written_by (l : leaf) =
                match l.st with
                | Stmt s -> List.filter_map (fun (r, w) -> if r = reg then Some w else None) (writes s)
                | _ -> []
              in
              let written = List.concat_map written_by all in
              (* nothing after the frame in its own trip (or in an inner loop, whose trips repeat) writes what it reads *)
              let apart (w : band) =
                match (offset b.lo w.lo, offset b.lo w.hi, offset b.lo b.hi) with
                | Some wl, Some wh, Some bh -> wh <= 0 || wl >= bh
                | _ -> false
              in
              List.for_all (fun (l : leaf) -> before l fr || List.for_all apart (written_by l)) all
              && trip_private v (b :: written))
            rs)

(* the body without the moved frames, and the frames with the loops and guards around them *)
let rec split_body (moved : prog -> bool) (p : prog) : prog * prog * bool =
  match p with
  | Skip -> (Skip, Skip, false)
  | Seq _ ->
      let parts = List.map (split_body moved) (flatten p) in
      ( rebuild (List.filter (fun x -> x <> Skip) (List.map (fun (a, _, _) -> a) parts)),
        rebuild (List.filter (fun x -> x <> Skip) (List.map (fun (_, b, _) -> b) parts)),
        List.exists (fun (_, _, m) -> m) parts )
  | ForRange (w, lo, hi, b) ->
      let keep, tail, m = split_body moved b in
      (* a loop emptied by the move goes; the tail keeps every loop (a presence and its complement, so the tail's
         arms keep the body's shape) *)
      ((if m && keep = Skip then Skip else ForRange (w, lo, hi, keep)), ForRange (w, lo, hi, tail), m)
  | Guard (sels, b) ->
      let keep, tail, m = split_body moved b in
      ( (if m && keep = Skip then Skip else Guard (sels, keep)),
        (if tail = Skip then Skip else Guard (sels, tail)),
        m )
  | x -> if moved x then (Skip, x, true) else (x, Skip, false)

let has_call p = Qec_ast.has_call p

(* one loop: [None] when nothing moves *)
let defer_loop (v : string) (lo : idx) (hi : idx) (body : prog) : (prog * prog) option =
  if has_call body then None
  else
    let all = leaves body in
    let movers = List.filter (movable (v, lo, hi) all) all in
    if movers = [] then None
    else
      let set = List.map (fun l -> l.st) movers in
      (* a leaf is identified by physical equality: two equal frame statements are moved together or not at all *)
      let moved x = List.exists (fun y -> y == x) set in
      let keep, tail, _ = split_body moved body in
      (* a loop of frame updates alone gains nothing: nothing else waits for them *)
      if keep = Skip then None else Some (ForRange (v, lo, hi, keep), ForRange (v, lo, hi, tail))

let count = ref 0

let rec rewrite (p : prog) : prog =
  match p with
  | Skip | Stmt _ | Call _ -> p
  | Seq (a, b) -> Seq (rewrite a, rewrite b)
  | Guard (s, b) -> Guard (s, rewrite b)
  | ForRange (v, lo, hi, b) -> (
      let b = rewrite b in
      match defer_loop v lo hi b with
      | Some (main, tail) ->
          incr count;
          Seq (main, tail)
      | None -> ForRange (v, lo, hi, b))

(* the file, and the number of loops whose frames moved *)
let apply (f : qec_file) : qec_file * int =
  count := 0;
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = rewrite g.gbody }) f.gadgets in
  let body = rewrite f.body in
  ({ f with gadgets; body }, !count)
