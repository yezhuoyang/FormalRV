(* `factory-ancillas` (.qec -> .qec, optional): a fix-up's |+> ancilla is taken from a logical of a magic
   state's block that the teleport has already read in the X basis, instead of a freshly allocated block.

     alloc LogicalAncilla[m, m+3) ; magic |CCZ> -> LogicalAncilla[m, m+3)
     ...
     merge X[LogicalAncilla[p][0]] ... -> c[lo, hi) ; X[..] = split          (the teleport's X readout of p)
     ...
     when s:                                     when s:
       alloc LogicalAncilla[k, k+1)                frame on c[hi-2, hi) Z[LogicalAncilla[p][0]]
       prepare |+> -> LogicalAncilla[k, k+1)       B with LogicalAncilla[k] read as LogicalAncilla[p]
       B

   After the X readout, logical 0 of block p is the X eigenstate of the outcome, c[hi-2, hi) as every lowering
   reads a merge's outcome: |+> on 0 and |-> = Z|+> on 1.  The frame Z on outcome 1 makes it |+>, which is what
   the fresh preparation gave.  Block p is not named between its readout and the fix-up, and is used by one
   fix-up only.  A fix-up that names any logical of its fresh block other than logical 0, or a block of width
   other than one, is left as it is.

   Cain–Xu's Toffoli (CX26 F18): "the fix-ups use up to 3P ancilla logical qubits, taken from factory blocks
   freed after the CCZ teleport".  Without the pass each of its three CNOT fix-ups takes a fresh LP24
   block; with it they take the three blocks of the consumed |CCZ>.  Not proved in Lean.
   Test: compiler/test/qppm_to_qec/factory_ancillas_tests.ml. *)
open Qec_ast
open Gexpr

let enabled () = !(Optional_passes.factory_ancillas.cell)
let rec flatten = function Seq (a, b) -> flatten a @ flatten b | Skip -> [] | p -> [ p ]
let rebuild = function [] -> Skip | x :: r -> List.fold_left (fun a b -> Seq (a, b)) x r
let logical_fam = areg_pretty ALogical
let same (a : idx) (b : idx) = Gexpr.fold a = Gexpr.fold b

(* every factor a statement names, and the blocks a surgery lists *)
let factors (s : stmt) : lfactor list =
  let fan (m : merged_blk option) = match m with Some { mfan = Some f; _ } -> [ f.ffactor ] | _ -> [] in
  match s with
  | MergeOp (t, m) -> t @ fan m
  | MergeBatch (ts, m) -> List.concat ts @ fan m
  | CondMerge (_, a, b) -> a @ b
  | Extract (_, Some e) -> Option.value ~default:[] e.eparents
  | Split (Some sp) -> sp.yields
  | Surgery s -> List.concat (surgery_products ~products:s.products ~pfam:s.pfam)
  | SplitSurgery (ps, pf, _, _) -> ( List.concat ps @ match pf with Some (_, _, _, t) -> t | None -> [])
  | Frame t | CondFrame (_, t) -> t
  | MeasLogical (f, _) -> [ f ]
  | PpmRot r -> r.raxis
  | PrepState (_, PLogical f) -> [ f ]
  | Transversal t -> t.tblocks
  | CatMeasure c -> List.concat c.cmproducts
  | _ -> []

(* does the statement name logical-ancilla block [p], by a factor, a surgery block or a band *)
let names_block (p : idx) (s : stmt) : bool =
  let in_band (b : band) =
    match (Gexpr.fold (Sub (p, b.lo)), Gexpr.fold (Sub (b.hi, p))) with
    | Lit x, Lit y -> x >= 0 && y > 0
    | _ -> true
  in
  List.exists (fun (f : lfactor) -> f.lfam = logical_fam && same f.patch p) (factors s)
  ||
  match s with
  | Surgery s -> List.exists (fun (fam, q) -> fam = logical_fam && same q p) s.blocks || s.bfam <> None
  | Alloc (ALogical, b) | PrepState (_, PFresh b) | Magic (_, _, Some b) -> in_band b
  | StoreSrc _ -> false
  | _ -> false

let rec prog_names_block (p : idx) (q : prog) : bool =
  match q with
  | Skip -> false
  | Stmt s -> names_block p s
  | Seq (a, b) -> prog_names_block p a || prog_names_block p b
  | ForRange (_, _, _, b) | Guard (_, b) -> prog_names_block p b
  (* a callee's blocks sit at its own base, past the caller's *)
  | Call _ -> false

(* the factors of the body that name block [k]: all on logical 0, or [None] *)
let rec uses_of (k : idx) (q : prog) : lfactor list option =
  match q with
  | Skip | Call _ -> Some []
  | Stmt s ->
      let fs = List.filter (fun (f : lfactor) -> f.lfam = logical_fam && same f.patch k) (factors s) in
      let other_names =
        match s with
        | Surgery s -> s.bfam <> None
        | Alloc (ALogical, _) | PrepState (_, PFresh _) | Magic (_, _, Some _) -> names_block k s
        | _ -> false
      in
      if other_names || List.exists (fun (f : lfactor) -> not (same f.logical (Lit 0))) fs then None
      else Some fs
  | Seq (a, b) -> ( match (uses_of k a, uses_of k b) with Some x, Some y -> Some (x @ y) | _ -> None)
  | ForRange (_, _, _, b) | Guard (_, b) -> uses_of k b

(* the body with block [k]'s factors and surgery blocks read as block [p] *)
let rename (k : idx) (p : lfactor) (q : prog) : prog =
  let f (x : lfactor) =
    if x.lfam = logical_fam && same x.patch k then { x with patch = p.patch; bound_depth = p.bound_depth }
    else x
  in
  let t = List.map f in
  let st (s : stmt) : stmt =
    match s with
    | MergeOp (tg, m) ->
        MergeOp
          ( t tg,
            Option.map
              (fun m -> { m with mfan = Option.map (fun fn -> { fn with ffactor = f fn.ffactor }) m.mfan })
              m )
    | MergeBatch (ts, m) -> MergeBatch (List.map t ts, m)
    | CondMerge (l, a, b) -> CondMerge (l, t a, t b)
    | Extract (r, Some e) -> Extract (r, Some { e with eparents = Option.map t e.eparents })
    | Split (Some sp) -> Split (Some { sp with yields = t sp.yields })
    | Surgery s ->
        Surgery
          {
            s with
            products = List.map t s.products;
            blocks =
              List.map
                (fun (fam, q) -> if fam = logical_fam && same q k then (fam, p.patch) else (fam, q))
                s.blocks;
            pfam = Option.map (fun (v, lo, hi, xs) -> (v, lo, hi, t xs)) s.pfam;
          }
    | SplitSurgery (ps, pf, w, b) ->
        SplitSurgery (List.map t ps, Option.map (fun (v, lo, hi, xs) -> (v, lo, hi, t xs)) pf, w, b)
    | Frame tg -> Frame (t tg)
    | CondFrame (l, tg) -> CondFrame (l, t tg)
    | MeasLogical (x, b) -> MeasLogical (f x, b)
    | PpmRot r -> PpmRot { r with raxis = t r.raxis }
    | PrepState (sp, PLogical x) -> PrepState (sp, PLogical (f x))
    | Transversal x -> Transversal { x with tblocks = t x.tblocks }
    | CatMeasure c ->
        CatMeasure
          {
            c with
            cmproducts = List.map t c.cmproducts;
            cmblocks =
              List.map
                (fun (fam, q) -> if fam = logical_fam && same q k then (fam, p.patch) else (fam, q))
                c.cmblocks;
          }
    | x -> x
  in
  let rec go = function
    | Skip -> Skip
    | Stmt s -> Stmt (st s)
    | Seq (a, b) -> Seq (go a, go b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
    | Guard (s, b) -> Guard (s, go b)
    | Call _ as c -> c
  in
  go q

(* the blocks of a magic state's band, when its width is a literal *)
let magic_blocks (b : band) : idx list =
  match Gexpr.fold (Sub (b.hi, b.lo)) with
  | Lit w when w > 0 && w <= 64 -> List.init w (fun j -> Gexpr.fold (Add (b.lo, Lit j)))
  | _ -> []

let count = ref 0

(* one scope: [magic] the blocks a magic state was delivered to, [free] those already read in X, with the
   selector of the outcome *)
let rec scope (items : prog list) : prog list =
  let magic = ref [] and free = ref [] and pending = ref None in
  let forget p = free := List.filter (fun ((f : lfactor), _) -> not (same f.patch p)) !free in
  let touch (q : prog) =
    List.iter (fun ((f : lfactor), _) -> if prog_names_block f.patch q then forget f.patch) !free
  in
  let step (q : prog) : prog =
    match q with
    | Stmt (Magic (_, _, Some b)) ->
        magic := magic_blocks b @ !magic;
        q
    | Stmt (MergeOp ([ f ], Some ({ mfan = None; _ } as m)))
      when f.lfam = logical_fam && f.lkind = Qppm_ast.X && same f.logical (Lit 0)
           && List.exists (same f.patch) !magic ->
        touch q;
        let sel =
          SelBits (CRec, { lo = Gexpr.fold (Sub (m.mout.hi, Lit 2)); hi = m.mout.hi }, f.bound_depth)
        in
        pending := Some (f, sel);
        q
    | Stmt (Split (Some { yields = [ y ]; _ }))
      when match !pending with Some (f, _) -> y.lfam = f.lfam && same y.patch f.patch | None -> false ->
        (match !pending with Some fs -> free := !free @ [ fs ] | None -> ());
        pending := None;
        q
    | Guard (sels, body) -> (
        let body' =
          match flatten body with
          | Stmt (Alloc (ALogical, b)) :: Stmt (PrepState (PSPlus, PFresh b')) :: rest
            when same b.lo b'.lo && same b.hi b'.hi && Gexpr.fold (Sub (b.hi, b.lo)) = Lit 1 -> (
              let rest = rebuild rest in
              touch rest;
              match (!free, uses_of b.lo rest) with
              | (p, sel) :: _, Some _ ->
                  incr count;
                  forget p.patch;
                  Some
                    (Seq (Stmt (CondFrame ([ sel ], [ { p with lkind = Qppm_ast.Z } ])), rename b.lo p rest))
              | _ -> None)
          | _ -> None
        in
        match body' with
        | Some b -> Guard (sels, b)
        | None ->
            touch q;
            Guard (sels, rewrite body))
    | ForRange (v, lo, hi, b) ->
        touch q;
        ForRange (v, lo, hi, rewrite b)
    | q ->
        touch q;
        q
  in
  List.map step items

and rewrite (p : prog) : prog = rebuild (scope (flatten p))

(* the file, and the number of fix-ups that took a freed block *)
let apply (f : qec_file) : qec_file * int =
  count := 0;
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = rewrite g.gbody }) f.gadgets in
  let body = rewrite f.body in
  ({ f with gadgets; body }, !count)
