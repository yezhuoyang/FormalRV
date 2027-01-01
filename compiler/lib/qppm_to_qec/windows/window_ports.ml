(* Rewriting a window: what may move, readers cut at a round, and ports hoisted out of a loop. *)

open Gexpr
open Integers
open Qec_ast
open Window_affine
open Window_operands
open Window_groups
open Window_shapes
open Window_plan

(* every selector read of a unit with its enclosing loops (innermost first) *)
let rec reads_in binders (p : prog) : (band * (string * idx * idx) list) list =
  match p with
  | Stmt s ->
      let selectors =
        match s with
        | CondFrame (ss, _) | CondMerge (ss, _, _) -> ss
        | StoreSrc (_, _, s) -> [ s ]
        | ParityRec (_, _, _, ss, _) -> ss
        | _ -> []
      in
      let selectors = selectors @ List.filter_map (fun f -> f.lsel) (Qec_operand_families.factors s) in
      let binders = match s with ParityRec (v, n, _, _, _) -> (v, Lit 0, n) :: binders | _ -> binders in
      List.map (fun b -> (b, binders)) (List.concat_map sel_bands selectors)
  | Seq (a, b) -> reads_in binders a @ reads_in binders b
  | ForRange (u, l, h, b) -> reads_in ((u, l, h) :: binders) b
  | Guard (ss, b) -> List.map (fun x -> (x, binders)) (List.concat_map sel_bands ss) @ reads_in binders b
  | _ -> []

(* a read is the moved outcome band (in a loop over the same trips), or outside the merge's record space: in the
   same pitch cells at offsets disjoint from the merge's (cell u holds [P u, P u + P), so two bands of different
   cells never meet), or before the first and after the last of the merge's bands *)
let read_ok (mv : moved) ((b : band), binders) =
  (* `commuting-groups`: a loop inside the one the band is indexed by does not change the band (a frame of a
     family's members, in a loop over them, reads its trip's outcome) *)
  let rec indexing = function
    | (u, _, _) :: rest when not (mentions u b.lo || mentions u b.hi) -> indexing rest
    | bs -> bs
  in
  let binders = if !(Optional_passes.commuting_groups.cell) then indexing binders else binders in
  let range_of l h = match (lit l, lit h) with Some a, Some b -> Some (a, b) | _ -> None in
  let template =
    match binders with
    | (u, l, h) :: _ when lit l = Some mv.lo && lit h = Some mv.hi ->
        affine ~range:(mv.lo, mv.hi) u b.lo = Some (mv.pitch, mv.out)
        && affine ~range:(mv.lo, mv.hi) u b.hi = Some (mv.pitch, mv.out + 2)
    | _ -> false
  in
  (* the read and the merge's records in cells of one alignment (both fit in [m0, m0 + P)), at disjoint offsets *)
  let other_offsets =
    match binders with
    | (u, l0, h0) :: _ -> (
        match range_of l0 h0 with
        | None -> false
        | Some r -> (
            match (affine ~range:r u b.lo, affine ~range:r u b.hi) with
            | Some (p, l), Some (p', h) ->
                p = mv.pitch && p' = mv.pitch && l <= h
                && max h mv.mh - min l mv.ml <= p
                && (h <= mv.ml || l >= mv.mh)
            | _ -> false))
    | [] -> false
  in
  template || other_offsets
  ||
  let ib = List.map (fun (u, l, h) -> (u, (l, h))) binders in
  match (Code_layout.interval ib b.lo, Code_layout.interval ib (fold_ (Sub (b.hi, Lit 1)))) with
  | Some (x, _), Some (_, y) -> y < (mv.pitch * mv.lo) + mv.ml || x >= (mv.pitch * (mv.hi - 1)) + mv.mh
  | _ -> false

(* Phase 2: the rewrite *)

(* the tail cursor of a unit: physical ancilla, syndrome and record bits, LogicalAncilla blocks *)
type cursor = { mutable phys : int; mutable syn : int; mutable recs : int; mutable logi : int }

let take (c : cursor) which n =
  let at = match which with `P -> c.phys | `S -> c.syn | `R -> c.recs | `L -> c.logi in
  (match which with
  | `P -> c.phys <- at + n
  | `S -> c.syn <- at + n
  | `R -> c.recs <- at + n
  | `L -> c.logi <- at + n);
  { lo = Lit at; hi = Lit (at + n) }

(* Port blocks of a windowed loop: the CCZ blocks a trip allocates, `P v + [l, h)`, are renamed to a band of the
   unit's tail allocated once before the loops, `T + w (v - lo) + [0, w)` (w = h - l), so that a window sees the
   ports of all its trips. Every reference to them in the loop is renamed with them (they are fresh per trip and
   named only by their trip, by independence), so this is a renaming of fresh blocks. *)
let relocate v ~pitch ~l ~h ~lo ~hi ~t0 (e : idx) : idx option =
  match affine ~range:(lo, hi) v e with
  | Some (p, j) when p = pitch && l <= j && j < h ->
      let w = h - l in
      let c = t0 - (w * lo) + (j - l) in
      Some (fold_ (if c >= 0 then Add (Mul (Lit w, Var v), Lit c) else Sub (Mul (Lit w, Var v), Lit (-c))))
  | _ -> None

(* `port-lanes`: an allocation `P v + [l, h)` of several blocks whose blocks the loop names one at a time (the two
   ancillas of a fix-up, each prepared, measured and read by statements of its own) is laid out lane by lane, block
   j of trip v at `T + (j - l) n + (v - lo)` for the n trips: the statements over one lane are then on a band of
   blocks of their own, and a scheduler that reads a loop's blocks as a range sees two lanes apart.  Also a
   renaming of fresh blocks. *)
let relocate_lanes v ~pitch ~l ~h ~lo ~hi ~t0 (e : idx) : idx option =
  match affine ~range:(lo, hi) v e with
  | Some (p, j) when p = pitch && l <= j && j < h ->
      let c = t0 + ((j - l) * (hi - lo)) - lo in
      Some (fold_ (if c >= 0 then Add (Var v, Lit c) else Sub (Var v, Lit (-c))))
  | _ -> None

(* every band of LogicalAncilla blocks that a statement of the groups names inside the allocation is one block (a
   magic state on several blocks is a band of them, and its blocks stay side by side) *)
let rec blockwise v lo hi ~pitch ~l ~h (p : prog) : bool =
  let one (b : band) =
    match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
    | Some (q, j), Some (q', j') -> (not (q = pitch && l <= j && j < h)) || (q' = q && j' = j + 1)
    | _ -> false
  in
  match p with
  | Stmt (Alloc (ALogical, b) | Magic (_, _, Some b) | PrepState (_, PFresh b)) -> one b
  | Seq (a, b) -> blockwise v lo hi ~pitch ~l ~h a && blockwise v lo hi ~pitch ~l ~h b
  | Guard (_, b) | ForRange (_, _, _, b) -> blockwise v lo hi ~pitch ~l ~h b
  | _ -> true

let rec map_lanc (f : idx -> idx option) (p : prog) : prog =
  let fac (x : lfactor) =
    if x.lfam = "LogicalAncilla" then match f x.patch with Some e -> { x with patch = e } | None -> x else x
  in
  let band (b : band) =
    match f b.lo with Some lo' -> { lo = lo'; hi = fold_ (Add (lo', Sub (b.hi, b.lo))) } | None -> b
  in
  let t = List.map fac in
  let st (s : stmt) : stmt =
    match s with
    | Alloc (ALogical, b) -> Alloc (ALogical, band b)
    | Magic (k, n, Some b) -> Magic (k, n, Some (band b))
    | PrepState (ps, PFresh b) -> PrepState (ps, PFresh (band b))
    | PrepState (ps, PLogical x) -> PrepState (ps, PLogical (fac x))
    | MergeOp (x, m) -> MergeOp (t x, m)
    | Extract (r, Some e) -> Extract (r, Some { e with eparents = Option.map t e.eparents })
    | Split (Some sp) -> Split (Some { sp with yields = t sp.yields })
    | Frame x -> Frame (t x)
    | CondFrame (ss, x) -> CondFrame (ss, t x)
    | CondMerge (ss, a, b) -> CondMerge (ss, t a, t b)
    | MeasLogical (x, b) -> MeasLogical (fac x, b)
    | Transversal x -> Transversal { x with tblocks = t x.tblocks }
    | s -> s
  in
  match p with
  | Stmt s -> Stmt (st s)
  | Seq (a, b) -> Seq (map_lanc f a, map_lanc f b)
  | Guard (ss, b) -> Guard (ss, map_lanc f b)
  | ForRange (x, lo, hi, b) -> ForRange (x, lo, hi, map_lanc f b)
  | p -> p

let loop v l h items =
  match seq items with Skip -> Skip | b -> if h <= l then Skip else ForRange (v, Lit l, Lit h, b)

(* a loop over [lo, hi) that reads moved outcome bands: cut at the windows' ends; inside a window, read its bit.
   A read is a moved merge's outcome band when it is that band on the loop's trips, `P u + [out, out + 2)` as an
   affine form over [lo, hi) ([read_ok]'s test): R1 writes `(r - 1)*P + c` in a loop from 1, a truncated
   subtraction that is not the form `P r + (c - P)` at r = 0, and its offset is negative. *)
let cut_reader u lo hi items (moved : moved list) : prog =
  let outcome_of (mv : moved) (b : band) =
    affine ~range:(lo, hi) u b.lo = Some (mv.pitch, mv.out)
    && affine ~range:(lo, hi) u b.hi = Some (mv.pitch, mv.out + 2)
  in
  let reads = List.concat_map prog_reads items in
  let rs = List.filter (fun mv -> mv.lo = lo && mv.hi = hi && List.exists (outcome_of mv) reads) moved in
  if rs = [] then loop u lo hi items
  else
    let cuts =
      List.sort_uniq compare
        (lo :: hi
        :: List.concat_map (fun mv -> List.concat_map (fun (r1, r2, _, _) -> [ r1; r2 + 1 ]) mv.segs) rs)
    in
    let rec segs = function
      | l :: (h :: _ as rest) ->
          let items =
            List.fold_left
              (fun items mv ->
                match List.find_opt (fun (r1, r2, _, _) -> r1 <= l && h - 1 <= r2) mv.segs with
                | Some (r1, _, c0, slope) ->
                    let at = fold_ (Add (c0, Mul (Lit slope, Sub (Var u, Lit r1)))) in
                    let bit = { lo = at; hi = fold_ (Add (at, Lit 1)) } in
                    List.map (rewrite_reads (outcome_of mv) bit mv.depth) items
                | None -> items)
              items rs
          in
          loop u l h items :: segs rest
      | _ -> []
    in
    seq (segs (List.filter (fun c -> c >= lo && c <= hi) cuts))

(* the ports of a planned loop: every group allocating blocks that its two-body windows name (the CCZ state's, and
   with `uniform-fixups` each fix-up's fresh block), renamed into a band of the tail of its own; the plan's groups
   and products are renamed in place, the allocations go before the loops. A two-body product whose port no
   allocation of the loop covers stays serial. *)
let hoist_ports env (cur : cursor) v lo hi (pl : plan) =
  let ports =
    List.filter_map
      (function Some ((pr : product), _, _, _) -> pr.pfac | None -> None)
      (Array.to_list pl.per)
  in
  if ports <> [] then begin
    let form (f : lfactor) = affine ~range:(lo, hi) v f.patch in
    let allocs =
      List.filter_map
        (fun (i, (g : group)) ->
          match g.items with
          | [ Stmt (Alloc (ALogical, b)) ] -> (
              match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
              | Some (p, l), Some (p', h) when p = p' && l < h -> Some (i, p, l, h)
              | _ -> None)
          | _ -> None)
        (List.mapi (fun i g -> (i, g)) (Array.to_list pl.gs))
    in
    let covers (_, p, l, h) = function Some (q, j) -> q = p && l <= j && j < h | None -> false in
    let used = List.filter (fun a -> List.exists (fun f -> covers a (form f)) ports) allocs in
    Array.iteri
      (fun i x ->
        match x with
        | Some ((pr : product), _, _, _) -> (
            match pr.pfac with
            | Some f when not (List.exists (fun a -> covers a (form f)) used) -> pl.per.(i) <- None
            | _ -> ())
        | None -> ())
      pl.per;
    (* `shared-ports`.  An allocation of one block a trip whose block is prepared by one statement, is the port
       of windowed products and is otherwise named only by readouts of its own (products of that one factor)
       becomes labels of shared blocks.  The trips are cut where the data wire of one of those products passes
       into another block: the trips of an interval have their products on the same data blocks, so a window of
       one of those blocks holds the interval's whole block and no other window of its group does; trip r of
       the interval from c is label r - c of the interval's block. *)
    let gs = List.mapi (fun i g -> (i, g)) (Array.to_list pl.gs) in
    let rec names ~pitch ~l (p : prog) : bool =
      match p with
      | Stmt s -> (
          match stmt_info ~wire:(fun _ -> Some (Lit 0)) s with
          | None -> true
          | Some (bands, ops) ->
              List.exists
                (fun (fam, e) -> fam = "LogicalAncilla" && affine ~range:(lo, hi) v e = Some (pitch, l))
                ops
              || List.exists
                   (fun (r, (b : band)) ->
                     r = RLanc
                     &&
                     match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
                     | Some (q, j), Some (q', j') -> q = pitch && q' = pitch && j <= l && l < j'
                     | _ -> true)
                   bands)
      | Seq (a, b) -> names ~pitch ~l a || names ~pitch ~l b
      | Guard (_, b) -> names ~pitch ~l b
      | ForRange _ | Call _ -> true
      | Skip -> false
    in
    let share (ia, pitch, l, h) =
      if (not (!(Optional_passes.shared_ports.cell) && !(Optional_passes.lp_windows.cell))) || h - l <> 1 then
        None
      else begin
        let on (f : lfactor) = form f = Some (pitch, l) in
        let preps =
          List.filter_map
            (fun (i, (g : group)) ->
              match g.items with
              | [ Stmt (PrepState (ps, PFresh b)) ]
                when affine ~range:(lo, hi) v b.lo = Some (pitch, l)
                     && affine ~range:(lo, hi) v b.hi = Some (pitch, l + 1) ->
                  Some (i, ps)
              | _ -> None)
            gs
        in
        let wins =
          List.filter_map
            (fun (i, _) ->
              match pl.per.(i) with
              | Some ((pr : product), _, _, _) when not pr.sread -> (
                  match pr.pfac with Some f when on f && lit f.logical = Some 0 -> Some i | _ -> None)
              | _ -> None)
            gs
        in
        (* a port of a window a trip keeps a block of its own: that window's system has one port label *)
        let a_trip =
          List.exists
            (fun i -> match pl.per.(i) with Some ((pr : product), _, _, _) -> pr.serial | None -> false)
            wins
        in
        let reads =
          List.filter_map
            (fun (i, _) ->
              match pl.per.(i) with
              | Some ((pr : product), _, _, _) when pr.sread && on pr.dfac -> Some i
              | _ -> None)
            gs
        in
        match preps with
        | [ (jp, ps) ]
          when wins <> [] && (not a_trip)
               && not
                    (List.exists
                       (fun (i, (g : group)) ->
                         i <> ia && i <> jp
                         && (not (List.mem i wins))
                         && (not (List.mem i reads))
                         && List.exists (names ~pitch ~l) g.items)
                       gs) ->
            let k = env.wires in
            let wires =
              List.filter_map
                (fun i ->
                  match pl.per.(i) with Some (_, _, _, (mv : moved)) -> Some (mv.a, mv.b) | None -> None)
                wins
            in
            let cut r =
              List.exists (fun (a, b) -> floor_div (b + (a * r)) k <> floor_div (b + (a * (r - 1))) k) wires
            in
            let cuts =
              Array.of_list
                ((lo :: List.filter cut (List.init (max 0 (hi - lo - 1)) (fun i -> lo + 1 + i))) @ [ hi ])
            in
            let n = Array.length cuts - 1 in
            let labels =
              match env.port_code with
              | Some pc -> if pc.name = env.code.name then env.orbits.nfree * env.orbits.ell else pc.k
              | None -> 0
            in
            if List.exists (fun i -> cuts.(i + 1) - cuts.(i) > labels) (List.init n Fun.id) then None
            else Some (ia, jp, ps, wins, reads, { cuts; sblocks = take cur `L n })
        | _ -> None
      end
    in
    let shared = List.filter_map share used in
    let used =
      List.filter (fun (ia, _, _, _) -> not (List.exists (fun (ia', _, _, _, _, _) -> ia' = ia) shared)) used
    in
    List.iter
      (fun (ia, jp, _, wins, reads, sh) ->
        pl.gs.(ia) <- { items = []; merge = None };
        pl.gs.(jp) <- { items = []; merge = None };
        List.iter
          (fun i ->
            match pl.per.(i) with
            | Some ((pr : product), m, r, mv) -> pl.per.(i) <- Some ({ pr with shared = Some sh }, m, r, mv)
            | None -> ())
          (wins @ reads))
      shared;
    (* the shared blocks: allocated together, prepared block by block (a preparation names one block) *)
    let pre =
      List.concat_map
        (fun (ia, _, ps, _, _, (sh : shared)) ->
          let w = Printf.sprintf "%s_s%d" v ia in
          let at = fold_ (Add (sh.sblocks.lo, Var w)) in
          [
            Stmt (Alloc (ALogical, sh.sblocks));
            ForRange
              ( w,
                Lit 0,
                Lit (Array.length sh.cuts - 1),
                Stmt (PrepState (ps, PFresh { lo = at; hi = fold_ (Add (at, Lit 1)) })) );
          ])
        shared
    in
    if used <> [] then begin
      let moved =
        List.map
          (fun (ia, pitch, l, h) ->
            let tail = take cur `L ((h - l) * (hi - lo)) in
            let lanes =
              !(Optional_passes.port_lanes.cell)
              && h - l > 1
              && List.for_all
                   (fun (i, (g : group)) -> i = ia || List.for_all (blockwise v lo hi ~pitch ~l ~h) g.items)
                   (List.mapi (fun i g -> (i, g)) (Array.to_list pl.gs))
            in
            ( ia,
              tail,
              (if lanes then relocate_lanes else relocate)
                v ~pitch ~l ~h ~lo ~hi
                ~t0:(Option.get (lit tail.lo)) ))
          used
      in
      let f e = List.find_map (fun (_, _, g) -> g e) moved in
      pl.gs <-
        Array.mapi
          (fun i (g : group) ->
            if List.exists (fun (ia, _, _) -> ia = i) moved then { items = []; merge = None }
            else { g with items = List.map (map_lanc f) g.items })
          pl.gs;
      Array.iteri
        (fun i x ->
          match x with
          | Some ((pr : product), m, r, mv) when pr.shared = None ->
              pl.per.(i) <-
                Some
                  ( {
                      pr with
                      pfac =
                        Option.map
                          (fun (x : lfactor) -> { x with patch = Option.value ~default:x.patch (f x.patch) })
                          pr.pfac;
                    },
                    m,
                    r,
                    mv )
          | _ -> ())
        pl.per;
      pl.pre <- List.map (fun (_, tail, _) -> Stmt (Alloc (ALogical, tail))) moved
    end;
    pl.pre <- pl.pre @ pre
  end;
  (* a readout whose block stays a block of its own stays a merge *)
  Array.iteri
    (fun i x ->
      match x with
      | Some ((pr : product), _, _, _) when pr.sread && pr.shared = None -> pl.per.(i) <- None
      | _ -> ())
    pl.per
