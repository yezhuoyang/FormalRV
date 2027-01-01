(* Surgery windows, the rewrite: windows in place of trips, and the readers of their records. *)

open Gexpr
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

(* the windows of one product group, with serial loops before, between and after; bands from the tail. A completed
   window (`window-completion`) lists every product in label order over its orbits (so that its system depends on
   the orbits only, and is generated once for all windows over them); a completing label d gets a dummy product with
   a fresh port in |+> (|0> for an X port), read out after the window in the other basis by one surgery of its block,
   and the data's Pauli frame on that readout (the product then the readout is the identity up to that frame:
   test/qppm_to_qec/uniform_fixups.ml). Trip r's record is bit pos0 + slope (r - r1) of the window's.

   `window-runs` (with `lp-windows`), a run of blocks as one loop. Trip r is on wire b + a r, so with
   g = gcd (a, k) the labels come back every T = k/g trips, q = a/g blocks further on. The windows of q
   consecutive blocks that hold T trips, followed by shifted copies of themselves, are one loop over the copies:
   in copy s a window binds block B + q s, its family runs over v < n with the label a v + l0 (the same literals
   in every copy, since a T = q k) and the port of trip r1 + T s + v, and its bands are pitched in s. The outcome
   bits of the run are laid side by side in trip order, so a reader's bit is affine in its trip over the whole
   run and its loop is not cut inside it. The copies act on different data blocks, ports and bands, so the loop
   is the windows one after another.

   `joint-windows`: [joint] is asked for every window written alone, and what it returns stands for the window. *)
(* a window's statements: its ancilla, the surgery, the extraction's ancilla and rounds, the decodes, the split *)
let window_statements ~rounds ~sys ~wname ~products ~blocks ~fam ~bfam ~sanc ~chk ~syn ~sout ~rd =
  [
    Stmt (Alloc (APhys, sanc));
    Stmt
      (Surgery
         { sys; wname; products; blocks; pfam = fam; bfam; sanc; sout; scommuting = true; sdistinct = true });
    Stmt (Alloc (APhys, chk));
    Stmt (ExtractSurgery (wname, rounds, chk, syn));
    Stmt (Decode (rounds, Some (CSyn, syn)));
    Stmt (Decode (rounds, Some (CRec, sout)));
    Stmt (SplitSurgery (products, fam, wname, rd));
  ]

(* The runs of a moved merge's windows (the comment above): the blocks q and the trips tper of a period, a
   window's first label and shape, and for the window i that starts a run its windows in one copy and the number
   of copies (1, 1: a window written alone). *)
type runs = { q : int; tper : int; label0 : win -> int; shape : win -> shape; run_at : int -> int * int }

let runs_of env (pr : product) (mv : moved) : runs =
  let k = env.wires in
  let ws = Array.of_list mv.ws in
  let nw = Array.length ws in
  let rec gcd x y = if y = 0 then x else gcd y (x mod y) in
  let q = mv.a / gcd mv.a k and tper = k / gcd mv.a k in
  let port = Option.map (fun (p : lfactor) -> (p.lkind, Option.get (lit p.logical))) pr.pfac in
  let label0 (w : win) = mv.b + (mv.a * w.wr1) - (k * w.wblk) in
  let shape (w : win) =
    shape_of env pr.dfac.lkind (List.init (w.wr2 - w.wr1 + 1) (fun t -> label0 w + (mv.a * t))) port
  in
  let run_at i =
    if not (!(Optional_passes.lp_windows.cell) && !(Optional_passes.window_runs.cell)) then (1, 1)
    else
      let rec span m = if i + m < nw && ws.(i + m).wblk < ws.(i).wblk + q then span (m + 1) else m in
      let m = span 1 in
      let whole =
        ws.(i + m - 1).wr2 - ws.(i).wr1 + 1 = tper
        && List.for_all (fun j -> ws.(i + j).wr2 + 1 = ws.(i + j + 1).wr1) (List.init (m - 1) Fun.id)
      in
      let copy c j =
        let x = ws.(i + j) and y = ws.(i + (c * m) + j) in
        y.wblk = x.wblk + (c * q) && y.wr1 = x.wr1 + (c * tper) && y.wr2 = x.wr2 + (c * tper)
      in
      let rec copies c =
        if i + ((c + 1) * m) <= nw && List.for_all (copy c) (List.init m Fun.id) then copies (c + 1) else c
      in
      let plain () =
        List.for_all
          (fun j ->
            let w = ws.(i + j) in
            w.dummies = [] && label0 w >= 0 && not (Hashtbl.mem shape_extras (shape w).sys))
          (List.init m Fun.id)
      in
      if whole && plain () then (m, copies 1) else (1, 1)
  in
  { q; tper; label0; shape; run_at }

(* the windows of a moved merge that are written alone, in trip order *)
let singles_of env (pr : product) (mv : moved) : win list =
  let ws = Array.of_list mv.ws and rs = runs_of env pr mv in
  let rec go i =
    if i >= Array.length ws then []
    else
      let m, copies = rs.run_at i in
      if copies >= 2 then go (i + (m * copies)) else ws.(i) :: go (i + 1)
  in
  go 0

let emit ?(joint : win -> prog option = fun _ -> None) ?(joined = false) ?(moved : moved list = []) env
    (cur : cursor) v lo hi (g : group) ((pr : product), (_ : merged_blk), rounds, (mv : moved)) : prog =
  let k = env.wires in
  let nrounds = Option.get (lit rounds) in
  let statements = window_statements ~rounds in
  (* `trip-outcomes`: one band for the outcome bits of the group's windows, trip r at bit r - lo, when every trip
     is in a window, a window's outcomes are its trips' alone (no completing product, no residual row) and none
     is joined with a window of another loop ([joined]: a joint window's outcomes are one band of its own) *)
  let outs_band =
    if
      !(Optional_passes.trip_outcomes.cell)
      && !(Optional_passes.lp_windows.cell) && (not joined) && (not pr.sread)
      && List.fold_left (fun acc (w : win) -> acc + w.wr2 - w.wr1 + 1) 0 mv.ws = hi - lo
      && List.for_all (fun (w : win) -> w.dummies = []) mv.ws
      && (pr.shared <> None
         ||
         let rs = runs_of env pr mv in
         List.for_all (fun (w : win) -> not (Hashtbl.mem shape_extras (rs.shape w).sys)) mv.ws)
    then Some (take cur `R (hi - lo))
    else None
  in
  let ws_ = Array.of_list mv.ws in
  (* the outcome band of the trips r1 .. r2 *)
  let outcomes r1 r2 extra =
    match outs_band with
    | Some o when extra = 0 ->
        { lo = fold_ (Add (o.lo, Lit (r1 - lo))); hi = fold_ (Add (o.lo, Lit (r2 + 1 - lo))) }
    | _ -> take cur `R (r2 - r1 + 1 + extra)
  in
  (* `masked-fixups`: the selector of a trip's product.  Where the selector is the outcome of a merge of this
     loop that a window measures, it is that window's bit: [sel_over r1 r2] for the trips r1 .. r2 when one
     window or run holds them all (a function of the trip, for a family), [sel_at r] for one trip. *)
  let leg =
    match pr.mask with
    | Some (SelBits (CRec, b, _)) ->
        List.find_opt
          (fun (m : moved) ->
            m.lo = lo && m.hi = hi && m != mv
            && affine ~range:(lo, hi) v b.lo = Some (m.pitch, m.out)
            && affine ~range:(lo, hi) v b.hi = Some (m.pitch, m.out + 2))
          moved
    | _ -> None
  in
  let bit (m : moved) (s1, _, base, slope) e =
    let at = fold_ (Add (base, Mul (Lit slope, Sub (e, Lit s1)))) in
    SelBits (CRec, { lo = at; hi = fold_ (Add (at, Lit 1)) }, m.depth)
  in
  (* a selector that no window's bit stands for must be one record bit itself (the staged compiler takes one) *)
  let one_bit sel =
    (match sel with
    | SelBits (CRec, b, _)
      when match (affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi) with
           | Some (p, l), Some (p', h) -> p = p' && h = l + 1
           | _ -> false ->
        ()
    | SelSrc _ -> ()
    | _ -> raise Unselectable);
    sel
  in
  let sel_over r1 r2 : (idx -> csel) option =
    match (pr.mask, leg) with
    | None, _ -> None
    | Some sel, None ->
        let sel = one_bit sel in
        Some (fun e -> ssel [ (v, e) ] sel)
    | Some _, Some m ->
        Option.map (fun seg -> bit m seg) (List.find_opt (fun (s1, s2, _, _) -> s1 <= r1 && r2 <= s2) m.segs)
  in
  let sel_at r : csel option =
    match (pr.mask, leg) with
    | None, _ -> None
    | Some sel, None -> Some (ssel [ (v, Lit r) ] (one_bit sel))
    | Some sel, Some m -> (
        match List.find_opt (fun (s1, s2, _, _) -> s1 <= r && r <= s2) m.segs with
        | Some seg -> Some (bit m seg (Lit r))
        | None -> Some (ssel [ (v, Lit r) ] (one_bit sel)))
  in
  (* `shared-ports`: the window of a data block whose products' ports are labels of shared blocks: its trips'
     products listed, each with its data label and its port's block and label; the port blocks of the window are
     those of its trips' intervals *)
  let shared_one (sh : shared) (w : win) : prog =
    let r1 = w.wr1 and r2 = w.wr2 in
    let n = r2 - r1 + 1 in
    let p =
      match pr.pfac with
      | Some p -> p
      | None -> failwith "surgery-windows: a shared port of a product without a port"
    in
    let ivs = List.sort_uniq compare (List.init n (fun i -> interval_of sh (r1 + i))) in
    let slot r =
      let iv = interval_of sh r in
      let rec at j = function
        | x :: rest -> if x = iv then j else at (j + 1) rest
        | [] -> failwith "surgery-windows: an interval of no slot"
      in
      at 0 ivs
    in
    let dlabel r = mv.b + (mv.a * r) - (k * w.wblk) and plabel r = r - sh.cuts.(interval_of sh r) in
    let shp =
      ports_shape env
        (List.init n (fun i ->
             let r = r1 + i in
             (pr.dfac.lkind, dlabel r, (slot r, (p.lkind, plabel r)))))
    in
    if Hashtbl.mem shape_extras shp.sys then
      failwith "surgery-windows: a window on shared port blocks that also measures residual rows";
    env.count <- env.count + 1;
    env.windows <- env.windows + 1;
    if not (List.mem shp.sys env.used) then env.used <- env.used @ [ shp.sys ];
    let wname = Printf.sprintf "%s_%d" shp.sys env.count in
    let sanc = take cur `P shp.anc in
    let chk = take cur `P shp.rows in
    let syn = take cur `S (nrounds * shp.rows) in
    let sout = outcomes r1 r2 0 in
    let rd = take cur `R shp.anc in
    mv.segs <- (r1, r2, sout.lo, 1) :: mv.segs;
    let products =
      List.init n (fun i ->
          let r = r1 + i in
          [
            { pr.dfac with patch = Lit w.wblk; logical = Lit (dlabel r); bound_depth = 0; lsel = sel_at r };
            {
              p with
              patch = shared_block sh (interval_of sh r);
              logical = Lit (plabel r);
              bound_depth = 0;
              lsel = sel_at r;
            };
          ])
    in
    let blocks = (env.data, Lit w.wblk) :: List.map (fun iv -> ("LogicalAncilla", shared_block sh iv)) ivs in
    env.log <-
      Printf.sprintf
        "window %s: %d products of block %d, trips %d .. %d, their ports labels of %d shared blocks" wname n
        w.wblk r1 r2 (List.length ivs)
      :: env.log;
    seq (statements ~sys:shp.sys ~wname ~products ~blocks ~fam:None ~bfam:None ~sanc ~chk ~syn ~sout ~rd)
  in
  (* `shared-ports`: the readouts of the labels of each shared block as one window on it, a family over the
     interval's trips; the outcome bits of all the blocks side by side in trip order, so a reader's bit is affine
     in its trip over the whole loop *)
  let shared_readout (sh : shared) : prog =
    let outs = take cur `R (hi - lo) in
    mv.segs <- [ (lo, hi - 1, outs.lo, 1) ];
    let nint = Array.length sh.cuts - 1 in
    let len i = sh.cuts.(i + 1) - sh.cuts.(i) in
    (* The window of each interval, written alone: the staged compiler places the statements of a unit as soon
       as their blocks are free, so the readouts of different blocks run together.  As the trips of loops over
       stretches of repeating blocks they run together too (with `parity-hulls`) in a quarter fewer statements,
       but a layer of 120 Toffolis then takes 445.8 ms instead of 435.3 ms. *)
    seq
      (List.init nint (fun iv ->
           let n = len iv in
           let shp = readout_shape env pr.dfac.lkind n in
           env.count <- env.count + 1;
           env.windows <- env.windows + 1;
           if not (List.mem shp.sys env.used) then env.used <- env.used @ [ shp.sys ];
           let wname = Printf.sprintf "%s_%d" shp.sys env.count in
           let sanc = take cur `P shp.anc in
           let chk = take cur `P shp.rows in
           let syn = take cur `S (nrounds * shp.rows) in
           let c0 = sh.cuts.(iv) in
           let sout =
             { lo = fold_ (Add (outs.lo, Lit (c0 - lo))); hi = fold_ (Add (outs.lo, Lit (c0 + n - lo))) }
           in
           let rd = take cur `R shp.anc in
           let blk = shared_block sh iv in
           let w = v ^ "_l" in
           let fac = { pr.dfac with patch = blk; logical = Var w; bound_depth = 0; lsel = None } in
           env.log <-
             Printf.sprintf "window %s: the readouts of %d labels of a shared block, trips %d .. %d" wname n
               c0
               (c0 + n - 1)
             :: env.log;
           seq
             (statements ~sys:shp.sys ~wname ~products:[]
                ~blocks:[ ("LogicalAncilla", blk) ]
                ~fam:(Some (w, Lit 0, Lit n, [ fac ]))
                ~bfam:None ~sanc ~chk ~syn ~sout ~rd)))
  in
  (* `shared-ports` with `window-runs`: the windows of [ks] of a run's copies as one period, when the intervals
     of every such period are the same ones at the same trips of it: each window lists its products as when
     written alone, its data block and its port blocks moved from period to period by one step *)
  let shared_run (sh : shared) i m sc ks ~tper ~q : prog =
    let sv = "rv_run_" ^ v in
    let t = ks * tper and qq = ks * q in
    let r0 = ws_.(i).wr1 in
    let p =
      match pr.pfac with
      | Some p -> p
      | None -> failwith "surgery-windows: a shared port of a product without a port"
    in
    let d = interval_of sh (r0 + t) - interval_of sh r0 in
    let over = sel_over r0 (r0 + (sc * t) - 1) in
    let members =
      List.init (m * ks) (fun j ->
          let w = ws_.(i + j) in
          let n = w.wr2 - w.wr1 + 1 in
          let ivs = List.sort_uniq compare (List.init n (fun x -> interval_of sh (w.wr1 + x))) in
          let slot r =
            let iv = interval_of sh r in
            let rec at j = function
              | x :: rest -> if x = iv then j else at (j + 1) rest
              | [] -> failwith "surgery-windows: an interval of no slot"
            in
            at 0 ivs
          in
          let dlabel r = mv.b + (mv.a * r) - (k * w.wblk) and plabel r = r - sh.cuts.(interval_of sh r) in
          let shp =
            ports_shape env
              (List.init n (fun x ->
                   let r = w.wr1 + x in
                   (pr.dfac.lkind, dlabel r, (slot r, (p.lkind, plabel r)))))
          in
          if Hashtbl.mem shape_extras shp.sys then
            failwith "surgery-windows: a window on shared port blocks that also measures residual rows";
          (w, n, ivs, shp, dlabel, plabel))
    in
    let sum f = List.fold_left (fun acc x -> acc + f x) 0 members in
    let pp = sum (fun (_, _, _, (sh : shape), _, _) -> sh.anc + sh.rows)
    and ps = sum (fun (_, _, _, (sh : shape), _, _) -> nrounds * sh.rows)
    and pd = sum (fun (_, _, _, (sh : shape), _, _) -> sh.anc) in
    let phys = take cur `P (sc * pp) and syns = take cur `S (sc * ps) in
    let outs = outcomes r0 (r0 + (sc * t) - 1) 0 in
    let rds = take cur `R (sc * pd) in
    let at (b : band) pitch off width =
      let c = Option.get (lit b.lo) + off in
      {
        lo = fold_ (Add (Mul (Lit pitch, Var sv), Lit c));
        hi = fold_ (Add (Mul (Lit pitch, Var sv), Lit (c + width)));
      }
    in
    let offp = ref 0 and offs = ref 0 and offd = ref 0 in
    let body =
      List.map
        (fun ((w : win), n, ivs, (shp : shape), dlabel, plabel) ->
          env.count <- env.count + 1;
          env.windows <- env.windows + sc;
          if not (List.mem shp.sys env.used) then env.used <- env.used @ [ shp.sys ];
          let wname = Printf.sprintf "%s_%d" shp.sys env.count in
          let sanc = at phys pp !offp shp.anc in
          let chk = at phys pp (!offp + shp.anc) shp.rows in
          let syn = at syns ps !offs (nrounds * shp.rows) in
          let sout = at outs t (w.wr1 - r0) n in
          let rd = at rds pd !offd shp.anc in
          offp := !offp + shp.anc + shp.rows;
          offs := !offs + (nrounds * shp.rows);
          offd := !offd + shp.anc;
          let blk = fold_ (Add (Mul (Lit qq, Var sv), Lit w.wblk)) in
          let port iv = fold_ (Add (Mul (Lit d, Var sv), shared_block sh iv)) in
          let sel r = Option.map (fun f -> f (fold_ (Add (Mul (Lit t, Var sv), Lit r)))) over in
          let products =
            List.init n (fun x ->
                let r = w.wr1 + x in
                [
                  { pr.dfac with patch = blk; logical = Lit (dlabel r); bound_depth = 0; lsel = sel r };
                  {
                    p with
                    patch = port (interval_of sh r);
                    logical = Lit (plabel r);
                    bound_depth = 0;
                    lsel = sel r;
                  };
                ])
          in
          let blocks = (env.data, blk) :: List.map (fun iv -> ("LogicalAncilla", port iv)) ivs in
          env.log <-
            Printf.sprintf
              "window %s: %d products of each of the blocks %d, %d, .. (%d of them), their ports labels of \
               %d shared blocks"
              wname n w.wblk (w.wblk + qq) sc (List.length ivs)
            :: env.log;
          (* a loop over the periods for each window of a period: the staged compiler runs the trips of a loop of
           one window together *)
          ForRange
            ( sv,
              Lit 0,
              Lit sc,
              seq
                (statements ~sys:shp.sys ~wname ~products ~blocks ~fam:None ~bfam:None ~sanc ~chk ~syn ~sout
                   ~rd) ))
        members
    in
    mv.segs <- (r0, r0 + (sc * t) - 1, outs.lo, 1) :: mv.segs;
    seq body
  in
  (* the periods of a run of [copies] copies from window i: the least number of copies a period (at most 8), with
     the number of periods, such that the cuts inside every period are at the same trips of it; none when the
     products are under selectors that are not one form over those trips *)
  let shared_periods (sh : shared) i copies ~tper : (int * int) option =
    let r0 = ws_.(i).wr1 in
    let inside t c =
      List.filter_map
        (fun x -> if x > r0 + (c * t) && x < r0 + ((c + 1) * t) then Some (x - (r0 + (c * t))) else None)
        (Array.to_list sh.cuts)
    in
    let rec try_ ks =
      if ks > 8 || copies / ks < 2 then None
      else
        let t = ks * tper and sc = copies / ks in
        let first = inside t 0 in
        if List.for_all (fun c -> inside t c = first) (List.init sc Fun.id) then begin
          (* the periods from the first that one form of the selectors covers *)
          let rec fit c =
            if c < 2 then None
            else if pr.mask = None || sel_over r0 (r0 + (c * t) - 1) <> None then Some (ks, c)
            else fit (c - 1)
          in
          fit sc
        end
        else try_ (ks + 1)
    in
    try_ 1
  in
  let one (w : win) : prog =
    match pr.shared with
    | Some sh -> shared_one sh w
    | None ->
        let r1 = w.wr1 and r2 = w.wr2 in
        let n = r2 - r1 + 1 and nd = List.length w.dummies in
        let labels = List.init n (fun i -> mv.b + (mv.a * (r1 + i)) - (k * w.wblk)) in
        let order = if nd = 0 then labels else List.sort compare (labels @ w.dummies) in
        (* a completed single-body group measures P_d x Z_N with a fresh port N in |0> (Z_N = +1: the product's outcome) *)
        let port =
          match pr.pfac with
          | Some p -> Some (p.lkind, Option.get (lit p.logical))
          | None -> if nd = 0 then None else Some (Qppm_ast.Z, 0)
        in
        let sh = shape_of env pr.dfac.lkind order port in
        env.count <- env.count + 1;
        env.windows <- env.windows + 1;
        if not (List.mem sh.sys env.used) then env.used <- env.used @ [ sh.sys ];
        let wname = Printf.sprintf "%s_%d" sh.sys env.count in
        (* the dummy ports, and a completed single-body group's real ports: fresh blocks of the tail *)
        let dports = if nd = 0 then None else Some (take cur `L nd) in
        let rports = if nd > 0 && pr.pfac = None then Some (take cur `L n) else None in
        let extras = Option.value ~default:[] (Hashtbl.find_opt shape_extras sh.sys) in
        let sanc = take cur `P sh.anc in
        let chk = take cur `P sh.rows in
        let syn = take cur `S (nrounds * sh.rows) in
        let sout = outcomes r1 r2 (nd + List.length extras) in
        let rd = take cur `R sh.anc in
        mv.segs <- (r1, r2, fold_ (Add (sout.lo, Lit w.pos0)), w.slope) :: mv.segs;
        (* the label a v + b - k B, nonnegative over the window's trips: a monus when b < k B *)
        let d = mv.b - (k * w.wblk) in
        let label =
          if d >= 0 then fold_ (Add (Mul (Lit mv.a, Var v), Lit d))
          else fold_ (Sub (Mul (Lit mv.a, Var v), Lit (-d)))
        in
        let over = sel_over r1 r2 in
        let vsel = Option.map (fun f -> f (Var v)) over in
        let dfac = { pr.dfac with patch = Lit w.wblk; logical = label; bound_depth = 0; lsel = vsel } in
        let target =
          dfac :: (match pr.pfac with Some p -> [ { p with bound_depth = 0; lsel = vsel } ] | None -> [])
        in
        let pletter = match pr.pfac with Some p -> p.lkind | None -> Qppm_ast.Z in
        let dport j =
          {
            lfam = "LogicalAncilla";
            patch = (match dports with Some b -> fold_ (Add (b.lo, Lit j)) | None -> Lit 0);
            logical = Lit 0;
            lkind = pletter;
            bound_depth = 0;
            lsel = None;
          }
        in
        let ddata ?sel l =
          { pr.dfac with patch = Lit w.wblk; logical = Lit l; bound_depth = 0; lsel = sel }
        in
        (* the products and bound blocks: a family over the trips, or (completed) every product listed in label order *)
        let products, blocks, fam, bfam =
          if nd = 0 && extras = [] && (pr.mask = None || over <> None) then
            ( [],
              [ (env.data, Lit w.wblk) ],
              Some (v, Lit r1, Lit (r2 + 1), target),
              Option.map (fun (p : lfactor) -> (v, Lit r1, Lit (r2 + 1), p.lfam, p.patch)) pr.pfac )
          else if nd = 0 then begin
            (* a window that also measures residual rows: every product listed, the trips' in trip order, then one
             product per residual row on the slot's block; their outcome bits follow the trips' and no one reads them.
             Also the window of products under selectors that are not one window's bits: each trip with its own. *)
            let port_at r =
              Option.map
                (fun (p : lfactor) ->
                  {
                    p with
                    patch = fold_ (subst_idx [ (v, Lit r) ] p.patch);
                    bound_depth = 0;
                    lsel = sel_at r;
                  })
                pr.pfac
            in
            let trips =
              List.mapi
                (fun i l -> ddata ?sel:(sel_at (r1 + i)) l :: Option.to_list (port_at (r1 + i)))
                labels
            in
            let residual =
              List.map
                (fun (sl, (lt, s)) ->
                  if sl = 0 then [ { (ddata s) with lkind = lt } ]
                  else
                    match port_at (r1 + sl - 1) with
                    | Some p -> [ { p with logical = Lit s; lkind = lt; lsel = None } ]
                    | None ->
                        failwith "surgery-windows: a residual row on a port slot of a window without ports")
                extras
            in
            ( trips @ residual,
              (env.data, Lit w.wblk)
              ::
              (match pr.pfac with
              | Some _ ->
                  List.init n (fun i ->
                      let p = Option.get (port_at (r1 + i)) in
                      (p.lfam, p.patch))
              | None -> []),
              None,
              None )
          end
          else begin
            let trip_of = Hashtbl.create 64 and dummy_of = Hashtbl.create 64 in
            List.iteri (fun i l -> Hashtbl.replace trip_of l (r1 + i)) labels;
            List.iteri (fun j l -> Hashtbl.replace dummy_of l j) w.dummies;
            let real_port r =
              match (pr.pfac, rports) with
              | Some p, _ ->
                  { p with patch = fold_ (subst_idx [ (v, Lit r) ] p.patch); bound_depth = 0; lsel = None }
              | None, Some b ->
                  {
                    lfam = "LogicalAncilla";
                    patch = fold_ (Add (b.lo, Lit (r - r1)));
                    logical = Lit 0;
                    lkind = Qppm_ast.Z;
                    bound_depth = 0;
                    lsel = None;
                  }
              | None, None -> failwith "surgery-windows: a completed single-body window has no real ports"
            in
            let items =
              List.map
                (fun l ->
                  match Hashtbl.find_opt trip_of l with
                  | Some r -> (ddata l, real_port r)
                  | None -> (ddata l, dport (Hashtbl.find dummy_of l)))
                order
            in
            ( List.map (fun (x, y) -> [ x; y ]) items,
              (env.data, Lit w.wblk) :: List.map (fun (_, (y : lfactor)) -> ("LogicalAncilla", y.patch)) items,
              None,
              None )
          end
        in
        (* a dummy port is prepared in the eigenbasis of the other letter and read out in it *)
        let other = if pletter = Qppm_ast.X then Qppm_ast.Z else Qppm_ast.X in
        let prep, readout =
          match dports with
          | None -> ([], fun () -> [])
          | Some band ->
              let pc =
                match env.port_code with
                | Some pc -> pc
                | None -> failwith "surgery-windows: a dummy port needs the port code"
              in
              let ps = if pletter = Qppm_ast.X then PSZero else PSPlus in
              let fresh_loop (b : band) cnt st =
                [
                  Stmt (Alloc (ALogical, b));
                  ForRange
                    ( v ^ "_d",
                      Lit 0,
                      Lit cnt,
                      Stmt
                        (PrepState
                           ( st,
                             PFresh
                               {
                                 lo = fold_ (Add (b.lo, Var (v ^ "_d")));
                                 hi = fold_ (Add (b.lo, Add (Var (v ^ "_d"), Lit 1)));
                               } )) );
                ]
              in
              ( (fresh_loop band nd ps @ match rports with Some rb -> fresh_loop rb n PSZero | None -> []),
                (* the dummy ports read out by one surgery of each block, in one loop over the band (each surgery's bands
                pitched by its width, after the window's); a destructive readout of one logical is admitted only at k = 1.
                Then each dummy's frame on its data label. *)
                fun () ->
                  let jv = v ^ "_r" in
                  let protocol =
                    Local_plan.measurement_protocol ~code:pc ~commuting:true
                      [ { (dport 0) with lkind = other } ]
                  in
                  let width = Local_plan.measurement_resources protocol in
                  let int e =
                    match lit e with
                    | Some n -> n
                    | None -> failwith "surgery-windows: a dummy readout width is not literal"
                  in
                  let wp = int width.physical and ws = int width.syndrome and wr = int width.records in
                  let at base w = fold_ (Add (Lit base, Mul (Lit w, Var jv))) in
                  let start : Resource_frame.t =
                    {
                      physical = at cur.phys wp;
                      syndrome = at cur.syn ws;
                      records = at cur.recs wr;
                      logical = Lit cur.logi;
                      source = Lit 0;
                    }
                  in
                  let target = [ { (dport 0) with lkind = other; patch = fold_ (Add (band.lo, Var jv)) } ] in
                  let plan =
                    Local_plan.place_measurement ~start ~block_name:(wname ^ "D")
                      ~destination:{ Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M }
                      (Local_plan.measurement_protocol ~code:pc ~commuting:true target)
                  in
                  let r0 = cur.recs and ow = wr in
                  (* a surgery's records are its outcome band *)
                  cur.phys <- cur.phys + (nd * wp);
                  cur.syn <- cur.syn + (nd * ws);
                  cur.recs <- cur.recs + (nd * wr);
                  ForRange (jv, Lit 0, Lit nd, Local_plan.measurement_body plan)
                  :: List.mapi
                       (fun j l ->
                         let hi = r0 + (j * wr) + ow in
                         Stmt
                           (CondFrame
                              ([ SelBits (CRec, { lo = Lit (hi - 2); hi = Lit hi }, mv.depth) ], [ ddata l ])))
                       w.dummies )
        in
        let readouts = readout () in
        env.log <-
          Printf.sprintf "window %s: %d products of block %d, trips %d .. %d%s%s" wname n w.wblk r1 r2
            (if pr.pfac = None then "" else ", each with its port")
            (if nd = 0 then "" else Printf.sprintf ", completed by %d dummy products" nd)
          :: env.log;
        seq
          (prep
          @ statements ~sys:sh.sys ~wname ~products ~blocks ~fam ~bfam ~sanc ~chk ~syn ~sout ~rd
          @ readouts)
  in
  let ws = Array.of_list mv.ws in
  let nw = Array.length ws in
  let { q; tper; label0; shape; run_at } = runs_of env pr mv in
  let run i m copies : prog =
    let sv = "rv_run_" ^ v in
    let r0 = ws.(i).wr1 in
    let members =
      List.init m (fun j ->
          let w = ws.(i + j) in
          (w, w.wr2 - w.wr1 + 1, shape w))
    in
    let sum f = List.fold_left (fun acc x -> acc + f x) 0 members in
    let pp = sum (fun (_, _, sh) -> sh.anc + sh.rows)
    and ps = sum (fun (_, _, sh) -> nrounds * sh.rows)
    and pd = sum (fun (_, _, sh) -> sh.anc) in
    let phys = take cur `P (copies * pp) and syns = take cur `S (copies * ps) in
    let outs = outcomes r0 (r0 + (copies * tper) - 1) 0 in
    let rds = take cur `R (copies * pd) in
    (* a band of copy sv: pitch sv + [base + off, base + off + width) *)
    let at (b : band) pitch off width =
      let c = Option.get (lit b.lo) + off in
      {
        lo = fold_ (Add (Mul (Lit pitch, Var sv), Lit c));
        hi = fold_ (Add (Mul (Lit pitch, Var sv), Lit (c + width)));
      }
    in
    let offp = ref 0 and offs = ref 0 and offd = ref 0 in
    let body =
      List.concat_map
        (fun ((w : win), n, (sh : shape)) ->
          env.count <- env.count + 1;
          env.windows <- env.windows + copies;
          if not (List.mem sh.sys env.used) then env.used <- env.used @ [ sh.sys ];
          let wname = Printf.sprintf "%s_%d" sh.sys env.count in
          let sanc = at phys pp !offp sh.anc in
          let chk = at phys pp (!offp + sh.anc) sh.rows in
          let syn = at syns ps !offs (nrounds * sh.rows) in
          let sout = at outs tper (w.wr1 - r0) n in
          let rd = at rds pd !offd sh.anc in
          offp := !offp + sh.anc + sh.rows;
          offs := !offs + (nrounds * sh.rows);
          offd := !offd + sh.anc;
          let blk = fold_ (Add (Mul (Lit q, Var sv), Lit w.wblk)) in
          (* the selector of the trip w.wr1 + tper sv + v, one form over the run ([pieces] writes a run only then) *)
          let vsel =
            Option.map
              (fun f -> f (fold_ (Add (Add (Var v, Mul (Lit tper, Var sv)), Lit w.wr1))))
              (sel_over r0 (r0 + (copies * tper) - 1))
          in
          let dfac =
            {
              pr.dfac with
              patch = blk;
              logical = fold_ (Add (Mul (Lit mv.a, Var v), Lit (label0 w)));
              bound_depth = 0;
              lsel = vsel;
            }
          in
          (* the port of trip w.wr1 + tper sv + v: its block is affine in the trip *)
          let pfac =
            Option.map
              (fun (p : lfactor) ->
                let pa, pb =
                  match affine ~range:(lo, hi) v p.patch with
                  | Some f -> f
                  | None -> failwith "surgery-windows: a port block is not affine in its trip"
                in
                {
                  p with
                  patch =
                    fold_
                      (Add (Add (Mul (Lit pa, Var v), Mul (Lit (pa * tper), Var sv)), Lit ((pa * w.wr1) + pb)));
                  bound_depth = 0;
                  lsel = vsel;
                })
              pr.pfac
          in
          let fam = Some (v, Lit 0, Lit n, dfac :: Option.to_list pfac) in
          let bfam = Option.map (fun (p : lfactor) -> (v, Lit 0, Lit n, p.lfam, p.patch)) pfac in
          env.log <-
            Printf.sprintf
              "window %s: %d products of each of the blocks %d, %d, .. (%d of them), trips %d + %d j .. %d + \
               %d j%s"
              wname n w.wblk (w.wblk + q) copies w.wr1 tper w.wr2 tper
              (if pr.pfac = None then "" else ", each with its port")
            :: env.log;
          statements ~sys:sh.sys ~wname ~products:[]
            ~blocks:[ (env.data, blk) ]
            ~fam ~bfam ~sanc ~chk ~syn ~sout ~rd)
        members
    in
    mv.segs <- (r0, r0 + (copies * tper) - 1, outs.lo, 1) :: mv.segs;
    ForRange (sv, Lit 0, Lit copies, seq body)
  in
  (* A product on one data wire at every trip, a window a trip: a loop over the trips whose statement is the
     window of that one product with the trip's port, its bands a cell a trip, its outcome bit the trip's.  Under
     selectors the loop is cut where the selector's form changes (the ends of the windows of the merge whose
     outcome it is). *)
  let a_trip () : prog =
    let blk = floor_div mv.b k in
    let label = mv.b - (k * blk) in
    let p =
      match pr.pfac with Some p -> p | None -> failwith "surgery-windows: a window a trip without a port"
    in
    let shp = shape_of env pr.dfac.lkind [ label ] (Some (p.lkind, Option.get (lit p.logical))) in
    if Hashtbl.mem shape_extras shp.sys then
      failwith "surgery-windows: a window a trip that also measures residual rows";
    if not (List.mem shp.sys env.used) then env.used <- env.used @ [ shp.sys ];
    let n = hi - lo in
    let cell = shp.anc + shp.rows in
    let phys = take cur `P (n * cell) and syns = take cur `S (n * nrounds * shp.rows) in
    let outs = take cur `R n and rds = take cur `R (n * shp.anc) in
    mv.segs <- [ (lo, hi - 1, outs.lo, 1) ];
    (* the band of trip v: pitch v + [base + off - pitch lo, ..) *)
    let at (b : band) pitch off width =
      let c = Option.get (lit b.lo) + off - (pitch * lo) in
      let start =
        if c >= 0 then fold_ (Add (Mul (Lit pitch, Var v), Lit c))
        else fold_ (Sub (Mul (Lit pitch, Var v), Lit (-c)))
      in
      { lo = start; hi = fold_ (Add (start, Lit width)) }
    in
    (* the trips in pieces over each of which the selector is one form *)
    let pieces =
      match (pr.mask, leg) with
      | None, _ -> [ (lo, hi - 1, None) ]
      | Some _, None -> [ (lo, hi - 1, sel_over lo (hi - 1)) ]
      | Some _, Some m ->
          let rec go r =
            if r >= hi then []
            else
              match List.find_opt (fun (s1, s2, _, _) -> s1 <= r && r <= s2) m.segs with
              | Some (_, s2, _, _) ->
                  let e = min s2 (hi - 1) in
                  (r, e, sel_over r e) :: go (e + 1)
              | None -> (r, r, Option.map (fun sel -> fun (_ : idx) -> sel) (sel_at r)) :: go (r + 1)
          in
          go lo
    in
    seq
      (List.map
         (fun (r1, r2, f) ->
           env.count <- env.count + 1;
           env.windows <- env.windows + (r2 - r1 + 1);
           let wname = Printf.sprintf "%s_%d" shp.sys env.count in
           let lsel = Option.map (fun f -> f (Var v)) f in
           let dfac = { pr.dfac with patch = Lit blk; logical = Lit label; bound_depth = 0; lsel } in
           let pfac = { p with bound_depth = 0; lsel } in
           env.log <-
             Printf.sprintf
               "window %s: the product of label %d of block %d with its trip's port, a window a trip, trips \
                %d .. %d"
               wname label blk r1 r2
             :: env.log;
           ForRange
             ( v,
               Lit r1,
               Lit (r2 + 1),
               seq
                 (statements ~sys:shp.sys ~wname
                    ~products:[ [ dfac; pfac ] ]
                    ~blocks:[ (env.data, Lit blk); (p.lfam, p.patch) ]
                    ~fam:None ~bfam:None ~sanc:(at phys cell 0 shp.anc) ~chk:(at phys cell shp.anc shp.rows)
                    ~syn:(at syns (nrounds * shp.rows) 0 (nrounds * shp.rows))
                    ~sout:(at outs 1 0 1) ~rd:(at rds shp.anc 0 shp.anc)) ))
         pieces)
  in
  match (pr.sread, pr.shared) with
  | true, Some sh ->
      ignore g;
      shared_readout sh
  | _ when pr.serial -> a_trip ()
  | _ ->
      (* the windows and runs in trip order, with the serial trips before, between and after them *)
      let rec pieces acc i curtrip =
        if i >= nw then List.rev (loop v curtrip hi g.items :: acc)
        else
          let m, copies = run_at i in
          let before = loop v curtrip ws.(i).wr1 g.items in
          (* products under selectors are a run only when one form gives the selector of every trip of the run *)
          let copies =
            if pr.mask = None then copies
            else
              let rec fit c =
                if c < 2 then 1
                else if sel_over ws.(i).wr1 (ws.(i).wr1 + (c * tper) - 1) <> None then c
                else fit (c - 1)
              in
              fit copies
          in
          let periods =
            match pr.shared with
            | Some sh when copies >= 2 ->
                Option.map (fun (ks, sc) -> (sh, ks, sc)) (shared_periods sh i copies ~tper)
            | _ -> None
          in
          (* a window on shared port blocks that is in no such period is written alone *)
          let copies = if pr.shared <> None then 1 else copies in
          match periods with
          | Some (sh, ks, sc) ->
              let r = shared_run sh i m sc ks ~tper ~q in
              pieces (r :: before :: acc) (i + (m * ks * sc)) (ws.(i + (m * ks * sc) - 1).wr2 + 1)
          | None ->
              if copies >= 2 then
                let r = run i m copies in
                pieces (r :: before :: acc) (i + (m * copies)) (ws.(i + (m * copies) - 1).wr2 + 1)
              else
                let w = match joint ws.(i) with Some p -> p | None -> one ws.(i) in
                pieces (w :: before :: acc) (i + 1) (ws.(i).wr2 + 1)
      in
      let out = seq (pieces [] 0 lo) in
      (* `trip-outcomes`: the windows' outcomes are one run of bits over the loop's trips *)
      (match outs_band with Some o -> mv.segs <- [ (lo, hi - 1, o.lo, 1) ] | None -> ());
      out
