(* The `surgery-windows` pass (`--opt surgery-windows`, QEC -> QEC after R1; off by default): whole-orbit surgery
   windows, variant A: single products, and two-body products with a port block.

   A loop `for lo <= v < hi` (literal bounds) of R1's output whose body is a sequence of GROUPS (a product group:
   the allocs, the merge, its extraction, decodes and split; or one other statement) is FISSIONED into one loop
   per group when its trips are provably independent:
   - every band of the body, written or read, is `P * v + [l, h)` with 0 <= l <= h <= P, one pitch P per
     register;
   - no two trips act on one operand: every data wire and every LogicalAncilla block the body names is affine in
     v with literal coefficients, and no two forms meet at different trips (a linear Diophantine condition,
     decided by the extended gcd, never by enumerating trips);
   - the body holds only statements whose operands and bands are known here (otherwise the loop is left as it is).
   Trips on disjoint operands and bands commute, so running the groups one after the other is the same program.

   A product group measuring Z or X (Surgery_windows.window_letters) on one data wire `c + a * v` (a dividing the
   code's free-orbit count), alone or with Z, X or Y on one port block `LogicalAncilla[p(v)][l]` (p affine and
   increasing, l literal: the adder's CCZ teleports), is cut, per data block, into the trips whose labels form
   complete whole orbits (Surgery_windows.windows ~complete:true, a contiguous trip range), each measured by one
   window in trip order; the trips before, between and after keep the serial loop. X products were serial until
   2026-10-09 (owner decision A5, lifted: compile as the paper assumes, with parallel ZX layers). A later group that reads the merge's outcome band (its last two record bits) is cut at the same points and
   reads the window's one-bit record instead; a merge whose record band is read in any other way stays serial.

   A window needs more classical records than the serial merges it replaces (each port part reads out its own
   ancilla), so its bands are not placed in the trips' space: they go in a TAIL of the gadget's frame that R1
   reserves (Rules1.tail_reserve). prepare_qec lowers once, asks [plan] for each gadget's tail, lowers again with
   the tails reserved, and calls [apply] with their starts; the program body has no caller, so its windows go
   after its own bands and its header grows.

   Before planning, one-trip loops are replaced by their body (R1 writes `for 0 <= g < 1 - (1 - (1 - (s - 1)))`
   around a level of the carry tree) and `rv_database` is read as 0 when every call passes it through from the
   program's 0; a unit gets these rewrites only when it gets a window. Each window shape is generated once
   (Surgery_generator: a part in symmetric mode from the code's declared `symmetry`, and for two-body products a
   star system of that part and one port part per product); its declarations are added to the file. The pass is
   not trusted: Qec_surgery_certificate checks every window it emits.

   Six further options, each off by default (docs/design/QPPM_TO_QEC_PASSES.md):
   - `commuting-groups`: a loop whose trips share an operand (a table write: every address's product is on the same
     word) is cut between two groups where every statement before the cut commutes with every statement after it
     at any other trip, and the groups whose own trips are independent are planned as above ([commuting_segments]);
   - `port-lanes`: fresh blocks a trip allocates together and names one at a time are laid out lane by lane
     ([relocate_lanes]);
   - `trip-bodies`: consecutive groups that are no window and name no data wire stay the body of one loop;
   - `data-first`: the groups of a trip are put in the order data, off the data, frame updates, each moving only
     past groups it commutes with in its trip ([data_first]);
   - `source-stores`: with `commuting-groups`, a loop that stores an outcome into a source cell of its trip is
     cut as well ([group_touches]);
   - `magic-chunks`: a loop whose trips request more magic states than the stated number of factories is cut into
     consecutive loops of at most that many requests ([magic_chunks]).
   `literal-base` ([literal_base], with or without windows): where the data base address is 0, every statement is
   written without it.

   `--opt merge-windows` (off by default; for a data code without a declared symmetry, where the orbit mode
   refuses): every product group at the top of a unit body is measured by one window of its own, with no orbit
   condition; see the merge-group section below. *)

open Gexpr
open Qec_ast

let enabled () = !(Optional_passes.surgery_windows.cell) || !(Optional_passes.merge_windows.cell)

let cap () = match Option.bind (Sys.getenv_opt "FORMALRV_WINDOW_CAP") int_of_string_opt with Some n -> n | None -> 2048
(* `window-completion`: the fewest real products a completed window takes (FORMALRV_COMPLETION_MIN, default 4) *)
let completion_min () = match Option.bind (Sys.getenv_opt "FORMALRV_COMPLETION_MIN") int_of_string_opt with Some n -> n | None -> 4

let fold_ e = try fold e with Refused _ -> e
let lit e = match fold_ e with Lit n -> Some n | _ -> None
let rec free_vars e = match e with
  | Var v -> [ v ]
  | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) -> free_vars x @ free_vars y
  | _ -> []

(* equal as expressions: structurally after folding, or as the same affine form in each of their variables (R1
   writes `r*4 + 2` where the pass builds `4*r + 2`) *)
let same a b =
  let a = fold_ a and b = fold_ b in
  a = b ||
  (let vars = List.sort_uniq compare (free_vars a @ free_vars b) in
   vars <> [] &&
   (let at env e = lit (subst_idx env e) in
    let pts = [ List.map (fun v -> (v, Lit 0)) vars; List.map (fun v -> (v, Lit 1)) vars ]
              @ List.mapi (fun i _ -> List.mapi (fun j v -> (v, Lit (if i = j then 2 else 0))) vars) vars in
    let rec lin e = match e with
      | Lit _ | Var _ -> true
      | Add (x, y) -> lin x && lin y
      | Mul (Lit _, y) | Mul (y, Lit _) -> lin y
      | _ -> false in
    (* sums of variables times literals only (no monus): two of them equal at 0, at 1 and at each unit point are
       the same function *)
    lin a && lin b && List.for_all (fun env -> at env a <> None && at env a = at env b) pts))

(* an expression affine in v with literal coefficients: (a, b) with e = a * v + b *)
let rec linear v e = match e with
  | _ when not (mentions v e) -> true
  | Var _ -> true
  | Add (x, y) | Sub (x, y) -> linear v x && linear v y
  | Mul (x, y) -> (linear v x && not (mentions v y)) || (linear v y && not (mentions v x))
  | _ -> false

(* With [range] = [lo, hi): affine on the trips of the loop. Every subtraction of the form is truncated, so it is
   affine on [lo, hi) when no subtraction truncates there: its operands, affine themselves, are ordered at both
   ends (their difference is affine, so its least value is at an end). R1 writes `(r - 1)*P` in loops from 1. *)
let affine ~range v e =
  (* `x / m` and `x mod m` (m a literal, x affine in v) where x stays in [q m, q m + m) over the range: q and x - q m
     (the unlookup's `i%2086 + i/2086*2087` over i < 2048) *)
  let lo, hi = range in
  let rec strip x = match x with
    | Div (y, Lit m) | Mod (y, Lit m) when m > 0 && linear v (strip y) && hi > lo ->
        let y = strip y in
        let at t = lit (subst_idx [ (v, Lit t) ] y) in
        (match at lo, at (hi - 1) with
         | Some a, Some b when a >= 0 && b >= 0 && a / m = b / m ->
             let q = a / m in
             (match x with Div _ -> Lit q | _ -> fold_ (Sub (y, Lit (q * m))))
         | _ -> x)
    | Add (a, b) -> Add (strip a, strip b)
    | Sub (a, b) -> Sub (strip a, strip b)
    | Mul (a, b) -> Mul (strip a, strip b)
    | x -> x in
  let e = fold_ (strip (fold_ e)) in
  if not (linear v e) then None
  else match range with
    | (lo, hi) ->
        let at t x = lit (subst_idx [ (v, Lit t) ] x) in
        let rec no_trunc x = match x with
          | Sub (a, b) ->
              no_trunc a && no_trunc b
              && List.for_all (fun t -> match at t a, at t b with Some p, Some q -> p >= q | _ -> false) [ lo; hi - 1 ]
          | Add (a, b) | Mul (a, b) -> no_trunc a && no_trunc b
          | _ -> true in
        if hi <= lo || not (no_trunc e) then None
        else match at lo e, at (if hi - lo >= 2 then lo + 1 else lo) e with
          | Some e0, Some e1 -> let a = if hi - lo >= 2 then e1 - e0 else 0 in Some (a, e0 - a * lo)
          | _ -> None

(* ── two trips on one operand ─────────────────────────────────────────────────────────────────────────── *)

let floor_div a b = let q = a / b and r = a mod b in if r <> 0 && (r < 0) <> (b < 0) then q - 1 else q
let ceil_div a b = - (floor_div (- a) b)
let rec egcd a b = if b = 0 then (abs a, (if a < 0 then -1 else 1), 0)
  else let g, x, y = egcd b (a mod b) in (g, y, x - (a / b) * y)

(** Do two operand forms a1 v + b1 and a2 v' + b2 meet at two different trips v <> v' of [lo, hi)?  Decided on the
    integer solutions of a1 u - a2 u' = d (u = v - lo), a line in the plane: its points in the trip square, less
    the one on the diagonal. Linear in nothing: a constant number of divisions. *)
let conflict (a1, b1) (a2, b2) lo hi =
  let n = hi - lo in
  if n < 2 then false
  else
    let d = b2 - b1 + (a2 - a1) * lo in
    let inside u = 0 <= u && u < n in
    if a1 = 0 && a2 = 0 then d = 0
    else if a1 = 0 then d mod a2 = 0 && inside (- d / a2)
    else if a2 = 0 then d mod a1 = 0 && inside (d / a1)
    else
      let g, x, y = egcd a1 (- a2) in
      if d mod g <> 0 then false
      else
        (* a1 x - a2 y' = g with y' = - y: u = x d/g + (a2/g') t, u' = ... ; with egcd of (a1, -a2) *)
        let k = d / g in
        let u0 = x * k and w0 = y * k in            (* a1 u0 + (- a2) w0 = d: u' = w0 *)
        let p = (- a2) / g and q = a1 / g in        (* the solutions: u = u0 - p t, u' = w0 + q t *)
        (* the t with 0 <= c + s t <= n - 1, for s <> 0 *)
        let range c s = if s > 0 then (ceil_div (- c) s, floor_div (n - 1 - c) s) else (ceil_div (n - 1 - c) s, floor_div (- c) s) in
        let l1, h1 = range u0 (- p) and l2, h2 = range w0 q in
        let tlo = max l1 l2 and thi = min h1 h2 in
        if tlo > thi then false
        else
          (* u = u' exactly when (- p - q) t = w0 - u0 *)
          let den = - p - q and num = w0 - u0 in
          if den = 0 then num <> 0
          else if num mod den <> 0 then true
          else let t0 = num / den in not (tlo = thi && tlo = t0)

(* ── statements: bands, operands, substitution ────────────────────────────────────────────────────────── *)

type reg = RAnc | RSyn | RC | RLanc

(* the record bands a selector reads (the moved outcome bands are records); [sel_reads]: every band it reads, with
   its register *)
let rec sel_bands = function SelBits (CRec, b, _) -> [ b ] | SelNot s -> sel_bands s | _ -> []
let rec sel_reads = function
  | SelBits (CRec, b, _) -> [ (RC, b) ] | SelBits (CSyn, b, _) -> [ (RSyn, b) ]
  | SelNot s -> sel_reads s | SelSrc _ | SelSeam -> []
let rec sel_known = function SelBits _ | SelSrc _ -> true | SelNot s -> sel_known s | SelSeam -> false

(* the bands a statement writes, allocates or reads, and the operands it acts on (family, address: a data wire,
   a LogicalAncilla block); None for a statement this pass does not know *)
let stmt_info ~(wire : lfactor -> idx option) (s : stmt) : ((reg * band) list * (string * idx) list) option =
  (* a factor read through a record selector (`lsel`) is not handled here: the statement is unknown *)
  let fac (f : lfactor) = if f.lsel <> None then None else match f.lfam with
    | "LogicalAncilla" -> Some (f.lfam, f.patch)
    | _ -> Option.map (fun w -> (f.lfam, w)) (wire f) in
  let facs t = let l = List.map fac t in if List.mem None l then None else Some (List.filter_map Fun.id l) in
  (* a LogicalAncilla block a statement acts on is also a one-block band of its register, so that it is held to
     the cell of the trip that allocates or prepares it (else a later group could act on a block an earlier trip's
     group has not prepared yet, once the loop is split) *)
  let with_ bands ops = Option.map (fun o ->
      (bands @ List.filter_map (fun (fam, e) -> if fam = "LogicalAncilla" then Some (RLanc, { lo = e; hi = fold_ (Add (e, Lit 1)) }) else None) o, o)) ops in
  match s with
  | Alloc (APhys, b) | PrepPlus b -> Some ([ (RAnc, b) ], [])
  | Alloc (ALogical, b) -> Some ([ (RLanc, b) ], [])
  | MergeOp (t, Some m) when m.mfan = None -> with_ [ (RAnc, m.manc); (RAnc, m.mcheck_anc); (RC, m.mout) ] (facs t)
  | Extract (_, Some e) when e.erange = None ->
      with_ ((match e.eanc with Some b -> [ (RAnc, b) ] | None -> []) @ [ (RSyn, e.edst) ])
        (match e.eparents with Some t -> facs t | None -> Some [])
  | Decode (_, Some (CSyn, b)) -> Some ([ (RSyn, b) ], [])
  | Decode (_, Some (CRec, b)) -> Some ([ (RC, b) ], [])
  | Split (Some sp) -> with_ [] (facs sp.yields)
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
  | ParityRec (_, _, _, ss, b) when List.for_all (function SelSrc _ -> true | _ -> false) ss -> Some ([ (RC, b) ], [])
  | _ -> None

let rec prog_reads (p : prog) : band list = match p with
  | Stmt (CondFrame (ss, _)) | Stmt (CondMerge (ss, _, _)) -> List.concat_map sel_bands ss
  | Stmt (StoreSrc (_, _, s)) -> sel_bands s
  | Seq (a, b) -> prog_reads a @ prog_reads b
  | ForRange (_, _, _, b) -> prog_reads b
  | Guard (ss, b) -> List.concat_map sel_bands ss @ prog_reads b
  | _ -> []

let same_band (a : band) (b : band) = same a.lo b.lo && same a.hi b.hi

(* [old]: the bands to rewrite *)
let rec rewrite_sel (old : band -> bool) next depth s = match s with
  | SelBits (CRec, b, _) when old b -> SelBits (CRec, next, depth)
  | SelNot t -> SelNot (rewrite_sel old next depth t)
  | s -> s

let rec rewrite_reads (old : band -> bool) next depth (p : prog) : prog = match p with
  | Stmt s ->
      let selectors=List.map (rewrite_sel old next depth) in
      let s=match s with
        | CondFrame(ss,t) -> CondFrame(selectors ss,t)
        | StoreSrc(r,i,s) -> StoreSrc(r,i,rewrite_sel old next depth s)
        | CondMerge(ss,a,b) -> CondMerge(selectors ss,a,b)
        | ParityRec(v,n,m,ss,b) -> ParityRec(v,n,m,selectors ss,b)
        | s -> s in
      Stmt(map_factor_sels selectors s)
  | Seq (a, b) -> Seq (rewrite_reads old next depth a, rewrite_reads old next depth b)
  | ForRange (x, l, h, b) -> ForRange (x, l, h, rewrite_reads old next depth b)
  | Guard (ss, b) -> Guard (List.map (rewrite_sel old next depth) ss, rewrite_reads old next depth b)
  | p -> p

let rec flatten (p : prog) : prog list = match p with
  | Seq (a, b) -> flatten a @ flatten b
  | Skip -> []
  | p -> [ p ]

let seq items = match List.filter (fun p -> p <> Skip) items with
  | [] -> Skip
  | x :: rest -> List.fold_left (fun a b -> Seq (a, b)) x rest

(* substitution of index variables in a unit body; a statement this pass does not know raises [Unsupported] *)
exception Unsupported
let sb env (b : band) = { lo = fold_ (subst_idx env b.lo); hi = fold_ (subst_idx env b.hi) }
let si env e = fold_ (subst_idx env e)
let rec ssel env = function
  | SelBits (r, b, d) -> SelBits (r, sb env b, d)
  | SelNot s -> SelNot (ssel env s)
  | SelSrc (r, i) -> SelSrc (r, si env i)
  | SelSeam -> SelSeam
let sfac env (f : lfactor) = { f with patch = si env f.patch; logical = si env f.logical; lsel = Option.map (ssel env) f.lsel }
let sstmt env (s : stmt) : stmt =
  let t = List.map (sfac env) in
  match s with
  | Alloc (r, b) -> Alloc (r, sb env b)
  | PrepPlus b -> PrepPlus (sb env b)
  | MergeOp (x, m) ->
      MergeOp (t x, Option.map (fun (m : merged_blk) ->
          if m.mfan <> None then raise Unsupported;
          { m with manc = sb env m.manc; mcheck_anc = sb env m.mcheck_anc; mout = sb env m.mout }) m)
  | Extract (r, e) ->
      Extract (si env r, Option.map (fun (e : extract_site) ->
          { e with eblk = { e.eblk with blk = si env e.eblk.blk; log = si env e.eblk.log }; edst = sb env e.edst
                 ; eanc = Option.map (sb env) e.eanc; eparents = Option.map t e.eparents
                 ; erange = Option.map (fun (f, b) -> (f, sb env b)) e.erange }) e)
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
let rec sprog env (p : prog) : prog = match p with
  | Skip -> Skip
  | Stmt s -> Stmt (sstmt env s)
  | Seq (a, b) -> Seq (sprog env a, sprog env b)
  | ForRange (v, lo, hi, b) -> ForRange (v, si env lo, si env hi, sprog (List.remove_assoc v env) b)
  | Guard (ss, b) -> Guard (List.map (ssel env) ss, sprog env b)
  | Call (n, args) -> Call (n, List.map (si env) args)

(* one-trip loops become their body, loops of no trip vanish (a body this pass cannot substitute keeps its loop) *)
let rec unloop (p : prog) : prog = match p with
  | Seq (a, b) -> seq [ unloop a; unloop b ]
  | Guard (ss, b) -> Guard (ss, unloop b)
  | ForRange (v, lo, hi, b) ->
      let b = unloop b in
      (match lit lo, lit hi with
       | Some l, Some h when h <= l -> Skip
       | Some l, Some h when h = l + 1 -> (try sprog [ (v, Lit l) ] b with Unsupported -> ForRange (v, lo, hi, b))
       | _ -> ForRange (v, lo, hi, b))
  | p -> p

(* `unroll-levels`: a loop of few literal trips whose index stands in an exponent (of a factor's block or label, or of
   an inner loop's bound), or in the bound of a loop inside it, is written out, one copy of its body a trip.  No
   operand of a level of a copy tree is affine in the level, and a layer of a phase grid runs the rows its number
   selects; written out, the loops inside are loops over their own index alone.  A loop whose body is one loop of
   at most one trip (a presence), taken exactly on an interval of its own trips, becomes the loop over that
   interval.  A body this pass cannot substitute keeps its loop. *)
let unroll_levels_max () = match Option.bind (Sys.getenv_opt "FORMALRV_UNROLL_LEVELS_MAX") int_of_string_opt with
  | Some n when n >= 1 -> n | _ -> 64
let rec in_exponent v (e : idx) : bool = match e with
  | Pow (a, b) -> List.mem v (free_vars b) || in_exponent v a
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> in_exponent v a || in_exponent v b
  | _ -> false
let stmt_factors (s : stmt) : lfactor list = match s with
  | MergeOp (t, _) | Frame t | CondFrame (_, t) -> t
  | CondMerge (_, a, b) -> a @ b
  | Extract (_, Some e) -> Option.value ~default:[] e.eparents
  | Split (Some sp) -> sp.yields
  | PrepState (_, PLogical f) | MeasLogical (f, _) -> [ f ]
  | _ -> []
let rec level_indexed v (p : prog) : bool = match p with
  | Stmt s -> List.exists (fun (f : lfactor) -> in_exponent v f.patch || in_exponent v f.logical) (stmt_factors s)
  | Seq (a, b) -> level_indexed v a || level_indexed v b
  | ForRange (w, lo, hi, b) -> List.mem v (free_vars lo) || List.mem v (free_vars hi) || (w <> v && level_indexed v b)
  | Guard (_, b) -> level_indexed v b
  | _ -> false
(* for v in [l, h): (for g < P1(v): body1; for g < P2(v): body2; ..), each P a 0/1 literal at every v and 1 exactly
   on an interval, the intervals one after another in the order of the bodies: the loops over those intervals, one
   after another.  Every trip runs the same statements in the same order as before. *)
let presence_interval v l h (b : prog) : prog option =
  let interval (p : prog) = match p with
    | ForRange (g, Lit 0, bound, inner) when lit bound = None && h - l <= 4096 ->
        let values = List.init (h - l) (fun i -> lit (subst_idx [ (v, Lit (l + i)) ] bound)) in
        if not (List.for_all (fun x -> x = Some 0 || x = Some 1) values) then None else
        let ones = List.filteri (fun i _ -> List.nth values i = Some 1) (List.init (h - l) (fun i -> l + i)) in
        (match ones with
         | [] -> Some (l, l, g, inner)
         | a :: _ -> let n = List.length ones in if ones = List.init n (fun i -> a + i) then Some (a, a + n, g, inner) else None)
    | _ -> None in
  let items = List.map interval (flatten b) in
  if items = [] || List.mem None items then None else
  let items = List.filter (fun (a, c, _, _) -> c > a) (List.filter_map Fun.id items) in
  let rec ordered = function (_, c, _, _) :: (((a, _, _, _) :: _) as rest) -> c <= a && ordered rest | _ -> true in
  if not (ordered items) then None else
  (try Some (seq (List.map (fun (a, c, g, inner) -> ForRange (v, Lit a, Lit c, sprog [ (g, Lit 0) ] inner)) items))
   with Unsupported -> None)
let rec unroll_levels (p : prog) : prog = match p with
  | Seq (a, b) -> seq [ unroll_levels a; unroll_levels b ]
  | Guard (ss, b) -> Guard (ss, unroll_levels b)
  | ForRange (v, lo, hi, b) ->
      (match lit lo, lit hi with
       | Some l, Some h ->
           (* the interval of a presence first: its loop stays a loop *)
           (match presence_interval v l h b with
            | Some q ->
                unloop (seq (List.map (function
                  | ForRange (w, a, c, inner) -> ForRange (w, a, c, unroll_levels inner) | q -> q) (flatten q)))
            | None when h - l >= 1 && h - l <= unroll_levels_max () && level_indexed v b ->
                (try seq (List.init (h - l) (fun i -> unroll_levels (unloop (sprog [ (v, Lit (l + i)) ] b))))
                 with Unsupported -> ForRange (v, lo, hi, unroll_levels b))
            | None -> ForRange (v, lo, hi, unroll_levels b))
       | _ -> ForRange (v, lo, hi, unroll_levels b))
  | p -> p

(* `magic-chunks`: a loop of literal bounds whose trips each request magic states (a layer of Toffolis) is cut into
   consecutive loops of at most FORMALRV_MAGIC_CHUNK_SIZE requests: the same trips in the same order.  The
   factories of a machine deliver so many states in one of their periods, and the trips whose states are not yet
   made wait for them whatever the loop; cut, each loop has windows of its own, and the fresh blocks of the later
   trips (their states' blocks, their fix-ups' ancillas) are requested when their loop runs, not held from the
   first.  The size is the machine's, which this stage does not read: the caller states it. *)
let magic_chunk_size () = match Option.bind (Sys.getenv_opt "FORMALRV_MAGIC_CHUNK_SIZE") int_of_string_opt with
  | Some n when n >= 1 -> n
  | _ -> failwith "--opt magic-chunks: FORMALRV_MAGIC_CHUNK_SIZE (the machine's factories) is not set"
let rec magic_requests (p : prog) : int = match p with
  | Stmt (Magic _) -> 1
  | Seq (a, b) -> magic_requests a + magic_requests b
  | Guard (_, b) -> magic_requests b
  | _ -> 0
let rec magic_chunks size (p : prog) : prog = match p with
  | Seq (a, b) -> seq [ magic_chunks size a; magic_chunks size b ]
  | Guard (ss, b) -> Guard (ss, magic_chunks size b)
  | ForRange (v, lo, hi, b) ->
      (match lit lo, lit hi, magic_requests b with
       | Some l, Some h, k when k >= 1 && (h - l) * k > size ->
           let trips = max 1 (size / k) in
           (* a binder a loop: the unit's plans are found by their loops' binders *)
           (try seq (List.init ((h - l + trips - 1) / trips) (fun i ->
                let w = Printf.sprintf "%s_m%d" v i in
                ForRange (w, Lit (l + i * trips), Lit (min h (l + (i + 1) * trips)), sprog [ (v, Var w) ] b)))
            with Unsupported -> ForRange (v, lo, hi, b))
       | _ -> ForRange (v, lo, hi, magic_chunks size b))
  | p -> p

(* ── groups and independence ───────────────────────────────────────────────────────────────────────────── *)

(* a group: its statements and, for a product group, the merge's target, block and extraction rounds *)
type group = { items : prog list; merge : (ltarget * merged_blk * idx) option }

let groups (body : prog list) : group list =
  let single p = { items = [ p ]; merge = None } in
  let rec go acc pending = function
    | [] -> List.rev (List.rev_map single (List.rev pending) @ acc)
    | (Stmt (Alloc (APhys, _) | PrepPlus _) as p) :: rest -> go acc (p :: pending) rest
    | (Stmt (MergeOp (t, Some m)) as p) :: rest ->
        let rec tail got = function
          | (Stmt (Extract (_, Some _) | Decode _) as q) :: r -> tail (q :: got) r
          | (Stmt (Split (Some _)) as q) :: r -> (List.rev (q :: got), r)
          | r -> (List.rev got, r) in
        let after, rest = tail [] rest in
        let rounds = List.find_map (function Stmt (Extract (r, Some _)) -> Some r | _ -> None) after in
        go ({ items = List.rev pending @ (p :: after); merge = Option.map (fun r -> (t, m, r)) rounds } :: acc) [] rest
    | p :: rest -> go (single p :: List.rev_map single (List.rev pending) @ acc) [] rest in
  go [] [] body

(* a statement that names no data wire: it acts on LogicalAncilla blocks and on bands alone *)
let rec off_data (p : prog) : bool = match p with
  | Stmt (Alloc _ | PrepPlus _ | Decode _ | Magic _ | PrepState (_, PFresh _)) -> true
  | Stmt (MergeOp _ | Extract _ | Split _ | Frame _ | CondFrame _ | CondMerge _ | PrepState (_, PLogical _) | MeasLogical _ as s) ->
      List.for_all (fun (f : lfactor) -> f.lfam = "LogicalAncilla") (stmt_factors s)
  | Stmt _ | Call _ -> false
  | Seq (a, b) -> off_data a && off_data b
  | Guard (_, b) | ForRange (_, _, _, b) -> off_data b
  | Skip -> true

(* the loop's trips are independent: every band pitched in v, every operand form disjoint across trips; the
   first reason they are not, otherwise *)
(* the bands of a loop's trips, per register: its pitch P and the offsets [l, h) of its bands, which must all fit
   in one cell of width P, so that the bands of two trips never meet; and the first reason they do not *)
type cells = { pitch : (reg, int * int * int) Hashtbl.t; mutable why : string option }
let cells () = { pitch = Hashtbl.create 4; why = None }
let cell_fail (c : cells) m = if c.why = None then c.why <- Some m
let cell_band (c : cells) v lo hi r (b : band) =
  match affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi with
  | Some (p, l), Some (p', h) when p = p' && p > 0 && l <= h ->
      (match Hashtbl.find_opt c.pitch r with
       | Some (q, _, _) when q <> p -> cell_fail c (Printf.sprintf "two pitches %d and %d in one register" q p)
       | Some (_, l0, h0) -> Hashtbl.replace c.pitch r (p, min l l0, max h h0)
       | None -> Hashtbl.replace c.pitch r (p, l, h))
  | _ -> cell_fail c (Printf.sprintf "band [%s,%s) is not pitched in %s" (Gexpr.pp b.lo) (Gexpr.pp b.hi) v)
let cells_fit (c : cells) =
  Hashtbl.iter (fun _ (p, l, h) ->
      if h - l > p then cell_fail c (Printf.sprintf "bands of one register span %d, more than the pitch %d" (h - l) p)) c.pitch

let independence ~wire v lo hi (items : prog list) : string option =
  let c = cells () and forms = Hashtbl.create 8 and sources = Hashtbl.create 2 in
  let fail = cell_fail c and band = cell_band c v lo hi in
  let rec walk = function
    | Stmt s -> (match stmt_info ~wire s with
        | None -> fail "a statement this pass does not know"
        | Some (bands, ops) ->
            List.iter (fun (r, b) -> band r b) bands;
            List.iter (fun (fam, e) ->
                if String.length fam > 7 && String.sub fam 0 7 = "source:" then begin
                  (* a source cell: base + a v with a symbolic base the loop does not change (a record base formal);
                     one such store per register, with a literal a <> 0, writes a cell of its own each trip *)
                  let others = List.filter (fun x -> x <> v) (free_vars e) in
                  match affine ~range:(lo, hi) v (fold_ (subst_idx (List.map (fun x -> (x, Lit 0)) others) e)) with
                  | Some (a, _) when a <> 0 ->
                      (match Hashtbl.find_opt sources fam with
                       | Some e' when e' <> fold_ e -> fail (Printf.sprintf "two stores into the source register %s" fam)
                       | _ -> Hashtbl.replace sources fam (fold_ e))
                  | _ -> fail (Printf.sprintf "source cell %s[%s] is not a distinct cell per trip of %s" fam (Gexpr.pp e) v)
                end else match affine ~range:(lo, hi) v e with
                | Some f -> Hashtbl.replace forms (fam, f) ()
                | None -> fail (Printf.sprintf "operand %s[%s] is not affine in %s" fam (Gexpr.pp e) v)) ops)
    | Seq (a, b) -> walk a; walk b
    | Guard (ss, b) -> if List.for_all sel_known ss then (List.iter (fun (r, x) -> band r x) (List.concat_map sel_reads ss); walk b) else fail "a guard on a seam"
    | ForRange _ -> fail "a nested loop"
    | Call _ -> fail "a call"
    | Skip -> () in
  List.iter walk items;
  cells_fit c;
  match c.why with
  | Some _ as w -> w
  | None ->
      let fs = Hashtbl.fold (fun k () acc -> k :: acc) forms [] in
      List.find_map (fun (fam, f) -> List.find_map (fun (fam', f') ->
          if fam = fam' && conflict f f' lo hi then
            Some (Printf.sprintf "two trips act on one %s operand (%d %s + %d and %d %s + %d)" fam (fst f) v (snd f) (fst f') v (snd f'))
          else None) fs) fs

let independent ~wire v lo hi items = independence ~wire v lo hi items = None

(* ── `commuting-groups`: a loop whose trips share an operand ───────────────────────────────────────────── *)

(* What a group does to a data wire, as far as two trips of the loop are concerned: a Pauli letter (of a measured
   product or of a frame; None for anything else) on the one wire `a v + b` of its trip, or on wires of an interval
   at any trip (the members of a family, a frame in a loop of its own). *)
type reach = One of (int * int) | Within of (int * int)
type touch = { tletter : Qppm_ast.pkind option; treach : reach }

(* two touches at two different trips may meet on a wire, and their letters are not one Pauli letter *)
let touches_clash lo hi (a : touch) (b : touch) =
  let span = function
    | One (p, q) -> let x = p * lo + q and y = p * (hi - 1) + q in (min x y, max x y)
    | Within (x, y) -> (x, y) in
  let meet = match a.treach, b.treach with
    | One f, One g -> conflict f g lo hi
    | r, r' -> let x, y = span r and x', y' = span r' in x <= y' && x' <= y in
  meet && not (match a.tletter, b.tletter with Some p, Some q -> p = q | _ -> false)

(* The data touches of each group of a loop body, or why the loop cannot be cut.  As for independent trips, every
   band is its trip's own (one pitch a register) and every LogicalAncilla block is its trip's; a family merge
   (members over a literal range) and a loop inside (literal bounds, or a presence `for g < e % 2`) are read here,
   their wires as an interval; nothing stores into a source register, whose cells a family's mask may read.
   With `source-stores` a store is taken when its cell is its trip's own, one affine form a register (as for
   independent trips), every read of that register in the loop is of that same cell, and no family reads source
   cells: a trip then writes and reads a cell no other trip names, so its store commutes with every other trip. *)
let group_touches ~wire v lo hi (gs : group list) : (touch list list, string) result =
  let c = cells () and ports = Hashtbl.create 8 in
  let fail = cell_fail c and band = cell_band c v lo hi in
  let cur = ref [] in
  let stores = Hashtbl.create 2 and source_reads = ref [] and family_sources = ref false in
  let rec sel_sources = function SelSrc (r, i) -> [ (r, i) ] | SelNot s -> sel_sources s | _ -> [] in
  let reads_of ss = source_reads := List.concat_map sel_sources ss @ !source_reads in
  let data ~pauli inner (f : lfactor) = match wire f with
    | None -> fail (Printf.sprintf "operand %s[%s][%s] is not a data wire" f.lfam (Gexpr.pp f.patch) (Gexpr.pp f.logical))
    | Some w ->
        let letter = if pauli then Some f.lkind else None in
        (match affine ~range:(lo, hi) v w with
         | Some (a, b) -> cur := { tletter = letter; treach = One (a, b) } :: !cur
         | None ->
             (match (try Code_layout.interval ((v, (Lit lo, Lit hi)) :: inner) w with Refused _ -> None) with
              | Some (x, y) -> cur := { tletter = letter; treach = Within (x, y) } :: !cur
              | None -> fail (Printf.sprintf "operand %s[%s] has no interval over the trips of %s" f.lfam (Gexpr.pp w) v))) in
  let factor ~pauli inner (f : lfactor) =
    if f.lsel <> None then fail "a factor selected by a record"
    else if f.lfam = "LogicalAncilla" then begin
      band RLanc { lo = f.patch; hi = fold_ (Add (f.patch, Lit 1)) };
      match affine ~range:(lo, hi) v f.patch with
      | Some form -> Hashtbl.replace ports form ()
      | None -> fail (Printf.sprintf "operand LogicalAncilla[%s] is not affine in %s" (Gexpr.pp f.patch) v)
    end else data ~pauli inner f in
  let stmt inner (s : stmt) = match s with
    | StoreSrc (r, i, sel) when !(Optional_passes.source_stores.cell) && sel_known sel && inner = [] ->
        List.iter (fun (rg, b) -> band rg b) (sel_reads sel); reads_of [ sel ];
        let others = List.filter (fun x -> x <> v) (free_vars i) in
        (match affine ~range:(lo, hi) v (fold_ (subst_idx (List.map (fun x -> (x, Lit 0)) others) i)) with
         | Some (a, _) when a <> 0 ->
             (match Hashtbl.find_opt stores r with
              | Some i' when not (same i' i) -> fail "two stores into one source register"
              | _ -> Hashtbl.replace stores r (fold_ i))
         | _ -> fail "a store into a source cell that is not its trip's own")
    | StoreSrc _ -> fail "a store into a source register"
    | MergeOp (t, Some m) ->
        List.iter (band RAnc) [ m.manc; m.mcheck_anc ]; band RC m.mout;
        List.iter (factor ~pauli:true inner) t;
        (match m.mfan with
         | None -> ()
         | Some fn when fn.frec <> None -> fail "a family selected by records"
         | Some fn ->
             if fn.finput || fn.fsrc <> None then family_sources := true;
             (match lit fn.flo, lit fn.fhi with
              | Some _, Some _ -> factor ~pauli:true ((fn.fbinder, (fn.flo, fn.fhi)) :: inner) fn.ffactor
              | _ -> fail "a family over a range that is not a literal"))
    | Extract (_, Some e) ->
        (* the blocks of a family's range are extracted with it: the rounds of the product its merge measures *)
        (match e.eanc with Some b -> band RAnc b | None -> ()); band RSyn e.edst;
        (match e.eparents with Some t -> List.iter (factor ~pauli:true inner) t | None -> ())
    | _ ->
        (match stmt_info ~wire s with
         | None -> fail "a statement this pass does not know"
         | Some (bands, _) ->
             List.iter (fun (r, b) -> band r b) bands;
             (match s with CondFrame (ss, _) | CondMerge (ss, _, _) | ParityRec (_, _, _, ss, _) -> reads_of ss | _ -> ());
             let pauli = (match s with Frame _ | CondFrame _ | CondMerge _ | Split _ -> true | _ -> false) in
             List.iter (factor ~pauli inner) (stmt_factors s)) in
  let rec walk inner (p : prog) = match p with
    | Skip -> ()
    | Stmt s -> stmt inner s
    | Seq (a, b) -> walk inner a; walk inner b
    | Guard (ss, b) ->
        if List.for_all sel_known ss then (List.iter (fun (r, x) -> band r x) (List.concat_map sel_reads ss); reads_of ss; walk inner b)
        else fail "a guard on a seam"
    | ForRange (w, l, h, b) ->
        (match lit l, lit h, fold_ h with
         | Some _, Some _, _ -> walk ((w, (l, h)) :: inner) b
         | Some 0, None, Mod (_, Lit 2) -> walk ((w, (Lit 0, Lit 1)) :: inner) b
         | _ -> fail "a loop inside whose bounds are not literals")
    | Call _ -> fail "a call" in
  let per = List.map (fun (g : group) -> cur := []; List.iter (walk []) g.items; !cur) gs in
  cells_fit c;
  let fs = Hashtbl.fold (fun k () acc -> k :: acc) ports [] in
  if List.exists (fun f -> List.exists (fun f' -> conflict f f' lo hi) fs) fs then fail "two trips act on one LogicalAncilla block";
  if Hashtbl.length stores > 0 then begin
    if !family_sources then fail "a family that reads source cells beside a store into a source register";
    List.iter (fun (r, i) -> match Hashtbl.find_opt stores r with
        | Some cell when not (same cell i) -> fail "a source cell that another trip stores is read"
        | _ -> ()) !source_reads
  end;
  match c.why with Some m -> Error m | None -> Ok per

(* The loop `for v: g_0; ..; g_n` as the loops of its segments, one after another, a segment a run of groups.
   The only pairs of statements that change order are a statement of an earlier segment at a later trip and one of
   a later segment at an earlier trip, so a cut between two groups keeps the program when every group before it
   commutes with every group after it at any other trip: bands and fresh blocks are a trip's own ([group_touches]),
   and two touches of one wire with one Pauli letter commute.  None when no cut holds. *)
let commuting_segments ~wire v lo hi (gs : group list) : (group list, string) result =
  match group_touches ~wire v lo hi gs with
  | Error m -> Error m
  | Ok per ->
      let ts = Array.of_list per and n = List.length gs in
      let clash i k = List.exists (fun a -> List.exists (touches_clash lo hi a) ts.(k)) ts.(i) in
      let cut = Array.init (n + 1) (fun c ->
          c > 0 && c < n && not (List.exists (fun i -> List.exists (fun k -> k >= c && clash i k) (List.init n Fun.id))
                                   (List.init c Fun.id))) in
      let rec split i acc = function
        | [] -> if acc = [] then [] else [ List.rev acc ]
        | g :: rest -> if cut.(i) && acc <> [] then List.rev acc :: split (i + 1) [ g ] rest else split (i + 1) (g :: acc) rest in
      (match split 0 [] gs with
       | [] | [ _ ] -> Error "no two groups commute at different trips"
       | segs -> Ok (List.map (function
           | [ g ] -> g
           | l -> { items = List.concat_map (fun (g : group) -> g.items) l; merge = None }) segs))

(* ── `data-first`: the order of the groups of one trip ─────────────────────────────────────────────────── *)

(* What a group does in its own trip: the bands it writes and the ones it only reads, each `P v + [l, h)` as its
   pitch and offsets, and its acts.  An act is on the wires or blocks `a v + b .. + width` of a family, on one
   label of a block or on all of it (a data wire is its own label), with the Pauli letter of a measured product or
   of a frame update, or with none (a preparation, a delivery, an allocation, a logical readout). *)
type act = { afam : string; aform : int * int; awidth : int; alabel : int option; aletter : Qppm_ast.pkind option }
type effects = { mutable ewrites : (reg * int * int * int) list; mutable ereads : (reg * int * int * int) list
               ; mutable eacts : act list }

(* None: a statement whose effects this pass does not read (a store into a source register, a record parity, a
   family merge, a loop, a call, a factor selected by a record), or a band or operand that is not its trip's own *)
let group_effects ~wire v lo hi (g : group) : effects option =
  let e = { ewrites = []; ereads = []; eacts = [] } and ok = ref true in
  let band write r (b : band) =
    match affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi with
    | Some (p, l), Some (p', h) when p = p' && p > 0 && l <= h ->
        if write then e.ewrites <- (r, p, l, h) :: e.ewrites else e.ereads <- (r, p, l, h) :: e.ereads
    | _ -> ok := false in
  let blocks (b : band) =
    match affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi with
    | Some (p, l), Some (p', h) when p = p' && l < h ->
        e.eacts <- { afam = "LogicalAncilla"; aform = (p, l); awidth = h - l; alabel = None; aletter = None } :: e.eacts
    | _ -> ok := false in
  let factor ~pauli (f : lfactor) =
    let letter = if pauli then Some f.lkind else None in
    if f.lsel <> None then ok := false
    else if f.lfam = "LogicalAncilla" then
      (match affine ~range:(lo, hi) v f.patch with
       | Some form -> e.eacts <- { afam = f.lfam; aform = form; awidth = 1; alabel = lit f.logical; aletter = letter } :: e.eacts
       | None -> ok := false)
    else match Option.bind (wire f) (affine ~range:(lo, hi) v) with
      | Some form -> e.eacts <- { afam = f.lfam; aform = form; awidth = 1; alabel = None; aletter = letter } :: e.eacts
      | None -> ok := false in
  let reads ss = if List.for_all sel_known ss then List.iter (fun (r, b) -> band false r b) (List.concat_map sel_reads ss) else ok := false in
  let stmt (s : stmt) = match s with
    | Alloc (APhys, b) | PrepPlus b -> band true RAnc b
    | Alloc (ALogical, b) | Magic (_, _, Some b) | PrepState (_, PFresh b) -> blocks b
    | MergeOp (t, Some m) when m.mfan = None ->
        List.iter (band true RAnc) [ m.manc; m.mcheck_anc ]; band true RC m.mout; List.iter (factor ~pauli:true) t
    | Extract (_, Some x) when x.erange = None ->
        (match x.eanc with Some b -> band true RAnc b | None -> ()); band true RSyn x.edst;
        (match x.eparents with Some t -> List.iter (factor ~pauli:true) t | None -> ())
    | Decode (_, Some (CSyn, b)) -> band true RSyn b
    | Decode (_, Some (CRec, b)) -> band true RC b
    | Split (Some sp) -> List.iter (factor ~pauli:true) sp.yields
    | Frame t -> List.iter (factor ~pauli:true) t
    | CondFrame (ss, t) -> reads ss; List.iter (factor ~pauli:true) t
    | CondMerge (ss, a, b) -> reads ss; List.iter (factor ~pauli:true) (a @ b)
    | PrepState (_, PLogical f) -> factor ~pauli:false f
    | MeasLogical (f, b) -> band true RC b; factor ~pauli:false f
    | _ -> ok := false in
  let rec walk (p : prog) = match p with
    | Skip -> ()
    | Stmt s -> stmt s
    | Seq (a, b) -> walk a; walk b
    | Guard (ss, b) -> reads ss; walk b
    | ForRange _ | Call _ -> ok := false in
  List.iter walk g.items;
  if !ok then Some e else None

(* two groups of one trip keep their order: one writes a band the other writes or reads, or they act on one wire, or
   on one label of one block, other than with one Pauli letter each (two products or frame updates of one letter on a
   wire commute; so do acts on different wires, blocks and bands) *)
let ordered_in_trip lo hi (x : effects option) (y : effects option) : bool =
  match x, y with
  | None, _ | _, None -> true
  | Some x, Some y ->
      (* two bands of one pitch meet in a trip where their offsets do; of two pitches, they are taken to meet *)
      let meet (r, p, l, h) (r', p', l', h') = r = r' && (p <> p' || (l < h' && l' < h)) in
      let bands a b = List.exists (fun p -> List.exists (meet p) b) a in
      let acts (a : act) (b : act) =
        a.afam = b.afam
        && (match a.alabel, b.alabel with Some i, Some j -> i = j | _ -> true)
        && (let (p, q) = a.aform and (p', q') = b.aform in
            (* in one trip: the same stride, so the two ranges at their offsets; otherwise at any trip *)
            if p = p' then q < q' + b.awidth && q' < q + a.awidth
            else List.exists (fun t -> let s = p * t + q and s' = p' * t + q' in s < s' + b.awidth && s' < s + a.awidth)
                (List.init (hi - lo) (fun i -> lo + i)))
        && not (match a.aletter, b.aletter with Some k, Some k' -> k = k' | _ -> false) in
      bands x.ewrites y.ewrites || bands x.ewrites y.ereads || bands x.ereads y.ewrites
      || List.exists (fun a -> List.exists (acts a) y.eacts) x.eacts

(* The groups of a trip by what they are: 1 a group that acts on a data wire and is not a frame update; 2 a group on
   fresh blocks and bands alone (their allocation, delivery and preparation, the measurements between them); 3
   frame updates. *)
let rec frames_only (p : prog) : bool = match p with
  | Stmt (Frame _ | CondFrame _) | Skip -> true
  | Seq (a, b) -> frames_only a && frames_only b
  | Guard (_, b) -> frames_only b
  | _ -> false
let rec fresh_only (p : prog) : bool = match p with
  | Stmt (Alloc (ALogical, _) | Magic _ | PrepState (_, PFresh _)) | Skip -> true
  | Seq (a, b) -> fresh_only a && fresh_only b
  | _ -> false
let group_class (g : group) : int =
  if List.for_all frames_only g.items then 3
  else if List.for_all off_data g.items then 2
  else 1

(* The groups of a trip with those on the data first, then those off the data, then the frame updates.  A group is
   put after the earlier groups it keeps its order with ([ordered_in_trip]), which are placed just before it when
   they are not placed yet, in the body's order.  Of the groups on the data, the next is the first that waits for
   nothing but the allocation, delivery or preparation of fresh blocks, so a fresh block is prepared right before
   the first group on the data that names it, and a group that waits for a readout does not hold back the groups
   after it; when every one waits, what the first waits for is placed.  Every pair that keeps its order has it in
   the result, so the result is the body with neighbours that commute exchanged: each trip does the same, and the
   trips follow one another as before (whether they are then run as loops of their groups is decided on the
   result, as without the option). *)
let data_first ~wire v lo hi (gs : group list) : group list =
  let a = Array.of_list gs in
  let n = Array.length a in
  let fx = Array.map (group_effects ~wire v lo hi) a and cls = Array.map group_class a in
  let fresh = Array.map (fun (g : group) -> List.for_all fresh_only g.items) a in
  let before = Array.init n (fun j -> List.filter (fun i -> ordered_in_trip lo hi fx.(i) fx.(j)) (List.init j Fun.id)) in
  let placed = Array.make n false and order = ref [] in
  let rec place j = if not placed.(j) then begin
      List.iter place before.(j); placed.(j) <- true; order := j :: !order end in
  let rec ready j = List.for_all (fun i -> placed.(i) || (fresh.(i) && ready i)) before.(j) in
  let rec data () =
    match List.filter (fun j -> cls.(j) = 1 && not placed.(j)) (List.init n Fun.id) with
    | [] -> ()
    | (first :: _) as left ->
        (match List.find_opt ready left with
         | Some j -> place j
         | None -> place (List.find (fun i -> not placed.(i)) before.(first)));
        data () in
  data ();
  List.iter (fun c -> Array.iteri (fun j k -> if k = c then place j) cls) [ 2; 3 ];
  List.rev_map (fun i -> a.(i)) !order

(* FORMALRV_WINDOW_LOG=1: why a loop with a Z product on the data gets no window *)
let diag = Sys.getenv_opt "FORMALRV_WINDOW_LOG" <> None

(* ── shapes and the pass's state ──────────────────────────────────────────────────────────────────────── *)

(* a window shape: its declarations, system name, ancilla (parts and bridges) and merged rows of one round *)
type shape = { decls : surgery_decl list; sys : string; anc : int; rows : int }

(* Imported declarations remain serialized, including when no window is selected.
   Neither an imported provider nor a generated shape may shadow another declaration. *)
let append_declarations existing added =
  let key = function
    | SPart p -> "part", p.pname | SSystem s -> "system", s.sname
    | SSym y -> "symmetry", y.yname | SPlace p -> "placement", p.plfam in
  List.fold_left (fun acc d ->
    match List.find_opt (fun old -> key old = key d) acc with
    | None -> acc @ [d]
    | Some old when old = d -> acc
    | Some _ -> let kind, name = key d in
        failwith (Printf.sprintf "conflicting surgery %s declaration: %s" kind name)) existing added

(* shapes are generated once per process: [plan] and [apply] see the same shapes under the same names *)
let shape_cache : (string, shape) Hashtbl.t = Hashtbl.create 8
(* `lp-windows`: per system, the declared rows its slots measure beside the products (slot, row), in the order
   of the system's products after the trips' *)
let shape_extras : (string, (int * (Qppm_ast.pkind * int)) list) Hashtbl.t = Hashtbl.create 8

type env = {
  code : Code.block;
  port_code : Code.block option;
  orbits : Surgery_windows.orbits;
  shift : Surgery_generator.shift;
  data : string;
  wires : int;                  (* wires a data block holds (Rules1.data_per_block): the code's k unless laid out narrower *)
  idle : (unit, string) result; (* the residual labels of the data code hold no wire of the file ([residual_idle]) *)
  db_zero : bool;               (* every call passes rv_database through from the program's 0 *)
  cap : int;
  mutable order : string list;
  mutable used : string list;
  mutable count : int;          (* window statements, which number the windows' names *)
  mutable windows : int;        (* windows run: a statement in a loop over a run of blocks is one per trip *)
  mutable log : string list;
  mutable unit_name : string;   (* the unit being rewritten, for the log *)
}

(* `lp-windows`: the layers and parallel copies of a thickened window *)
let lp_layers () = match Option.bind (Sys.getenv_opt "FORMALRV_LP_LAYERS") int_of_string_opt with Some n -> n | None -> 1
let lp_copies () = match Option.bind (Sys.getenv_opt "FORMALRV_LP_COPIES") int_of_string_opt with Some n -> n | None -> 1

let rows_of (code_of : string -> Code.block) (parts : surgery_part list) (slots : string list) =
  List.fold_left (fun acc pn ->
      let p = List.find (fun (p : surgery_part) -> p.pname = pn) parts in
      acc + List.length (code_of p.pcode).stabs + List.length (List.filter (function PrNew _ | PrFlux _ -> true | _ -> false) p.prows)) 0 slots

(* The labels of a code from [kc] up hold no wire of the file: every logical index it names on a block of the
   families is a literal below kc or a remainder by a literal at most kc (the two forms R1 writes a wire's label
   in; a layout of at most kc wires a block, `prepare_qec --wires-per-block`, gives the second). *)
let residual_idle (file : qec_file) ~(families : string list) ~(kc : int) : (unit, string) result =
  let bad = ref None in
  let see where (f : lfactor) =
    if !bad = None && List.mem f.lfam families then
      match fold_ f.logical with
      | Lit j when j < kc -> ()
      | Mod (_, Lit p) when p <= kc -> ()
      | e -> bad := Some (Printf.sprintf "%s names the label %s of a %s block" where (Gexpr.pp e) f.lfam) in
  let rec walk where (p : prog) = match p with
    | Stmt s -> List.iter (see where) (try Qec_operand_families.factors s with Refused _ -> [])
    | Seq (a, b) -> walk where a; walk where b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk where b
    | _ -> () in
  walk "the program" file.body;
  List.iter (fun (g : gadget) -> walk ("gadget " ^ g.gname) g.gbody) file.gadgets;
  match !bad with None -> Ok () | Some m -> Error m

(* A window of a code with residual pairs also measures the declared residual rows on its columns and rows. It
   is built only when those labels are idle in the whole file, so that the rows act on logical qubits no
   statement addresses. *)
let residual_rows env sys (extras : (int * (Qppm_ast.pkind * int)) list) =
  if extras <> [] then begin
    (match env.idle with
     | Ok () -> ()
     | Error m ->
         raise (Lp_surgery.Refused (Printf.sprintf "%s: the window also measures %d declared residual rows, and %s; lay the program out on the canonical labels (--wires-per-block %d)"
                                      sys (List.length extras) m (env.orbits.nfree * env.orbits.ell))));
    Hashtbl.replace shape_extras sys extras
  end

(* the window of a shape, generated once: single products on the data block, or two-body products with a port *)
let shape_of env letter labels (port : (Qppm_ast.pkind * int) option) : shape =
  let key = Printf.sprintf "%s/%s|%s|%s|%s" env.code.name (match env.port_code with Some c -> c.name | None -> "-")
      (Qppm_ast.pkind_pretty letter) (String.concat "," (List.map string_of_int labels))
      (match port with None -> "-" | Some (l, i) -> Printf.sprintf "%s%d" (Qppm_ast.pkind_pretty l) i) in
  if not (List.mem key env.order) then env.order <- env.order @ [ key ];
  match Hashtbl.find_opt shape_cache key with
  | Some s -> s
  | None ->
      let name = Printf.sprintf "W%s%s%d" (Qppm_ast.pkind_pretty letter) (if port = None then "" else "P") (Hashtbl.length shape_cache) in
      let code_of n = if n = env.code.name then env.code else match env.port_code with
          | Some c when c.name = n -> c | _ -> failwith ("surgery-windows: no code " ^ n) in
      let s = match port with
        | None when !(Optional_passes.lp_windows.cell) ->
            let kc = env.orbits.nfree * env.orbits.ell in
            let b = Lp_surgery.build ~kc ~name ~layers:(lp_layers ()) ~copies:(lp_copies ()) env.code (List.map (fun l -> [ (letter, l) ]) labels) in
            residual_rows env b.Lp_surgery.system.sname (List.map (function [ f ] -> (0, f) | _ -> raise (Lp_surgery.Refused (name ^ ": the window also measures a product of declared rows"))) b.Lp_surgery.extra);
            { decls = [ SPart b.Lp_surgery.part; SSystem b.Lp_surgery.system ]; sys = b.Lp_surgery.system.sname; anc = b.Lp_surgery.part.pancilla
            ; rows = rows_of code_of [ b.Lp_surgery.part ] [ b.Lp_surgery.part.pname ] }
        | Some (pl, pi) when !(Optional_passes.lp_windows.cell) ->
            let pc = match env.port_code with Some c -> c | None -> failwith "surgery-windows: no port code" in
            let kc = env.orbits.nfree * env.orbits.ell in
            let st = Lp_surgery.build_star ~kc ~port_kc:(if pc.name = env.code.name then kc else pc.k) ~name ~layers:(lp_layers ()) ~copies:(lp_copies ())
                env.code pc (List.map (fun l -> ((letter, l), (pl, pi))) labels) in
            residual_rows env st.Lp_surgery.ssystem.sname st.Lp_surgery.sextra;
            (* The port's part depends on the port code, its factor and the thickening only, so every window with
               that port declares it under one name and the file holds it once (append_declarations refuses two
               different parts of one name): one round unit and one certificate for the ports of every window. *)
            let parts, system = match st.Lp_surgery.parts with
              | [ d; p ] ->
                  let shared = Printf.sprintf "LpPort%s%d%s_%dx%d" (Qppm_ast.pkind_pretty pl) pi pc.name (lp_layers ()) (lp_copies ()) in
                  ([ d; { p with pname = shared } ],
                   { st.Lp_surgery.ssystem with srows = List.map (function
                         | SrSlot (lo, hi, n) when n = p.pname -> SrSlot (lo, hi, shared) | r -> r) st.Lp_surgery.ssystem.srows })
              | ps -> (ps, st.Lp_surgery.ssystem) in
            let slots = List.concat_map (function SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> p) | _ -> []) system.srows in
            let anc = st.Lp_surgery.bridges + List.fold_left (fun acc pn ->
                acc + (List.find (fun (p : surgery_part) -> p.pname = pn) parts).pancilla) 0 slots in
            { decls = List.map (fun p -> SPart p) parts @ [ SSystem system ]; sys = system.sname; anc
            ; rows = rows_of code_of parts slots
                     + List.length (List.filter (function SrFlux _ -> true | _ -> false) system.srows) }
        | None ->
            let b, _ = Surgery_generator.build_sym ~shift:env.shift ~name env.code (List.map (fun l -> [ (letter, l) ]) labels) in
            let w = b.Surgery_generator.window in
            { decls = [ SPart w.part; SSystem w.system ]; sys = w.system.sname; anc = w.part.pancilla
            ; rows = rows_of code_of [ w.part ] [ w.part.pname ] }
        | Some (pl, pi) ->
            let pc = match env.port_code with Some c -> c | None -> failwith "surgery-windows: no port code" in
            let t = List.length labels in
            let w = Surgery_generator.generate_system ~shift:(fun s -> if s = 0 then Some env.shift else None) ~name
                (env.code :: List.init t (fun _ -> pc)) (List.mapi (fun j l -> [ (0, letter, l); (j + 1, pl, pi) ]) labels) in
            let slots = List.concat_map (function SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> p) | _ -> []) w.bsystem.srows in
            let anc = w.bsystem.sbridges + List.fold_left (fun acc pn ->
                acc + (List.find (fun (p : surgery_part) -> p.pname = pn) w.parts).pancilla) 0 slots in
            { decls = List.map (fun p -> SPart p) w.parts @ [ SSystem w.bsystem ]; sys = w.bsystem.sname; anc
            ; rows = rows_of code_of w.parts slots } in
      Hashtbl.replace shape_cache key s;
      s

(* the data wire of one data factor: patch = W / k and logical = W % k, or both literal; rv_database read as 0
   when every call passes it through from 0 *)
let wire_of env (f : lfactor) : idx option =
  if f.lfam <> env.data then None
  else
    let z e = if env.db_zero then fold_ (subst_idx [ ("rv_database", Lit 0) ] e) else fold_ e in
    let k = env.wires in
    match z f.patch, z f.logical with
    | Div (w, Lit k1), Mod (w', Lit k2) when k1 = k && k2 = k && w = w' -> Some w
    | Lit p, Lit l -> Some (Lit (p * k + l))
    | _ -> None

(* the outcome band of a merge: its last two record bits *)
let outcome (m : merged_blk) = { lo = fold_ (Sub (m.mout.hi, Lit 2)); hi = m.mout.hi }

(* ── phase 1: the plan of a loop ──────────────────────────────────────────────────────────────────────── *)

(* A windowed merge's records move: its outcome band `P v + [out, out + 2)` over the trips of window w becomes the
   window's bit `c[c0 + v - r1]`. A read anywhere in the unit must be that outcome band in a loop over the same
   trips [lo, hi), or lie outside the merge's record space; otherwise the merge stays serial. *)
(* a window of a moved merge: its block, its trips [wr1, wr2] in trip order, and the labels that complete its orbits
   (`window-completion`; none for a whole-orbit window) *)
type win = { wblk : int; wr1 : int; wr2 : int; dummies : int list; pos0 : int; slope : int }

type moved = { pitch : int; ml : int; mh : int; out : int; lo : int; hi : int; a : int; b : int
             ; ws : win list; depth : int
             ; mutable segs : (int * int * idx * int) list }
(* segs: the trips [r1, r2] of one window, or of a run of windows written as one loop, with the record bit of
   trip r: base + slope (r - r1) *)

(* a whole-orbit window as a [win]: labels l0, l0 + a, .. of block B are the wires k B + l *)
let win_of env ~a ~b (w : Surgery_windows.window) =
  let r1 = (env.code.k * w.block + w.first_orbit - b) / a in
  { wblk = w.block; wr1 = r1; wr2 = r1 + Surgery_windows.products env.orbits w - 1; dummies = []; pos0 = 0; slope = 1 }

(* what a windowed group measures: the data factor, the port factor (two-body) *)
type product = { dfac : lfactor; pfac : lfactor option }

(* gs0: the groups as planned, before their port blocks are renamed (the renaming keeps the trips independent, and
   [independence] reads a trip's blocks side by side) *)
type plan = { mutable gs : group array; per : (product * merged_blk * idx * moved) option array; mutable pre : prog list
            ; gs0 : group array }

let plan_loop env depth v lo hi (body : prog) : plan option =
  let items = flatten body in
  let note m = if diag then env.log <- Printf.sprintf "no window: %s: loop %s in [%d,%d): %s" env.unit_name v lo hi m :: env.log in
  let z_product = List.exists (fun (g : group) -> match g.merge with
      | Some (t, _, _) -> List.exists (fun (f : lfactor) -> f.lfam = env.data && List.mem f.lkind Surgery_windows.window_letters) t
      | None -> false) (groups items) in
  (* the groups of the loops the body becomes, and whether a group's trips may be measured at once: every group of
     independent trips; with `commuting-groups`, the segments of a loop whose trips share an operand, and of those
     the ones whose own trips are independent *)
  let wire = wire_of env in
  let gs = groups items in
  let gs = if not !(Optional_passes.data_first.cell) then gs else begin
      let gs' = data_first ~wire v lo hi gs in
      let moved = List.length (List.filter (fun (x, y) -> x != y) (List.combine gs gs')) in
      if diag && moved > 0 then
        env.log <- Printf.sprintf "data-first: %s: loop %s in [%d,%d): %d of %d groups at another place" env.unit_name v lo hi moved (List.length gs) :: env.log;
      gs' end in
  let cut = match independence ~wire v lo hi items with
    | None -> Some (gs, fun (_ : group) -> true)
    | Some why when !(Optional_passes.commuting_groups.cell) ->
        (match commuting_segments ~wire v lo hi gs with
         | Ok segs ->
             if diag then env.log <- Printf.sprintf "commuting-groups: %s: loop %s in [%d,%d) cut into %d loops (%s)" env.unit_name v lo hi (List.length segs) why :: env.log;
             Some (segs, fun (g : group) -> independent ~wire v lo hi g.items)
         | Error m -> if z_product then note (why ^ "; not cut: " ^ m); None)
    | Some why -> if z_product then note why; None in
  match cut with
  | None -> None
  | Some (gs, at_once) ->
    let gs = Array.of_list gs and o = env.orbits in
    let per = Array.map (fun g -> match g.merge with
        | Some (t, m, rounds) when m.mfan = None && lit rounds <> None && at_once g ->
            let datas, others = List.partition (fun (f : lfactor) -> f.lfam = env.data) t in
            let prod = match datas, others with
              | [ d ], [] when List.mem d.lkind Surgery_windows.window_letters -> Some { dfac = d; pfac = None }
              | [ d ], [ p ] when List.mem d.lkind Surgery_windows.window_letters && p.lfam = "LogicalAncilla" && env.port_code <> None
                                  && lit p.logical <> None
                                  && (match affine ~range:(lo, hi) v p.patch with Some (pa, _) -> pa > 0 | None -> false) ->
                  Some { dfac = d; pfac = Some p }
              | _ -> None in
            (match prod with
             | None -> None
             | Some pr ->
                 (match Option.bind (wire_of env pr.dfac) (affine ~range:(lo, hi) v), affine ~range:(lo, hi) v m.mout.lo, affine ~range:(lo, hi) v m.mout.hi with
                  | Some (a, b), Some (p, ml), Some (p', mh) when a > 0 && p = p' ->
                      let ws =
                        if !(Optional_passes.lp_windows.cell) then
                          (* one window per block for the trips that fall in it, no completion *)
                          List.filter_map (fun (blk, r1, r2) ->
                              if r2 - r1 + 1 <= env.cap then Some { wblk = blk; wr1 = r1; wr2 = r2; dummies = []; pos0 = 0; slope = 1 } else None)
                            (Surgery_windows.block_runs o ~c:b ~a ~lo ~hi)
                        else if !(Optional_passes.window_completion.cell) then
                          List.filter_map (fun (cw : Surgery_windows.completion) ->
                              let w = { wblk = cw.cblock; wr1 = cw.r1; wr2 = cw.r2; dummies = cw.dummies; pos0 = cw.pos0; slope = cw.slope } in
                              (* a completed window with fewer real products than the minimum is slower than the
                                 serial merges (its dummy readouts and its hub cost one window each) *)
                              let real = w.wr2 - w.wr1 + 1 in
                              if real + List.length w.dummies <= env.cap && (w.dummies = [] || real >= completion_min ()) then Some w else None)
                            (Surgery_windows.completions o ~c:b ~a ~lo ~hi)
                        else
                          List.filter_map (fun w -> if Surgery_windows.products o w <= env.cap then Some (win_of env ~a ~b w) else None)
                            (Surgery_windows.windows ~complete:true o ~c:b ~a ~lo ~hi) in
                      if ws = [] then (note (Printf.sprintf "wire %d + %d %s: no complete orbit set" b a v); None)
                      else Some (pr, m, rounds, { pitch = p; ml; mh; out = mh - 2; lo; hi; a; b; ws; depth; segs = [] })
                  | _ -> None))
        | _ -> None) gs in
    if Array.for_all Option.is_none per then None else Some { gs; per; pre = []; gs0 = gs }

(* every selector read of a unit with its enclosing loops (innermost first) *)
let rec reads_in binders (p : prog) : (band * (string * idx * idx) list) list = match p with
  | Stmt s ->
      let selectors=match s with CondFrame(ss,_) | CondMerge(ss,_,_) -> ss
        | StoreSrc(_,_,s) -> [s] | ParityRec(_,_,_,ss,_) -> ss | _ -> [] in
      let selectors=selectors @ List.filter_map (fun f -> f.lsel) (Qec_operand_families.factors s) in
      let binders=match s with ParityRec(v,n,_,_,_) -> (v,Lit 0,n)::binders | _ -> binders in
      List.map (fun b -> b,binders) (List.concat_map sel_bands selectors)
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
    | bs -> bs in
  let binders = if !(Optional_passes.commuting_groups.cell) then indexing binders else binders in
  let range_of l h = match lit l, lit h with Some a, Some b -> Some (a, b) | _ -> None in
  let template = match binders with
    | (u, l, h) :: _ when lit l = Some mv.lo && lit h = Some mv.hi ->
        affine ~range:(mv.lo, mv.hi) u b.lo = Some (mv.pitch, mv.out) && affine ~range:(mv.lo, mv.hi) u b.hi = Some (mv.pitch, mv.out + 2)
    | _ -> false in
  (* the read and the merge's records in cells of one alignment (both fit in [m0, m0 + P)), at disjoint offsets *)
  let other_offsets = match binders with
    | (u, l0, h0) :: _ ->
        (match range_of l0 h0 with
         | None -> false
         | Some r ->
             (match affine ~range:r u b.lo, affine ~range:r u b.hi with
              | Some (p, l), Some (p', h) -> p = mv.pitch && p' = mv.pitch && l <= h
                                             && max h mv.mh - min l mv.ml <= p && (h <= mv.ml || l >= mv.mh)
              | _ -> false))
    | [] -> false in
  template || other_offsets ||
  (let ib = List.map (fun (u, l, h) -> (u, (l, h))) binders in
   match Code_layout.interval ib b.lo, Code_layout.interval ib (fold_ (Sub (b.hi, Lit 1))) with
   | Some (x, _), Some (_, y) -> y < mv.pitch * mv.lo + mv.ml || x >= mv.pitch * (mv.hi - 1) + mv.mh
   | _ -> false)

(* ── phase 2: the rewrite ────────────────────────────────────────────────────────────────────────────── *)

(* the tail cursor of a unit: physical ancilla, syndrome and record bits, LogicalAncilla blocks *)
type cursor = { mutable phys : int; mutable syn : int; mutable recs : int; mutable logi : int }
let take (c : cursor) which n =
  let at = match which with `P -> c.phys | `S -> c.syn | `R -> c.recs | `L -> c.logi in
  (match which with `P -> c.phys <- at + n | `S -> c.syn <- at + n | `R -> c.recs <- at + n | `L -> c.logi <- at + n);
  { lo = Lit at; hi = Lit (at + n) }

(* Port blocks of a windowed loop: the CCZ blocks a trip allocates, `P v + [l, h)`, are renamed to a band of the
   unit's tail allocated once before the loops, `T + w (v - lo) + [0, w)` (w = h - l), so that a window sees the
   ports of all its trips. Every reference to them in the loop is renamed with them (they are fresh per trip and
   named only by their trip, by independence), so this is a renaming of fresh blocks. *)
let relocate v ~pitch ~l ~h ~lo ~hi ~t0 (e : idx) : idx option =
  match affine ~range:(lo, hi) v e with
  | Some (p, j) when p = pitch && l <= j && j < h ->
      let w = h - l in
      let c = t0 - w * lo + (j - l) in
      Some (fold_ (if c >= 0 then Add (Mul (Lit w, Var v), Lit c) else Sub (Mul (Lit w, Var v), Lit (- c))))
  | _ -> None
(* `port-lanes`: an allocation `P v + [l, h)` of several blocks whose blocks the loop names one at a time (the two
   ancillas of a fix-up, each prepared, measured and read by statements of its own) is laid out lane by lane, block
   j of trip v at `T + (j - l) n + (v - lo)` for the n trips: the statements over one lane are then on a band of
   blocks of their own, and a scheduler that reads a loop's blocks as a range sees two lanes apart.  Also a
   renaming of fresh blocks. *)
let relocate_lanes v ~pitch ~l ~h ~lo ~hi ~t0 (e : idx) : idx option =
  match affine ~range:(lo, hi) v e with
  | Some (p, j) when p = pitch && l <= j && j < h ->
      let c = t0 + (j - l) * (hi - lo) - lo in
      Some (fold_ (if c >= 0 then Add (Var v, Lit c) else Sub (Var v, Lit (- c))))
  | _ -> None
(* every band of LogicalAncilla blocks that a statement of the groups names inside the allocation is one block (a
   magic state on several blocks is a band of them, and its blocks stay side by side) *)
let rec blockwise v lo hi ~pitch ~l ~h (p : prog) : bool =
  let one (b : band) = match affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi with
    | Some (q, j), Some (q', j') -> not (q = pitch && l <= j && j < h) || (q' = q && j' = j + 1)
    | _ -> false in
  match p with
  | Stmt (Alloc (ALogical, b) | Magic (_, _, Some b) | PrepState (_, PFresh b)) -> one b
  | Seq (a, b) -> blockwise v lo hi ~pitch ~l ~h a && blockwise v lo hi ~pitch ~l ~h b
  | Guard (_, b) | ForRange (_, _, _, b) -> blockwise v lo hi ~pitch ~l ~h b
  | _ -> true
let rec map_lanc (f : idx -> idx option) (p : prog) : prog =
  let fac (x : lfactor) = if x.lfam = "LogicalAncilla" then (match f x.patch with Some e -> { x with patch = e } | None -> x) else x in
  let band (b : band) = match f b.lo with
    | Some lo' -> { lo = lo'; hi = fold_ (Add (lo', Sub (b.hi, b.lo))) }
    | None -> b in
  let t = List.map fac in
  let st (s : stmt) : stmt = match s with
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
    | s -> s in
  match p with
  | Stmt s -> Stmt (st s)
  | Seq (a, b) -> Seq (map_lanc f a, map_lanc f b)
  | Guard (ss, b) -> Guard (ss, map_lanc f b)
  | ForRange (x, lo, hi, b) -> ForRange (x, lo, hi, map_lanc f b)
  | p -> p

let loop v l h items = match seq items with Skip -> Skip | b -> if h <= l then Skip else ForRange (v, Lit l, Lit h, b)

(* a loop over [lo, hi) that reads moved outcome bands: cut at the windows' ends; inside a window, read its bit.
   A read is a moved merge's outcome band when it is that band on the loop's trips, `P u + [out, out + 2)` as an
   affine form over [lo, hi) ([read_ok]'s test): R1 writes `(r - 1)*P + c` in a loop from 1, a truncated
   subtraction that is not the form `P r + (c - P)` at r = 0, and its offset is negative. *)
let cut_reader u lo hi items (moved : moved list) : prog =
  let outcome_of (mv : moved) (b : band) =
    affine ~range:(lo, hi) u b.lo = Some (mv.pitch, mv.out) && affine ~range:(lo, hi) u b.hi = Some (mv.pitch, mv.out + 2) in
  let reads = List.concat_map prog_reads items in
  let rs = List.filter (fun mv -> mv.lo = lo && mv.hi = hi && List.exists (outcome_of mv) reads) moved in
  if rs = [] then loop u lo hi items
  else
    let cuts = List.sort_uniq compare (lo :: hi :: List.concat_map (fun mv ->
        List.concat_map (fun (r1, r2, _, _) -> [ r1; r2 + 1 ]) mv.segs) rs) in
    let rec segs = function
      | l :: (h :: _ as rest) ->
          let items = List.fold_left (fun items mv ->
              match List.find_opt (fun (r1, r2, _, _) -> r1 <= l && h - 1 <= r2) mv.segs with
              | Some (r1, _, c0, slope) ->
                  let at = fold_ (Add (c0, Mul (Lit slope, Sub (Var u, Lit r1)))) in
                  let bit = { lo = at; hi = fold_ (Add (at, Lit 1)) } in
                  List.map (rewrite_reads (outcome_of mv) bit mv.depth) items
              | None -> items) items rs in
          loop u l h items :: segs rest
      | _ -> [] in
    seq (segs (List.filter (fun c -> c >= lo && c <= hi) cuts))

(* the ports of a planned loop: every group allocating blocks that its two-body windows name (the CCZ state's, and
   with `uniform-fixups` each fix-up's fresh block), renamed into a band of the tail of its own; the plan's groups
   and products are renamed in place, the allocations go before the loops. A two-body product whose port no
   allocation of the loop covers stays serial. *)
let hoist_ports (cur : cursor) v lo hi (pl : plan) =
  let ports = List.filter_map (function Some ((pr : product), _, _, _) -> pr.pfac | None -> None) (Array.to_list pl.per) in
  if ports <> [] then begin
    let form (f : lfactor) = affine ~range:(lo, hi) v f.patch in
    let allocs = List.filter_map (fun (i, (g : group)) -> match g.items with
        | [ Stmt (Alloc (ALogical, b)) ] ->
            (match affine ~range:(lo, hi) v b.lo, affine ~range:(lo, hi) v b.hi with
             | Some (p, l), Some (p', h) when p = p' && l < h -> Some (i, p, l, h)
             | _ -> None)
        | _ -> None) (List.mapi (fun i g -> (i, g)) (Array.to_list pl.gs)) in
    let covers (_, p, l, h) = function Some (q, j) -> q = p && l <= j && j < h | None -> false in
    let used = List.filter (fun a -> List.exists (fun f -> covers a (form f)) ports) allocs in
    Array.iteri (fun i x -> match x with
        | Some ((pr : product), _, _, _) ->
            (match pr.pfac with
             | Some f when not (List.exists (fun a -> covers a (form f)) used) -> pl.per.(i) <- None
             | _ -> ())
        | None -> ()) pl.per;
    if used <> [] then begin
      let moved = List.map (fun (ia, pitch, l, h) ->
          let tail = take cur `L ((h - l) * (hi - lo)) in
          let lanes = !(Optional_passes.port_lanes.cell) && h - l > 1
                      && List.for_all (fun (i, (g : group)) -> i = ia || List.for_all (blockwise v lo hi ~pitch ~l ~h) g.items)
                           (List.mapi (fun i g -> (i, g)) (Array.to_list pl.gs)) in
          (ia, tail, (if lanes then relocate_lanes else relocate) v ~pitch ~l ~h ~lo ~hi ~t0:(Option.get (lit tail.lo)))) used in
      let f e = List.find_map (fun (_, _, g) -> g e) moved in
      pl.gs <- Array.mapi (fun i (g : group) ->
          if List.exists (fun (ia, _, _) -> ia = i) moved then { items = []; merge = None }
          else { g with items = List.map (map_lanc f) g.items }) pl.gs;
      Array.iteri (fun i x -> match x with
          | Some ((pr : product), m, r, mv) ->
              pl.per.(i) <- Some ({ pr with pfac = Option.map (fun (x : lfactor) ->
                  { x with patch = Option.value ~default:x.patch (f x.patch) }) pr.pfac }, m, r, mv)
          | None -> ()) pl.per;
      pl.pre <- List.map (fun (_, tail, _) -> Stmt (Alloc (ALogical, tail))) moved
    end
  end

(* the windows of one product group, with serial loops before, between and after; bands from the tail. A completed
   window (`window-completion`) lists every product in label order over its orbits (so that its system depends on
   the orbits only, and is generated once for all windows over them); a completing label d gets a dummy product with
   a fresh port in |+> (|0> for an X port), read out after the window in the other basis by one surgery of its block,
   and the data's Pauli frame on that readout (the product then the readout is the identity up to that frame:
   test/uniform_fixups.ml). Trip r's record is bit pos0 + slope (r - r1) of the window's.

   `window-runs` (with `lp-windows`), a run of blocks as one loop. Trip r is on wire b + a r, so with
   g = gcd (a, k) the labels come back every T = k/g trips, q = a/g blocks further on. The windows of q
   consecutive blocks that hold T trips, followed by shifted copies of themselves, are one loop over the copies:
   in copy s a window binds block B + q s, its family runs over v < n with the label a v + l0 (the same literals
   in every copy, since a T = q k) and the port of trip r1 + T s + v, and its bands are pitched in s. The outcome
   bits of the run are laid side by side in trip order, so a reader's bit is affine in its trip over the whole
   run and its loop is not cut inside it. The copies act on different data blocks, ports and bands, so the loop
   is the windows one after another. *)
let emit env (cur : cursor) v lo hi (g : group) ((pr : product), (_ : merged_blk), rounds, (mv : moved)) : prog =
  let k = env.wires in
  let nrounds = Option.get (lit rounds) in
  let statements ~sys ~wname ~products ~blocks ~fam ~bfam ~sanc ~chk ~syn ~sout ~rd =
    [ Stmt (Alloc (APhys, sanc));
      Stmt (Surgery { sys; wname; products; blocks; pfam = fam; bfam; sanc; sout; scommuting = true; sdistinct = true });
      Stmt (Alloc (APhys, chk));
      Stmt (ExtractSurgery (wname, rounds, chk, syn));
      Stmt (Decode (rounds, Some (CSyn, syn)));
      Stmt (Decode (rounds, Some (CRec, sout)));
      Stmt (SplitSurgery (products, fam, wname, rd)) ] in
  let one (w : win) : prog =
      let r1 = w.wr1 and r2 = w.wr2 in
      let n = r2 - r1 + 1 and nd = List.length w.dummies in
      let labels = List.init n (fun i -> mv.b + mv.a * (r1 + i) - k * w.wblk) in
      let order = if nd = 0 then labels else List.sort compare (labels @ w.dummies) in
      (* a completed single-body group measures P_d x Z_N with a fresh port N in |0> (Z_N = +1: the product's outcome) *)
      let port = match pr.pfac with
        | Some p -> Some (p.lkind, Option.get (lit p.logical))
        | None -> if nd = 0 then None else Some (Qppm_ast.Z, 0) in
      let sh = shape_of env pr.dfac.lkind order port in
      env.count <- env.count + 1; env.windows <- env.windows + 1;
      if not (List.mem sh.sys env.used) then env.used <- env.used @ [ sh.sys ];
      let wname = Printf.sprintf "%s_%d" sh.sys env.count in
      (* the dummy ports, and a completed single-body group's real ports: fresh blocks of the tail *)
      let dports = if nd = 0 then None else Some (take cur `L nd) in
      let rports = if nd > 0 && pr.pfac = None then Some (take cur `L n) else None in
      let extras = Option.value ~default:[] (Hashtbl.find_opt shape_extras sh.sys) in
      let sanc = take cur `P sh.anc in
      let chk = take cur `P sh.rows in
      let syn = take cur `S (nrounds * sh.rows) in
      let sout = take cur `R (nd + n + List.length extras) in
      let rd = take cur `R sh.anc in
      mv.segs <- (r1, r2, fold_ (Add (sout.lo, Lit w.pos0)), w.slope) :: mv.segs;
      (* the label a v + b - k B, nonnegative over the window's trips: a monus when b < k B *)
      let d = mv.b - k * w.wblk in
      let label = if d >= 0 then fold_ (Add (Mul (Lit mv.a, Var v), Lit d)) else fold_ (Sub (Mul (Lit mv.a, Var v), Lit (- d))) in
      let dfac = { pr.dfac with patch = Lit w.wblk; logical = label; bound_depth = 0; lsel = None } in
      let target = dfac :: (match pr.pfac with Some p -> [ { p with bound_depth = 0; lsel = None } ] | None -> []) in
      let pletter = match pr.pfac with Some p -> p.lkind | None -> Qppm_ast.Z in
      let dport j = { lfam = "LogicalAncilla"; patch = (match dports with Some b -> fold_ (Add (b.lo, Lit j)) | None -> Lit 0)
                    ; logical = Lit 0; lkind = pletter; bound_depth = 0; lsel = None } in
      let ddata l = { pr.dfac with patch = Lit w.wblk; logical = Lit l; bound_depth = 0; lsel = None } in
      (* the products and bound blocks: a family over the trips, or (completed) every product listed in label order *)
      let products, blocks, fam, bfam =
        if nd = 0 && extras = [] then
          ([], [ (env.data, Lit w.wblk) ], Some (v, Lit r1, Lit (r2 + 1), target),
           Option.map (fun (p : lfactor) -> (v, Lit r1, Lit (r2 + 1), p.lfam, p.patch)) pr.pfac)
        else if nd = 0 then begin
          (* a window that also measures residual rows: every product listed, the trips' in trip order, then one
             product per residual row on the slot's block; their outcome bits follow the trips' and no one reads them *)
          let port_at r = Option.map (fun (p : lfactor) ->
              { p with patch = fold_ (subst_idx [ (v, Lit r) ] p.patch); bound_depth = 0; lsel = None }) pr.pfac in
          let trips = List.mapi (fun i l -> ddata l :: Option.to_list (port_at (r1 + i))) labels in
          let residual = List.map (fun (sl, (lt, s)) ->
              if sl = 0 then [ { (ddata s) with lkind = lt } ]
              else match port_at (r1 + sl - 1) with
                | Some p -> [ { p with logical = Lit s; lkind = lt } ]
                | None -> failwith "surgery-windows: a residual row on a port slot of a window without ports") extras in
          (trips @ residual,
           (env.data, Lit w.wblk) :: (match pr.pfac with
               | Some _ -> List.init n (fun i -> let p = Option.get (port_at (r1 + i)) in (p.lfam, p.patch))
               | None -> []), None, None)
        end else begin
          let trip_of = Hashtbl.create 64 and dummy_of = Hashtbl.create 64 in
          List.iteri (fun i l -> Hashtbl.replace trip_of l (r1 + i)) labels;
          List.iteri (fun j l -> Hashtbl.replace dummy_of l j) w.dummies;
          let real_port r = match pr.pfac, rports with
            | Some p, _ -> { p with patch = fold_ (subst_idx [ (v, Lit r) ] p.patch); bound_depth = 0; lsel = None }
            | None, Some b -> { lfam = "LogicalAncilla"; patch = fold_ (Add (b.lo, Lit (r - r1))); logical = Lit 0
                              ; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }
            | None, None -> failwith "surgery-windows: a completed single-body window has no real ports" in
          let items = List.map (fun l -> match Hashtbl.find_opt trip_of l with
              | Some r -> (ddata l, real_port r)
              | None -> (ddata l, dport (Hashtbl.find dummy_of l))) order in
          (List.map (fun (x, y) -> [ x; y ]) items,
           (env.data, Lit w.wblk) :: List.map (fun (_, (y : lfactor)) -> ("LogicalAncilla", y.patch)) items, None, None)
        end in
      (* a dummy port is prepared in the eigenbasis of the other letter and read out in it *)
      let other = if pletter = Qppm_ast.X then Qppm_ast.Z else Qppm_ast.X in
      let prep, readout = match dports with
        | None -> ([], fun () -> [])
        | Some band ->
            let pc = match env.port_code with Some pc -> pc | None -> failwith "surgery-windows: a dummy port needs the port code" in
            let ps = if pletter = Qppm_ast.X then PSZero else PSPlus in
            let fresh_loop (b : band) cnt st =
              [ Stmt (Alloc (ALogical, b));
                ForRange (v ^ "_d", Lit 0, Lit cnt,
                          Stmt (PrepState (st, PFresh { lo = fold_ (Add (b.lo, Var (v ^ "_d"))); hi = fold_ (Add (b.lo, Add (Var (v ^ "_d"), Lit 1))) }))) ] in
            (fresh_loop band nd ps @ (match rports with Some rb -> fresh_loop rb n PSZero | None -> []),
             (* the dummy ports read out by one surgery of each block, in one loop over the band (each surgery's bands
                pitched by its width, after the window's); a destructive readout of one logical is admitted only at k = 1.
                Then each dummy's frame on its data label. *)
             fun () ->
               let jv = v ^ "_r" in
               let protocol = Local_plan.measurement_protocol ~code:pc ~commuting:true [ { (dport 0) with lkind = other } ] in
               let width = Local_plan.measurement_resources protocol in
               let int e = match lit e with Some n -> n | None -> failwith "surgery-windows: a dummy readout width is not literal" in
               let wp = int width.physical and ws = int width.syndrome and wr = int width.records in
               let at base w = fold_ (Add (Lit base, Mul (Lit w, Var jv))) in
               let start : Resource_frame.t =
                 { physical = at cur.phys wp; syndrome = at cur.syn ws; records = at cur.recs wr; logical = Lit cur.logi; source = Lit 0 } in
               let target = [ { (dport 0) with lkind = other; patch = fold_ (Add (band.lo, Var jv)) } ] in
               let plan = Local_plan.place_measurement ~start ~block_name:(wname ^ "D")
                   ~destination:{ Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M }
                   (Local_plan.measurement_protocol ~code:pc ~commuting:true target) in
               let r0 = cur.recs and ow = wr in   (* a surgery's records are its outcome band *)
               cur.phys <- cur.phys + nd * wp; cur.syn <- cur.syn + nd * ws; cur.recs <- cur.recs + nd * wr;
               ForRange (jv, Lit 0, Lit nd, Local_plan.measurement_body plan)
               :: List.mapi (fun j l ->
                   let hi = r0 + j * wr + ow in
                   Stmt (CondFrame ([ SelBits (CRec, { lo = Lit (hi - 2); hi = Lit hi }, mv.depth) ], [ ddata l ]))) w.dummies) in
      let readouts = readout () in
      env.log <- Printf.sprintf "window %s: %d products of block %d, trips %d .. %d%s%s" wname n w.wblk r1 r2
          (if pr.pfac = None then "" else ", each with its port")
          (if nd = 0 then "" else Printf.sprintf ", completed by %d dummy products" nd) :: env.log;
      seq (prep @ statements ~sys:sh.sys ~wname ~products ~blocks ~fam ~bfam ~sanc ~chk ~syn ~sout ~rd @ readouts) in
  let ws = Array.of_list mv.ws in
  let nw = Array.length ws in
  let rec gcd x y = if y = 0 then x else gcd y (x mod y) in
  let q = mv.a / gcd mv.a k and tper = k / gcd mv.a k in
  let port = Option.map (fun (p : lfactor) -> (p.lkind, Option.get (lit p.logical))) pr.pfac in
  let label0 (w : win) = mv.b + mv.a * w.wr1 - k * w.wblk in
  let shape (w : win) = shape_of env pr.dfac.lkind (List.init (w.wr2 - w.wr1 + 1) (fun t -> label0 w + mv.a * t)) port in
  (* the run that starts at window i: its windows in one copy and the number of copies (1: no run) *)
  let run_at i =
    if not (!(Optional_passes.lp_windows.cell) && !(Optional_passes.window_runs.cell)) then (1, 1)
    else
      let rec span m = if i + m < nw && ws.(i + m).wblk < ws.(i).wblk + q then span (m + 1) else m in
      let m = span 1 in
      let whole = ws.(i + m - 1).wr2 - ws.(i).wr1 + 1 = tper
                  && List.for_all (fun j -> ws.(i + j).wr2 + 1 = ws.(i + j + 1).wr1) (List.init (m - 1) Fun.id) in
      let copy c j = let x = ws.(i + j) and y = ws.(i + c * m + j) in
        y.wblk = x.wblk + c * q && y.wr1 = x.wr1 + c * tper && y.wr2 = x.wr2 + c * tper in
      let rec copies c = if i + (c + 1) * m <= nw && List.for_all (copy c) (List.init m Fun.id) then copies (c + 1) else c in
      let plain () = List.for_all (fun j -> let w = ws.(i + j) in
          w.dummies = [] && label0 w >= 0 && not (Hashtbl.mem shape_extras (shape w).sys)) (List.init m Fun.id) in
      if whole && plain () then (m, copies 1) else (1, 1) in
  let run i m copies : prog =
    let sv = "rv_run_" ^ v in
    let r0 = ws.(i).wr1 in
    let members = List.init m (fun j -> let w = ws.(i + j) in (w, w.wr2 - w.wr1 + 1, shape w)) in
    let sum f = List.fold_left (fun acc x -> acc + f x) 0 members in
    let pp = sum (fun (_, _, sh) -> sh.anc + sh.rows) and ps = sum (fun (_, _, sh) -> nrounds * sh.rows)
    and pd = sum (fun (_, _, sh) -> sh.anc) in
    let phys = take cur `P (copies * pp) and syns = take cur `S (copies * ps) in
    let outs = take cur `R (copies * tper) in
    let rds = take cur `R (copies * pd) in
    (* a band of copy sv: pitch sv + [base + off, base + off + width) *)
    let at (b : band) pitch off width =
      let c = Option.get (lit b.lo) + off in
      { lo = fold_ (Add (Mul (Lit pitch, Var sv), Lit c)); hi = fold_ (Add (Mul (Lit pitch, Var sv), Lit (c + width))) } in
    let offp = ref 0 and offs = ref 0 and offd = ref 0 in
    let body = List.concat_map (fun ((w : win), n, (sh : shape)) ->
        env.count <- env.count + 1; env.windows <- env.windows + copies;
        if not (List.mem sh.sys env.used) then env.used <- env.used @ [ sh.sys ];
        let wname = Printf.sprintf "%s_%d" sh.sys env.count in
        let sanc = at phys pp !offp sh.anc in
        let chk = at phys pp (!offp + sh.anc) sh.rows in
        let syn = at syns ps !offs (nrounds * sh.rows) in
        let sout = at outs tper (w.wr1 - r0) n in
        let rd = at rds pd !offd sh.anc in
        offp := !offp + sh.anc + sh.rows; offs := !offs + nrounds * sh.rows; offd := !offd + sh.anc;
        let blk = fold_ (Add (Mul (Lit q, Var sv), Lit w.wblk)) in
        let dfac = { pr.dfac with patch = blk; logical = fold_ (Add (Mul (Lit mv.a, Var v), Lit (label0 w))); bound_depth = 0; lsel = None } in
        (* the port of trip w.wr1 + tper sv + v: its block is affine in the trip *)
        let pfac = Option.map (fun (p : lfactor) ->
            let pa, pb = match affine ~range:(lo, hi) v p.patch with
              | Some f -> f | None -> failwith "surgery-windows: a port block is not affine in its trip" in
            { p with patch = fold_ (Add (Add (Mul (Lit pa, Var v), Mul (Lit (pa * tper), Var sv)), Lit (pa * w.wr1 + pb)))
                   ; bound_depth = 0; lsel = None }) pr.pfac in
        let fam = Some (v, Lit 0, Lit n, dfac :: Option.to_list pfac) in
        let bfam = Option.map (fun (p : lfactor) -> (v, Lit 0, Lit n, p.lfam, p.patch)) pfac in
        env.log <- Printf.sprintf "window %s: %d products of each of the blocks %d, %d, .. (%d of them), trips %d + %d j .. %d + %d j%s"
            wname n w.wblk (w.wblk + q) copies w.wr1 tper w.wr2 tper (if pr.pfac = None then "" else ", each with its port") :: env.log;
        statements ~sys:sh.sys ~wname ~products:[] ~blocks:[ (env.data, blk) ] ~fam ~bfam ~sanc ~chk ~syn ~sout ~rd) members in
    mv.segs <- (r0, r0 + copies * tper - 1, outs.lo, 1) :: mv.segs;
    ForRange (sv, Lit 0, Lit copies, seq body) in
  (* the windows and runs in trip order, with the serial trips before, between and after them *)
  let rec pieces acc i curtrip =
    if i >= nw then List.rev (loop v curtrip hi g.items :: acc)
    else
      let m, copies = run_at i in
      let before = loop v curtrip ws.(i).wr1 g.items in
      if copies >= 2 then
        let r = run i m copies in
        pieces (r :: before :: acc) (i + m * copies) (ws.(i + m * copies - 1).wr2 + 1)
      else
        let w = one ws.(i) in
        pieces (w :: before :: acc) (i + 1) (ws.(i).wr2 + 1) in
  seq (pieces [] 0 lo)

(* The unit: plan every loop with literal bounds, keep the merges whose records every read of the unit allows,
   then rewrite the planned loops and cut every reader. The tail widths it used, or None when it has no window. *)
let unit_rewrite env (cur : cursor) (body0 : prog) : (prog * cursor) option =
  let body = unloop body0 in
  let body = if !(Optional_passes.unroll_levels.cell) then unroll_levels body else body in
  let body = if !(Optional_passes.magic_chunks.cell) then magic_chunks (magic_chunk_size ()) body else body in
  let plans = ref [] in
  let rec plan_walk depth binders (p : prog) = match p with
    | Seq (a, b) -> plan_walk depth binders a; plan_walk depth binders b
    | Guard (_, b) -> plan_walk depth binders b
    | ForRange (v, lo, hi, b) ->
        plan_walk (depth + 1) ((v, lo, hi) :: binders) b;
        (match lit lo, lit hi with
         | Some l, Some h -> (match plan_loop env depth v l h b with Some pl -> plans := (b, (v, l, h, pl)) :: !plans | None -> ())
         | _ -> ())
    | _ -> () in
  plan_walk 0 [] body;
  let reads = reads_in [] body in
  (* keep a merge only when every read of the unit allows its move *)
  List.iter (fun (_, (_, _, _, pl)) ->
      Array.iteri (fun i x -> match x with
          | Some (_, _, _, mv) when not (List.for_all (read_ok mv) reads) ->
              env.log <- "a merge stays serial: its records are read outside its outcome band" :: env.log;
              pl.per.(i) <- None
          | _ -> ()) pl.per) !plans;
  (* the CCZ ports of each planned loop renamed into the tail, before the moved merges are known: a two-body
     product whose ports have no allocation in its loop stays serial *)
  let start = { phys = cur.phys; syn = cur.syn; recs = cur.recs; logi = cur.logi } in
  List.iter (fun (_, (v, l, h, pl)) -> hoist_ports cur v l h pl) (List.rev !plans);
  let moved = List.concat_map (fun (_, (_, _, _, pl)) -> List.filter_map (Option.map (fun (_, _, _, mv) -> mv)) (Array.to_list pl.per)) !plans in
  if moved = [] then begin cur.phys <- start.phys; cur.syn <- start.syn; cur.recs <- start.recs; cur.logi <- start.logi; None end
  else begin
    (* the window groups first (in order), so every moved merge knows its record bits before any reader is cut *)
    let emitted = ref [] in
    List.iter (fun (b, (v, l, h, pl)) ->
        Array.iteri (fun i g -> match pl.per.(i) with
            | Some x -> emitted := ((b, i), emit env cur v l h g x) :: !emitted
            | None -> ()) pl.gs) (List.rev !plans);
    (* by the loop body's identity: two equal loops of one unit are two places *)
    let emitted_of b i = snd (List.find (fun ((b', i'), _) -> b' == b && i' = i) !emitted) in
    let rec rw (p : prog) : prog = match p with
      | Seq (a, b) -> Seq (rw a, rw b)
      | Guard (ss, b) -> Guard (ss, rw b)
      | ForRange (v, lo, hi, b) ->
          (match List.assq_opt b !plans with
           | Some (_, l, h, pl) when Array.exists Option.is_some pl.per ->
               (* `trip-bodies`: from a group that is no window, the longest run of such groups that name no data
                  wire and whose trips are independent is one loop, in the body's order; otherwise each group is a
                  loop.  (A frame on a data block is left out: the trips of a loop that holds one follow one another
                  on that block.)  With `data-first` the delivery of a magic state stays a loop of its own: the
                  preparations that now follow it are not held to its trips. *)
               let n = Array.length pl.gs in
               let run i j = List.concat (List.init (j - i) (fun d -> pl.gs.(i + d).items))
               and planned i j = List.concat (List.init (j - i) (fun d -> pl.gs0.(i + d).items)) in
               let delivers i = !(Optional_passes.data_first.cell)
                                && List.exists (function Stmt (Magic _) -> true | _ -> false) pl.gs0.(i).items in
               let rec go i acc =
                 if i >= n then List.rev acc
                 else if Option.is_some pl.per.(i) then go (i + 1) (emitted_of b i :: acc)
                 else
                   let rec last j =
                     if !(Optional_passes.trip_bodies.cell) && j < n && Option.is_none pl.per.(j)
                        && not (delivers i || delivers j)
                        && List.for_all off_data (planned i (j + 1))
                        && independent ~wire:(wire_of env) v l h (planned i (j + 1)) then last (j + 1) else j in
                   let j = last (i + 1) in
                   go j (cut_reader v l h (run i j) moved :: acc) in
               seq (pl.pre @ go 0 [])
           | _ ->
               let b = rw b in
               (match lit lo, lit hi with
                | Some l, Some h -> cut_reader v l h (flatten b) moved
                | _ -> ForRange (v, lo, hi, b)))
      | p -> p in
    let out = rw body in
    Some (out, { phys = cur.phys - start.phys; syn = cur.syn - start.syn; recs = cur.recs - start.recs; logi = cur.logi - start.logi })
  end


(* ── merge-group mode (`merge-windows`) ──────────────────────────────────────────────────────────────── *)

(* With `merge-windows` (off by default) and a data code without a declared symmetry, a product group at the top of
   a unit body (no enclosing loop or guard) is measured by one surgery window when every factor is a literal X or Z
   logical of a block whose family's code is declared, and the merge has no fan. The serial group measures the
   product [rounds] times through a cat state and then extracts the merged block; the window runs [rounds] rounds
   of the merged code (kept, deformed and new checks, Surgery_generator) in place of both, and its one-bit record is
   the product. One slot per distinct (family, block) in the factors' order: one slot is a part
   (Surgery_generator.build), several a bridged or star system (Surgery_generator.generate_system). A read of the
   merge's outcome band (its last two record bits) anywhere in the unit reads the window's bit instead; a group
   whose other record bits are read, or whose records are not literal, stays serial. Bands come from the unit's
   tail as in the orbit mode. Not trusted: Qec_surgery_certificate checks every window. *)

type genv = { gproviders : (string * (Qppm_ast.pkind * int) list *
                            Qec_surgery_certificate.graph_descriptor option Lazy.t * shape Lazy.t) list
            ; ggraphs : (surgery_part * Qec_surgery_certificate.graph_descriptor option Lazy.t) list
            ; mutable gorder : string list; mutable gused : string list; mutable gcount : int; mutable gauthored : int
            ; mutable glog : string list; mutable gunit : string }

let genv_catalog codes declarations =
  let parts = List.filter_map (function SPart p -> Some p | _ -> None) declarations in
  let syms = List.filter_map (function SSym y -> Some y | _ -> None) declarations in
  let graphs = List.map (fun p -> p, lazy (Qec_surgery_certificate.graph_of_part ~syms codes p)) parts in
  let providers = List.filter_map (function
    | SSystem s when s.smeasures = 1 && s.sbridges = 0 && s.sfamily = None ->
        (match List.filter_map (function SrSlot (a,b,p) -> Some (a,b,p) | _ -> None) s.srows,
               List.filter_map (function SrProduct (g,ps) -> Some (g,ps) | _ -> None) s.srows with
         | [(0,1,pname)], [(0,[(0,g)])] ->
             Option.bind (List.find_opt (fun p -> p.pname = pname) parts) (fun p ->
               match List.filter_map (function PrGives (j,false,ops,_,_) when j = g -> Some ops | _ -> None) p.prows with
               | [ops] -> Some (p.pcode, List.sort compare ops, List.assoc p graphs, lazy (
                   match Lazy.force (List.assoc p graphs) with
                   | None -> raise (Surgery_generator.Refused ("authored provider " ^ s.sname ^ ": unsupported graph shape"))
                   | Some graph ->
                       let rows = Array.length graph.gd_base + Array.length graph.gd_new + Array.length graph.gd_cycles in
                       (match Qec_surgery_certificate.select_graph_protocol ~syms ~codes ~parts:[p] ~system:s ~check_rows:rows () with
                        | Some _ -> ()
                        | None -> raise (Surgery_generator.Refused ("authored provider " ^ s.sname ^ ": unsupported graph system")));
                       { decls = []; sys = s.sname; anc = p.pancilla; rows }))
               | _ -> None)
         | _ -> None)
    | _ -> None) declarations in
  { gproviders = providers; ggraphs = graphs; gorder = []; gused = []; gcount = 0; gauthored = 0; glog = []; gunit = "program" }

let genv (file:qec_file) = genv_catalog file.codes file.fsurgery

let has_authored_graph env code =
  List.exists (fun (p,graph) -> String.lowercase_ascii p.pcode = String.lowercase_ascii code &&
    Lazy.force graph <> None) env.ggraphs

(* the code of each family a unit names, from its formals (a gadget's or the program's) *)
let family_codes (file : qec_file) (formals : formal list) : (string * Code.block) list =
  let find c = List.find_opt (fun (b : Code.block) -> String.lowercase_ascii b.name = String.lowercase_ascii c) file.codes in
  List.filter_map (function FFam (c, _, fam) -> Option.map (fun b -> (fam, b)) (find c) | _ -> None) formals

(* Prefer an exact authored cyclic graph. A catalog that supplies such a graph
   for a code must cover its requested product explicitly; generated fallback
   remains available only for codes without authored graph providers. *)
let gshape (env : genv) (slots : (Code.block * (Qppm_ast.pkind * int) list) list) : shape =
  let provider = match slots with
    | [(code,ops)] -> List.find_opt (fun (name,want,graph,_) ->
        String.lowercase_ascii name = String.lowercase_ascii code.Code.name && List.sort compare ops = want && Lazy.force graph <> None) env.gproviders
    | _ -> None in
  match provider with
  | Some (_,_,_,shape) -> Lazy.force shape
  | None ->
  if List.exists (fun ((c:Code.block),_) -> has_authored_graph env c.name) slots then
    raise (Surgery_generator.Refused "authored graph catalog has no exact one-slot provider for this product; generic replacement refused");
  let key = "M|" ^ String.concat ";" (List.map (fun ((c : Code.block), h) ->
      c.name ^ ":" ^ String.concat "," (List.map (fun (l, i) -> Qppm_ast.pkind_pretty l ^ string_of_int i) h)) slots) in
  if not (List.mem key env.gorder) then env.gorder <- env.gorder @ [ key ];
  match Hashtbl.find_opt shape_cache key with
  | Some s -> s
  | None ->
      let name = Printf.sprintf "WM%d" (Hashtbl.length shape_cache) in
      let codes = List.map fst slots in
      let code_of n = List.find (fun (c : Code.block) -> c.name = n) codes in
      let s = match slots with
        | [ (c, h) ] ->
            let w = (Surgery_generator.build ~name c [ h ]).Surgery_generator.window in
            { decls = [ SPart w.part; SSystem w.system ]; sys = w.system.sname; anc = w.part.pancilla
            ; rows = rows_of code_of [ w.part ] [ w.part.pname ] }
        | _ ->
            let w = Surgery_generator.generate_system ~name codes
                [ List.concat (List.mapi (fun j (_, h) -> List.map (fun (l, i) -> (j, l, i)) h) slots) ] in
            let parts = List.concat_map (function SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> p) | _ -> []) w.bsystem.srows in
            let anc = w.bsystem.sbridges + List.fold_left (fun acc pn ->
                acc + (List.find (fun (p : surgery_part) -> p.pname = pn) w.parts).pancilla) 0 parts in
            { decls = List.map (fun p -> SPart p) w.parts @ [ SSystem w.bsystem ]; sys = w.bsystem.sname; anc
            ; rows = rows_of code_of w.parts parts } in
      Hashtbl.replace shape_cache key s;
      s

(* the slots of a product: one per (family, block) in the factors' order, each with its halves; None when a factor
   is not a literal X or Z logical of a declared code *)
let gslots codes (t : ltarget) =
  let rec go acc = function
    | [] -> Some acc
    | (f : lfactor) :: rest ->
        (match List.assoc_opt f.lfam codes, lit f.logical with
         | Some code, Some l when f.lsel = None && List.mem f.lkind [ Qppm_ast.X; Qppm_ast.Z ] && l >= 0 && l < code.Code.k ->
             let rec add = function
               | [] -> [ ((f.lfam, f.patch), code, [ (f.lkind, l) ]) ]
               | ((fam, p), c, h) :: r when fam = f.lfam && same p f.patch -> ((fam, p), c, h @ [ (f.lkind, l) ]) :: r
               | x :: r -> x :: add r in
             go (add acc) rest
         | _ -> None) in
  go [] t

(* Both tail placement and native reservation emit this same serialized protocol.
   In graph mode the adjacent decode/decode/split is one joint decoder bundle. *)
let gwindow_body ~shape ~wname ~target ~blocks ~rounds ~sanc ~chk ~syn ~sout ~rd =
  [ Stmt (Alloc (APhys, sanc));
    Stmt (Surgery { sys=shape.sys;wname;products=[target];blocks;pfam=None;bfam=None;
      sanc;sout;scommuting=true;sdistinct=true });
    Stmt (Alloc (APhys,chk));
    Stmt (ExtractSurgery(wname,rounds,chk,syn));
    Stmt (Decode(rounds,Some(CSyn,syn)));
    Stmt (Decode(rounds,Some(CRec,sout)));
    Stmt (SplitSurgery([target],None,wname,rd)) ]

(* one unit in merge-group mode: the windows of its top-level groups, every read of their outcome bands rewritten *)
let gunit_rewrite (env : genv) codes (cur : cursor) (body : prog) : (prog * cursor) option =
  let start = { phys = cur.phys; syn = cur.syn; recs = cur.recs; logi = cur.logi } in
  let reads = reads_in [] body in
  let read_range ((b : band), binders) =
    let ib = List.map (fun (u, l, h) -> (u, (l, h))) binders in
    match Code_layout.interval ib b.lo, Code_layout.interval ib (fold_ (Sub (b.hi, Lit 1))) with
    | Some (x, _), Some (_, y) -> Some (x, y)
    | _ -> None in
  let moved = ref [] in
  let serial_note why = env.glog <- Printf.sprintf "%s: a merge stays serial: %s" env.gunit why :: env.glog in
  let one (g : group) : prog list =
    match g.merge with
    | Some (t, m, rounds) when m.mfan = None && lit rounds <> None ->
        (match lit m.mout.lo, lit m.mout.hi, gslots codes t with
         | Some ml, Some mh, Some slots when mh - ml >= 2 ->
             let out = { lo = Lit (mh - 2); hi = Lit mh } in
             let reads_ok = List.for_all (fun ((b, _) as r) ->
                 same_band b out || (match read_range r with Some (x, y) -> y < ml || x >= mh | None -> false)) reads in
             if not reads_ok then (serial_note "its records are read outside its outcome band"; g.items)
             else
               (match (try Ok (gshape env (List.map (fun (_, c, h) -> (c, h)) slots))
                       with Surgery_generator.Refused why | Qec_surgery_certificate.Invalid why -> Error why) with
                | Error why -> serial_note why; g.items
                | Ok sh ->
                    env.gcount <- env.gcount + 1;
                    if sh.decls = [] then env.gauthored <- env.gauthored + 1;
                    if not (List.mem sh.sys env.gused) then env.gused <- env.gused @ [ sh.sys ];
                    let wname = Printf.sprintf "%s_%d" sh.sys env.gcount in
                    let sanc = take cur `P sh.anc in
                    let chk = take cur `P sh.rows in
                    let syn = take cur `S (Option.get (lit rounds) * sh.rows) in
                    let sout = take cur `R 1 in
                    let rd = take cur `R sh.anc in
                    let target = List.map (fun (f : lfactor) -> { f with bound_depth = 0; lsel = None }) t in
                    moved := (out, sout) :: !moved;
                    env.glog <- Printf.sprintf "window %s: %s, %d slot(s)%s" wname env.gunit (List.length slots)
                        (if sh.decls = [] then ", exact authored graph provider" else ", generated provider") :: env.glog;
                    gwindow_body ~shape:sh ~wname ~target ~blocks:(List.map (fun (b,_,_) -> b) slots)
                      ~rounds ~sanc ~chk ~syn ~sout ~rd)
         | _ -> serial_note "its record bands or logical operands are symbolic or unsupported"; g.items)
    | _ -> g.items in
  let rewritten = seq (List.concat_map one (groups (flatten body))) in
  if !moved = [] then begin
    cur.phys <- start.phys; cur.syn <- start.syn; cur.recs <- start.recs; cur.logi <- start.logi; None
  end else
    let rewritten = List.fold_left (fun p (old, bit) -> rewrite_reads (same_band old) bit 0 p) rewritten !moved in
    Some (rewritten, { phys = cur.phys - start.phys; syn = cur.syn - start.syn; recs = cur.recs - start.recs
                     ; logi = cur.logi - start.logi })

(* Checked native providers are selected before loop/call allocation. Their
   source-cell result is part of that same plan, so no private serial outcome
   must be found and rewritten afterwards. Public [apply] still never enlarges
   an arbitrary serialized QEC interval. *)
let native_graph_lowerer ~catalog:(codes,declarations) lower =
  let env=genv_catalog codes declarations in
  let alternatives=Hashtbl.create 8 in
  let shapes code kind =
    if code.Code.k > cap () then
      failwith "native graph readout: residue count exceeds the existing surgery-window cap";
    let key=code.Code.name,kind in
    match Hashtbl.find_opt alternatives key with
    | Some shapes -> shapes
    | None ->
        let shapes=List.init code.k (fun j -> gshape env [code,[kind,j]]) in
        Hashtbl.add alternatives key shapes; shapes in
  fun ~quiet ->
    let emitted=Hashtbl.create 16 and next=ref 0 in
    let provide (p:Local_plan.measurement_protocol) block_name (dst:Qppm_ast.csite) ~source_store =
      match p.target with
      | [f] when f.lsel=None && List.mem f.lkind [Qppm_ast.X;Qppm_ast.Z] ->
          (match List.assoc_opt f.lfam p.codes with
           | Some code when has_authored_graph env code.name ->
               let choices = match fold_ f.logical with
                 | Lit j when f.lfam="LogicalAncilla" && j>=0 && j<code.Code.k ->
                     Some(false,[j,gshape env [code,[f.lkind,j]]])
                 | Mod(_,Lit k) when f.lfam<>"LogicalAncilla" && source_store && k=code.Code.k && k>1 ->
                     Some(true,List.mapi(fun j sh->j,sh)(shapes code f.lkind))
                 | _ -> None in
               Option.map (fun (dispatch,ss) ->
                 if p.phase<>None then failwith "native graph readout: phased parent extraction is unsupported";
                 let declared=List.find_opt (fun (c:Code.block) -> c.name=code.name) codes in
                 if declared<>Some code then failwith "native graph readout: native code differs from its provider catalog";
                 let rounds=match lit p.rounds with Some n when n>0 -> n
                   | _ -> failwith "native graph readout: rounds must be a positive literal" in
                 let resources : Resource_frame.t =
                   {syndrome=Lit(List.fold_left (fun n (_,s) -> max n (checked_mul rounds s.rows)) 0 ss);
                    physical=Lit(List.fold_left (fun n (_,s) -> max n (checked_add s.anc s.rows)) 0 ss);
                    records=Lit(List.fold_left (fun n (_,s) -> max n (checked_add 1 s.anc)) 0 ss);
                    logical=Lit 0;source=Lit 0} in
                 incr next;
                 let id= !next in
                 let name=block_name ^ "NativeGraph" ^ string_of_int id in
                 let output (start:Resource_frame.t)=Local_plan.band start.records (Lit 1) in
                 let binding ~(start:Resource_frame.t) ~depth =
                   if source_store then SelSrc(dst.creg,fold_(of_gexpr dst.cidx))
                   else SelBits(CRec,output start,depth) in
                 let body ~(start:Resource_frame.t) ~depth =
                   let branch (j,sh) =
                     let target=[{f with logical=Lit j;lsel=None}] in
                     let sanc=Local_plan.band start.physical (Lit sh.anc) in
                     let chk=Local_plan.band sanc.hi (Lit sh.rows) in
                     let syn=Local_plan.band start.syndrome (Lit(checked_mul rounds sh.rows)) in
                     let sout=output start in
                     let rd=Local_plan.band sout.hi (Lit sh.anc) in
                     let wname=name ^ "Arm" ^ string_of_int j in
                     Hashtbl.replace emitted wname (id,dispatch);
                     let store=if source_store then
                       [Stmt(StoreSrc(dst.creg,fold_(of_gexpr dst.cidx),SelBits(CRec,sout,depth)))] else [] in
                     let body=seq(gwindow_body ~shape:sh ~wname ~target ~blocks:[f.lfam,f.patch]
                         ~rounds:p.rounds ~sanc ~chk ~syn ~sout ~rd @ store) in
                     if not dispatch then body else
                     (* Source parsers reserve rv_: source names cannot capture
                        this unused arm binder. Private literal readouts need no arm. *)
                     ForRange("rv_nativeGraphChoice" ^ string_of_int id ^ "_" ^ string_of_int j,
                       Lit 0,fold_(idx_equal f.logical (Lit j)),body) in
                   seq(List.map branch ss) in
                 {Local_plan.resources;body;binding}) choices
           | _ -> None)
      | _ -> None in
    let lowered=Local_plan.with_measurement_provider provide (fun () -> lower ~quiet) in
    (* Native lowering may retry as it discovers kept source registers. Count
       only the selected bodies that survive in the final emitted file. *)
    let sites=Hashtbl.create 16 and fixed=Hashtbl.create 16 and arms=ref 0 in
    let rec count = function
      | Stmt(Surgery s) -> (match Hashtbl.find_opt emitted s.wname with
          | Some (id,dispatch) -> Hashtbl.replace sites id ();
              if dispatch then incr arms else Hashtbl.replace fixed id ()
          | None -> ())
      | Seq(a,b) -> count a;count b
      | ForRange(_,_,_,b) | Guard(_,b) -> count b
      | _ -> () in
    count lowered.Rules1.file.body;
    List.iter (fun (g:gadget) -> count g.gbody) lowered.file.gadgets;
    lowered,[Printf.sprintf "native graph readouts: %d source measurements, %d exact residue arms, %d fixed singleton sites; native allocation, result bindings and source loops retained"
       (Hashtbl.length sites) !arms (Hashtbl.length fixed)]

(* ── the pass over a file ─────────────────────────────────────────────────────────────────────────────── *)

(* every call passes rv_database through (the callee's own formal) or 0, and the program passes 0 *)
let db_zero (file : qec_file) : bool =
  let pos = Hashtbl.create 64 in
  List.iter (fun (g : gadget) ->
      let names = List.filter_map (function FIdx x -> Some x | _ -> None) g.gformals in
      let rec find i = function [] -> None | x :: r -> if x = "rv_database" then Some i else find (i + 1) r in
      Option.iter (fun i -> Hashtbl.replace pos g.gname i) (find 0 names)) file.gadgets;
  let ok = ref true in
  let rec walk inside (p : prog) = match p with
    | Call (n, args) ->
        (match Hashtbl.find_opt pos n with
         | Some i -> (match List.nth_opt args i with
             | Some (Lit 0) -> ()
             | Some (Var "rv_database") when inside -> ()
             | _ -> ok := false)
         | None -> ())
    | Seq (a, b) -> walk inside a; walk inside b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk inside b
    | _ -> () in
  walk false file.body;
  List.iter (fun (g : gadget) -> walk (Hashtbl.mem pos g.gname) g.gbody) file.gadgets;
  !ok

(* `literal-families`: where rv_database is 0 (`db_zero`), a family merge's members and its extraction's block range
   are written without it.  The windows of this pass already name their blocks that way; a family merge is not a
   window, and its members' blocks and labels are literals in a copy with literal formals only once the base is
   gone.  The fixed factors, the bands and every other statement are unchanged.  It does not need the windows:
   prepare_qec runs it on a lowering without them too, so a windowed stage and its serial stage name the same
   members. *)
let literal_families (file : qec_file) : qec_file * string list =
  if not (!(Optional_passes.literal_families.cell) && db_zero file) then (file, []) else
  let n = ref 0 in
  let z e = fold_ (subst_idx [ ("rv_database", Lit 0) ] e) in
  let stmt (s : stmt) : stmt = match s with
    | MergeOp (t, Some ({ mfan = Some fn; _ } as m)) ->
        incr n;
        MergeOp (t, Some { m with mfan = Some { fn with ffactor = { fn.ffactor with patch = z fn.ffactor.patch; logical = z fn.ffactor.logical } } })
    | Extract (r, Some ({ erange = Some (fam, b); _ } as e)) ->
        Extract (r, Some { e with erange = Some (fam, { lo = z b.lo; hi = z b.hi }) })
    | s -> s in
  let rec walk (p : prog) : prog = match p with
    | Stmt s -> Stmt (stmt s)
    | Seq (a, b) -> Seq (walk a, walk b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, walk b)
    | Guard (ss, b) -> Guard (ss, walk b)
    | p -> p in
  let file = { file with body = walk file.body; gadgets = List.map (fun (g : gadget) -> { g with gbody = walk g.gbody }) file.gadgets } in
  (file, if !n = 0 then [] else [ Printf.sprintf "literal-families: %d family merges written without rv_database" !n ])

(* `literal-base`: where rv_database is 0 (`db_zero`), every statement of a gadget is written without it, and every
   call passes 0.  A frame update on wire w of a gadget names `LogicData[(rv_database + w)/k][(rv_database + w)%k]`:
   with the base a formal the staged compiler cannot tell which blocks a gadget's frames touch, takes the whole
   register, and a call on other blocks waits for them; without it the block is a literal or a quotient of the
   loop index, which it bounds.  A statement the substitution does not know (a window's, a family merge, which
   `literal-families` writes) is left as it is.  Like `literal-families` it does not need the windows: prepare_qec
   runs it on a lowering without them too, so a windowed stage and its serial stage name the same wires. *)
let literal_base (file : qec_file) : qec_file * string list =
  if not (!(Optional_passes.literal_base.cell) && db_zero file) then (file, []) else
  let env = [ ("rv_database", Lit 0) ] in
  let n = ref 0 in
  let rec walk (p : prog) : prog = match p with
    | Stmt s -> (try Stmt (sstmt env s) with Unsupported -> p)
    | Seq (a, b) -> Seq (walk a, walk b)
    | ForRange (v, lo, hi, b) -> ForRange (v, si env lo, si env hi, walk b)
    | Guard (ss, b) -> Guard (List.map (ssel env) ss, walk b)
    | Call (c, args) -> Call (c, List.map (si env) args)
    | p -> p in
  let gadgets = List.map (fun (g : gadget) ->
      if not (List.mem (FIdx "rv_database") g.gformals) then g else
      let b = walk g.gbody in
      if b <> g.gbody then incr n;
      { g with gbody = b }) file.gadgets in
  ({ file with gadgets }, if !n = 0 then [] else [ Printf.sprintf "literal-base: %d gadgets written without rv_database" !n ])

let make_env (file : qec_file) : (env, string) result =
  let data_code = List.find_map (function FFam (c, _, name) when name <> "LogicalAncilla" -> Some (c, name) | _ -> None) file.prog_formals in
  let sym = Option.bind data_code (fun (c, _) ->
      List.find_map (function SSym y when String.lowercase_ascii y.ycode = String.lowercase_ascii c -> Some y | _ -> None) file.fsurgery) in
  let find c = List.find_opt (fun (b : Code.block) -> String.lowercase_ascii b.name = String.lowercase_ascii c) file.codes in
  match data_code, sym with
  | Some (cname, data), Some y ->
      (match find cname with
       | None -> Error ("surgery-windows: no code " ^ cname)
       | Some code ->
           let k = code.k and m = y.yorder and stride = y.ystride in
           let shift = { Surgery_generator.perm = Array.init code.n (fun q -> sym_cyc m q 1); order = m
                       ; label = Array.init (2 * k) (fun j -> if j < k then sym_label stride m j 1 else k + sym_label stride m (j - k) 1)
                       ; sym_name = y.yname; stride } in
           let port_code = Option.bind (List.find_map (function FFam (c, _, "LogicalAncilla") -> Some c | _ -> None) file.prog_formals) find in
           let wires = Rules1.data_per_block code in
           let idle = residual_idle file ~kc:(stride * m)
               ~families:(data :: (match port_code with Some pc when pc.name = code.name -> [ "LogicalAncilla" ] | _ -> [])) in
           let providers = genv file in
           if has_authored_graph providers code.name ||
               (match port_code with Some c -> has_authored_graph providers c.name | None -> false) then
             Error "surgery-windows: an authored graph provider requires exact merge-window selection; orbit generation is disabled for its code"
           else if wires <> k && not !(Optional_passes.lp_windows.cell) then
             Error "surgery-windows: a layout of fewer wires a block than the code's labels (--wires-per-block) needs lp-windows"
           else
           Ok { code; port_code; orbits = { Surgery_windows.k = wires; ell = m; nfree = stride }; shift; data; wires; idle; db_zero = db_zero file
              ; cap = cap (); order = []; used = []; count = 0; windows = 0; log = []; unit_name = "program" })
  | _ -> Error "surgery-windows: the data family's code declares no symmetry; nothing changed"

(* the tail widths a unit's windows take, in R1's coordinates *)
let widths (c : cursor) : Recursive_contract.resources =
  { syndrome = Lit c.syn; physical = Lit c.phys; logical = Lit c.logi; records = Lit c.recs; source = Lit 0 }

(* merge-group mode over a file: the tails ([gplan]) and the windows in them ([gapply]) *)
let gplan (file : qec_file) : (string * Recursive_contract.resources) list * string list =
  let env = genv file in
  let needs = List.filter_map (fun (g : gadget) ->
      env.gunit <- g.gname;
      match gunit_rewrite env (family_codes file (g.gformals @ file.prog_formals)) { phys = 0; syn = 0; recs = 0; logi = 0 } g.gbody with
      | Some (_, used) -> Some (g.gname, widths used)
      | None -> None) file.gadgets in
  (needs, List.rev env.glog)

(** The frame tail each gadget's windows need (gadgets with no window are absent). The program body is not
    planned here: its windows are placed after its own bands by [apply]. Without a symmetry, `merge-windows`
    plans the merge-group mode. *)
let plan (file : qec_file) : (string * Recursive_contract.resources) list * string list =
  match make_env file with
  | Error m -> if !(Optional_passes.merge_windows.cell) then gplan file else ([], [ m ])
  | Ok env ->
      let needs = List.filter_map (fun (g : gadget) ->
          env.unit_name <- g.gname;
          match unit_rewrite env { phys = 0; syn = 0; recs = 0; logi = 0 } g.gbody with
          | Some (_, used) -> Some (g.gname, widths used)
          | None -> None) file.gadgets in
      (needs, List.rev env.log)

(* the end of every band a body names, per register: where a program body's windows may start *)
let band_ends (body : prog) : cursor option =
  let c = { phys = 0; syn = 0; recs = 0; logi = 0 } and ok = ref true in
  let note r (b : band) = match lit b.hi with
    | Some h -> (match r with RAnc -> c.phys <- max c.phys h | RSyn -> c.syn <- max c.syn h | RC -> c.recs <- max c.recs h | RLanc -> c.logi <- max c.logi h)
    | None -> ok := false in
  let rec walk binders (p : prog) = match p with
    | Stmt s -> (match stmt_info ~wire:(fun _ -> Some (Lit 0)) s with
        | Some (bands, _) -> List.iter (fun (r, (b : band)) ->
            let ib = List.map (fun (u, l, h) -> (u, (l, h))) binders in
            match Code_layout.interval ib (fold_ (Sub (b.hi, Lit 1))) with
            | Some (_, y) -> note r { b with hi = Lit (y + 1) }
            | None -> ok := false) bands
        | None -> ok := false)
    | Seq (a, b) -> walk binders a; walk binders b
    | ForRange (u, l, h, b) -> walk ((u, l, h) :: binders) b
    | Guard (_, b) -> walk binders b
    | Call _ -> ok := false
    | Skip -> () in
  walk [] body;
  if !ok then Some c else None

(** The pass over a file: windows in every gadget whose tail R1 reserved ([tails]: its start and the reserved
    widths, which must be exactly what [plan] asked for), and in the program body after its own bands. The code
    of the data family and its declared `symmetry` decide the orbits; without a symmetry nothing changes. *)
let rec apply ?(tails : string -> (Recursive_contract.resources * Recursive_contract.resources) option = fun _ -> None)
    (file : qec_file) : qec_file * string list =
  match make_env file with
  | Error m -> if !(Optional_passes.merge_windows.cell) then gapply ~tails file else (file, [ m ])
  | Ok env ->
      let as_int e = match lit e with Some n -> n | None -> -1 in
      let gadgets = List.map (fun (g : gadget) ->
          match tails g.gname with
          | None -> g
          | Some (start, reserved) ->
              let cur = { phys = as_int start.physical; syn = as_int start.syndrome; recs = as_int start.records; logi = as_int start.logical } in
              if cur.phys < 0 || cur.syn < 0 || cur.recs < 0 || cur.logi < 0 then begin
                env.log <- Printf.sprintf "gadget %s: its tail starts at a symbolic offset; no window" g.gname :: env.log; g
              end else
                (env.unit_name <- g.gname;
                 match unit_rewrite env cur g.gbody with
                 | None -> g
                 | Some (b, used) ->
                     if widths used <> { reserved with source = Lit 0 } then
                       failwith (Printf.sprintf "surgery-windows: gadget %s: its windows take %s, R1 reserved %s" g.gname
                                   (String.concat ", " (List.map Gexpr.pp [ (widths used).physical; (widths used).syndrome; (widths used).records; (widths used).logical ]))
                                   (String.concat ", " (List.map Gexpr.pp [ reserved.physical; reserved.syndrome; reserved.records; reserved.logical ])));
                     { g with gbody = b })) file.gadgets in
      let file = { file with gadgets } in
      let file = match band_ends (unloop file.body) with
        | None -> file
        | Some ends ->
            let cur = { phys = ends.phys; syn = ends.syn; recs = ends.recs; logi = ends.logi } in
            env.unit_name <- "program";
            (match unit_rewrite env cur file.body with
             | None -> file
             | Some (b, _) ->
                 let grow old n = match old with Some e -> Some (fold_ (Qec_ast.max_idx e (Lit n))) | None -> Some (Lit n) in
                 let prog_formals = List.map (function
                     | FFam (c, n, "LogicalAncilla") -> FFam (c, fold_ (Qec_ast.max_idx n (Lit cur.logi)), "LogicalAncilla")
                     | f -> f) file.prog_formals in
                 { file with body = b; prog_formals; prog_c = grow file.prog_c (max cur.syn cur.recs); prog_anc = grow file.prog_anc cur.phys }) in
      let decls = List.concat_map (fun key -> let s = Hashtbl.find shape_cache key in
                                    if List.mem s.sys env.used then s.decls else []) env.order in
      ({ file with fsurgery = append_declarations file.fsurgery decls },
       List.rev env.log @ [ Printf.sprintf "surgery-windows: %d windows of %d shapes%s" env.windows (List.length env.used)
                              (if env.count = env.windows then "" else Printf.sprintf ", written as %d statements" env.count) ])

(* merge-group mode: windows in every gadget whose tail R1 reserved, and in the program body after its own bands *)
and gapply ~tails (file : qec_file) : qec_file * string list =
  let env = genv file in
  let as_int e = match lit e with Some n -> n | None -> -1 in
  let gadgets = List.map (fun (g : gadget) ->
      env.gunit <- g.gname;
      match tails g.gname with
      | None -> g
      | Some (start, reserved) ->
          let cur = { phys = as_int start.physical; syn = as_int start.syndrome; recs = as_int start.records; logi = as_int start.logical } in
          if cur.phys < 0 || cur.syn < 0 || cur.recs < 0 || cur.logi < 0 then begin
            env.glog <- Printf.sprintf "gadget %s: its tail starts at a symbolic offset; no window" g.gname :: env.glog; g
          end else
            (match gunit_rewrite env (family_codes file (g.gformals @ file.prog_formals)) cur g.gbody with
             | None -> g
             | Some (b, used) ->
                 if widths used <> { reserved with source = Lit 0 } then
                   failwith (Printf.sprintf "merge-windows: gadget %s: its windows take %s, R1 reserved %s" g.gname
                               (String.concat ", " (List.map Gexpr.pp [ (widths used).physical; (widths used).syndrome; (widths used).records; (widths used).logical ]))
                               (String.concat ", " (List.map Gexpr.pp [ reserved.physical; reserved.syndrome; reserved.records; reserved.logical ])));
                 { g with gbody = b })) file.gadgets in
  let file = { file with gadgets } in
  env.gunit <- "program";
  let file = match band_ends file.body with
    | None -> file
    | Some ends ->
        let cur = { phys = ends.phys; syn = ends.syn; recs = ends.recs; logi = ends.logi } in
        (match gunit_rewrite env (family_codes file file.prog_formals) cur file.body with
         | None -> file
         | Some (b, _) ->
             let grow old n = match old with Some e -> Some (fold_ (Qec_ast.max_idx e (Lit n))) | None -> Some (Lit n) in
             { file with body = b; prog_c = grow file.prog_c (max cur.syn cur.recs); prog_anc = grow file.prog_anc cur.phys }) in
  let decls = List.concat_map (fun key -> let s = Hashtbl.find shape_cache key in
                                if List.mem s.sys env.gused then s.decls else []) env.gorder in
  ({ file with fsurgery = append_declarations file.fsurgery decls },
   List.rev env.glog @ [ Printf.sprintf "merge-windows: %d windows of %d shapes" env.gcount (List.length env.gused);
     Printf.sprintf "merge-windows coverage: %d exact authored graph sites; %d serial merge sites remain (static bodies, calls not expanded; nested/guarded or unsupported sites remain serial)"
       env.gauthored (Qec_print.count_file file).merges ])

(** The pass as prepare_qec runs it: [lower ~quiet] lowers the whole source, and [syms] carries additional
    authored surgery declarations (the original symmetry-only callers remain supported). The first lowering is planned; when a gadget's windows need a tail the
    source is lowered again with the tails reserved (Rules1.tail_reserve, emptied again afterwards) and the
    windows are placed there. A lowering that does not record tails gets no gadget window. *)
let lower_with_windows ~(lower : quiet:bool -> Rules1.result) ~(syms : surgery_decl list) : Rules1.result * string list =
  let with_syms (l : Rules1.result) = { l.Rules1.file with fsurgery = append_declarations l.Rules1.file.fsurgery syms } in
  Hashtbl.reset Rules1.tail_reserve;
  Hashtbl.reset Rules1.tail_start;
  let first = lower ~quiet:false in
  let needs, plan_log = plan (with_syms first) in
  List.iter (fun (g, r) -> Hashtbl.replace Rules1.tail_reserve g r) needs;
  let reserved = List.map (fun (g, (r : Recursive_contract.resources)) ->
      Printf.sprintf "surgery-windows: gadget %s reserves a tail of %s ancilla qubits, %s syndrome bits, %s record bits and %s LogicalAncilla blocks"
        g (Gexpr.pp r.physical) (Gexpr.pp r.syndrome) (Gexpr.pp r.records) (Gexpr.pp r.logical)) needs in
  let lowered = if needs = [] then first else lower ~quiet:true in
  let tails g = match Hashtbl.find_opt Rules1.tail_reserve g, Hashtbl.find_opt Rules1.tail_start g with
    | Some r, Some s -> Some (s, r) | _ -> None in
  let missing = List.filter_map (fun (g, _) -> if tails g = None then Some ("surgery-windows: gadget " ^ g ^ ": its lowering recorded no tail; no window") else None) needs in
  let file, log = Fun.protect ~finally:(fun () -> Hashtbl.reset Rules1.tail_reserve) (fun () -> apply ~tails (with_syms lowered)) in
  let plan_notes = List.filter (fun l -> not (String.length l > 7 && String.sub l 0 7 = "window ")) plan_log in
  ({ lowered with Rules1.file = file }, List.map (fun l -> "surgery-windows plan: " ^ l) plan_notes @ reserved @ missing @ log)

let lower_with_native_windows ~catalog ~lower ~syms =
  if not !(Optional_passes.merge_windows.cell) then lower_with_windows ~lower ~syms else
  let native=native_graph_lowerer ~catalog lower and notes=ref [] in
  let lower ~quiet = let result,log=native ~quiet in notes:=log;result in
  let result,log=lower_with_windows ~lower ~syms in
  result,!notes @ log
