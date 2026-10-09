(* The `surgery-windows` pass (`--opt surgery-windows`, QEC -> QEC after R1; off by default): whole-orbit surgery
   windows, variant A. Design: FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/
   WINDOWS_A.md.

   A loop `for lo <= v < hi` (literal bounds) of R1's output whose body is a sequence of GROUPS (a product group:
   the allocs, the merge, its extraction, decodes and split; or one other statement) is FISSIONED into one loop
   per group when the trips are provably independent: every band of the body is `P * v + [l, h)` with
   0 <= l <= h <= P, one pitch per register. A product group measuring one data factor on wire `c + a * v` (a
   dividing the code's free-orbit count) is cut, per block, into the trips whose labels form complete whole
   orbits (Surgery_windows.windows ~complete:true, a contiguous trip range), each measured by one window in trip
   order, and the trips before, between and after, which keep the serial loop. A later group that reads the
   merge's outcome band (its last two record bits) is cut at the same points and reads the window's one-bit
   record instead. A merge whose record band is read in any other way stays serial.

   Everything is symbolic in v: affine forms checked at three points, literal bounds and the arithmetic of
   Surgery_windows; no trip is enumerated. Each distinct window shape (letter and labels) is generated once by
   Surgery_generator in symmetric mode from the code's declared `symmetry`, and its part and system are added to
   the file's declarations. The pass is not trusted: Qec_surgery_certificate checks every window it emits. *)

open Gexpr
open Qec_ast

let enabled () = !(Optional_passes.surgery_windows.cell)

let cap () = match Option.bind (Sys.getenv_opt "FORMALRV_WINDOW_CAP") int_of_string_opt with Some n -> n | None -> 4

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

let affine v e =
  let e = fold_ e in
  if not (linear v e) then None
  else match lit (subst_idx [ (v, Lit 0) ] e), lit (subst_idx [ (v, Lit 1) ] e), lit (subst_idx [ (v, Lit 2) ] e) with
    | Some b, Some b1, Some b2 when b1 - b = b2 - b1 -> Some (b1 - b, b)
    | _ -> None

(* ── bands a statement uses, selectors a body reads ──────────────────────────────────────────────────── *)

type reg = RAnc | RSyn | RC | RLanc

let stmt_bands (s : stmt) : (reg * band) list =
  match s with
  | Alloc (APhys, b) | PrepPlus b -> [ (RAnc, b) ]
  | Alloc (ALogical, b) -> [ (RLanc, b) ]
  | MergeOp (_, Some m) -> [ (RAnc, m.manc); (RAnc, m.mcheck_anc); (RC, m.mout) ]
  | Extract (_, Some e) -> (match e.eanc with Some b -> [ (RAnc, b) ] | None -> []) @ [ (RSyn, e.edst) ]
  | Decode (_, Some (CSyn, b)) -> [ (RSyn, b) ]
  | Decode (_, Some (CRec, b)) -> [ (RC, b) ]
  | Magic (_, _, Some b) -> [ (RLanc, b) ]
  | PrepState (_, PFresh b) -> [ (RLanc, b) ]
  | _ -> []

let rec sel_bands = function SelBits (CRec, b, _) -> [ b ] | SelNot s -> sel_bands s | _ -> []

let rec prog_reads (p : prog) : band list = match p with
  | Stmt (CondFrame (ss, _)) | Stmt (CondMerge (ss, _, _)) -> List.concat_map sel_bands ss
  | Seq (a, b) -> prog_reads a @ prog_reads b
  | ForRange (_, _, _, b) -> prog_reads b
  | Guard (ss, b) -> List.concat_map sel_bands ss @ prog_reads b
  | _ -> []

let same_band (a : band) (b : band) = same a.lo b.lo && same a.hi b.hi

let rec rewrite_sel old next depth s = match s with
  | SelBits (CRec, b, _) when same_band b old -> SelBits (CRec, next, depth)
  | SelNot t -> SelNot (rewrite_sel old next depth t)
  | s -> s

let rec rewrite_reads old next depth (p : prog) : prog = match p with
  | Stmt (CondFrame (ss, t)) -> Stmt (CondFrame (List.map (rewrite_sel old next depth) ss, t))
  | Stmt (CondMerge (ss, a, b)) -> Stmt (CondMerge (List.map (rewrite_sel old next depth) ss, a, b))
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

(* every band of the body is P * v + [l, h) with 0 <= l <= h <= P, one pitch per register *)
let pitched v (items : prog list) : bool =
  let pitch = Hashtbl.create 4 and ok = ref true in
  let rec walk = function
    | Stmt s -> List.iter (fun (r, (b : band)) ->
        match affine v b.lo, affine v b.hi with
        | Some (p, l), Some (p', h) when p = p' && p > 0 && 0 <= l && l <= h && h <= p ->
            (match Hashtbl.find_opt pitch r with
             | Some q when q <> p -> ok := false
             | _ -> Hashtbl.replace pitch r p)
        | _ -> ok := false) (stmt_bands s)
    | Seq (a, b) -> walk a; walk b
    | Guard (_, b) -> walk b
    | ForRange _ | Call _ -> ok := false
    | Skip -> () in
  List.iter walk items;
  !ok

(* ── the pass ─────────────────────────────────────────────────────────────────────────────────────────── *)

type env = {
  code : Code.block;
  orbits : Surgery_windows.orbits;
  shift : Surgery_generator.shift;
  data : string;
  cap : int;
  made : (Qppm_ast.pkind * int list, Surgery_generator.window * int) Hashtbl.t;
  mutable order : (Qppm_ast.pkind * int list) list;
  mutable count : int;
  mutable log : string list;
}

(* the window of a shape, generated once; with its merged rows per round *)
let window_of env letter labels =
  let key = (letter, labels) in
  match Hashtbl.find_opt env.made key with
  | Some w -> w
  | None ->
      let name = Printf.sprintf "W%s%d" (Qppm_ast.pkind_pretty letter) (Hashtbl.length env.made) in
      let b, _ = Surgery_generator.build_sym ~shift:env.shift ~name env.code (List.map (fun l -> [ (letter, l) ]) labels) in
      let w = b.Surgery_generator.window in
      let rows = List.length env.code.stabs + List.length (List.filter (function PrNew _ -> true | _ -> false) w.part.prows) in
      Hashtbl.replace env.made key (w, rows);
      env.order <- env.order @ [ key ];
      (w, rows)

(* the data wire of one data factor: patch = W / k and logical = W % k, or both literal *)
let wire_of k (f : lfactor) : idx option =
  match fold_ f.patch, fold_ f.logical with
  | Div (w, Lit k1), Mod (w', Lit k2) when k1 = k && k2 = k && w = w' -> Some w
  | Lit p, Lit l -> Some (Lit (p * k + l))
  | _ -> None

(* the outcome band of a merge: its last two record bits *)
let outcome (m : merged_blk) = { lo = fold_ (Sub (m.mout.hi, Lit 2)); hi = m.mout.hi }

(* ── phase 1: the plan of a loop ──────────────────────────────────────────────────────────────────────── *)

(* A windowed merge's records move: its outcome band `P v + [out, out + 2)` over the trips of window w becomes the
   window's bit `c[c0 + v - r1]`. A read anywhere in the unit must be that outcome band in a loop over the same
   trips [lo, hi), or lie outside the merge's record space; otherwise the merge stays serial. *)
type moved = { pitch : int; ml : int; mh : int; out : int; lo : int; hi : int; a : int; b : int
             ; ws : Surgery_windows.window list; c0 : Surgery_windows.window -> idx; depth : int }

(* the trips of a window, in trip order: labels l0, l0 + a, .. of block B are the wires k B + l *)
let range env (mv : moved) (w : Surgery_windows.window) =
  let r1 = (env.code.k * w.block + w.first_orbit - mv.b) / mv.a in
  (r1, r1 + Surgery_windows.products env.orbits w - 1)

type plan = { loop_body : prog; gs : group array; per : (lfactor * merged_blk * idx * moved) option array }

let plan_loop env depth v lo hi (body : prog) : plan option =
  let items = flatten body in
  if not (pitched v items) then None
  else
    let gs = Array.of_list (groups items) and k = env.code.k and o = env.orbits in
    let per = Array.map (fun g -> match g.merge with
        | Some ([ f ], m, rounds) when f.lfam = env.data ->
            (match Option.bind (wire_of k f) (affine v), affine v m.mout.lo, affine v m.mout.hi with
             | Some (a, b), Some (p, ml), Some (p', mh) when a > 0 && p = p' ->
                 (* a window fits in the space its trips no longer use: ancilla (part + check qubits), records
                    (outcomes + readout), syndrome (rounds x rows); else those trips stay serial *)
                 let pitch e = match affine v e with Some (q, _) -> q | None -> 0 in
                 let syn_pitch = match List.find_map (function Stmt (Extract (_, Some e)) -> Some e.edst.lo | _ -> None) g.items with
                   | Some e -> pitch e | None -> 0 in
                 let fits (w : Surgery_windows.window) =
                   let n = Surgery_windows.products o w in
                   n <= env.cap &&
                   (let win, rows = window_of env f.lkind (List.init n (fun i -> w.first_orbit + a * i)) in
                    win.part.pancilla + rows <= pitch m.manc.lo * n
                    && n + win.part.pancilla <= p * n
                    && (match lit rounds with Some r -> r * rows <= syn_pitch * n | None -> false)) in
                 let ws = List.filter fits (Surgery_windows.windows ~complete:true o ~c:b ~a ~lo ~hi) in
                 if ws = [] then None
                 else
                   let mv0 = { pitch = p; ml; mh; out = mh - 2; lo; hi; a; b; ws; c0 = (fun _ -> Lit 0); depth } in
                   let mv = { mv0 with c0 = (fun w -> let r1, _ = range env mv0 w in fold_ (subst_idx [ (v, Lit r1) ] m.mout.lo)) } in
                   Some (f, m, rounds, mv)
             | _ -> None)
        | _ -> None) gs in
    if Array.for_all Option.is_none per then None else Some { loop_body = body; gs; per }

(* every selector read of a unit with its enclosing loops (innermost first) *)
let rec reads_in binders (p : prog) : (band * (string * idx * idx) list) list = match p with
  | Stmt (CondFrame (ss, _)) | Stmt (CondMerge (ss, _, _)) -> List.map (fun b -> (b, binders)) (List.concat_map sel_bands ss)
  | Seq (a, b) -> reads_in binders a @ reads_in binders b
  | ForRange (u, l, h, b) -> reads_in ((u, l, h) :: binders) b
  | Guard (ss, b) -> List.map (fun x -> (x, binders)) (List.concat_map sel_bands ss) @ reads_in binders b
  | _ -> []

(* a read is the moved outcome band (in a loop over the same trips), or outside the merge's record space *)
let read_ok (mv : moved) ((b : band), binders) =
  let template = match binders with
    | (u, l, h) :: _ when lit l = Some mv.lo && lit h = Some mv.hi ->
        affine u b.lo = Some (mv.pitch, mv.out) && affine u b.hi = Some (mv.pitch, mv.out + 2)
    | _ -> false in
  template ||
  (let ib = List.map (fun (u, l, h) -> (u, (l, h))) binders in
   match Code_layout.interval ib b.lo, Code_layout.interval ib (fold_ (Sub (b.hi, Lit 1))) with
   | Some (x, _), Some (_, y) -> y < mv.pitch * mv.lo + mv.ml || x >= mv.pitch * (mv.hi - 1) + mv.mh
   | _ -> false)

(* ── phase 2: the rewrite ────────────────────────────────────────────────────────────────────────────── *)

let loop v l h items = if h <= l then Skip else ForRange (v, Lit l, Lit h, seq items)

(* a loop over [lo, hi) that reads moved outcome bands: cut at the windows' ends; inside a window, read its bit *)
let cut_reader env u lo hi items (moved : moved list) : prog =
  let tbl (mv : moved) = { lo = fold_ (Add (Mul (Lit mv.pitch, Var u), Lit mv.out)); hi = fold_ (Add (Mul (Lit mv.pitch, Var u), Lit (mv.out + 2))) } in
  let reads = List.concat_map prog_reads items in
  let rs = List.filter (fun mv -> mv.lo = lo && mv.hi = hi && List.exists (same_band (tbl mv)) reads) moved in
  if rs = [] then loop u lo hi items
  else
    let cuts = List.sort_uniq compare (lo :: hi :: List.concat_map (fun mv ->
        List.concat_map (fun w -> let r1, r2 = range env mv w in [ r1; r2 + 1 ]) mv.ws) rs) in
    let rec segs = function
      | l :: (h :: _ as rest) ->
          let items = List.fold_left (fun items mv ->
              match List.find_opt (fun w -> let r1, r2 = range env mv w in r1 <= l && h - 1 <= r2) mv.ws with
              | Some w ->
                  let r1, _ = range env mv w and c0 = mv.c0 w in
                  let bit = { lo = fold_ (Add (c0, Sub (Var u, Lit r1))); hi = fold_ (Add (c0, Sub (Add (Var u, Lit 1), Lit r1))) } in
                  List.map (rewrite_reads (tbl mv) bit mv.depth) items
              | None -> items) items rs in
          loop u l h items :: segs rest
      | _ -> [] in
    seq (segs (List.filter (fun c -> c >= lo && c <= hi) cuts))

(* the windows of one product group, with serial loops before, between and after *)
let emit env v lo hi (g : group) ((f : lfactor), (m : merged_blk), rounds, (mv : moved)) : prog =
  let k = env.code.k in
  let pieces, last = List.fold_left (fun (acc, cur) (w : Surgery_windows.window) ->
      let r1, r2 = range env mv w in
      let n = r2 - r1 + 1 in
      let win, rows = window_of env f.lkind (List.init n (fun i -> mv.b + mv.a * (r1 + i) - k * w.block)) in
      env.count <- env.count + 1;
      let wname = Printf.sprintf "%s_%d" win.system.sname env.count in
      let at e = fold_ (subst_idx [ (v, Lit r1) ] e) in
      let sanc = { lo = at m.manc.lo; hi = fold_ (Add (at m.manc.lo, Lit win.part.pancilla)) } in
      let chk = { lo = sanc.hi; hi = fold_ (Add (sanc.hi, Lit rows)) } in
      let syn_lo = match List.find_map (function Stmt (Extract (_, Some e)) -> Some e.edst.lo | _ -> None) g.items with
        | Some e -> at e | None -> Lit 0 in
      let syn = { lo = syn_lo; hi = fold_ (Add (syn_lo, Mul (rounds, Lit rows))) } in
      let sout = { lo = mv.c0 w; hi = fold_ (Add (mv.c0 w, Lit n)) } in
      let rd = { lo = sout.hi; hi = fold_ (Add (sout.hi, Lit win.part.pancilla)) } in
      (* the label a v + b - k B, nonnegative over the window's trips: a monus when b < k B *)
      let d = mv.b - k * w.block in
      let label = if d >= 0 then fold_ (Add (Mul (Lit mv.a, Var v), Lit d)) else fold_ (Sub (Mul (Lit mv.a, Var v), Lit (- d))) in
      let fam = Some (v, Lit r1, Lit (r2 + 1), [ { f with patch = Lit w.block; logical = label } ]) in
      env.log <- Printf.sprintf "window %s: %d products of block %d, trips %d .. %d" wname n w.block r1 r2 :: env.log;
      (acc @ [ loop v cur r1 g.items;
               seq [ Stmt (Alloc (APhys, sanc));
                     Stmt (Surgery { sys = win.system.sname; wname; products = []; blocks = [ (env.data, Lit w.block) ];
                                     pfam = fam; bfam = None; sanc; sout; scommuting = true; sdistinct = true });
                     Stmt (Alloc (APhys, chk));
                     Stmt (ExtractSurgery (wname, rounds, chk, syn));
                     Stmt (Decode (rounds, Some (CSyn, syn)));
                     Stmt (Decode (rounds, Some (CRec, sout)));
                     Stmt (SplitSurgery ([], fam, wname, rd)) ] ], r2 + 1)) ([], lo) mv.ws in
  ignore lo; ignore hi;
  seq (pieces @ [ loop v last hi g.items ])

(* the unit: plan every innermost loop with literal bounds, keep the merges whose records every read of the unit
   allows, then rewrite the planned loops and cut every reader *)
let unit_rewrite env (body : prog) : prog =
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
  let moved = List.concat_map (fun (_, (_, _, _, pl)) -> List.filter_map (Option.map (fun (_, _, _, mv) -> mv)) (Array.to_list pl.per)) !plans in
  let rec rw (p : prog) : prog = match p with
    | Seq (a, b) -> Seq (rw a, rw b)
    | Guard (ss, b) -> Guard (ss, rw b)
    | ForRange (v, lo, hi, b) ->
        (match List.assq_opt b !plans with
         | Some (_, l, h, pl) when Array.exists Option.is_some pl.per ->
             seq (Array.to_list (Array.mapi (fun i (g : group) -> match pl.per.(i) with
                 | Some x -> emit env v l h g x
                 | None -> cut_reader env v l h g.items moved) pl.gs))
         | _ ->
             let b = rw b in
             (match lit lo, lit hi with
              | Some l, Some h when moved <> [] -> cut_reader env v l h (flatten b) moved
              | _ -> ForRange (v, lo, hi, b)))
    | p -> p in
  if moved = [] then body else rw body

(** The pass over a file: the data family's code and its declared `symmetry` decide the orbits; without a
    symmetry for that code, nothing changes. *)
let apply (file : qec_file) : qec_file * string list =
  let data_code = List.find_map (function FFam (c, _, name) when name <> "LogicalAncilla" -> Some (c, name) | _ -> None) file.prog_formals in
  let sym = Option.bind data_code (fun (c, _) ->
      List.find_map (function SSym y when String.lowercase_ascii y.ycode = String.lowercase_ascii c -> Some y | _ -> None) file.fsurgery) in
  match data_code, sym with
  | Some (cname, data), Some y ->
      (match List.find_opt (fun (c : Code.block) -> String.lowercase_ascii c.name = String.lowercase_ascii cname) file.codes with
       | None -> (file, [ "surgery-windows: no code " ^ cname ])
       | Some code ->
           let k = code.k and m = y.yorder and stride = y.ystride in
           let shift = { Surgery_generator.perm = Array.init code.n (fun q -> sym_cyc m q 1); order = m
                       ; label = Array.init (2 * k) (fun j -> if j < k then sym_label stride m j 1 else k + sym_label stride m (j - k) 1)
                       ; sym_name = y.yname; stride } in
           let env = { code; orbits = { Surgery_windows.k; ell = m; nfree = stride }; shift; data; cap = cap ()
                     ; made = Hashtbl.create 8; order = []; count = 0; log = [] } in
           let body = unit_rewrite env file.body in
           let gadgets = List.map (fun g -> { g with gbody = unit_rewrite env g.gbody }) file.gadgets in
           (* the shapes of the windows emitted (a shape generated for a fit test only is not declared) *)
           let used = List.filter (fun key -> let w, _ = Hashtbl.find env.made key in
                                     List.exists (fun l -> String.length l > 7 && String.sub l 0 7 = "window "
                                                            && (let n = String.length w.system.sname in
                                                                String.length l > 7 + n && String.sub l 7 n = w.system.sname)) env.log) env.order in
           let decls = List.concat_map (fun key -> let w, _ = Hashtbl.find env.made key in [ SPart w.part; SSystem w.system ]) used in
           ({ file with body; gadgets; fsurgery = file.fsurgery @ decls },
            List.rev env.log @ [ Printf.sprintf "surgery-windows: %d windows of %d shapes" env.count (List.length used) ]))
  | _ -> (file, [ "surgery-windows: the data family's code declares no symmetry; nothing changed" ])
