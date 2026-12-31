(* A loop cut where a presence of its body changes (`presence-split`). *)

open Gexpr
open Sysc_ir
open Unit_rewrites

(* Optimization `presence-split` (design 4.6a, S3): a loop whose body holds a presence
   `1 - (1 - x)` with x = a - (v + k) (or (v + k) - a), a and k free of the index v, is cut at
   the presence's breakpoint b:

     for lo <= v < hi: B     becomes     for lo <= v < b: B1 ; for b <= v < hi: B2

   B1 and B2 are B with the truncated subtractions and presences that the piece's range
   decides (lo <= v <= b - 1, or b <= v <= hi - 1) replaced by their values.  The two loops run
   the same trips in the same order when lo <= b <= hi, and each replacement is an equality on
   its piece, so the program is the same.  A loop left with no operation is dropped.  P6
   charges a symbolic presence as taken, so the uncut loop charged every trip the present
   alternative (CainXu's inverse QCLA level loops: the level s = 0, which never runs).

   Checked in the pass: lo <= b <= hi and every replacement are decided by Sysc_lin (Farkas
   certificates) and proved again by Sysc_prove under the same range; the cut is taken only
   when both agree, and counted.  Nothing after P2 re-derives it (C2 ran before; K4-K6 compare
   from this pass's output on). *)
let presence_splits = ref 0
let presence_split_refused = ref 0

(* the unit's carried preconditions, as pairs (x, y) for x >= y: the second prover's context *)
let split_pre : (idx * idx) list ref = ref []

let pre_ctx () : Sysc_prove.ctx =
  let c0 = Sysc_prove.empty () in
  List.fold_left
    (fun c (x, y) -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
    c0 !split_pre

(* `scaled-presences` (with `presence-split`): a presence of a scaled index c*v + k is split too *)
let scaled_presences = ref false

(* The work of a statement, per kind (an operation's name, a call's callee; under a guard
   apart), as a symbolic count: a loop sums its body over its range, a dispatch on a presence
   counts arm 1 by the presence and arm 0 by its complement.  None when a dispatch is on
   anything else.  `presence-split` must keep it: compared before and after at sampled
   valuations (Sysc_prove.sample_violation, both ways), a translation check beside the proofs.
   Literal counts are added as they meet: otherwise a chain of one `+ 1` per operation (a
   whole-block readout, one measurement per qubit of the block) is thousands deep in Gidney2025's
   program unit, and comparing two such chains holds P presence-split for hours. *)
let census (p : prog) : (string * idx) list option =
  let depth = ref 0 in
  let add acc (k, e) =
    match List.assoc_opt k acc with
    | Some x -> (k, add_normalized x e) :: List.remove_assoc k acc
    | None -> (k, e) :: acc
  in
  let exception Opaque in
  let rec go (p : prog) : (string * idx) list =
    match p with
    | Skip | Def _ | IDef _ -> []
    | Op o -> [ ("op:" ^ List.hd (String.split_on_char ' ' (op_pretty o)), Lit 1) ]
    | Call (n, _) -> [ ("call:" ^ n, Lit 1) ]
    | Seq _ -> List.fold_left (fun acc it -> List.fold_left add acc (go it)) [] (items p)
    | For (v, lo, hi, b) ->
        incr depth;
        let w = Printf.sprintf "rv_census%d" !depth in
        let r =
          List.map (fun (k, e) -> (k, Sum (w, Sub (hi, lo), subst_idx [ (v, Add (lo, Var w)) ] e))) (go b)
        in
        decr depth;
        r
    | Guard (_, b) | GuardNot (_, b) -> List.map (fun (k, e) -> (k ^ "@guard", e)) (go b)
    | Cases (sel, arms) -> (
        match fold sel with
        | Lit j -> ( match List.assoc_opt j arms with Some a -> go a | None -> [])
        | Sub (Lit 1, Sub (Lit 1, _)) as pr ->
            List.fold_left
              (fun acc (j, a) ->
                let weight = if j = 1 then pr else if j = 0 then Sub (Lit 1, pr) else Lit 0 in
                List.fold_left add acc (List.map (fun (k, e) -> (k, Mul (weight, e))) (go a)))
              [] arms
        | _ -> raise Opaque)
  in
  try Some (go p) with Opaque -> None

let same_census (a : prog) (b : prog) : bool =
  match (census a, census b) with
  | Some ca, Some cb ->
      let keys = List.sort_uniq compare (List.map fst ca @ List.map fst cb) in
      List.for_all
        (fun k ->
          let x = Option.value ~default:(Lit 0) (List.assoc_opt k ca)
          and y = Option.value ~default:(Lit 0) (List.assoc_opt k cb) in
          Sysc_prove.sample_violation x y = None && Sysc_prove.sample_violation y x = None)
        keys
  | _ -> false

(* Presences that read an index: their breakpoints, and what a range of the index decides
   (`presence-split`, and L2's demand, `split_sums`) *)

(* e = c*v + k with c and k free of v, c >= 1 under the unit's preconditions and c not 1 (the
   scaled index of a window loop's partial last window, min(c, a - c*v)) *)
let scaled_index (v : string) (e : idx) : (idx * idx) option =
  let mentions x = List.mem v (expr_vars x) in
  let k = fold (subst_idx [ (v, Lit 0) ] e) in
  let c = fold (Sub (subst_idx [ (v, Lit 1) ] e, k)) in
  if mentions c || mentions k || c = Lit 0 || c = Lit 1 then None
  else if not (Polynomial_forms.equal e (Add (Mul (c, Var v), k))) then None
  else if not (try Sysc_prove.geq ~ctx:(pre_ctx ()) c (Lit 1) with _ -> false) then None
  else Some (c, k)

(* The breakpoints of the presences `1 - (1 - x)` that read v in [es], with x = a - (v + k) or
   (v + k) - a (a, k free of v), and, when [scaled], x = a - (c*v + k) or (c*v + k) - a: a
   ceiling ceil((m - k)/c), carried with (m, c, k).  A presence inside a sum is read when its
   breakpoint is free of the sum's binder. *)
let presence_breakpoints ~(scaled : bool) (v : string) (es : idx list) : (idx * (idx * idx * idx) option) list
    =
  let mentions e = List.mem v (expr_vars e) in
  let cands = ref [] in
  let add bound ?ceil b =
    let b = fold b in
    if
      (not (mentions b))
      && (not (List.exists (fun w -> List.mem w (expr_vars b)) bound))
      && not (List.mem_assoc b !cands)
    then cands := (b, ceil) :: !cands
  in
  let affine e =
    (* e = v + k, k free of v *)
    match Linear_bounds.form_of e with
    | terms, _ when List.assoc_opt v terms = Some 1 ->
        let k = fold (subst_idx [ (v, Lit 0) ] e) in
        if mentions k then None else Some k
    | _ -> None
    | exception _ -> None
  in
  let scaled_of e = if scaled then scaled_index v e else None in
  (* the least v >= 0 with c*v + k >= m: ceil((m - k)/c) = ((m - k) + c - 1)/c, written
     (m - 1)/c when k = c, so that no truncated subtraction stands inside where m >= 1 *)
  let ceiling bound m c k =
    let n =
      if Polynomial_forms.equal k c then fold (Sub (m, Lit 1)) else fold (Add (Sub (m, k), Sub (c, Lit 1)))
    in
    add bound ~ceil:(m, c, k) (Div (n, c))
  in
  let rec breaks bound (x : idx) =
    match x with
    | Sub (a, e) when (not (mentions a)) && mentions e -> (
        match affine e with
        | Some k -> add bound (Sub (a, k))
        (* a presence's complement 1 - y reads y's breakpoint (scaled search only, so that the
            plain cuts stay as they were) *)
        | None -> (
            match scaled_of e with
            | Some (c, k) -> ceiling bound a c k
            | None -> if scaled then breaks bound e))
    | Sub (e, a) when (not (mentions a)) && mentions e -> (
        match (affine e, if scaled then flat x else x) with
        | Some k, _ -> add bound (Add (Sub (a, k), Lit 1))
        | None, Sub (a', e') when (not (mentions a')) && mentions e' && scaled_of e' <> None ->
            let c, k = Option.get (scaled_of e') in
            ceiling bound a' c k
        | None, _ -> (
            match scaled_of e with
            | Some (c, k) -> ceiling bound (Add (a, Lit 1)) c k
            | None -> breaks bound e))
    | Add (a, b) | Sub (a, b) | Mul (a, b) ->
        breaks bound a;
        breaks bound b
    | _ -> ()
  in
  let rec scan bound (e : idx) =
    match e with
    | Sub (Lit 1, Sub (Lit 1, x)) when mentions x ->
        breaks bound x;
        scan bound x
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
        scan bound a;
        scan bound b
    | Sum (w, n, b) when w <> v ->
        scan bound n;
        scan (w :: bound) b
    | _ -> ()
  in
  List.iter (scan []) es;
  List.rev !cands

(* What the piece lo' <= v <= hi' - 1 decides: [apply] given the map that replaces the truncated
   subtractions and presences the piece decides by their values (decided by `Sysc_lin` under the
   piece's range, proved again by `Sysc_prove` with the unit's preconditions), the number decided
   and whether every decision was proved again.  [ceil] (below, (m, c, k)): the ceiling
   breakpoint's fact for the piece. *)
let range_decisions ?ceil (v : string) (lo' : idx) (hi' : idx) (apply : (idx -> idx) -> 'a) : 'a * int * bool
    =
  let mentions e = List.mem v (expr_vars e) in
  (* a bound that is a truncated subtraction a - k, in linear form: v >= a - k gives
     v + k >= a, and v <= (a - k) - 1 gives v + 1 + k <= a (then a - k >= 1 is exact) *)
  let f = Linear_bounds.form_of in
  (* a ceiling breakpoint b = ceil((m - k)/c) (c >= 1), written without a truncated
     subtraction: v < b gives c*v + k + 1 <= m, v >= b gives c*v + k >= m (where m <= k,
     b = 0 and the piece below is empty); on a piece of a cut clipped to [lo, hi) the fact
     holds wherever the piece has a trip *)
  let ceil_pair =
    match ceil with
    | Some (true, (m, c, k)) -> [ (m, Add (Add (Mul (c, Var v), k), Lit 1)) ]
    | Some (false, (m, c, k)) -> [ (Add (Mul (c, Var v), k), m) ]
    | None -> []
  in
  let facts =
    [
      Linear_facts.fsub (f (Var v)) (f lo');
      Linear_facts.fadd (Linear_facts.fsub (Linear_bounds.below_form hi') (f (Var v))) ([], -1);
    ]
    @ (match lo' with
      | Sub (a, k) -> [ Linear_facts.fsub (Linear_facts.fadd (f (Var v)) (f k)) (f a) ]
      | _ -> [])
    @ (match hi' with
      | Sub (a, k) ->
          [ Linear_facts.fadd (Linear_facts.fsub (f a) (Linear_facts.fadd (f (Var v)) (f k))) ([], -1) ]
      | _ -> [])
    @ List.map (fun (x, y) -> Linear_facts.fsub (f x) (f y)) ceil_pair
  in
  let done_ = ref [] in
  let rec dec (e : idx) : idx =
    match e with
    (* `scaled-presences`: a nested truncated subtraction read with its terms gathered,
       wherever it stands (inside a presence's complement `1 - (1 - (1 - y))` too) *)
    | Sub (Sub _, _) when ceil <> None && flat e <> e -> dec (flat e)
    | Sub (Lit 1, Sub (Lit 1, x)) ->
        let x' = dec x in
        if try Conditional_facts.known_positive x' with _ -> false then (
          done_ := `Pos x' :: !done_;
          Lit 1)
        else fold (Sub (Lit 1, Sub (Lit 1, x')))
    | Sub (a, b) ->
        let a' = dec a and b' = dec b in
        if
          mentions (Sub (a', b'))
          &&
          try
            Linear_bounds.provable_ge
              (Linear_facts.fsub (Linear_bounds.form_of b') (Linear_bounds.form_of a'))
          with _ -> false
        then (
          done_ := `Zero (a', b') :: !done_;
          Lit 0)
        else fold (Sub (a', b'))
    | Add (a, b) -> fold (Add (dec a, dec b))
    | Mul (a, b) -> fold (Mul (dec a, dec b))
    | Sum (w, n, b) when w <> v -> Sum (w, dec n, dec b)
    | e -> e
  in
  let r = Linear_bounds.with_facts ~ge:facts (fun () -> apply (fun e -> if mentions e then dec e else e)) in
  (* the second proof, by Sysc_prove under the same range *)
  let c0 = Sysc_prove.empty () in
  let pv = Sysc_prove.poly c0 (Var v) in
  let ctx =
    Sysc_prove.extend
      (Sysc_prove.extend c0 (Sysc_prove.psub pv (Sysc_prove.poly c0 lo')))
      (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi') pv) (Sysc_prove.pconst 1))
  in
  (* with the unit's preconditions and the same linear readings of a truncated bound *)
  let more =
    !split_pre
    @ (match lo' with Sub (a, k) -> [ (Add (Var v, k), a) ] | _ -> [])
    @ (match hi' with Sub (a, k) -> [ (a, Add (Add (Var v, k), Lit 1)) ] | _ -> [])
    @ ceil_pair
  in
  let ctx =
    List.fold_left
      (fun c (x, y) -> Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
      ctx more
  in
  let agreed =
    List.for_all
      (fun d ->
        let ok =
          match d with
          | `Pos x -> ( try Sysc_prove.geq ~ctx x (Lit 1) with _ -> false)
          | `Zero (a, b) -> ( try Sysc_prove.geq ~ctx b a with _ -> false)
        in
        if (not ok) && Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
          Printf.eprintf "[split]   not proved again: %s\n%!"
            (match d with `Pos x -> pp x ^ " >= 1" | `Zero (a, b) -> pp b ^ " >= " ^ pp a);
        ok)
      !done_
  in
  (r, List.length !done_, agreed)

(* The cut point of a breakpoint: b itself when lo <= b <= hi is proved; a ceiling not proved in
   range (the window count not tied to the loop's bound) at min(hi, max(lo, b)), where every
   trip below is below b, every trip from it on is at least b, and a piece where neither holds
   has no trip; None otherwise. *)
let cut_point (lo : idx) (hi : idx) ((b, ceil) : idx * (idx * idx * idx) option) : idx option =
  if try Sysc_prove.geq b lo && Sysc_prove.geq hi b with _ -> false then Some b
  else if ceil <> None then Some (fold (Sub (hi, Sub (hi, Add (lo, Sub (b, lo))))))
  else None

(* L2 (the listing's demand): a sum Σ v < n . B whose body holds a presence of v, written as the
   two sums `presence-split` makes of the loop, Σ v < p . B| + Σ v < n - p . B|(v := p + v), p
   the cut point, when both pieces decide at least one presence and every decision is proved
   again (an identity: the two ranges partition [0, n)).  Sums inside are split first. *)
let rec split_sums (e : idx) : idx =
  match e with
  | Sum (v, n, b) -> (
      let b = split_sums b in
      let whole = Sum (v, n, b) in
      let try_at cand =
        match cut_point (Lit 0) n cand with
        | None -> None
        | Some p ->
            let ceil = snd cand in
            let b1, n1, ok1 =
              range_decisions ?ceil:(Option.map (fun c -> (true, c)) ceil) v (Lit 0) p (fun f -> f b)
            and b2, n2, ok2 =
              range_decisions ?ceil:(Option.map (fun c -> (false, c)) ceil) v p n (fun f -> f b)
            in
            if n1 = 0 || n2 = 0 || not (ok1 && ok2) then None
            else Some (fold (Add (Sum (v, p, b1), Sum (v, Sub (n, p), subst_idx [ (v, Add (p, Var v)) ] b2))))
      in
      match List.find_map try_at (presence_breakpoints ~scaled:true v [ b ]) with
      | Some e' -> e'
      | None -> whole)
  | Add (a, b) -> Add (split_sums a, split_sums b)
  | Mul (a, b) -> Mul (split_sums a, split_sums b)
  | Sub (a, b) -> Sub (split_sums a, split_sums b)
  | e -> e

let rec presence_split (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map presence_split (items p)))
  | For (v, lo, hi, body) -> (
      let body = presence_split body in
      match split_at_presence v lo hi body with Some q -> q | None -> For (v, lo, hi, body))
  | Guard (bs, body) -> Guard (bs, presence_split body)
  | GuardNot (bs, body) -> GuardNot (bs, presence_split body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, presence_split a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

and split_at_presence (v : string) (lo : idx) (hi : idx) (body : prog) : prog option =
  let mentions e = List.mem v (expr_vars e) in
  if mentions lo || mentions hi || Sysc_ir.at_most_one lo hi then None
  else begin
    (* the breakpoints of the presences that read v *)
    let es = ref [] in
    ignore
      (map_idx_prog
         (fun e ->
           es := e :: !es;
           e)
         body);
    (* a breakpoint that reads the variable of a loop inside has no value at this loop *)
    let inner = fold_prog (fun inner -> function For (w, _, _, _) -> w :: inner | _ -> inner) [] body in
    let cands =
      List.filter
        (fun (b, _) -> not (List.exists (fun w -> List.mem w inner) (expr_vars b)))
        (presence_breakpoints ~scaled:!scaled_presences v (List.rev !es))
    in
    (* one piece: the body under lo' <= v <= hi' - 1, every decided subtraction and presence
       replaced *)
    let piece ?ceil lo' hi' = range_decisions ?ceil v lo' hi' (fun f -> map_idx_prog f body) in
    (* a loop that holds no operation, call or definition does nothing *)
    let rec prune (p : prog) : prog =
      match p with
      | Seq _ -> seq_all (List.map prune (items p))
      | For (w, l, h, b) -> (
          match (fold (Sub (h, l)), prune b) with Lit 0, _ | _, Skip -> Skip | _, b -> For (w, l, h, b))
      | Guard (bs, b) -> ( match prune b with Skip -> Skip | b -> Guard (bs, b))
      | GuardNot (bs, b) -> ( match prune b with Skip -> Skip | b -> GuardNot (bs, b))
      (* a dispatch on a decided selector is the arm it names, or nothing *)
      | Cases (sel, arms) -> (
          match fold sel with
          | Lit j -> ( match List.assoc_opt j arms with Some a -> prune a | None -> Skip)
          | sel -> Cases (sel, List.map (fun (j, a) -> (j, prune a)) arms))
      | p -> p
    in
    (* SYSC_SPLIT_MUTATE=1 (a control of the census check): the cut one trip late, its presences
       forced present below it and absent from it on, with no proof *)
    let forced value =
      let rec f (e : idx) : idx =
        match e with
        | Sub (Lit 1, Sub (Lit 1, x)) when mentions x -> Lit value
        | Add (a, b) -> Add (f a, f b)
        | Sub (a, b) -> Sub (f a, f b)
        | Mul (a, b) -> Mul (f a, f b)
        | e -> e
      in
      (map_idx_prog (fun e -> if mentions e then fold (f e) else e) body, 1, true)
    in
    let mutate = Sys.getenv_opt "SYSC_SPLIT_MUTATE" <> None in
    let try_at ((b, ceil) as cand) =
      (* lo <= b <= hi: by Sysc_prove alone (a breakpoint `a - k` is a truncated subtraction,
         which it splits by cases); a ceiling not proved in range is clipped (`cut_point`) *)
      let point = if mutate then Some (fold (Add (b, Lit 1))) else cut_point lo hi cand in
      if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
        Printf.eprintf "[split] loop %s in [%s, %s): breakpoint %s, in range %b\n%!" v (pp lo) (pp hi)
          (pp (Option.value ~default:b point))
          (point <> None);
      match point with
      | None -> None
      | Some b ->
          let b1, n1, ok1 =
            if mutate then forced 1 else piece ?ceil:(Option.map (fun c -> (true, c)) ceil) lo b
          and b2, n2, ok2 =
            if mutate then forced 0 else piece ?ceil:(Option.map (fun c -> (false, c)) ceil) b hi
          in
          if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
            Printf.eprintf "[split]   decided %d (second proof %b) below, %d (%b) from it on\n%!" n1 ok1 n2
              ok2;
          if n1 = 0 || n2 = 0 then None
          else if not (ok1 && ok2) then (
            incr presence_split_refused;
            None)
          else begin
            let tag = Printf.sprintf "#split%d" (!presence_splits + 1) in
            let p1 = prune (unroll_small (For (v, lo, b, b1)))
            and p2 = prune (unroll_small (For (v, b, hi, b2))) in
            (* a group is defined once per unit: the second copy's are renamed when both remain *)
            let p2 =
              if p1 <> Skip && p2 <> Skip && defines body then
                rename_groups (fun g -> if defines_group g body then g ^ tag else g) p2
              else p2
            in
            let cut = seq_all [ p1; p2 ] in
            (* the translation check: the same work before and after *)
            if same_census (For (v, lo, hi, body)) cut then (
              incr presence_splits;
              Some cut)
            else (
              incr presence_split_refused;
              None)
          end
    in
    List.fold_left (fun acc c -> match acc with Some _ -> acc | None -> try_at c) None cands
  end

and defines_group (g : string) (p : prog) : bool =
  fold_prog (fun acc -> function (Def (h, _, _) | IDef (h, _, _)) when h = g -> true | _ -> acc) false p

let reset () =
  scaled_presences := false;
  presence_splits := 0;
  presence_split_refused := 0;
  split_pre := []
