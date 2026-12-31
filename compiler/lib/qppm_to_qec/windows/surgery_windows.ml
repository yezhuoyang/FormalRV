(* Whole-orbit surgery windows (`--opt surgery-windows`, CainXu O6 step 5, variant A).

   A code with a declared shift symmetry of order [ell] whose logical labels come in [nfree] free orbits
   (`symmetry NAME of CODE shift=ell labels=nfree`, the LP24 orbit basis: label l = nfree * s + o, s < ell, o <
   nfree; labels from nfree * ell on are fixed) measures a set of single-label products in one window whose rows
   are families `ALL s < ell .` when the set is a union of whole orbits. Program wire w sits in block w / k at
   label w mod k (the dense Logical Qubit Assignment of a single family, k the code's logical count).

   A loop `for lo <= r < hi` measuring one product on wire c + a * r per trip hits, in block b, the labels
   congruent to (c - k b) mod a. When a divides nfree, orbit o (o congruent to that residue) is hit whole exactly
   when the progression runs from label o to label o + nfree * (ell - 1) of the block: the whole orbits of a
   block are an arithmetic progression of orbit indices, computed from the progression's end points. Everything
   here is arithmetic on (c, a, lo, hi): no trip is enumerated, and the work is linear in the number of blocks
   the progression touches. *)

type orbits = { k : int; ell : int; nfree : int }

(* the remainder in [0, y), for possibly negative numerators *)
let fmod x y = x - (y * Integers.floor_div x y)

(** The whole orbits a progression measures in one block: orbits first_orbit, first_orbit + stride, ...
    ([count] of them), each with ell products. *)
type window = { block : int; first_orbit : int; stride : int; count : int }

let products o w = w.count * o.ell

(** The blocks in which the progression c + a*r (lo <= r < hi) measures whole orbits, with each block's orbit
    progression. [] when a does not divide nfree or the loop is empty. *)
let windows ?(complete = false) (o : orbits) ~c ~a ~lo ~hi : window list =
  if hi <= lo || a <= 0 || o.nfree mod a <> 0 || c + (a * lo) < 0 then []
  else
    let first = c + (a * lo) and last = c + (a * (hi - 1)) in
    let span = o.nfree * (o.ell - 1) in
    let b0 = max 0 (Integers.floor_div first o.k) and b1 = Integers.floor_div last o.k in
    let rec go b acc =
      if b > b1 then List.rev acc
      else
        let base = o.k * b in
        let r0 = fmod (c - base) a in
        (* the hit orbits are r0, r0 + a, ... < nfree *)
        (* orbit o is whole when first <= base + o and base + o + span <= last *)
        let omin = max r0 (first - base) and omax = min (o.nfree - 1) (last - base - span) in
        let o_lo = r0 + (a * max 0 (Integers.floor_div (omin - r0 + a - 1) a)) in
        (* least hit orbit >= omin *)
        let acc =
          if omax < o_lo || (complete && ((omax - o_lo) / a) + 1 < o.nfree / a) then acc
          else { block = b; first_orbit = o_lo; stride = a; count = ((omax - o_lo) / a) + 1 } :: acc
        in
        go (b + 1) acc
    in
    go b0 []

(** Orbit completion (`--opt window-completion`): in each block the progression c + a*r (lo <= r < hi)
    touches, its trips on orbit labels [r1, r2] (labels below nfree * ell; the fixed labels come after them in
    the block and stay serial), and the labels that complete the orbits those trips touch. A window measures
    the orbits whole: each completing label with a dummy port, the identity up to a Pauli frame
    (test/qppm_to_qec/uniform_fixups.ml). The labels of one block are listed (at most k of them); no trip
    outside a block's window is visited. The window lists its products in label order over its orbits, so that
    its system depends on its orbits only; trip r's product is at position pos0 + slope (r - r1) (a block
    whose positions are not affine in the trip is left serial). *)
type completion = { cblock : int; r1 : int; r2 : int; dummies : int list; pos0 : int; slope : int }

let completions (o : orbits) ~c ~a ~lo ~hi : completion list =
  if hi <= lo || a <= 0 || c + (a * lo) < 0 then []
  else
    let first = c + (a * lo) and last = c + (a * (hi - 1)) in
    let nl = o.nfree * o.ell in
    let rec go b acc =
      if o.k * b > last then List.rev acc
      else
        let base = o.k * b in
        let rlo = max lo (Integers.ceil_div (base - c) a)
        and rhi = min (hi - 1) (Integers.floor_div (base + nl - 1 - c) a) in
        let acc =
          if rlo > rhi then acc
          else
            let real = Hashtbl.create 64 in
            for r = rlo to rhi do
              Hashtbl.replace real (c + (a * r) - base) ()
            done;
            let orbs =
              List.sort_uniq compare (Hashtbl.fold (fun l () acc -> (l mod o.nfree) :: acc) real [])
            in
            let dummies =
              List.concat_map
                (fun ob ->
                  List.filter
                    (fun l -> not (Hashtbl.mem real l))
                    (List.init o.ell (fun sh -> ob + (o.nfree * sh))))
                orbs
            in
            let order = List.sort compare (Hashtbl.fold (fun l () acc -> l :: acc) real [] @ dummies) in
            let pos = Hashtbl.create 64 in
            List.iteri (fun i l -> Hashtbl.replace pos l i) order;
            let at r = Hashtbl.find pos (c + (a * r) - base) in
            let pos0 = at rlo in
            let slope = if rhi > rlo then at (rlo + 1) - pos0 else 1 in
            let affine = ref true in
            for r = rlo to rhi do
              if at r <> pos0 + (slope * (r - rlo)) then affine := false
            done;
            if !affine then
              { cblock = b; r1 = rlo; r2 = rhi; dummies = List.sort compare dummies; pos0; slope } :: acc
            else acc
        in
        go (b + 1) acc
    in
    go (max 0 (Integers.floor_div first o.k)) []

(** The trips of the progression c + a*r (lo <= r < hi) in each block it touches, on orbit labels only:
    (block, first trip, last trip). No orbit condition: a window generator that measures any set of labels
    (`lp-windows`, Lp_surgery) takes one window per block. A block holds [o.k] wires, which may be fewer than
    the orbit labels (`prepare_qec --wires-per-block`): a trip is in the block of its wire, never in an
    earlier one. *)
let block_runs (o : orbits) ~c ~a ~lo ~hi : (int * int * int) list =
  if hi <= lo || a <= 0 || c + (a * lo) < 0 then []
  else
    let first = c + (a * lo) and last = c + (a * (hi - 1)) in
    let nl = min (o.nfree * o.ell) o.k in
    let rec go b acc =
      if o.k * b > last then List.rev acc
      else
        let base = o.k * b in
        let rlo = max lo (Integers.ceil_div (base - c) a)
        and rhi = min (hi - 1) (Integers.floor_div (base + nl - 1 - c) a) in
        go (b + 1) (if rlo > rhi then acc else (b, rlo, rhi) :: acc)
    in
    go (max 0 (Integers.floor_div first o.k)) []

(** The number of products of the progression that whole-orbit windows measure. *)
let window_products ?complete o ~c ~a ~lo ~hi =
  List.fold_left (fun n w -> n + products o w) 0 (windows ?complete o ~c ~a ~lo ~hi)

(* Census of a gadget at literal arguments (the cross-check of variant A against an enumeration)

   Products are measurements that name exactly one data qubit (`q[...]`) and possibly ancillas; a loop of them
   whose address is affine in the loop variable, c + a * r with c and a literal, contributes (hi - lo) products
   and Surgery_windows.window_products of them in whole-orbit windows. Every distinct call context is evaluated
   once (memo on the callee and its folded arguments). A loop whose body calls a gadget with arguments that
   depend on the loop variable is walked per trip only when it has at most [short_loop] literal trips (the
   adder's levels); a longer one is counted as unresolved, never enumerated. A call whose arguments are partly
   literal is walked with those bound: what depends on the others is not counted in windows. [only]: count
   products of those letters in windows, the others as serial. *)

open Gexpr
open Qppm_ast

(* The letters of the data factor a window measures: Z and X (compiled as the paper assumes,
   parallel ZZ and ZX layers; the orbit basis is shift-covariant on both sides, Y5). *)
let window_letters = [ Z; X ]

type census = { products : int; in_windows : int; unresolved : int; shapes : (string * int * int * int) list }
(* shapes: (letter, first orbit, stride, count) of every whole-orbit window met, deduplicated by the caller *)

let zero = { products = 0; in_windows = 0; unresolved = 0; shapes = [] }

let add x y =
  {
    products = x.products + y.products;
    in_windows = x.in_windows + y.in_windows;
    unresolved = x.unresolved + y.unresolved;
    shapes = List.rev_append x.shapes y.shapes;
  }

let times n x =
  { x with products = n * x.products; in_windows = n * x.in_windows; unresolved = n * x.unresolved }

let short_loop = 64

(* does a body mention v anywhere (an index, a bound, a condition, an argument) *)
let mentions_ast v (b : ast) =
  let found = ref false in
  ignore
    (map_exprs
       (fun e ->
         if mentions v e then found := true;
         e)
       b);
  !found

let subst_ast env (b : ast) = if env = [] then b else map_exprs (fun e -> subst_idx env e) b

let census ?complete ?only ?(on_unresolved : string -> unit = fun _ -> ())
    ?(globals : (string * int) list = []) (o : orbits) (file : qppm_file) (top : string)
    (args : (string * int) list) : census =
  let by_name = Hashtbl.create 64 in
  List.iter (fun g -> Hashtbl.replace by_name g.gname g) file.gadgets;
  let memo = Hashtbl.create 64 and active = Hashtbl.create 8 in
  let lit e = match try fold e with Refused _ -> e with Lit n -> Some n | _ -> None in
  let pred_value env p =
    let s e = subst_idx env e in
    match p with
    | PIsZero e -> Option.map (fun n -> n = 0) (lit (s e))
    | PNonzero e -> Option.map (fun n -> n <> 0) (lit (s e))
    | PTestBit (e, k) -> (
        match (lit (s e), lit (s k)) with Some x, Some k -> Some ((x lsr k) land 1 = 1) | _ -> None)
  in
  let data_factor fs =
    match List.filter (fun (f : pfactor) -> f.reg = Q) fs with [ f ] -> Some f | _ -> None
  in
  let letter (f : pfactor) = match f.kind with X -> "X" | Z -> "Z" | Y -> "Y" in
  (* an address affine in v: (c, a) with c, a literal, checked at three points and by the shape of the term *)
  let rec linear v e =
    match e with
    | _ when not (mentions v e) -> true
    | Var _ -> true
    | Add (x, y) | Sub (x, y) -> linear v x && linear v y
    | Mul (x, y) -> (linear v x && not (mentions v y)) || (linear v y && not (mentions v x))
    | _ -> false
  in
  let affine env v e =
    let e = fold (subst_idx env e) in
    if not (linear v e) then None
    else
      match
        (lit (subst_idx [ (v, Lit 0) ] e), lit (subst_idx [ (v, Lit 1) ] e), lit (subst_idx [ (v, Lit 2) ] e))
      with
      | Some c, Some c1, Some c2 when c1 - c = c2 - c1 -> Some (c, c1 - c)
      | _ -> None
  in
  let current = ref "" in
  let unresolved what =
    on_unresolved (!current ^ ": " ^ what);
    { zero with unresolved = 1 }
  in
  let rec gadget name (args : (string * int) list) : census =
    let key =
      name ^ "(" ^ String.concat "," (List.map (fun (x, v) -> x ^ "=" ^ string_of_int v) args) ^ ")"
    in
    match Hashtbl.find_opt memo key with
    | Some r -> r
    | None when Hashtbl.mem active key ->
        (* a recursive gadget reached again in the same context (its arguments not literal): not counted *)
        unresolved ("recursion into " ^ key)
    | None ->
        Hashtbl.replace active key ();
        let r =
          match Hashtbl.find_opt by_name name with
          | None -> zero
          | Some g ->
              let saved = !current in
              current := name;
              Fun.protect ~finally:(fun () ->
                  current := saved;
                  Hashtbl.remove active key)
              @@ fun () ->
              body
                (List.map
                   (fun (x, v) -> (x, Lit v))
                   (args @ List.filter (fun (x, _) -> not (List.mem_assoc x args)) globals))
                None g.gbody
        in
        Hashtbl.remove active key;
        Hashtbl.replace memo key r;
        r
  (* [loop]: the innermost enclosing loop (v, lo, hi) with literal bounds, if any *)
  and body env loop b : census =
    match b with
    | Nop -> zero
    | App (x, y) -> add (body env loop x) (body env loop y)
    | Ite (p, x, y) -> (
        match pred_value env p with
        | Some true -> body env loop x
        | Some false -> body env loop y
        | None
          when let r = add (body env loop x) (body env loop y) in
               r.products = 0 && r.unresolved = 0 ->
            zero
        | None ->
            add
              (unresolved
                 ("condition "
                 ^ match p with PIsZero e | PNonzero e | PTestBit (e, _) -> pp (fold (subst_idx env e))))
              (add (body env loop x) (body env loop y)))
    | Cond (_, x) | Embed (_, x) -> body env loop x
    | ForRange (v, lo, hi, x) | ForRangeH (v, lo, hi, x) -> for_loop env v lo hi x
    | ForRangeDown (v, hi, x) -> for_loop env v (Lit 0) hi x
    | Call (callee, args, _) -> (
        match Hashtbl.find_opt by_name callee with
        | None -> zero
        | Some c ->
            let vals = List.map (fun a -> lit (subst_idx env a)) args in
            let known =
              List.filter_map
                (fun (x, v) -> Option.map (fun n -> (x, n)) v)
                (List.combine (List.filteri (fun i _ -> i < List.length vals) c.gparams) vals)
            in
            if List.length known = List.length vals then gadget callee known
            else add (unresolved ("call " ^ callee ^ " with arguments not literal")) (gadget callee known))
    | MeasP (fs, _) -> (
        match data_factor fs with
        | None -> zero
        | Some f -> (
            match loop with
            | Some (v, lo, hi) -> (
                match affine env v f.qubit with
                | Some _ when match only with Some ls -> not (List.mem f.kind ls) | None -> false ->
                    { zero with products = hi - lo }
                | Some (c, a) when !(Optional_passes.lp_windows.cell) ->
                    let rs = block_runs o ~c ~a ~lo ~hi in
                    {
                      products = hi - lo;
                      in_windows = List.fold_left (fun n (_, r1, r2) -> n + r2 - r1 + 1) 0 rs;
                      unresolved = 0;
                      shapes =
                        List.map (fun (b, r1, r2) -> (letter f, c + (a * r1) - (o.k * b), a, r2 - r1 + 1)) rs;
                    }
                | Some (c, a) ->
                    let ws = windows ?complete o ~c ~a ~lo ~hi in
                    {
                      products = hi - lo;
                      in_windows = List.fold_left (fun n w -> n + products o w) 0 ws;
                      unresolved = 0;
                      shapes = List.map (fun w -> (letter f, w.first_orbit, w.stride, w.count)) ws;
                    }
                | None -> { zero with products = hi - lo })
            | None -> { zero with products = 1 }))
    | _ -> zero
  and for_loop env v lo hi x =
    match (lit (subst_idx env lo), lit (subst_idx env hi)) with
    | Some lo, Some hi when hi <= lo -> zero
    | Some lo, Some hi ->
        let env' = List.remove_assoc v env in
        (* the loop's own measurements (outside nested loops and calls) are progressions over v; each nested loop
           or call, with the conditions around it, is a child: the same every trip when it does not mention v
           (counted hi - lo times), else walked per trip when the loop is short, else unresolved *)
        let own = body env' (Some (v, lo, hi)) (own_part x) in
        let child c =
          if not (mentions_ast v (subst_ast env' c)) then times (hi - lo) (body env' None c)
          else if hi - lo <= short_loop then
            List.fold_left add zero (List.init (hi - lo) (fun t -> body ((v, Lit (lo + t)) :: env') None c))
          else unresolved (Printf.sprintf "loop over %s (%d trips) whose child moves with it" v (hi - lo))
        in
        List.fold_left (fun acc c -> add acc (child c)) own (children x)
    | _ -> unresolved ("loop over " ^ v ^ " with bounds not literal: " ^ pp (fold (subst_idx env hi)))
  and own_part b =
    match b with
    | Call _ | ForRange _ | ForRangeH _ | ForRangeDown _ -> Nop
    | App (x, y) -> App (own_part x, own_part y)
    | Ite (p, x, y) -> Ite (p, own_part x, own_part y)
    | Cond (c, x) -> Cond (c, own_part x)
    | Embed (e, x) -> Embed (e, own_part x)
    | leaf -> leaf
  and children b =
    match b with
    | Call _ | ForRange _ | ForRangeH _ | ForRangeDown _ -> [ b ]
    | App (x, y) -> children x @ children y
    | Ite (p, x, y) ->
        List.map (fun c -> Ite (p, c, Nop)) (children x) @ List.map (fun c -> Ite (p, Nop, c)) (children y)
    | Cond (c, x) -> List.map (fun y -> Cond (c, y)) (children x)
    | Embed (e, x) -> List.map (fun y -> Embed (e, y)) (children x)
    | _ -> []
  in
  gadget top args
