(* `split-conditions` (.qppm, optional): a loop whose body reads a value `if x < y then a else b` with
   x = k·v + c in the loop's binder v (k ≥ 1 a number; c and y not naming v or a binder of the body;
   x may be such a form divided by a number) is split at the threshold t = ⌈(y ∸ c)/k⌉, the first
   trip where the condition fails:

       for lo <= v < hi: B   ⇒   for lo <= v < min(hi, t): B[a]
                                 for max(lo, t) <= v < hi: B[b]

   The trips run in the same order with the same statements, so the program is the same; records,
   ports and calls are written as expressions of v and keep their indices.  A wire that moves from
   one register to another at a trip (an adder's operand and its zero padding, `triPad`) is then one
   wire in each loop, which the layout places in one family.  The two loops are split again while a
   threshold of the binder is left; loops inside the body first.  A descending loop is not split.

   Before the residue copies (`Split_residues`), [unroll_residues] unrolls, in order, a loop of at most
   [max_trips] literal trips whose body takes a remainder of an expression of its binder: the
   choice `(b + 5·j) mod 2` of the GCD's flag store becomes `(b0 + 5·j) mod 2` at each trip, a residue
   of the formal j alone, which the copies make a number.

   With a layout, [split_at_boundaries] splits a loop of literal bounds where a wire `k·v + c` of
   numbers meets a literal boundary of the layout's families, the same rewrite at that trip.

   Both [unroll_residues] and [apply] first make numbers of the remainders and quotients of multiples
   (`simplify`: `(3·i + 1) mod 3` is 1, `(3·i + 1)/3` is i), exact over the naturals.

   Not proved in Lean.  Entry points: [unroll_residues], [apply], [split_at_boundaries]. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.split_conditions.cell)

let mentions = Split_residues.mentions

(* the binders a body introduces *)
let rec binders (p : ast) : string list = match p with
  | App (a, b) | Ite (_, a, b) -> binders a @ binders b
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> v :: binders b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> binders b
  | ParityC (v, _, _, _, _) -> [ v ]
  | _ -> []

(* the conditions `x < y` of the conditionals in an expression (not inside a bounded sum) *)
let rec conditions_of (e : expr) : (expr * expr) list = match e with
  | IfLt (x, y, a, b) -> (x, y) :: List.concat_map conditions_of [ x; y; a; b ]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> conditions_of a @ conditions_of b
  | Arr (_, x) | TableMax (_, x) -> conditions_of x
  | RecBand (a, b, c) -> conditions_of a @ conditions_of b @ conditions_of c
  | Var _ | Lit _ | Sum _ -> []

(* the conditions of a body's expressions *)
let conditions (p : ast) : (expr * expr) list =
  let found = ref [] in
  ignore (map_exprs (fun e -> found := !found @ conditions_of e; e) p);
  !found

(* the floors in the two arms of `if c`: `v != 0` (and `v = 0` in its else arm) gives v ≥ 1 *)
let arm_floors floors (c : gpred) =
  let at_least_one v = (v, max 1 (Option.value ~default:0 (List.assoc_opt v floors))) :: List.remove_assoc v floors in
  match c with
  | PNonzero (Var v) -> (at_least_one v, floors)
  | PIsZero (Var v) -> (floors, at_least_one v)
  | _ -> (floors, floors)

(* each condition of a body with the floors where it is read: the literal lower bounds of the loops
   around it and of the arms of `if v != 0` *)
let rec conditions_at (floors : (string * int) list) (p : ast) : ((expr * expr) * (string * int) list) list =
  let inside v lo = match (try Some (fold (of_gexpr lo)) with Refused _ -> None) with
    | Some (Lit n) -> (v, n) :: List.remove_assoc v floors
    | _ -> List.remove_assoc v floors in
  match p with
  | App (a, b) -> conditions_at floors a @ conditions_at floors b
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) -> (match p with
      | ForRange (_, lo, _, _) | ForRangeH (_, lo, _, _) -> conditions_at (inside v lo) b
      | _ -> [])
  | ForRangeDown (v, _, b) -> conditions_at (inside v (Lit 0)) b
  | Ite (c, a, b) -> let ft, fe = arm_floors floors c in conditions_at ft a @ conditions_at fe b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> conditions_at floors b
  | leaf -> List.map (fun c -> (c, floors)) (conditions leaf)


(* x as k·v + s + n, k ≥ 0: s an expression without v, n an integer; a subtraction `a − c` of a
   number is read as exact where a ≥ c at v's least value [floor] *)
let rec linear ?(floor = 0) v (e : expr) : (int * expr * int) option =
  if not (mentions v e) then Some (0, e, 0) else match e with
  | Var _ -> Some (1, Lit 0, 0)
  | Add (a, b) -> (match linear ~floor v a, linear ~floor v b with
      | Some (k, s, n), Some (k', s', n') -> Some (k + k', Add (s, s'), n + n')
      | _ -> None)
  | Mul (Lit m, a) | Mul (a, Lit m) ->
      Option.map (fun (k, s, n) -> (m * k, Mul (Lit m, s), m * n)) (linear ~floor v a)
  | Sub (a, Lit c) -> (match linear ~floor v a with
      | Some (k, s, n) when k * floor + n >= c -> Some (k, s, n - c)
      | _ -> None)
  | _ -> None

(* the threshold of `x < y` in v: x = k·v + s + n, or (k·v + s + n)/m with `/m < y` read as `< m·y`;
   t = ⌈(y − s − n)/k⌉ *)
let rec threshold ?(floor = 0) v (x, y) : expr option =
  match x with
  | Div (a, Lit m) when m > 0 && not (mentions v y) -> threshold ~floor v (a, Mul (Lit m, y))
  | _ ->
      if mentions v y then None else
      match linear ~floor v x with
      | Some (k, s, n) when k >= 1 ->
          let room = if n >= 0 then Sub (y, Add (s, Lit n)) else Sub (Add (y, Lit (- n)), s) in
          Some (if k = 1 then room else Div (Add (room, Lit (k - 1)), Lit k))
      | _ -> None

(* the body with every conditional on (x, y) taken as its arm [taken] *)
let resolve (x, y) taken (p : ast) : ast =
  let rec go e = match e with
    | IfLt (x', y', a, b) when x' = x && y' = y -> go (if taken then a else b)
    | IfLt (x', y', a, b) -> IfLt (go x', go y', go a, go b)
    | Add (a, b) -> Add (go a, go b) | Sub (a, b) -> Sub (go a, go b) | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b) | Mod (a, b) -> Mod (go a, go b) | Pow (a, b) -> Pow (go a, go b)
    | Arr (n, a) -> Arr (n, go a) | TableMax (n, a) -> TableMax (n, go a)
    | RecBand (a, b, c) -> RecBand (go a, go b, go c)
    | Var _ | Lit _ | Sum _ -> e in
  map_exprs go p

let number e = match (try Some (fold (of_gexpr e)) with Refused _ -> None) with
  | Some (Lit n) -> Some n | _ -> None
(* a ≤ b for every value of the names, by the natural-number prover *)
let below a b = try Nat_inequality.le ~hyps:[] ~monus:true (of_gexpr a) (of_gexpr b) with Refused _ -> false
(* min and max of two bounds, a conditional only where neither is known to be the smaller *)
let lower_of a b = match number a, number b with
  | Some m, Some n -> Lit (min m n)
  | _ -> if below a b then a else if below b a then b else IfLt (a, b, a, b)
let upper_of a b = match number a, number b with
  | Some m, Some n -> Lit (max m n)
  | _ -> if below a b then b else if below b a then a else IfLt (a, b, b, a)

let splits = ref 0

let rec split_loop v lo hi body : ast =
  let inner = binders body in
  let free e = not (List.exists (fun w -> mentions w e) inner) in
  (* a condition's floor of v: the least over the places it is read *)
  let start = Option.value ~default:0 (number lo) in
  let found = conditions_at [ (v, start) ] body in
  let floor_of cond = List.fold_left (fun m (c, floors) ->
      if c = cond then min m (Option.value ~default:0 (List.assoc_opt v floors)) else m) max_int found in
  match List.find_map (fun ((x, y) as cond) ->
      if not (free y) then None else
      match threshold ~floor:(floor_of cond) v cond with
      | Some t when free t -> Some (cond, t)
      | _ -> None) (List.sort_uniq compare (List.map fst found)) with
  | None -> ForRange (v, lo, hi, body)
  | Some (cond, t) ->
      incr splits;
      App (split_loop v lo (lower_of hi t) (resolve cond true body),
           split_loop v (upper_of lo t) hi (resolve cond false body))

let rec walk (p : ast) : ast = match p with
  | App (a, b) -> App (walk a, walk b)
  | Ite (c, a, b) -> Ite (c, walk a, walk b)
  | ForRange (v, lo, hi, b) -> split_loop v lo hi (walk b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, walk b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, walk b)
  | Cond (c, b) -> Cond (c, walk b)
  | CondNot (c, b) -> CondNot (c, walk b)
  | Embed (off, b) -> Embed (off, walk b)
  | p -> p

(* ── Remainders and quotients of multiples ───────────────────────────────────────────────────── *)

(* e as Σ kᵢ·xᵢ + c, every kᵢ and c a number, over names with the literal lower bounds [floors]
   (the loops around it): a subtraction `a - c` of a number is read as exact where the floors show
   a ≥ c, so `3·(i - 1) + 2` in a loop from 1 is 3·i - 1 *)
let rec terms (floors : (string * int) list) (e : expr) : ((string * int) list * int) option =
  match e with
  | Lit n -> Some ([], n)
  | Var v -> Some ([ (v, 1) ], 0)
  | Add (a, b) -> (match terms floors a, terms floors b with
      | Some (xs, c), Some (ys, d) -> Some (xs @ ys, c + d) | _ -> None)
  | Mul (Lit m, a) | Mul (a, Lit m) ->
      Option.map (fun (xs, c) -> (List.map (fun (v, k) -> (v, m * k)) xs, m * c)) (terms floors a)
  | Sub (a, Lit c) -> (match terms floors a with
      | Some (xs, d) ->
          let least = d + List.fold_left (fun acc (v, k) ->
              acc + k * Option.value ~default:0 (List.assoc_opt v floors)) 0 xs in
          if least >= c then Some (xs, d - c) else None
      | _ -> None)
  | _ -> None

let rebuild (xs : (string * int) list) (c : int) : expr =
  let term (v, k) = if k = 1 then Var v else Mul (Lit k, Var v) in
  match List.filter (fun (_, k) -> k <> 0) xs with
  | [] -> Lit (max 0 c)
  | x :: rest -> let s = List.fold_left (fun acc y -> Add (acc, term y)) (term x) rest in
      if c = 0 then s else if c > 0 then Add (s, Lit c) else Sub (s, Lit (- c))

let floor_div a k = if a >= 0 then a / k else - ((- a + k - 1) / k)

(* `(k·m + c) mod k = c mod k` and `(k·m + c) / k = m + ⌊c / k⌋` over the naturals, m a sum of
   names with numbers and k·m + c a natural: the choice of a lane's register by `(3·i + 1) mod 3`
   is the number 1 *)
let rec simplify ?(floors = []) (e : expr) : expr =
  let simplify = simplify ~floors in
  let e = match e with
    | Add (a, b) -> Add (simplify a, simplify b) | Sub (a, b) -> Sub (simplify a, simplify b)
    | Mul (a, b) -> Mul (simplify a, simplify b) | Div (a, b) -> Div (simplify a, simplify b)
    | Mod (a, b) -> Mod (simplify a, simplify b) | Pow (a, b) -> Pow (simplify a, simplify b)
    | Arr (n, a) -> Arr (n, simplify a) | TableMax (n, a) -> TableMax (n, simplify a)
    | IfLt (a, b, c, d) -> IfLt (simplify a, simplify b, simplify c, simplify d)
    | RecBand (a, b, c) -> RecBand (simplify a, simplify b, simplify c)
    | Var _ | Lit _ | Sum _ -> e in
  match e with
  | Mod (a, Lit k) when k > 0 -> (match terms floors a with
      | Some (xs, c) when List.for_all (fun (_, m) -> m mod k = 0) xs -> Lit (c - k * floor_div c k)
      | _ -> e)
  | Div (a, Lit k) when k > 0 -> (match terms floors a with
      | Some (xs, c) when List.for_all (fun (_, m) -> m mod k = 0) xs ->
          rebuild (List.map (fun (v, m) -> (v, m / k)) xs) (floor_div c k)
      | _ -> e)
  | _ -> e

(* a body's expressions simplified, each with the literal lower bounds of the loops around it and of
   the arms of `if v != 0` *)
let rec simplify_body (floors : (string * int) list) (p : ast) : ast =
  let e = simplify ~floors in
  let inside v lo = match number lo with
    | Some n -> (v, n) :: List.remove_assoc v floors
    | None -> List.remove_assoc v floors in
  let pred = function
    | PIsZero x -> PIsZero (e x) | PNonzero x -> PNonzero (e x) | PTestBit (x, y) -> PTestBit (e x, e y) in
  match p with
  | App (a, b) -> App (simplify_body floors a, simplify_body floors b)
  | ForRange (v, lo, hi, b) -> ForRange (v, e lo, e hi, simplify_body (inside v lo) b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, e lo, e hi, simplify_body (inside v lo) b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, e hi, simplify_body (inside v (Lit 0)) b)
  | Ite (c, a, b) ->
      let then_floors, else_floors = arm_floors floors c in
      Ite (pred c, simplify_body then_floors a, simplify_body else_floors b)
  | Cond (c, b) -> Cond ({ c with cidx = e c.cidx }, simplify_body floors b)
  | CondNot (c, b) -> CondNot ({ c with cidx = e c.cidx }, simplify_body floors b)
  | Embed (off, b) -> Embed (e off, simplify_body floors b)
  | leaf -> map_exprs e leaf

let simplify_all (f : qppm_file) : qppm_file =
  { f with gadgets = List.map (fun g -> { g with gbody = simplify_body [] g.gbody }) f.gadgets
  ; prog_body = Option.map (simplify_body []) f.prog_body }

(* each unit of [f] through [step]; the log names the units where [step] counted *)
let each_unit (step : ast -> ast) (what : string) (f : qppm_file) : qppm_file * string list =
  let log = ref [] in
  let unit name body =
    splits := 0;
    let body = step body in
    if !splits > 0 then log := Printf.sprintf "%s: %d loops %s" name !splits what :: !log;
    body in
  let gadgets = List.map (fun g -> { g with gbody = unit g.gname g.gbody }) f.gadgets in
  let prog_body = Option.map (unit "program") f.prog_body in
  ({ f with gadgets; prog_body }, List.rev !log)

(** Every gadget body and the program body; the log names the gadgets split and the loops made. *)
let apply (f : qppm_file) : qppm_file * string list = each_unit walk "split at a threshold" (simplify_all f)

(* ── Short loops with a remainder of their binder, unrolled ─────────────────────────────── *)

let max_trips = 16

let rec takes_residue v (e : expr) = match e with
  | Mod (a, Lit _) when mentions v a -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
      takes_residue v a || takes_residue v b
  | Arr (_, x) | TableMax (_, x) -> takes_residue v x
  | IfLt (a, b, c, d) -> takes_residue v a || takes_residue v b || takes_residue v c || takes_residue v d
  | RecBand (a, b, c) -> takes_residue v a || takes_residue v b || takes_residue v c
  | Var _ | Lit _ | Sum _ -> false

let body_takes_residue v (p : ast) =
  let found = ref false in
  ignore (map_exprs (fun e -> if takes_residue v e then found := true; e) p);
  !found

let substitute v n (p : ast) : ast =
  let rec go e = match e with
    | Var w when w = v -> Lit n
    | Var _ | Lit _ -> e
    | Add (a, b) -> Add (go a, go b) | Sub (a, b) -> Sub (go a, go b) | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b) | Mod (a, b) -> Mod (go a, go b) | Pow (a, b) -> Pow (go a, go b)
    | Arr (m, a) -> Arr (m, go a) | TableMax (m, a) -> TableMax (m, go a)
    | IfLt (a, b, c, d) -> IfLt (go a, go b, go c, go d)
    | RecBand (a, b, c) -> RecBand (go a, go b, go c)
    | Sum (w, a, b) -> if w = v then Sum (w, go a, b) else Sum (w, go a, go b) in
  map_exprs go p

let rec unroll (p : ast) : ast = match p with
  | App (a, b) -> App (unroll a, unroll b)
  | Ite (c, a, b) -> Ite (c, unroll a, unroll b)
  | ForRange (v, lo, hi, b) ->
      let b = unroll b in
      (match number lo, number hi with
       | Some a, Some h when h > a && h - a <= max_trips && body_takes_residue v b
                             && not (List.mem v (binders b)) ->
           incr splits;
           List.fold_left (fun acc i -> App (acc, substitute v i b)) (substitute v a b)
             (List.init (h - a - 1) (fun i -> a + 1 + i))
       | _ -> ForRange (v, lo, hi, b))
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, unroll b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, unroll b)
  | Cond (c, b) -> Cond (c, unroll b)
  | CondNot (c, b) -> CondNot (c, unroll b)
  | Embed (off, b) -> Embed (off, unroll b)
  | p -> p

(** Before the residue copies: every unit's short loops with a remainder of their binder, unrolled. *)
let unroll_residues (f : qppm_file) : qppm_file * string list =
  each_unit unroll "unrolled (a remainder of the binder)" (simplify_all f)

(* ── Loops split where a wire meets a family boundary ─────────────────────────────────────── *)

(* the wires of a body's statements *)
let rec wires (p : ast) : expr list = match p with
  | App (a, b) | Ite (_, a, b) -> wires a @ wires b
  | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b)
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> wires b
  | MeasP (fs, _) | FrameP fs | FrameC fs -> List.map (fun f -> f.qubit) fs
  | PpmRot r -> List.map (fun f -> f.qubit) r.paxis
  | _ -> []

(* A loop of literal bounds whose wire k·v + c (k, c numbers) passes a boundary B of the layout's
   families between two trips is split at the first trip at or past B, ⌈(B − c)/k⌉: a range of a
   register that two families hold (a constant written across a lane's two families) is one wire a
   family in each part.  A loop of at most [max_evaluated] trips is also split where any other wire,
   a callee's through a call (`reached_wires`: the GCD's flag store, `603 − ((b + 5·j)/2 + 1)` of
   the caller's j), changes family between two trips, each trip evaluated.  The same rewrite as the
   thresholds: the trips in order, each unchanged. *)
let substitute_all (env : (string * expr) list) (e : expr) : expr =
  let rec go e = match e with
    | Var w -> (match List.assoc_opt w env with Some x -> x | None -> e)
    | Lit _ -> e
    | Add (a, b) -> Add (go a, go b) | Sub (a, b) -> Sub (go a, go b) | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b) | Mod (a, b) -> Mod (go a, go b) | Pow (a, b) -> Pow (go a, go b)
    | Arr (m, a) -> Arr (m, go a) | TableMax (m, a) -> TableMax (m, go a)
    | IfLt (a, b, c, d) -> IfLt (go a, go b, go c, go d)
    | RecBand (a, b, c) -> RecBand (go a, go b, go c)
    | Sum _ -> e in
  go e

(* the wires of a body and, through a call, those of its callee (to [depth] calls) that name only the
   callee's formals, with the call's actuals for them *)
let rec reached_wires (gadgets : gadget list) (depth : int) (p : ast) : expr list = match p with
  | App (a, b) | Ite (_, a, b) -> reached_wires gadgets depth a @ reached_wires gadgets depth b
  | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b)
  | Cond (_, b) | CondNot (_, b) -> reached_wires gadgets depth b
  | Call (name, args, MapId) when depth > 0 ->
      (match List.find_opt (fun (g : gadget) -> g.gname = name) gadgets with
       | Some g when List.length g.gparams = List.length args ->
           let local = binders g.gbody in
           List.filter_map (fun w ->
               if List.exists (fun x -> mentions x w) local then None
               else Some (substitute_all (List.combine g.gparams args) w))
             (reached_wires gadgets (depth - 1) g.gbody)
       | _ -> [])
  | p -> wires p

(* at most this many trips are evaluated one by one *)
let max_evaluated = 1024

let rec at_boundaries (gadgets : gadget list) (bounds : int list) (p : ast) : ast =
  let at_boundaries = at_boundaries gadgets in
  match p with
  | App (a, b) -> App (at_boundaries bounds a, at_boundaries bounds b)
  | Ite (c, a, b) -> Ite (c, at_boundaries bounds a, at_boundaries bounds b)
  | ForRange (v, lo, hi, b) ->
      let b = at_boundaries bounds b in
      (match number lo, number hi with
       | Some a, Some h when h - a >= 2 ->
           let linear_points = List.concat_map (fun w ->
               match linear ~floor:a v w with
               | Some (k, s, n) when k >= 1 -> (match number s with
                   | Some s0 -> let c0 = s0 + n in List.filter_map (fun bd ->
                       if k * a + c0 < bd && bd <= k * (h - 1) + c0 then Some ((bd - c0 + k - 1) / k) else None) bounds
                   | None -> [])
               | _ -> []) (wires b) in
           (* any other wire, a callee's included, evaluated at each trip: a cut where its family
              (the number of boundaries at or below it) changes *)
           let family n = List.length (List.filter (fun bd -> bd <= n) bounds) in
           let evaluated_points = if h - a > max_evaluated then [] else
             List.concat_map (fun w ->
                 if not (mentions v w) then [] else
                 let at = Array.init (h - a) (fun i ->
                     Option.map family (number (substitute_all [ (v, Lit (a + i)) ] w))) in
                 if Array.exists Option.is_none at then [] else
                 List.filter_map (fun i -> if at.(i) <> at.(i - 1) then Some (a + i) else None)
                   (List.init (h - a - 1) (fun i -> i + 1)))
               (reached_wires gadgets 2 b) in
           let points = List.sort_uniq compare (linear_points @ evaluated_points) in
           if points = [] then ForRange (v, lo, hi, b) else begin
             splits := !splits + List.length points;
             let cuts = (a :: points) @ [ h ] in
             let rec loops = function
               | x :: (y :: _ as rest) -> ForRange (v, Lit x, Lit y, b) :: loops rest
               | _ -> [] in
             match loops cuts with
             | first :: rest -> List.fold_left (fun acc l -> App (acc, l)) first rest
             | [] -> ForRange (v, lo, hi, b)
           end
       | _ -> ForRange (v, lo, hi, b))
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, at_boundaries bounds b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, at_boundaries bounds b)
  | Cond (c, b) -> Cond (c, at_boundaries bounds b)
  | CondNot (c, b) -> CondNot (c, at_boundaries bounds b)
  | Embed (off, b) -> Embed (off, at_boundaries bounds b)
  | p -> p

(** Every unit, at the literal boundaries [bounds] of the layout's families. *)
let split_at_boundaries (bounds : int list) (f : qppm_file) : qppm_file * string list =
  each_unit (at_boundaries f.gadgets bounds) "split at a family boundary" f
