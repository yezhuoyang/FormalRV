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

(* the conditions `x < y` of the conditionals in a body's expressions (not inside a bounded sum) *)
let conditions (p : ast) : (expr * expr) list =
  let found = ref [] in
  let rec scan e = match e with
    | IfLt (x, y, a, b) -> found := (x, y) :: !found; scan x; scan y; scan a; scan b
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> scan a; scan b
    | Arr (_, x) | TableMax (_, x) -> scan x
    | RecBand (a, b, c) -> scan a; scan b; scan c
    | Var _ | Lit _ | Sum _ -> () in
  ignore (map_exprs (fun e -> scan e; e) p);
  List.rev !found

(* x as k·v + c, k ≥ 0 *)
let rec linear v (e : expr) : (int * expr) option =
  if not (mentions v e) then Some (0, e) else match e with
  | Var _ -> Some (1, Lit 0)
  | Add (a, b) -> (match linear v a, linear v b with
      | Some (k, c), Some (k', c') -> Some (k + k', Add (c, c'))
      | _ -> None)
  | Mul (Lit m, a) | Mul (a, Lit m) ->
      Option.map (fun (k, c) -> (m * k, Mul (Lit m, c))) (linear v a)
  | _ -> None

(* the threshold of `x < y` in v: x = k·v + c, or (k·v + c)/m with `/m < y` read as `< m·y` *)
let rec threshold v (x, y) : expr option =
  match x with
  | Div (a, Lit m) when m > 0 && not (mentions v y) -> threshold v (a, Mul (Lit m, y))
  | _ ->
      if mentions v y then None else
      match linear v x with
      | Some (k, c) when k >= 1 ->
          Some (if k = 1 then Sub (y, c) else Div (Add (Sub (y, c), Lit (k - 1)), Lit k))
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
  match List.find_map (fun ((x, y) as cond) ->
      if not (free y) then None else
      match threshold v cond with
      | Some t when free t -> Some (cond, t)
      | _ -> None) (conditions body) with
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
let apply (f : qppm_file) : qppm_file * string list = each_unit walk "split at a threshold" f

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
  each_unit unroll "unrolled (a remainder of the binder)" f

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
   family in each part.  The same rewrite as the thresholds: the trips in order, each unchanged. *)
let rec at_boundaries (bounds : int list) (p : ast) : ast = match p with
  | App (a, b) -> App (at_boundaries bounds a, at_boundaries bounds b)
  | Ite (c, a, b) -> Ite (c, at_boundaries bounds a, at_boundaries bounds b)
  | ForRange (v, lo, hi, b) ->
      let b = at_boundaries bounds b in
      (match number lo, number hi with
       | Some a, Some h when h - a >= 2 ->
           let points = List.sort_uniq compare (List.concat_map (fun w ->
               match linear v w with
               | Some (k, c) when k >= 1 -> (match number c with
                   | Some c0 -> List.filter_map (fun bd ->
                       if k * a + c0 < bd && bd <= k * (h - 1) + c0 then Some ((bd - c0 + k - 1) / k) else None) bounds
                   | None -> [])
               | _ -> []) (wires b)) in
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
  each_unit (at_boundaries bounds) "split at a family boundary" f
