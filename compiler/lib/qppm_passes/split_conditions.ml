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
   A condition of a callee on its formals alone (`if si + 1 < 128 then si + 129 else 861` of the
   square's step), with a call's actuals for them, splits the caller's loop the same way, and the
   calls of each loop go to a copy of the callee with the condition taken (`NAME__ifK_t`/`_f`).
   A condition `x < a ∸ b` with the binder in b is read as `x + b < a` (equal over the naturals).
   A condition no such form reads (a descending index, `n - (k + si + 1) + 1 < n - (si + 1)`) is
   split where the linear form of y − x, each difference taken as exact, changes sign, and only
   when the natural-number prover confirms both parts under the loop's trip facts.

   Before the residue copies (`Split_residues`), [unroll_residues] unrolls, in order, a loop of at most
   [max_trips] literal trips whose body takes a remainder of an expression of its binder: the
   choice `(b + 5·j) mod 2` of the GCD's flag store becomes `(b0 + 5·j) mod 2` at each trip, a residue
   of the formal j alone, which the copies make a number.

   With a layout, [split_at_boundaries] splits a loop of literal bounds where a wire `k·v + c` of
   numbers meets a literal boundary of the layout's families, the same rewrite at that trip; and,
   for a short loop, where any wire, a callee's too, changes family between two trips.  A call
   reaching such a callee's wire goes, in each part, to a copy of the callee for that part
   (`NAME__partK`, down the calls to the wire), so a copy's call sites lie in one family and its
   formals have the part's bounds as facts (`Site_facts`).  Every copy's spec is its source's.

   Both [unroll_residues] and [apply] first make numbers of the remainders and quotients of multiples
   (`simplify`: `(3·i + 1) mod 3` is 1, `(3·i + 1)/3` is i), exact over the naturals; a multiple of
   any term, a difference that may truncate too, is dropped from a remainder and divided out of a
   quotient (`(3·(160 − (k + 3)) + 2) mod 3` is 2).

   Not proved in Lean.  Entry points: [unroll_residues], [apply], [split_at_boundaries]. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.split_conditions.cell)
let mentions = Split_residues.mentions

let substitute_all (env : (string * expr) list) (e : expr) : expr =
  let rec go e =
    match e with
    | Var w -> ( match List.assoc_opt w env with Some x -> x | None -> e)
    | Lit _ -> e
    | Add (a, b) -> Add (go a, go b)
    | Sub (a, b) -> Sub (go a, go b)
    | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b)
    | Mod (a, b) -> Mod (go a, go b)
    | Pow (a, b) -> Pow (go a, go b)
    | Arr (m, a) -> Arr (m, go a)
    | TableMax (m, a) -> TableMax (m, go a)
    | IfLt (a, b, c, d) -> IfLt (go a, go b, go c, go d)
    | RecBand (a, b, c) -> RecBand (go a, go b, go c)
    | Sum _ -> e
  in
  go e

(* the binders a body introduces *)
let rec binders (p : ast) : string list =
  match p with
  | App (a, b) | Ite (_, a, b) -> binders a @ binders b
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> v :: binders b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> binders b
  | ParityC (v, _, _, _, _) -> [ v ]
  | _ -> []

(* the conditions `x < y` of the conditionals in an expression (not inside a bounded sum) *)
let rec conditions_of (e : expr) : (expr * expr) list =
  match e with
  | IfLt (x, y, a, b) -> (x, y) :: List.concat_map conditions_of [ x; y; a; b ]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
      conditions_of a @ conditions_of b
  | Arr (_, x) | TableMax (_, x) -> conditions_of x
  | RecBand (a, b, c) -> conditions_of a @ conditions_of b @ conditions_of c
  | Var _ | Lit _ | Sum _ -> []

(* the conditions of a body's expressions *)
let conditions (p : ast) : (expr * expr) list =
  let found = ref [] in
  ignore
    (map_exprs
       (fun e ->
         found := !found @ conditions_of e;
         e)
       p);
  !found

(* the floors in the two arms of `if c`: `v != 0` (and `v = 0` in its else arm) gives v ≥ 1 *)
let arm_floors floors (c : gpred) =
  let at_least_one v =
    (v, max 1 (Option.value ~default:0 (List.assoc_opt v floors))) :: List.remove_assoc v floors
  in
  match c with
  | PNonzero (Var v) -> (at_least_one v, floors)
  | PIsZero (Var v) -> (floors, at_least_one v)
  | _ -> (floors, floors)

(* each condition of a body with the floors where it is read: the literal lower bounds of the loops
   around it and of the arms of `if v != 0` *)
let rec conditions_at (floors : (string * int) list) (p : ast) : ((expr * expr) * (string * int) list) list =
  let inside v lo =
    match try Some (fold (of_gexpr lo)) with Refused _ -> None with
    | Some (Lit n) -> (v, n) :: List.remove_assoc v floors
    | _ -> List.remove_assoc v floors
  in
  match p with
  | App (a, b) -> conditions_at floors a @ conditions_at floors b
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) -> (
      match p with
      | ForRange (_, lo, _, _) | ForRangeH (_, lo, _, _) -> conditions_at (inside v lo) b
      | _ -> [])
  | ForRangeDown (v, _, b) -> conditions_at (inside v (Lit 0)) b
  | Ite (c, a, b) ->
      let ft, fe = arm_floors floors c in
      conditions_at ft a @ conditions_at fe b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> conditions_at floors b
  | leaf -> List.map (fun c -> (c, floors)) (conditions leaf)

(* x as k·v + s + n, k ≥ 0: s an expression without v, n an integer; a subtraction `a − c` of a
   number is read as exact where a ≥ c at v's least value [floor] *)
let rec linear ?(floor = 0) v (e : expr) : (int * expr * int) option =
  if not (mentions v e) then Some (0, e, 0)
  else
    match e with
    | Var _ -> Some (1, Lit 0, 0)
    | Add (a, b) -> (
        match (linear ~floor v a, linear ~floor v b) with
        | Some (k, s, n), Some (k', s', n') -> Some (k + k', Add (s, s'), n + n')
        | _ -> None)
    | Mul (Lit m, a) | Mul (a, Lit m) ->
        Option.map (fun (k, s, n) -> (m * k, Mul (Lit m, s), m * n)) (linear ~floor v a)
    | Sub (a, Lit c) -> (
        match linear ~floor v a with
        | Some (k, s, n) when (k * floor) + n >= c -> Some (k, s, n - c)
        | _ -> None)
    | _ -> None

(* the threshold of `x < y` in v: x = k·v + s + n, or (k·v + s + n)/m with `/m < y` read as `< m·y`;
   t = ⌈(y − s − n)/k⌉ *)
let rec threshold ?(floor = 0) v (x, y) : expr option =
  match x with
  | Div (a, Lit m) when m > 0 && not (mentions v y) -> threshold ~floor v (a, Mul (Lit m, y))
  | _ when mentions v y -> (
      (* x < a ∸ b is x + b < a over the naturals (both fail when b >= a): the step's
         `0 < n - (si + 1)` of its caller's binder *)
      match y with
      | Sub (a, b) when mentions v b && not (mentions v a) -> threshold ~floor v (Add (x, b), a)
      | _ -> None)
  | _ -> (
      match linear ~floor v x with
      | Some (k, s, n) when k >= 1 -> (
          let room = if n >= 0 then Sub (y, Add (s, Lit n)) else Sub (Add (y, Lit (-n)), s) in
          (* ⌈(k·Y ∸ c)/k⌉ is Y ∸ ⌊c/k⌋ over the naturals: the step's `3·i + 1 < 3·tr` is i < tr, a
             bound the prover reads, not (3·tr ∸ 1 + 2)/3 *)
          (* c = s + n, n possibly negative (a form under `if v != 0`): s folded alone *)
          let c =
            match try Some (fold (of_gexpr s)) with Refused _ -> None with
            | Some (Lit s0) -> Some (s0 + n)
            | _ -> None
          in
          (* and ⌈(k·Y + d ∸ c)/k⌉ is Y + ⌈(d − c)/k⌉ when d >= c *)
          let times = function
            | Mul (Lit m, yy) -> Some (m, yy)
            | Mul (yy, Lit m) -> Some (m, yy)
            | _ -> None
          in
          let offset =
            match y with
            | Add (a, Lit d) when d >= 0 && times a <> None -> Some (a, d)
            | Add (Lit d, a) when d >= 0 && times a <> None -> Some (a, d)
            | a -> Some (a, 0)
          in
          let multiple =
            match offset with
            | Some (a, d) -> ( match times a with Some (m, yy) when m = k -> Some (yy, d) | _ -> None)
            | None -> None
          in
          match (multiple, c) with
          | Some (yy, d), Some c when k > 1 ->
              let e = d - c in
              Some
                (if e >= 0 then if (e + k - 1) / k = 0 then yy else Add (yy, Lit ((e + k - 1) / k))
                 else if -e / k = 0 then yy
                 else Sub (yy, Lit (-e / k)))
          | _ -> Some (if k = 1 then room else Div (Add (room, Lit (k - 1)), Lit k)))
      | _ -> None)

(* the body with every conditional on (x, y) taken as its arm [taken] *)
let resolve (x, y) taken (p : ast) : ast =
  let rec go e =
    match e with
    | IfLt (x', y', a, b) when x' = x && y' = y -> go (if taken then a else b)
    | IfLt (x', y', a, b) -> IfLt (go x', go y', go a, go b)
    | Add (a, b) -> Add (go a, go b)
    | Sub (a, b) -> Sub (go a, go b)
    | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b)
    | Mod (a, b) -> Mod (go a, go b)
    | Pow (a, b) -> Pow (go a, go b)
    | Arr (n, a) -> Arr (n, go a)
    | TableMax (n, a) -> TableMax (n, go a)
    | RecBand (a, b, c) -> RecBand (go a, go b, go c)
    | Var _ | Lit _ | Sum _ -> e
  in
  map_exprs go p

let number e =
  match try Some (fold (of_gexpr e)) with Refused _ -> None with Some (Lit n) -> Some n | _ -> None

(* a ≤ b for every value of the names, by the natural-number prover *)
let below a b = try Nat_inequality.le ~hyps:[] ~monus:true (of_gexpr a) (of_gexpr b) with Refused _ -> false

(* min and max of two bounds, a conditional only where neither is known to be the smaller *)
let lower_of a b =
  match (number a, number b) with
  | Some m, Some n -> Lit (min m n)
  | _ -> if below a b then a else if below b a then b else IfLt (a, b, a, b)

let upper_of a b =
  match (number a, number b) with
  | Some m, Some n -> Lit (max m n)
  | _ -> if below a b then b else if below b a then a else IfLt (a, b, b, a)

(* Conditions on a callee's formals, decided by the caller's loop *)

(* a copy's spec is its source's (`Code_layout.clone_origin`), as for every other pass's copies *)
let register copy source =
  Code_layout.pre_clone_origin := (copy, Code_layout.origin_of_pre source) :: !Code_layout.pre_clone_origin;
  Code_layout.clone_origin := (copy, Code_layout.origin_of_pre source) :: !Code_layout.clone_origin

(* the gadgets of the file being split, and the copies made: (callee, its condition, taken) *)
let gadgets_now : gadget list ref = ref []
let copies : (string * (expr * expr) * bool, gadget) Hashtbl.t = Hashtbl.create 16
let numbers : (string * (expr * expr), int) Hashtbl.t = Hashtbl.create 16

(* a gadget of the file, or a copy made so far (whose own conditions split the caller's loop again) *)
let gadget_named name =
  match List.find_opt (fun (g : gadget) -> g.gname = name) !gadgets_now with
  | Some g -> Some g
  | None ->
      Hashtbl.fold
        (fun _ (g : gadget) found -> if found = None && g.gname = name then Some g else found)
        copies None

(* the conditions of a gadget that name only its formals, not a binder of its body *)
let formal_conditions (g : gadget) : (expr * expr) list =
  let local = binders g.gbody in
  List.sort_uniq compare
    (List.filter
       (fun (x, y) -> not (List.exists (fun w -> mentions w x || mentions w y) local))
       (conditions g.gbody))

(* the condition at a call: the callee's, with the call's actuals for its formals *)
let at_call (g : gadget) args (x, y) =
  let env = List.combine g.gparams args in
  (substitute_all env x, substitute_all env y)

(* the conditions a body's calls carry from their callees: (at the caller, callee, at the callee) *)
let rec call_conditions (p : ast) : ((expr * expr) * string * (expr * expr)) list =
  match p with
  | App (a, b) | Ite (_, a, b) -> call_conditions a @ call_conditions b
  | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | CondNot (_, b) ->
      call_conditions b
  | Call (name, args, MapId) -> (
      match gadget_named name with
      | Some g when List.length g.gparams = List.length args ->
          List.map (fun c -> (at_call g args c, name, c)) (formal_conditions g)
      | _ -> [])
  | _ -> []

(* the copy of [name] with its condition [c] taken as [taken] *)
let copy_of name c taken : string =
  match Hashtbl.find_opt copies (name, c, taken) with
  | Some g -> g.gname
  | None ->
      let g = Option.get (gadget_named name) in
      (* numbered by the conditions of [name] met so far; both arms of one condition share it *)
      let k =
        match Hashtbl.find_opt numbers (name, c) with
        | Some k -> k
        | None ->
            let k = Hashtbl.fold (fun (n, _) _ m -> if n = name then m + 1 else m) numbers 0 in
            Hashtbl.replace numbers (name, c) k;
            k
      in
      let cname = Printf.sprintf "%s__if%d_%s" name k (if taken then "t" else "f") in
      Hashtbl.replace copies (name, c, taken) { g with gname = cname; gbody = resolve c taken g.gbody };
      register cname name;
      cname

(* the calls of [name] whose condition at the call is [at] go to its copy with [c] taken as [taken] *)
let rec retarget name at c taken (p : ast) : ast =
  let go = retarget name at c taken in
  match p with
  | App (a, b) -> App (go a, go b)
  | Ite (q, a, b) -> Ite (q, go a, go b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, go b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, go b)
  | Cond (s, b) -> Cond (s, go b)
  | CondNot (s, b) -> CondNot (s, go b)
  | Embed (off, b) -> Embed (off, go b)
  | Call (n, args, MapId) when n = name -> (
      match gadget_named name with
      | Some g when List.length g.gparams = List.length args && at_call g args c = at ->
          Call (copy_of name c taken, args, MapId)
      | _ -> p)
  | p -> p

let splits = ref 0

(* A condition x < y of the binder v that [threshold] does not read (a descending index of the
   step's `n - (k + si + 1) + 1 < n - (si + 1)`): its difference y − x as a linear form, each
   difference taken as exact, is c·v + d with no other name, so it changes at one trip t; the
   prover then confirms each part (x + 1 <= y where it holds, y <= x where it fails) under the
   loop's trip facts, so no difference is assumed exact.  Some (t, it holds below t). *)
let guessed v lo hi (x, y) : (expr * bool) option =
  let rec form e =
    match e with
    | Lit n -> Some ([], n)
    | Var w -> Some ([ (w, 1) ], 0)
    | Add (a, b) | Sub (a, b) -> (
        match (form a, form b) with
        | Some (xs, c), Some (ys, d) ->
            let sign = match e with Sub _ -> -1 | _ -> 1 in
            Some (xs @ List.map (fun (w, k) -> (w, sign * k)) ys, c + (sign * d))
        | _ -> None)
    | Mul (Lit k, a) | Mul (a, Lit k) ->
        Option.map (fun (xs, c) -> (List.map (fun (w, m) -> (w, k * m)) xs, k * c)) (form a)
    | _ -> None
  in
  match form (Sub (y, x)) with
  | None -> None
  | Some (cs, d) ->
      let names = List.sort_uniq compare (List.map fst cs) in
      let coeff w = List.fold_left (fun s (w', k) -> if w' = w then s + k else s) 0 cs in
      if List.exists (fun w -> w <> v && coeff w <> 0) names || coeff v = 0 then None
      else
        let c = coeff v in
        let fdiv a k = if a >= 0 then a / k else -((-a + k - 1) / k) in
        (* 0 < c·v + d: v >= ⌈(1 − d)/c⌉ when c > 0, v <= ⌊(d − 1)/(−c)⌋ when c < 0 *)
        let t, below = if c > 0 then (-fdiv (d - 1) c, false) else (fdiv (d - 1) (-c) + 1, true) in
        let g e = of_gexpr e in
        let trips plo phi =
          [
            (g plo, g (Var v));
            (g (Add (Var v, Lit 1)), g phi);
            (g lo, g (Var v));
            (g (Add (Var v, Lit 1)), g hi);
          ]
        in
        let prove hyps a b = try Nat_inequality.le ~hyps ~monus:true (g a) (g b) with Refused _ -> false in
        let holds hyps = prove hyps (Add (x, Lit 1)) y and fails hyps = prove hyps y x in
        let low = trips lo (Lit t) and high = trips (Lit t) hi in
        let start = Option.value ~default:0 (number lo) in
        if t <= start then if if below then fails high else holds high then Some (Lit t, below) else None
        else if if below then holds low && fails high else fails low && holds high then Some (Lit t, below)
        else None

(* the two parts of a loop cut at t, a part the prover shows empty (its end at or below its start) left out *)
let parts v lo hi t (low : ast) (high : ast) split : ast =
  let hi_low = lower_of hi t and lo_high = upper_of lo t in
  let empty a b = below b a in
  match (empty lo hi_low, empty lo_high hi) with
  | true, true -> ForRange (v, lo, hi_low, low)
  | true, false -> split v lo_high hi high
  | false, true -> split v lo hi_low low
  | false, false -> App (split v lo hi_low low, split v lo_high hi high)

let rec split_loop v lo hi body : ast =
  let inner = binders body in
  let free e = not (List.exists (fun w -> mentions w e) inner) in
  (* a condition's floor of v: the least over the places it is read *)
  let start = Option.value ~default:0 (number lo) in
  let found = conditions_at [ (v, start) ] body in
  let floor_of cond =
    List.fold_left
      (fun m (c, floors) -> if c = cond then min m (Option.value ~default:0 (List.assoc_opt v floors)) else m)
      max_int found
  in
  let own = List.map (fun c -> (c, None)) (List.sort_uniq compare (List.map fst found)) in
  (* a callee's condition on its formals, with the call's actuals: the caller's loop decides it *)
  let through = List.map (fun (at, name, c) -> (at, Some (name, c))) (call_conditions body) in
  match
    List.find_map
      (fun (((_, y) as cond), via) ->
        if not (free y) then None
        else
          let floor = match via with None -> floor_of cond | Some _ -> start in
          match threshold ~floor v cond with Some t when free t -> Some (cond, via, t) | _ -> None)
      (own @ through)
  with
  | None -> (
      (* the conditions, the loop's own and its callees' at the calls, that only the prover settles
         (the square's inverse calls its step at si = n - (k + 2)) *)
      match
        List.find_map
          (fun (((_, y) as cond), via) ->
            if not (free y) then None else Option.map (fun r -> (cond, via, r)) (guessed v lo hi cond))
          (own @ through)
      with
      | None -> ForRange (v, lo, hi, body)
      | Some (cond, via, (t, below)) -> (
          incr splits;
          let arm taken =
            match via with
            | None -> resolve cond taken body
            | Some (name, c) -> retarget name cond c taken body
          in
          let start = Option.value ~default:0 (number lo) in
          match number t with
          | Some n when n <= start -> split_loop v lo hi (arm (not below))
          | _ -> parts v lo hi t (arm below) (arm (not below)) split_loop))
  | Some (cond, via, t) ->
      incr splits;
      let arm taken =
        match via with None -> resolve cond taken body | Some (name, c) -> retarget name cond c taken body
      in
      parts v lo hi t (arm true) (arm false) split_loop

let rec walk (p : ast) : ast =
  match p with
  | App (a, b) -> App (walk a, walk b)
  | Ite (c, a, b) -> Ite (c, walk a, walk b)
  | ForRange (v, lo, hi, b) -> split_loop v lo hi (walk b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, walk b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, walk b)
  | Cond (c, b) -> Cond (c, walk b)
  | CondNot (c, b) -> CondNot (c, walk b)
  | Embed (off, b) -> Embed (off, walk b)
  | p -> p

(* Remainders and quotients of multiples *)

(* e as Σ kᵢ·xᵢ + c, every kᵢ and c an integer, over names with literal bounds: [floors] the least
   values and [ceilings] the largest (the loops around it, the arms of `if v != 0`).  A subtraction
   `a - b` is read as exact where the bounds show a - b ≥ 0, so `3·(i - 1) + 2` in a loop from 1 is
   3·i - 1 and `129 - (q + 1)` for q < 128 is 128 - q. *)
let rec terms floors ceilings (e : expr) : ((string * int) list * int) option =
  let terms = terms floors ceilings in
  match e with
  | Lit n -> Some ([], n)
  | Var v -> Some ([ (v, 1) ], 0)
  | Add (a, b) -> (
      match (terms a, terms b) with Some (xs, c), Some (ys, d) -> Some (xs @ ys, c + d) | _ -> None)
  | Mul (Lit m, a) | Mul (a, Lit m) ->
      Option.map (fun (xs, c) -> (List.map (fun (v, k) -> (v, m * k)) xs, m * c)) (terms a)
  | Sub (a, b) -> (
      match (terms a, terms b) with
      | Some (xs, c), Some (ys, d) -> (
          let form = (merge (xs @ List.map (fun (v, k) -> (v, -k)) ys), c - d) in
          match least floors ceilings form with Some m when m >= 0 -> Some form | _ -> None)
      | _ -> None)
  | _ -> None

(* like names collected, coefficients summed *)
and merge (xs : (string * int) list) : (string * int) list =
  List.fold_left
    (fun acc (v, k) ->
      match List.assoc_opt v acc with
      | Some k' -> (v, k + k') :: List.remove_assoc v acc
      | None -> acc @ [ (v, k) ])
    [] xs

(* the least value of Σ kᵢ·xᵢ + c over the bounds, when every name it needs is bounded *)
and least floors ceilings ((xs, c) : (string * int) list * int) : int option =
  List.fold_left
    (fun acc (v, k) ->
      match acc with
      | None -> None
      | Some m ->
          if k >= 0 then Some (m + (k * Option.value ~default:0 (List.assoc_opt v floors)))
          else Option.map (fun h -> m + (k * h)) (List.assoc_opt v ceilings))
    (Some c) xs

(* Σ kᵢ·xᵢ + c, a natural, as an expression: the positive part less the negative part *)
let rebuild (xs : (string * int) list) (c : int) : expr =
  let term (v, k) = if k = 1 then Var v else Mul (Lit k, Var v) in
  let sum ts n =
    match List.map term ts with
    | [] -> Lit n
    | x :: rest ->
        let s = List.fold_left (fun acc y -> Add (acc, y)) x rest in
        if n = 0 then s else Add (s, Lit n)
  in
  let xs = List.filter (fun (_, k) -> k <> 0) (merge xs) in
  let pos = List.filter (fun (_, k) -> k > 0) xs
  and neg = List.map (fun (v, k) -> (v, -k)) (List.filter (fun (_, k) -> k < 0) xs) in
  if neg = [] && c >= 0 then sum pos c else Sub (sum pos (max 0 c), sum neg (max 0 (-c)))

let floor_div a k = if a >= 0 then a / k else -((-a + k - 1) / k)

(* `(k·m + c) mod k = c mod k` and `(k·m + c) / k = m + ⌊c / k⌋` over the integers, m a sum of names
   with integer coefficients and k·m + c a natural: the choice of a lane's register by
   `(3·i + 1) mod 3` is the number 1 *)
let rec simplify ?(floors = []) ?(ceilings = []) (e : expr) : expr =
  let simplify = simplify ~floors ~ceilings in
  let e =
    match e with
    | Add (a, b) -> Add (simplify a, simplify b)
    | Sub (a, b) -> Sub (simplify a, simplify b)
    | Mul (a, b) -> Mul (simplify a, simplify b)
    | Div (a, b) -> Div (simplify a, simplify b)
    | Mod (a, b) -> Mod (simplify a, simplify b)
    | Pow (a, b) -> Pow (simplify a, simplify b)
    | Arr (n, a) -> Arr (n, simplify a)
    | TableMax (n, a) -> TableMax (n, simplify a)
    | IfLt (a, b, c, d) -> IfLt (simplify a, simplify b, simplify c, simplify d)
    | RecBand (a, b, c) -> RecBand (simplify a, simplify b, simplify c)
    | Var _ | Lit _ | Sum _ -> e
  in
  match e with
  | Mod (a, Lit k) when k > 0 -> (
      match terms floors ceilings a with
      | Some (xs, c) when List.for_all (fun (_, m) -> m mod k = 0) xs -> Lit (c - (k * floor_div c k))
      | _ -> ( match multiples k a with Some (_, c) -> Lit (c mod k) | None -> e))
  | Div (a, Lit k) when k > 0 -> (
      match terms floors ceilings a with
      | Some (xs, c) when List.for_all (fun (_, m) -> m mod k = 0) xs ->
          rebuild (List.map (fun (v, m) -> (v, m / k)) xs) (floor_div c k)
      | _ -> (
          match multiples k a with
          | Some (xs, c) ->
              let scaled = List.map (fun (x, q) -> if q = 1 then x else Mul (Lit q, x)) xs in
              List.fold_left
                (fun acc t -> Add (acc, t))
                (List.hd scaled)
                (List.tl scaled @ if c / k = 0 then [] else [ Lit (c / k) ])
          | None -> e))
  | _ -> e

(* [a] as a sum of multiples of k of any terms and numbers: (terms with their quotient by k, the
   numbers' sum).  Then a mod k is that sum's and a / k the quotients' sum plus its quotient, for
   every value of the terms, a truncated difference too: `(3·(160 - (k + 3)) + 2) mod 3` is 2. *)
and multiples k (a : expr) : ((expr * int) list * int) option =
  let rec go = function
    | Add (x, y) -> (
        match (go x, go y) with Some (xs, c), Some (ys, d) -> Some (xs @ ys, c + d) | _ -> None)
    | Lit n when n >= 0 -> Some ([], n)
    | Mul (Lit m, x) when m > 0 && m mod k = 0 -> Some ([ (x, m / k) ], 0)
    | Mul (x, Lit m) when m > 0 && m mod k = 0 -> Some ([ (x, m / k) ], 0)
    | _ -> None
  in
  match go a with Some ((_ :: _, _) as r) -> Some r | _ -> None

(* a body's expressions simplified, each with the literal bounds of the loops around it and of the
   arms of `if v != 0` *)
let rec simplify_body ?(ceilings = []) (floors : (string * int) list) (p : ast) : ast =
  let e = simplify ~floors ~ceilings in
  let inside v lo hi =
    ( (match number lo with
      | Some n -> (v, n) :: List.remove_assoc v floors
      | None -> List.remove_assoc v floors),
      match number hi with
      | Some n -> (v, n - 1) :: List.remove_assoc v ceilings
      | None -> List.remove_assoc v ceilings )
  in
  let body (fl, ce) b = simplify_body ~ceilings:ce fl b in
  let pred = function
    | PIsZero x -> PIsZero (e x)
    | PNonzero x -> PNonzero (e x)
    | PTestBit (x, y) -> PTestBit (e x, e y)
  in
  match p with
  | App (a, b) -> App (simplify_body ~ceilings floors a, simplify_body ~ceilings floors b)
  | ForRange (v, lo, hi, b) -> ForRange (v, e lo, e hi, body (inside v lo hi) b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, e lo, e hi, body (inside v lo hi) b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, e hi, body (inside v (Lit 0) hi) b)
  | Ite (c, a, b) ->
      let then_floors, else_floors = arm_floors floors c in
      Ite (pred c, simplify_body ~ceilings then_floors a, simplify_body ~ceilings else_floors b)
  | Cond (c, b) -> Cond ({ c with cidx = e c.cidx }, simplify_body ~ceilings floors b)
  | CondNot (c, b) -> CondNot ({ c with cidx = e c.cidx }, simplify_body ~ceilings floors b)
  | Embed (off, b) -> Embed (e off, simplify_body ~ceilings floors b)
  | leaf -> map_exprs e leaf

let simplify_all (f : qppm_file) : qppm_file =
  {
    f with
    gadgets = List.map (fun g -> { g with gbody = simplify_body [] g.gbody }) f.gadgets;
    prog_body = Option.map (simplify_body []) f.prog_body;
  }

(* each unit of [f] through [step]; the log names the units where [step] counted *)
let each_unit (step : ast -> ast) (what : string) (f : qppm_file) : qppm_file * string list =
  let log = ref [] in
  let unit name body =
    splits := 0;
    let body = step body in
    if !splits > 0 then log := Printf.sprintf "%s: %d loops %s" name !splits what :: !log;
    body
  in
  let gadgets = List.map (fun g -> { g with gbody = unit g.gname g.gbody }) f.gadgets in
  let prog_body = Option.map (unit "program") f.prog_body in
  ({ f with gadgets; prog_body }, List.rev !log)

(** Every gadget body and the program body; the log names the gadgets split and the loops made. *)
let apply (f : qppm_file) : qppm_file * string list =
  let f = simplify_all f in
  gadgets_now := f.gadgets;
  Hashtbl.reset copies;
  Hashtbl.reset numbers;
  let f, log = each_unit walk "split at a threshold" f in
  (* the callees' copies, split in turn (their calls may make more copies), at most four rounds *)
  let rec more (f : qppm_file) log seen rounds =
    let fresh = Hashtbl.fold (fun _ g acc -> if List.mem g.gname seen then acc else g :: acc) copies [] in
    if fresh = [] || rounds = 0 then (f, log)
    else begin
      let fresh = List.sort (fun (a : gadget) b -> compare a.gname b.gname) fresh in
      gadgets_now := f.gadgets @ fresh;
      let split, l = each_unit walk "split at a threshold" { f with gadgets = fresh; prog_body = None } in
      let f = { f with gadgets = f.gadgets @ split.gadgets } in
      gadgets_now := f.gadgets;
      more f
        (log @ l
        @ List.map
            (fun (g : gadget) ->
              g.gname ^ ": a copy with a condition of its formals decided by its caller's loop")
            fresh)
        (seen @ List.map (fun (g : gadget) -> g.gname) fresh)
        (rounds - 1)
    end
  in
  more f log [] 4

(* Short loops with a remainder of their binder, unrolled *)

let max_trips = 16

let rec takes_residue v (e : expr) =
  match e with
  | Mod (a, Lit _) when mentions v a -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
      takes_residue v a || takes_residue v b
  | Arr (_, x) | TableMax (_, x) -> takes_residue v x
  | IfLt (a, b, c, d) -> takes_residue v a || takes_residue v b || takes_residue v c || takes_residue v d
  | RecBand (a, b, c) -> takes_residue v a || takes_residue v b || takes_residue v c
  | Var _ | Lit _ | Sum _ -> false

let body_takes_residue v (p : ast) =
  let found = ref false in
  ignore
    (map_exprs
       (fun e ->
         if takes_residue v e then found := true;
         e)
       p);
  !found

let substitute v n (p : ast) : ast =
  let rec go e =
    match e with
    | Var w when w = v -> Lit n
    | Var _ | Lit _ -> e
    | Add (a, b) -> Add (go a, go b)
    | Sub (a, b) -> Sub (go a, go b)
    | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b)
    | Mod (a, b) -> Mod (go a, go b)
    | Pow (a, b) -> Pow (go a, go b)
    | Arr (m, a) -> Arr (m, go a)
    | TableMax (m, a) -> TableMax (m, go a)
    | IfLt (a, b, c, d) -> IfLt (go a, go b, go c, go d)
    | RecBand (a, b, c) -> RecBand (go a, go b, go c)
    | Sum (w, a, b) -> if w = v then Sum (w, go a, b) else Sum (w, go a, go b)
  in
  map_exprs go p

let rec unroll (p : ast) : ast =
  match p with
  | App (a, b) -> App (unroll a, unroll b)
  | Ite (c, a, b) -> Ite (c, unroll a, unroll b)
  | ForRange (v, lo, hi, b) -> (
      let b = unroll b in
      match (number lo, number hi) with
      | Some a, Some h
        when h > a && h - a <= max_trips && body_takes_residue v b && not (List.mem v (binders b)) ->
          incr splits;
          List.fold_left
            (fun acc i -> App (acc, substitute v i b))
            (substitute v a b)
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

(* Loops split where a wire meets a family boundary *)

(* the data wires of a body's statements (an ancilla's index is in no family of the layout) *)
let rec wires (p : ast) : expr list =
  let data fs = List.filter_map (fun f -> if f.reg = Q then Some f.qubit else None) fs in
  match p with
  | App (a, b) | Ite (_, a, b) -> wires a @ wires b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      wires b
  | MeasP (fs, _) | FrameP fs | FrameC fs -> data fs
  | PpmRot r -> data r.paxis
  | _ -> []

(* A loop of literal bounds whose wire k·v + c (k, c numbers) passes a boundary B of the layout's
   families between two trips is split at the first trip at or past B, ⌈(B − c)/k⌉: a range of a
   register that two families hold (a constant written across a lane's two families) is one wire a
   family in each part.  A loop of at most [max_evaluated] trips is also split where any other wire,
   a callee's through a call (`reached_wires`: the GCD's flag store, `603 − ((b + 5·j)/2 + 1)` of
   the caller's j), changes family between two trips, each trip evaluated.  The same rewrite as the
   thresholds: the trips in order, each unchanged. *)
(* the wires of a body and, through a call, those of its callee (to [depth] calls) that name only the
   callee's formals, with the call's actuals for them *)
let rec reached_wires (gadgets : gadget list) (depth : int) (p : ast) : expr list =
  match p with
  | App (a, b) | Ite (_, a, b) -> reached_wires gadgets depth a @ reached_wires gadgets depth b
  | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) | CondNot (_, b) ->
      reached_wires gadgets depth b
  | Call (name, args, MapId) when depth > 0 -> (
      match List.find_opt (fun (g : gadget) -> g.gname = name) gadgets with
      | Some g when List.length g.gparams = List.length args ->
          let local = binders g.gbody in
          List.filter_map
            (fun w ->
              if List.exists (fun x -> mentions x w) local then None
              else Some (substitute_all (List.combine g.gparams args) w))
            (reached_wires gadgets (depth - 1) g.gbody)
      | _ -> [])
  | p -> wires p

(* at most this many trips are evaluated one by one *)
let max_evaluated = 1024

(* the copies made for the parts of a cut loop, and their count *)
let part_copies : gadget list ref = ref []
let parts = ref 0

(* In one part of a cut loop, a call that reaches a wire of [changing] (to [depth] calls; [env] takes
   the unit's formals to the loop's terms) goes to a copy of its callee for this part, the callee's
   own such calls to copies likewise: each copy's sites are then the part's, and its formals' bounds
   those of the part (Site_facts).  Other calls are left as they are (the GCD step beside the flag
   store it is grouped with). *)
let rec part_calls (gadgets : gadget list) depth env changing (p : ast) : ast =
  let go = part_calls gadgets depth env changing in
  match p with
  | App (a, b) -> App (go a, go b)
  | Ite (c, a, b) -> Ite (c, go a, go b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, go b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, go b)
  | Cond (c, b) -> Cond (c, go b)
  | CondNot (c, b) -> CondNot (c, go b)
  | Call (name, args, MapId) when depth > 0 -> (
      match List.find_opt (fun (g : gadget) -> g.gname = name) gadgets with
      | Some g
        when List.length g.gparams = List.length args
             && List.exists
                  (fun w -> List.mem (substitute_all env w) changing)
                  (reached_wires gadgets depth p) ->
          incr parts;
          let cname = Printf.sprintf "%s__part%d" name !parts in
          let env' = List.combine g.gparams (List.map (substitute_all env) args) in
          (* the body first: its own copies join [part_copies] before this one *)
          let gbody = part_calls gadgets (depth - 1) env' changing g.gbody in
          part_copies := { g with gname = cname; gbody } :: !part_copies;
          register cname name;
          Call (cname, args, MapId)
      | _ -> p)
  | p -> p

let rec at_boundaries (gadgets : gadget list) (bounds : int list) (p : ast) : ast =
  let at_boundaries = at_boundaries gadgets in
  match p with
  | App (a, b) -> App (at_boundaries bounds a, at_boundaries bounds b)
  | Ite (c, a, b) -> Ite (c, at_boundaries bounds a, at_boundaries bounds b)
  | ForRange (v, lo, hi, b) -> (
      let b = at_boundaries bounds b in
      match (number lo, number hi) with
      | Some a, Some h when h - a >= 2 ->
          let linear_points =
            List.concat_map
              (fun w ->
                match linear ~floor:a v w with
                | Some (k, s, n) when k >= 1 -> (
                    match number s with
                    | Some s0 ->
                        let c0 = s0 + n in
                        List.filter_map
                          (fun bd ->
                            if (k * a) + c0 < bd && bd <= (k * (h - 1)) + c0 then Some ((bd - c0 + k - 1) / k)
                            else None)
                          bounds
                    | None -> [])
                | _ -> [])
              (wires b)
          in
          (* any other wire, a callee's included, evaluated at each trip: a cut where its family
              (the number of boundaries at or below it) changes *)
          let family n = List.length (List.filter (fun bd -> bd <= n) bounds) in
          let evaluated =
            if h - a > max_evaluated then []
            else
              List.map
                (fun w ->
                  if not (mentions v w) then (w, [])
                  else
                    let at =
                      Array.init (h - a) (fun i ->
                          Option.map family (number (substitute_all [ (v, Lit (a + i)) ] w)))
                    in
                    if Array.exists Option.is_none at then (w, [])
                    else
                      ( w,
                        List.filter_map
                          (fun i -> if at.(i) <> at.(i - 1) then Some (a + i) else None)
                          (List.init (h - a - 1) (fun i -> i + 1)) ))
                (reached_wires gadgets 2 b)
          in
          let evaluated_points = List.concat_map snd evaluated in
          let changing = List.filter_map (fun (w, ps) -> if ps = [] then None else Some w) evaluated in
          let points = List.sort_uniq compare (linear_points @ evaluated_points) in
          if points <> [] && Sys.getenv_opt "FORMALRV_SPLIT_TRACE" = Some "1" then begin
            Printf.eprintf "split trace: loop %s in [%d, %d) cut at %s\n%!" v a h
              (String.concat " " (List.map string_of_int points));
            List.iter
              (fun (w, ps) ->
                if ps <> [] then
                  let rec show = function
                    | IfLt (x, y, t, e) ->
                        Printf.sprintf "(if %s < %s then %s else %s)" (show x) (show y) (show t) (show e)
                    | Add (x, y) -> "(" ^ show x ^ " + " ^ show y ^ ")"
                    | Sub (x, y) -> "(" ^ show x ^ " - " ^ show y ^ ")"
                    | Mul (x, y) -> show x ^ "*" ^ show y
                    | Div (x, y) -> show x ^ "/" ^ show y
                    | Mod (x, y) -> show x ^ "%" ^ show y
                    | e -> ( try pp e with Refused _ -> "?")
                  in
                  Printf.eprintf "split trace:   %s changes family at %s\n%!" (show w)
                    (String.concat " " (List.map string_of_int ps)))
              evaluated
          end;
          if points = [] then ForRange (v, lo, hi, b)
          else begin
            splits := !splits + List.length points;
            let cuts = (a :: points) @ [ h ] in
            (* a callee's wire that changes family: each part calls its own copy *)
            let rec loops = function
              | x :: (y :: _ as rest) ->
                  ForRange (v, Lit x, Lit y, if changing = [] then b else part_calls gadgets 2 [] changing b)
                  :: loops rest
              | _ -> []
            in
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
  part_copies := [];
  parts := 0;
  let f, log = each_unit (at_boundaries f.gadgets bounds) "split at a family boundary" f in
  (* the parts' copies, split in turn (a loop of theirs may be cut and make more), at most four rounds *)
  let rec more (f : qppm_file) log rounds =
    let fresh = List.rev !part_copies in
    part_copies := [];
    if fresh = [] then (f, log)
    else begin
      let split, l =
        if rounds = 0 then ({ f with gadgets = fresh }, [])
        else
          each_unit
            (at_boundaries (f.gadgets @ fresh) bounds)
            "split at a family boundary"
            { f with gadgets = fresh; prog_body = None }
      in
      more
        { f with gadgets = f.gadgets @ split.gadgets }
        (log @ l
        @ List.map (fun (g : gadget) -> g.gname ^ ": a copy for one part of its caller's cut loop") fresh)
        (max 0 (rounds - 1))
    end
  in
  more f log 4
