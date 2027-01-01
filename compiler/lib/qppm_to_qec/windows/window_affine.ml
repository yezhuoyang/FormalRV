(* Surgery windows, indices that are affine in a loop variable, and when two trips meet. *)

open Gexpr

let enabled () = !(Optional_passes.surgery_windows.cell) || !(Optional_passes.merge_windows.cell)

let cap () =
  match Option.bind (Sys.getenv_opt "FORMALRV_WINDOW_CAP") int_of_string_opt with Some n -> n | None -> 2048

(* `window-completion`: the fewest real products a completed window takes (FORMALRV_COMPLETION_MIN, default 4) *)
let completion_min () =
  match Option.bind (Sys.getenv_opt "FORMALRV_COMPLETION_MIN") int_of_string_opt with
  | Some n -> n
  | None -> 4

let fold_ e = try fold e with Refused _ -> e
let lit e = match fold_ e with Lit n -> Some n | _ -> None

let rec free_vars e =
  match e with
  | Var v -> [ v ]
  | Add (x, y) | Sub (x, y) | Mul (x, y) | Div (x, y) | Mod (x, y) | Pow (x, y) -> free_vars x @ free_vars y
  | _ -> []

(* equal as expressions: structurally after folding, or as the same affine form in each of their variables (R1
   writes `r*4 + 2` where the pass builds `4*r + 2`) *)
let same a b =
  let a = fold_ a and b = fold_ b in
  a = b
  ||
  let vars = List.sort_uniq compare (free_vars a @ free_vars b) in
  vars <> []
  &&
  let at env e = lit (subst_idx env e) in
  let pts =
    [ List.map (fun v -> (v, Lit 0)) vars; List.map (fun v -> (v, Lit 1)) vars ]
    @ List.mapi (fun i _ -> List.mapi (fun j v -> (v, Lit (if i = j then 2 else 0))) vars) vars
  in
  let rec lin e =
    match e with
    | Lit _ | Var _ -> true
    | Add (x, y) -> lin x && lin y
    | Mul (Lit _, y) | Mul (y, Lit _) -> lin y
    | _ -> false
  in
  (* sums of variables times literals only (no monus): two of them equal at 0, at 1 and at each unit point are
       the same function *)
  lin a && lin b && List.for_all (fun env -> at env a <> None && at env a = at env b) pts

(* an expression affine in v with literal coefficients: (a, b) with e = a * v + b *)
let rec linear v e =
  match e with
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
  let rec strip x =
    match x with
    | (Div (y, Lit m) | Mod (y, Lit m)) when m > 0 && linear v (strip y) && hi > lo -> (
        let y = strip y in
        let at t = lit (subst_idx [ (v, Lit t) ] y) in
        match (at lo, at (hi - 1)) with
        | Some a, Some b when a >= 0 && b >= 0 && a / m = b / m -> (
            let q = a / m in
            match x with Div _ -> Lit q | _ -> fold_ (Sub (y, Lit (q * m))))
        | _ -> x)
    | Add (a, b) -> Add (strip a, strip b)
    | Sub (a, b) -> Sub (strip a, strip b)
    | Mul (a, b) -> Mul (strip a, strip b)
    | x -> x
  in
  let e = fold_ (strip (fold_ e)) in
  if not (linear v e) then None
  else
    match range with
    | lo, hi -> (
        let at t x = lit (subst_idx [ (v, Lit t) ] x) in
        let rec no_trunc x =
          match x with
          | Sub (a, b) ->
              no_trunc a && no_trunc b
              && List.for_all
                   (fun t -> match (at t a, at t b) with Some p, Some q -> p >= q | _ -> false)
                   [ lo; hi - 1 ]
          | Add (a, b) | Mul (a, b) -> no_trunc a && no_trunc b
          | _ -> true
        in
        if hi <= lo || not (no_trunc e) then None
        else if hi - lo = 1 && !(Optional_passes.masked_fixups.cell) then
          (* A loop of one trip (`masked-fixups` keeps one that holds a product under a selector).  Any slope
             describes its one trip; the form's own, read at the next index when nothing truncates there, is the
             pitch of its bands and the stride of its wires, as for the loop of more trips it is a piece of. *)
          match (at lo e, at (lo + 1) e) with
          | Some e0, Some e1 when e1 >= e0 ->
              let rec holds x =
                match x with
                | Sub (a, b) -> (
                    holds a && holds b
                    && match (at (lo + 1) a, at (lo + 1) b) with Some p, Some q -> p >= q | _ -> false)
                | Add (a, b) | Mul (a, b) -> holds a && holds b
                | _ -> true
              in
              let a = if holds e then e1 - e0 else 0 in
              Some (a, e0 - (a * lo))
          | Some e0, _ -> Some (0, e0)
          | _ -> None
        else
          match (at lo e, at (if hi - lo >= 2 then lo + 1 else lo) e) with
          | Some e0, Some e1 ->
              let a = if hi - lo >= 2 then e1 - e0 else 0 in
              Some (a, e0 - (a * lo))
          | _ -> None)

(* Two trips on one operand *)

let floor_div a b =
  let q = a / b and r = a mod b in
  if r <> 0 && r < 0 <> (b < 0) then q - 1 else q

let ceil_div a b = -(floor_div (-a) b)

let rec egcd a b =
  if b = 0 then (abs a, (if a < 0 then -1 else 1), 0)
  else
    let g, x, y = egcd b (a mod b) in
    (g, y, x - (a / b * y))

(* Do two operand forms a1 v + b1 and a2 v' + b2 meet at two different trips v <> v' of [lo, hi)?  Decided on the
    integer solutions of a1 u - a2 u' = d (u = v - lo), a line in the plane: its points in the trip square, less
    the one on the diagonal. Linear in nothing: a constant number of divisions. *)
let conflict (a1, b1) (a2, b2) lo hi =
  let n = hi - lo in
  if n < 2 then false
  else
    let d = b2 - b1 + ((a2 - a1) * lo) in
    let inside u = 0 <= u && u < n in
    if a1 = 0 && a2 = 0 then d = 0
    else if a1 = 0 then d mod a2 = 0 && inside (-d / a2)
    else if a2 = 0 then d mod a1 = 0 && inside (d / a1)
    else
      let g, x, y = egcd a1 (-a2) in
      if d mod g <> 0 then false
      else
        (* a1 x - a2 y' = g with y' = - y: u = x d/g + (a2/g') t, u' = ... ; with egcd of (a1, -a2) *)
        let k = d / g in
        let u0 = x * k and w0 = y * k in
        (* a1 u0 + (- a2) w0 = d: u' = w0 *)
        let p = -a2 / g and q = a1 / g in
        (* the solutions: u = u0 - p t, u' = w0 + q t *)
        (* the t with 0 <= c + s t <= n - 1, for s <> 0 *)
        let range c s =
          if s > 0 then (ceil_div (-c) s, floor_div (n - 1 - c) s)
          else (ceil_div (n - 1 - c) s, floor_div (-c) s)
        in
        let l1, h1 = range u0 (-p) and l2, h2 = range w0 q in
        let tlo = max l1 l2 and thi = min h1 h2 in
        if tlo > thi then false
        else
          (* u = u' exactly when (- p - q) t = w0 - u0 *)
          let den = -p - q and num = w0 - u0 in
          if den = 0 then num <> 0
          else if num mod den <> 0 then true
          else
            let t0 = num / den in
            not (tlo = thi && tlo = t0)
