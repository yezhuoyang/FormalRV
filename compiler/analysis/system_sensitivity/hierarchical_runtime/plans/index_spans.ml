(* The least and the largest value of an index expression whose variables have
   spans of naturals. *)
open Formalrv_compile

(* [None] is a value that the inputs do not give: an unavailable table or
   parameter, a value past the machine integers, or a table read over more than
   [wide] cells. *)
let wide = 65_536

let eval ~arrays ~unknown env (e : Gexpr.expr) =
  let exception Unknown in
  let checked f = try f () with Gexpr.Refused _ | Failure _ -> raise Unknown in
  let table name lo hi =
    if List.mem name unknown || hi - lo >= wide then raise Unknown;
    let rec go i (a, b) =
      if i > hi then (a, b)
      else match arrays name i with Some n when n >= 0 -> go (i + 1) (min a n, max b n) | _ -> raise Unknown
    in
    go lo (max_int, 0)
  in
  let rec ev (e : Gexpr.expr) =
    match e with
    | Lit n -> if n < 0 then raise Unknown else (n, n)
    | Var x -> ( match List.assoc_opt x env with Some (Some s) -> s | _ -> raise Unknown)
    | Add (a, b) ->
        let a1, a2 = ev a and b1, b2 = ev b in
        checked (fun () -> (Gexpr.checked_add a1 b1, Gexpr.checked_add a2 b2))
    | Sub (a, b) ->
        let a1, a2 = ev a and b1, b2 = ev b in
        (max 0 (a1 - b2), max 0 (a2 - b1))
    | Mul (a, b) ->
        let a1, a2 = ev a and b1, b2 = ev b in
        checked (fun () -> (Gexpr.checked_mul a1 b1, Gexpr.checked_mul a2 b2))
    | Pow (a, b) ->
        let a1, a2 = ev a and b1, b2 = ev b in
        let lo = if a1 = 0 then if b2 = 0 then 1 else 0 else checked (fun () -> Gexpr.checked_pow a1 b1)
        and hi = if a2 = 0 then if b1 = 0 then 1 else 0 else checked (fun () -> Gexpr.checked_pow a2 b2) in
        (lo, hi)
    | Div (a, b) ->
        let a1, a2 = ev a and b1, b2 = ev b in
        if b2 = 0 then raise Unknown;
        (a1 / b2, a2 / max 1 b1)
    | Mod (a, b) ->
        let a1, a2 = ev a and b1, b2 = ev b in
        if b2 = 0 then raise Unknown;
        if a2 < b1 then (a1, a2)
        else if b1 = b2 && a1 / b1 = a2 / b1 then (a1 mod b1, a2 mod b1)
        else (0, min a2 (b2 - 1))
    | Arr (name, i) ->
        let i1, i2 = ev i in
        table name i1 i2
    | TableMax (name, bound) ->
        let n1, n2 = ev bound in
        let top n = if n = 0 then 0 else snd (table name 0 (n - 1)) in
        (top n1, top n2)
    | IfLt (x, y, a, b) ->
        let x1, x2 = ev x and y1, y2 = ev y in
        if x2 < y1 then ev a
        else if x1 >= y2 then ev b
        else
          let a1, a2 = ev a and b1, b2 = ev b in
          (min a1 b1, max a2 b2)
    | Sum _ | RecBand _ -> raise Unknown
  in
  try Some (ev e) with Unknown -> None

(* The value of a predicate, where its spans fix it. *)
let decide eval = function
  | Gexpr.PIsZero e -> (
      match eval e with Some (0, 0) -> Some true | Some (least, _) when least > 0 -> Some false | _ -> None)
  | PNonzero e -> (
      match eval e with Some (0, 0) -> Some false | Some (least, _) when least > 0 -> Some true | _ -> None)
  | PTestBit (e, k) -> (
      match (eval e, eval k) with
      | Some (x, x'), Some (b, b') when x = x' && b = b' -> Some (b < Sys.int_size - 1 && (x lsr b) land 1 = 1)
      | _ -> None)

(* The spans merged where they overlap or touch, in order. *)
let merge spans =
  List.fold_left
    (fun acc (lo, hi) ->
      match acc with (a, b) :: rest when lo <= b + 1 -> (a, max b hi) :: rest | _ -> (lo, hi) :: acc)
    [] (List.sort compare spans)
  |> List.rev |> Array.of_list

(* Whether a span meets one of the [merged] spans. *)
let meets merged (lo, hi) =
  (* the first merged span that ends at or past lo *)
  let rec find a b =
    if a >= b then a
    else
      let m = (a + b) / 2 in
      if snd merged.(m) < lo then find (m + 1) b else find a m
  in
  let k = find 0 (Array.length merged) in
  k < Array.length merged && fst merged.(k) <= hi
