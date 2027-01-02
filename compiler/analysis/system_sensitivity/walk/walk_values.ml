(* The values of index expressions at the point of a walk.  A name without a value, or an entry of a table
   that the walk does not have, makes an expression unavailable; nothing is guessed. *)

open Formalrv_compile
open Walk_costs
open Contract_nodes

type env = (string * int option) list

type t = {
  arrays : string -> int -> int option;
  report : Walk_report.t;
  maxima : (string * int, int) Hashtbl.t;  (** of a table up to a bound *)
  names_maximum : bool Expr_cache.t;
}

let create ~arrays (report : Walk_report.t) : t =
  { arrays; report; maxima = Hashtbl.create 64; names_maximum = Expr_cache.create 256 }

let rec names_maximum (t : t) (e : Gexpr.idx) : bool =
  let inside = List.exists (names_maximum t) in
  match Expr_cache.find_opt t.names_maximum e with
  | Some found -> found
  | None ->
      let found =
        match e with
        | TableMax _ -> true
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) | Sum (_, a, b) ->
            inside [ a; b ]
        | Arr (_, a) -> inside [ a ]
        | IfLt (a, b, c, d) -> inside [ a; b; c; d ]
        | RecBand (a, b, c) -> inside [ a; b; c ]
        | Lit _ | Var _ -> false
      in
      Expr_cache.add t.names_maximum e found;
      found

(* A variable, or an entry of a table under the name `TABLE[INDEX]`. *)
let lookup (t : t) (env : env) (key : string) : int =
  let natural = function Some n when n >= 0 -> n | _ -> raise (Unavailable key) in
  match List.assoc_opt key env with
  | Some value -> natural value
  | None -> (
      match String.index_opt key '[' with
      | Some i when String.length key > i + 2 && key.[String.length key - 1] = ']' ->
          let index = int_of_string (String.sub key (i + 1) (String.length key - i - 2)) in
          natural (t.arrays (String.sub key 0 i) index)
      | _ -> raise (Unavailable key))

(* The maxima of tables replaced by their values, each computed once; the arithmetic around them is left to
   the shared index evaluator. *)
let rec with_maxima (t : t) (env : env) (e : Gexpr.idx) : Gexpr.idx =
  let inner = with_maxima t env in
  if not (names_maximum t e) then e
  else
    match e with
    | TableMax (name, bound) -> (
        let upper = Gexpr.idx_eval (lookup t env) (index_image (inner bound)) in
        match Hashtbl.find_opt t.maxima (name, upper) with
        | Some value -> Lit value
        | None ->
            let value = Gexpr.idx_eval (lookup t env) (TableMax (name, Lit upper)) in
            Hashtbl.add t.maxima (name, upper) value;
            Lit value)
    | Add (a, b) -> Add (inner a, inner b)
    | Sub (a, b) -> Sub (inner a, inner b)
    | Mul (a, b) -> Mul (inner a, inner b)
    | Pow (a, b) -> Pow (inner a, inner b)
    | Div (a, b) -> Div (inner a, inner b)
    | Mod (a, b) -> Mod (inner a, inner b)
    | Arr (n, a) -> Arr (n, inner a)
    | IfLt (a, b, c, d) -> IfLt (inner a, inner b, inner c, inner d)
    | Lit _ | Var _ | RecBand _ | Sum _ -> e

let eval (t : t) (env : env) (e : Gexpr.idx) : int =
  try
    let e = with_maxima t env e in
    if conditional_count e then
      let interval = function Some n -> Sysc_box.point n | None -> Sysc_box.top in
      match Sysc_box.eval (List.map (fun (name, value) -> (name, interval value)) env) e with
      | lo, Some hi when lo = hi -> lo
      | _ -> raise (Unavailable "non-exact conditional count")
    else Gexpr.idx_eval (lookup t env) (index_image e)
  with Gexpr.Refused why | Failure why -> raise (Unavailable why)

let known (t : t) (env : env) (e : Gexpr.idx) : int option =
  try Some (eval t env e) with Unavailable _ -> None

(* The value, when it is a natural number *)
let natural (t : t) (env : env) (e : Gexpr.idx) : int option =
  match known t env e with Some n when n >= 0 -> Some n | _ -> None

let required (t : t) (env : env) (what : string) (e : Gexpr.idx) : int =
  match natural t env e with
  | Some n -> n
  | None -> refuse ("unavailable, negative or overflowing " ^ what ^ ": " ^ Gexpr.pp e)

let decided (t : t) (env : env) (predicate : Gexpr.gpred) : bool option =
  match predicate with
  | PIsZero e -> Option.map (( = ) 0) (known t env e)
  | PNonzero e -> Option.map (( <> ) 0) (known t env e)
  | PTestBit (e, bit) -> (
      match (known t env e, known t env bit) with
      | Some _, Some bit when bit >= Sys.int_size - 1 -> Some false
      | Some x, Some bit -> Some ((x lsr bit) land 1 = 1)
      | _ -> None)

(* The upper end of a loop from [lower], and whether it is a bound only: a loop from zero of at most one trip,
   whose end has no value, reserves that trip. *)
let loop_upper (t : t) (env : env) ~(lower : int) (binder : string) (e : Gexpr.idx) : int * bool =
  match natural t env e with
  | Some n -> (n, false)
  | None -> (
      match if lower = 0 then Sysc_box.upper [] e else None with
      | Some upper when upper <= 1 ->
          Walk_report.note t.report
            "Unavailable zero-or-one loop guards reserve their shared interval upper bound, including bits \
             of unavailable large constants; known guards retain their actual value.";
          (upper, true)
      | _ -> (required t env ("loop upper bound " ^ binder) e, false))

let note_maxima (t : t) : unit =
  if Hashtbl.length t.maxima > 0 then
    Walk_report.note t.report
      (Printf.sprintf
         "Exact table maxima are reused for %d distinct table-prefix bounds; values come from the supplied \
          arrays and shared index evaluator."
         (Hashtbl.length t.maxima))
