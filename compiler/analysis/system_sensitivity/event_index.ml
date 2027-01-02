(* Timed source-event schedules for one selected source macro specialization.

   Extraction expands the parsed .prog body into its events in source order:
   quantum operands, record reads of every enclosing runtime guard, and record
   writes of measurements. A predicate that reads an unavailable table or a
   withheld argument takes both alternatives in sequence, and runtime guards
   are all-taken. A schedule of this envelope program stays valid with the same
   start times for every table value and outcome: dropping events removes only
   dependencies, service occupancy and factory demand.

   Record indices may depend on one record-origin argument with coefficient
   one. They are then macro-local: barrier composition completes earlier work
   before a macro starts, so any read of an earlier record is already
   satisfied. Wires, loop bounds and decided predicates may not depend on the
   origin or on a withheld argument; mixing origin-relative and absolute
   records in one macro is refused because they could alias.

   Generation and checking are separate. The generator is a time-ordered list
   scheduler. The checker accepts any start-time vector that satisfies the
   per-wire and record hazards, each service's concurrency cap and the
   single-slot factory supply, independently of how it was produced. *)

open Formalrv_compile
open Gexpr

let refuse fmt = Printf.ksprintf (fun s -> invalid_arg ("source events: " ^ s)) fmt

exception Withheld of string

(* origin * O + base, for the single macro-local record origin O.

   [rel] says how the value follows the placement of the unit's source cells. A
   unit is extracted once, with each variable that only places records at one
   base; a source cell must still be the program's cell wherever the unit is
   called. [Moved (cs, z, needs)]: the value is z + sum of c * (placement j)
   over the (j, c) of [cs], exactly, at every natural placement where each
   form (cs', z') of [needs] is not negative (a truncated subtraction inside
   did not truncate; the caller checks them at each placement); [base] is its
   value at the bases the unit was extracted at. [Fixed]: no placement enters it.
   [Unmovable]: a placement, or a base that is no cell placement, enters it in
   a way that is not such a sum. Only source-cell indices read [rel]; wires,
   bounds, bands and ancillas read [base], as before. *)
type form = (int * int) list * int
type rel = Fixed | Moved of (int * int) list * int * form list | Unmovable
type value = { origin : bool; base : int; rel : rel }

let const n = { origin = false; base = n; rel = Fixed }

(* Placement [j] of the unit's source cells, at the base [b]. *)
let placed j b = { origin = false; base = b; rel = Moved ([ (j, 1) ], 0, []) }

(* A base that places bands and ancillas only: no source cell may read it. *)
let rebased b = { origin = false; base = b; rel = Unmovable }

type slot = Known of value | Hidden

type argument =
  | Value of int
  | Withheld_argument
  | Record_origin
  | Placed of int * int (* [placed j b] *)
  | Rebased of int (* [rebased b] *)

let argument_slot = function
  | Value n -> if n < 0 then invalid_arg "source events: negative argument" else Known (const n)
  | Withheld_argument -> Hidden
  | Record_origin -> Known { origin = true; base = 0; rel = Fixed }
  | Placed (j, b) -> Known (placed j b)
  | Rebased b -> Known (rebased b)

let rel_parts v =
  match v.rel with Fixed -> Some ([], v.base, []) | Moved (c, z, n) -> Some (c, z, n) | Unmovable -> None

(* c * a + d * b over the placements, coefficients that cancel dropped *)
let rel_mix c a d b =
  let rec merge x y =
    match (x, y) with
    | [], l -> List.map (fun (j, k) -> (j, d * k)) l
    | l, [] -> List.map (fun (i, k) -> (i, c * k)) l
    | (i, k) :: xs, (j, l) :: ys ->
        if i < j then (i, c * k) :: merge xs y
        else if j < i then (j, d * l) :: merge x ys
        else (i, (c * k) + (d * l)) :: merge xs ys
  in
  List.filter (fun (_, k) -> k <> 0) (merge a b)

let rel_made c z needs = if c = [] && needs = [] then Fixed else Moved (c, z, needs)

let rel_sum a b =
  match (rel_parts a, rel_parts b) with
  | Some (ca, za, na), Some (cb, zb, nb) -> rel_made (rel_mix 1 ca 1 cb) (za + zb) (na @ nb)
  | _ -> Unmovable

(* Truncated subtraction: the plain difference wherever it is not negative.
   That holds at every placement when the subtrahend is fixed, at most the
   minuend's fixed part, and the minuend's coefficients are naturals;
   otherwise it becomes a need of the value. *)
let rel_diff a b =
  match (rel_parts a, rel_parts b) with
  | Some (ca, za, na), Some (cb, zb, nb) ->
      let c = rel_mix 1 ca (-1) cb and z = za - zb in
      let sure = cb = [] && z >= 0 && List.for_all (fun (_, k) -> k >= 0) ca in
      rel_made c (if c = [] then max 0 z else z) ((if sure || c = [] then [] else [ (c, z) ]) @ na @ nb)
  | _ -> Unmovable

let natural what v = if v.origin then refuse "%s depends on the record origin" what else v.base

let beyond_machine m =
  let k = "overflow" in
  let rec has i =
    i + String.length k <= String.length m && (String.sub m i (String.length k) = k || has (i + 1))
  in
  has 0

(* The one record standing for every record index beyond the machine integers. *)
let merged_record = max_int - 3

let rec symbolic ~arrays ~unknown env e =
  let v = symbolic ~arrays ~unknown env in
  (* an operand's natural value, and whether no placement enters it *)
  let operand e =
    let x = v e in
    (natural "arithmetic operand" x, x.rel = Fixed)
  in
  let made ok n = if ok then const n else { (const n) with rel = Unmovable } in
  match e with
  | Lit n -> if n < 0 then refuse "negative literal" else const n
  | Var x -> (
      match List.assoc_opt x env with
      | Some (Known v) -> v
      | Some Hidden -> raise (Withheld x)
      | None -> refuse "unbound source input: %s" x)
  | Add (a, b) ->
      let a = v a and b = v b in
      if a.origin && b.origin then refuse "doubled record origin";
      { origin = a.origin || b.origin; base = checked_add a.base b.base; rel = rel_sum a b }
  | Sub (a, b) -> (
      let a = v a and b = v b in
      match (a.origin, b.origin) with
      | true, true | false, false -> { (const (max 0 (a.base - b.base))) with rel = rel_diff a b }
      | false, true -> refuse "subtraction of the record origin"
      | true, false ->
          if a.base < b.base then refuse "record-origin subtraction may truncate";
          { origin = true; base = a.base - b.base; rel = rel_diff a b })
  | Mul (a, b) -> (
      match (v a, v b) with
      | { origin = false; base = 0; rel = Fixed }, _ | _, { origin = false; base = 0; rel = Fixed } -> const 0
      | { origin = false; base = 1; rel = Fixed }, x | x, { origin = false; base = 1; rel = Fixed } -> x
      | { origin = false; base = x; rel = rx }, { origin = false; base = y; rel = ry } ->
          let scaled k c z needs = Moved (List.map (fun (i, n) -> (i, n * k)) c, z * k, needs) in
          {
            (const (checked_mul x y)) with
            rel =
              (match (rx, ry) with
              | Fixed, Fixed -> Fixed
              | Fixed, Moved (c, z, n) -> scaled x c z n
              | Moved (c, z, n), Fixed -> scaled y c z n
              | _ -> Unmovable);
          }
      | _ -> refuse "scaled record origin")
  | Pow (a, b) ->
      let x, fx = operand a in
      let y, fy = operand b in
      made (fx && fy) (checked_pow x y)
  (* A divisor beyond the machine integers exceeds every natural here: the
     quotient is 0 and the remainder the dividend (a bit far above a constant). *)
  | Div (a, b) -> (
      let x, fx = operand a in
      match operand b with
      | y, fy -> if y = 0 then refuse "division by zero" else made (fx && fy) (x / y)
      | exception Gexpr.Refused m when beyond_machine m -> made fx 0)
  | Mod (a, b) -> (
      let x, fx = operand a in
      match operand b with
      | y, fy -> if y = 0 then refuse "remainder by zero" else made (fx && fy) (x mod y)
      | exception Gexpr.Refused m when beyond_machine m -> made fx x)
  | Arr (name, i) -> (
      let i, fi = operand i in
      if List.mem name unknown then raise (Withheld name);
      match arrays name i with
      | Some n when n >= 0 -> made fi n
      | _ -> refuse "unavailable table cell %s[%d]" name i)
  | TableMax (name, bound) ->
      if List.mem name unknown then raise (Withheld name);
      let upper, fu = operand bound in
      let rec go i acc =
        if i >= upper then acc
        else
          match arrays name i with
          | Some n when n >= 0 -> go (i + 1) (max acc n)
          | _ -> refuse "unavailable table cell %s[%d]" name i
      in
      made fu (go 0 0)
  | IfLt (x, y, a, b) ->
      let x, fx = operand x in
      let y, fy = operand y in
      let r = if x < y then v a else v b in
      if fx && fy then r else { r with rel = Unmovable }
  | Sum (binder, bound, body) ->
      let upper, fu = operand bound in
      let fixed = ref fu in
      let rec go i acc =
        if i >= upper then acc
        else
          let x = symbolic ~arrays ~unknown ((binder, Known (const i)) :: env) body in
          if x.rel <> Fixed then fixed := false;
          go (i + 1) (checked_add acc (natural "bounded sum" x))
      in
      let total = go 0 0 in
      made !fixed total
  | RecBand _ -> refuse "record band used as a source operand"

(* A call's argument: its value, or withheld when a table hides it or it lies
   beyond the machine integers (textbook Shor's constants a^(2^j) mod N at a
   2,048-bit N); a withheld argument is taken both ways where it decides. *)
let known_or_hidden ~arrays ~unknown env a =
  try Known (symbolic ~arrays ~unknown env a) with
  | Withheld _ -> Hidden
  | Gexpr.Refused m when beyond_machine m -> Hidden

(* Natural-number bounds of an expression whose unavailable table cells may
   be any natural: (lower, Some upper) or (lower, None) when unbounded.
   Subtraction truncates at zero, as in the source language. *)
let rec interval ~arrays ~unknown env e =
  let iv = interval ~arrays ~unknown env in
  (* An unavailable input is some natural number. *)
  let exact () =
    match symbolic ~arrays ~unknown env e with
    | v ->
        if v.origin then refuse "record origin in a bounded expression";
        (v.base, Some v.base)
    | exception Withheld _ -> (0, None)
  in
  let up f a b = match (a, b) with Some a, Some b -> Some (f a b) | _ -> None in
  match e with
  | Lit _ | Var _ -> exact ()
  | (Arr (name, _) | TableMax (name, _)) when List.mem name unknown -> (0, None)
  | Arr _ | TableMax _ -> exact ()
  | Add (a, b) ->
      let la, ua = iv a and lb, ub = iv b in
      (checked_add la lb, up checked_add ua ub)
  | Sub (a, b) ->
      let la, ua = iv a and lb, ub = iv b in
      ((match ub with Some ub -> max 0 (la - ub) | None -> 0), Option.map (fun ua -> max 0 (ua - lb)) ua)
  | Mul (a, b) -> (
      let la, ua = iv a and lb, ub = iv b in
      (checked_mul la lb, match (ua, ub) with Some 0, _ | _, Some 0 -> Some 0 | _ -> up checked_mul ua ub))
  | Mod (a, m) -> (
      let _, ua = iv a and lm, um = iv m in
      if lm = 0 then refuse "remainder by a possibly zero modulus";
      ( 0,
        match (ua, um) with
        | Some ua, Some um -> Some (min ua (um - 1))
        | Some ua, None -> Some ua
        | None, Some um -> Some (um - 1)
        | None, None -> None ))
  | Div (a, b) -> (
      (* An unbounded natural divided by anything nonzero stays in [0,inf). *)
      match iv a with
      | 0, None -> (0, None)
      | la, ua ->
          let lb, ub = iv b in
          if lb = 0 then refuse "division by a possibly zero divisor";
          ((match ub with Some ub -> la / ub | None -> 0), Option.map (fun ua -> ua / lb) ua))
  | IfLt (_, _, a, b) ->
      let la, ua = iv a and lb, ub = iv b in
      (min la lb, up max ua ub)
  (* A power beyond the machine integers is at least max_int. *)
  | Pow _ -> ( try exact () with Gexpr.Refused _ -> (max_int, None))
  | Sum _ | RecBand _ -> exact ()

let decide ~arrays ~unknown env p =
  let n e = natural "predicate" (symbolic ~arrays ~unknown env e) in
  match p with
  | PIsZero e -> n e = 0
  | PNonzero e -> n e <> 0
  | PTestBit (e, k) ->
      let x = n e and bit = n k in
      bit < Sys.int_size - 1 && (x lsr bit) land 1 = 1

(* The source cells of a unit that move with its placement, for the extractors
   whose record identifiers are integers: cell k of the table has the index
   z + sum of c * (placement j) ([Moved]); an event names it by an identifier
   from [moved_base] on. *)
(* A set of needs: [cell_needs] lists each need once, newest first, and a
   membership test on that list made a unit with many moved cells quadratic
   (Pinnacle's program row: 13 hours in [List.mem] against 4 minutes). *)
module Form_set = Hashtbl.Make (struct
  type t = form

  let equal = ( = )
  let hash f = Hashtbl.hash_param 256 1024 f
end)

let add_needs seen (needs : form list ref) added =
  List.iter
    (fun n ->
      if not (Form_set.mem seen n) then (
        Form_set.add seen n ();
        needs := n :: !needs))
    added

type cell_table = {
  cell_index : (form, int) Hashtbl.t;
  cell_forms : (int, form) Hashtbl.t;
  mutable cell_needs : form list;
  cell_seen : unit Form_set.t;
}

let cell_table () =
  {
    cell_index = Hashtbl.create 16;
    cell_forms = Hashtbl.create 16;
    cell_needs = [];
    cell_seen = Form_set.create 16;
  }

let moved_cell (t : cell_table option) what (v : value) =
  match (v.rel, t) with
  | Fixed, _ -> None
  | Moved (c, z, needs), Some t ->
      let r = ref t.cell_needs in
      add_needs t.cell_seen r needs;
      t.cell_needs <- !r;
      Some
        (match Hashtbl.find_opt t.cell_index (c, z) with
        | Some k -> k
        | None ->
            let k = Hashtbl.length t.cell_index in
            Hashtbl.add t.cell_index (c, z) k;
            Hashtbl.add t.cell_forms k (c, z);
            k)
  | Moved _, None -> refuse "%s moves with a record placement, and this extraction places none" (what ())
  | Unmovable, _ -> refuse "%s does not move with its record placement" (what ())

(* The form of the cell an event names by [index]: a moved cell's, from [moved_base] on, or the index itself. *)
let cell_form t ~moved_base index : form =
  match if index >= moved_base then Hashtbl.find_opt t.cell_forms (index - moved_base) else None with
  | Some form -> form
  | None -> ([], index)

(* Program records: a moved cell is [prog_moved_base + k]. *)
let prog_moved_base = 1 lsl 60

(* The record a wide parity reads (`walk wide-parities`): every program record.
   Only an extraction with [wide_parity] emits it, and there a program record of
   that index is refused. *)
let prog_all_records = max_int - 4

(* PPM records: a moved cell has the base [ppm_moved_base + k] in its identifier. *)
let ppm_moved_base = 1 lsl 54

(* `walk one-record <root>`: the one record that stands for every source cell
   named inside the root's call subtree (One_record.gadgets). The
   planner refuses a program whose cells reach this index elsewhere. *)
let ppm_one_record = 1 lsl 53
