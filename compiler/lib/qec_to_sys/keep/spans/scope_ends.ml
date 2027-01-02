(* C6, spans: every end of a unit's body against the unit's declared span.

   The ends of a unit are few forms at many literals: the times of a body are sums over one base, and its scopes
   follow one another (GidneyEkera2021's unary lookup: 2,091 ends, 786 after the grouping of a scope, 48 forms).  Two
   ends of one form (`exact_of`: the same terms) differ by a literal at every valuation, so the largest of a form
   within the span puts every end of that form within it, whatever scope it is in, when both stand under the same
   arms. *)

open Gexpr
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Span_scope

type form = (string * int) list

let form e : form * int =
  let terms, literal = exact_of e in
  (List.sort compare terms, literal)

(* The largest literal of each form under each arms, and whether that end is within the span, asked once *)
type largest = ((idx * int) list * form, int * bool Lazy.t) Hashtbl.t

(* an end as it is read where x stands for x + 1 (`Span_scope.place.shifted`), and back *)
let read (p : place) e = if p.shifted = [] then e else fold (subst_idx p.shifted e)

let unread (p : place) e =
  let back = function x, Add _ -> Some (x, Sub (Var x, Lit 1)) | _ -> None in
  match List.filter_map back p.shifted with [] -> e | back -> fold (subst_idx back e)

(* Scope by scope, so that one loop that is not compared leaves the rest compared; a dispatch arm by arm, under its
   fact.  [scope] is given the place of each statement. *)
let rec each_scope place scope (p : S.prog) =
  match p with
  | S.Seq _ -> List.iter (each_scope place scope) (s_items p)
  | S.Case (sel, arms) -> List.iter (fun (n, body) -> each_scope (in_arm place sel n) scope body) arms
  | _ -> scope place p

(* The unit's largest ends, read before any is compared *)
let survey u ~span body : largest =
  let largest = Hashtbl.create 64 in
  let note place e =
    let e = read place e in
    let form, literal = form e in
    match Hashtbl.find_opt largest (place.arms, form) with
    | Some (most, _) when most >= literal -> ()
    | _ ->
        let within = lazy (End_within.check u place ~span:(read place span) e) in
        Hashtbl.replace largest (place.arms, form) (literal, within)
  in
  let scope place p =
    Option.iter
      (List.iter (note place))
      (Statement_ends.ends { u with quiet = true } place ~clocks:(ref []) [] p)
  in
  each_scope (top ()) scope body;
  largest

(* The ends of one scope that have one form: the largest, and all of them in order *)
type group = { form : form; most : int; top : idx; members : idx list }

let groups ends : group list =
  let found = Hashtbl.create 16 in
  let add order e =
    let form, literal = form e in
    match Hashtbl.find_opt found form with
    | None ->
        Hashtbl.replace found form { form; most = literal; top = e; members = [ e ] };
        form :: order
    | Some g ->
        let g = if literal > g.most then { g with most = literal; top = e } else g in
        Hashtbl.replace found form { g with members = e :: g.members };
        order
  in
  let order = List.fold_left add [] ends in
  let group form =
    let g = Hashtbl.find found form in
    { g with members = List.rev g.members }
  in
  List.rev_map group order

(* The ends of a scope: a group by the unit's largest end of its form, else by its own largest, else each end on its
   own *)
let compare_ends u ~span (largest : largest) place ends =
  let span = read place span in
  let ends = List.map (fun e -> Table_numbers.settle (read place e)) ends in
  k6_where := Printf.sprintf "spans %s: %d ends against the span" u.name (List.length ends);
  let within = End_within.check u place ~span in
  let under_largest g =
    match Hashtbl.find_opt largest (place.arms, g.form) with
    | Some (most, within) when most >= g.most -> Lazy.force within
    | _ -> false
  in
  let at_point e =
    holds_at_point u place (fun at ctx ->
        let span = at (unread place span) and e = at (unread place e) in
        at_least_at_point ctx span e || (!End_within.point_ends && End_within.closed_at_point e span))
  in
  let check_end e =
    if within e || at_point e || within_at_every_call u place (unread place e) (unread place span) then
      proved u
    else
      left_open u "an operation ending at %s is not proved within the declared span %s"
        (pp (fold e))
        (pp (fold span))
  in
  let check_group g =
    if under_largest g || (List.length g.members > 1 && within g.top) then
      proved ~count:(List.length g.members) u
    else List.iter check_end g.members
  in
  List.iter check_group (groups ends)

let describe : S.prog -> string = function
  | S.ForRange (v, lo, hi, period, _) ->
      Printf.sprintf "for %s <= %s < %s every %s" (pp lo) v (pp hi) (pp period)
  | S.Op o -> "operation at " ^ pp o.at
  | S.Call (callee, _, at) -> Printf.sprintf "call %s at %s" callee (pp at)
  | _ -> "a guard or dispatch"

let check u ~span body =
  let largest = survey u ~span body in
  let scope place p =
    let clocks = ref [] in
    match Statement_ends.ends u place ~clocks [] p with
    | Some ends ->
        List.iter (Trip_fit.check u place) !clocks;
        compare_ends u ~span largest place ends
    | None ->
        trace u (fun () -> "not compared: " ^ describe p);
        u.report.span_not_compared <- u.report.span_not_compared + 1
  in
  each_scope (top ()) scope body
