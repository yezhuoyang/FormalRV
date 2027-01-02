(* C6, spans: the unit being checked, and what holds at a statement of it. *)

open Gexpr
module S = Sys_ast

(* the goals proved at the parameter point only (`Known_facts.point_env`) *)
let proved_at_point = ref 0

type unit_check = {
  name : string;
  report : Presence_bounds.span_report;
  duration : S.op -> idx;
  span_of : string -> idx list -> idx option; (* a callee's declared span at its arguments *)
  quiet : bool; (* no trace *)
}

(* SYSC_SPAN_TRACE=<unit> (or `*`): each obligation of that unit and why a scope is not compared *)
let trace u (line : unit -> string) =
  let asked = match Sys.getenv_opt "SYSC_SPAN_TRACE" with Some n -> n = u.name || n = "*" | None -> false in
  if asked && not u.quiet then Printf.eprintf "[span] %s: %s\n%!" u.name (line ())

let proved ?(count = 1) u = u.report.span_proved <- u.report.span_proved + count

let left_open u fmt =
  let note line = u.report.span_open <- (u.name ^ ": " ^ line) :: u.report.span_open in
  Printf.ksprintf note fmt

(* What holds where a statement stands *)
type place = {
  arms : (idx * int) list; (* the dispatch arms around it, innermost first *)
  known : Known_facts.t;
  shifted : (string * idx) list;
      (* Inside an arm where a variable x >= 1, x is read as x + 1 over the naturals (the same valuations), so that
         `x - 1` is exact and `2^(x - 1)` a power the prover relates to 2^x; where x <= 0, x is 0. *)
}

let top () : place = { arms = []; known = Known_facts.of_list []; shifted = [] }

(* The arm `n:` of `case sel:`: exactly that arm runs, so sel = n.  A presence `1 - (1 - x)` (how the `.qec` writes
   x >= 1) says more: arm 1 gives x >= 1, arm 0 x <= 0. *)
let in_arm (p : place) sel n : place =
  let presence, value =
    match (fold sel, n) with
    | Sub (Lit 1, Sub (Lit 1, x)), 1 -> ([ (x, Lit 1) ], Some (x, Add (x, Lit 1)))
    | Sub (Lit 1, Sub (Lit 1, x)), 0 -> ([ (Lit 0, x) ], Some (x, Lit 0))
    | _ -> ([], None)
  in
  let shifted =
    match value with
    | Some (Var x, value) when not (List.mem_assoc x p.shifted) -> (x, value) :: p.shifted
    | _ -> p.shifted
  in
  let known = Known_facts.assume p.known ([ (sel, Lit n); (Lit n, sel) ] @ presence) in
  { arms = (sel, n) :: p.arms; known; shifted }

(* A trip of `for lo <= v < hi` *)
let in_trip (p : place) v lo hi : place =
  { p with known = Known_facts.assume p.known (Sysc_prove.in_range v lo hi) }

(* ---- Goals ---- *)

let holds (goal : unit -> bool) = goal () || Sysc_prove.with_strong goal
let at_least (p : place) a b = holds (fun () -> Sysc_prove.geq ~ctx:p.known.ctx a b)

(* `point-checks`: a goal at the parameter point: the unit's names of one value there replaced by it, in the goal
   and in the facts.  [goal] is given the replacement and the facts. *)
let holds_at_point u (p : place) (goal : (idx -> idx) -> Sysc_prove.ctx -> bool) : bool =
  match !Known_facts.point_env u.name with
  | None -> false
  | Some env ->
      (* a value that leaves the native integers at the point (a long loop's count times its period) is not proved
         there, not a failed compile *)
      let r =
        try
          let at, known = Known_facts.at_point p.known env in
          goal at known.ctx
        with Gexpr.Refused _ -> false
      in
      if r then incr proved_at_point;
      r

(* ... `b <= a`, a remainder in b bounded by its divisor if need be *)
let at_least_at_point ctx a b =
  let at_least b = holds (fun () -> Sysc_prove.geq ~ctx a b) in
  at_least b || match Monotone.remainders_at_most b with Some most -> at_least most | None -> false

(* [e] <= [span] by their values at every call of the unit where the arms around the statement are taken *)
let within_at_every_call u (p : place) e span : bool =
  let value = Table_numbers.value in
  let r =
    Point_instances.every u.name ~reads:(e :: span :: List.map fst p.arms) (fun values ->
        List.exists (fun (sel, n) -> value values sel <> n) p.arms || value values e <= value values span)
  in
  if r then incr proved_at_point;
  r

let reset () = proved_at_point := 0
