(* When an index is certainly outside a register.

   A unit declares its registers, `q: W` and `c: K`, and its body names wires and record slots by
   expressions in the formals and the loop variables.  `outside` answers whether some trip of the
   enclosing loops puts the index at or above the width, for every value of the formals at which
   those loops run.  A program for which it holds is wrong at every size, so a front end refuses
   it.  An index that is outside only for some sizes is left to `requires`. *)

open Gexpr
open Prog

(** A loop around a statement: [first <= binder < stop]. [every_trip] is false when a branch inside the loop
    reads its variable, so that some trip may not reach the statement. [on_a_trip] is true when the limits are
    those on one trip of a loop further out: on that trip the loop may not run. *)
type loop = { binder : string; first : gexpr; stop : gexpr; every_trip : bool; on_a_trip : bool }

let loop (binder : string) (first : gexpr) (stop : gexpr) : loop =
  { binder; first; stop; every_trip = true; on_a_trip = false }

(** The [loops], the innermost first, around an arm of a branch whose condition reads [read]. Where the limits
    of a loop that the branch chooses trips of read the variable of an outer loop, a trip of that one may have
    none of the chosen trips, so that it is not certain either. *)
let under_branch (read : gexpr list) (loops : loop list) : loop list =
  let mark read l =
    if List.exists (mentions_e l.binder) read then (l.first :: l.stop :: read, { l with every_trip = false })
    else (read, l)
  in
  snd (List.fold_left_map mark read loops)

let folded (e : gexpr) : gexpr = try fold_e e with Refused _ -> e

(** Give every loop variable a name that no source has: a variable may have the name of a formal, or of a loop
    further out. *)
let rename (loops : loop list) (index : gexpr) : loop list * gexpr =
  let rec go depth names = function
    | [] -> ([], subst_e names index)
    | l :: inner ->
        let binder = "#" ^ string_of_int depth in
        let renamed = { l with binder; first = subst_e names l.first; stop = subst_e names l.stop } in
        let inner, index = go (depth + 1) ((l.binder, Var binder) :: names) inner in
        (renamed :: inner, index)
  in
  go 0 [] loops

(* The first and the last trip are tried for a loop that always runs, and for `0 <= v < n`, which
   runs exactly when `n` is a successor.  The variable of any other loop stays a free natural
   number, so that only an index outside on all its trips counts. *)
let rec outside_renamed (loops : loop list) (width : gexpr) (index : gexpr) : bool =
  match loops with
  | [] -> Nat_inequality.le width index
  | l :: inner -> (
      let at (formals : (string * gexpr) list) (trip : gexpr) =
        let put e = subst_e [ (l.binder, trip) ] (subst_e formals e) in
        let on_the_trip i =
          let read = mentions_e l.binder i.first || mentions_e l.binder i.stop in
          { i with first = put i.first; stop = put i.stop; on_a_trip = i.on_a_trip || read }
        in
        outside_renamed (List.map on_the_trip inner) (put width) (put index)
      in
      let runs = Nat_inequality.le (Add (folded l.first, Lit 1)) (folded l.stop) in
      match (folded l.first, folded l.stop) with
      | Lit a, Lit b when b <= a -> false
      | _ when l.on_a_trip && not runs -> false
      | _ when not l.every_trip -> outside_renamed inner width index
      | Lit 0, Var n ->
          let successor = [ (n, Add (Var n, Lit 1)) ] in
          at successor (Var n) || at successor (Lit 0)
      | first, stop when runs ->
          let last =
            match stop with
            | Lit b -> Lit (b - 1)
            | Add (x, Lit k) when k >= 1 -> folded (Add (x, Lit (k - 1)))
            | _ -> Sub (stop, Lit 1)
          in
          at [] last || at [] first
      | _ -> outside_renamed inner width index)

(** Does some trip of [loops], the outermost first, put [index] at or above [width] at every size at which the
    loops run? *)
let outside (loops : loop list) (width : gexpr) (index : gexpr) : bool =
  let loops, index = rename loops index in
  outside_renamed loops width index
