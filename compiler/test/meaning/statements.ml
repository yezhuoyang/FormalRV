(* What a `.qppm` program does, statement by statement, with every index a number. *)
open Formalrv_compile
open Gexpr
open Qppm_ast

type statement = {
  under : (csite * bool) list;  (** the records that decide whether it runs, and their value *)
  what : ast;  (** the statement, its wires those of the program *)
  parity : int list;  (** the records that a parity reads *)
}

(* some number for each entry of a table: the same entry is the same number *)
let tables =
  Index_range.
    {
      entry = (fun name i -> Hashtbl.hash (name, i) mod 1000);
      largest_before = (fun name i -> Hashtbl.hash (name, -i) mod 1000);
    }

let on_wires shift axis =
  List.map (fun f -> if f.reg = Q then { f with qubit = Add (Lit shift, f.qubit) } else f) axis

(* a statement below a placement, and its indices as numbers *)
let placed shift value p =
  let numbers = map_exprs (fun e -> Lit (value e)) in
  numbers
    (match p with
    | MeasP (axis, c) -> MeasP (on_wires shift axis, c)
    | Meas (q, c) -> Meas (Add (Lit shift, q), c)
    | FrameP axis -> FrameP (on_wires shift axis)
    | FrameC axis -> FrameC (on_wires shift axis)
    | PpmRot r -> PpmRot { r with paxis = on_wires shift r.paxis }
    | p -> p)

(** The statements of a program in the order in which they run, where [params] gives the parameters.
    [every_arm]: also those of the arm of an `if` that is not taken. *)
let run ?(every_arm = false) ?(params = []) (file : qppm_file) : statement list =
  let seen = ref [] in
  let rec go under env shift p =
    let value = Index_range.value ~tables env in
    let trips v numbers b = List.iter (fun n -> go under ((v, n) :: env) shift b) numbers in
    let record (c : csite) = { c with cidx = Lit (value c.cidx) } in
    match p with
    | Nop -> ()
    | App (a, b) ->
        go under env shift a;
        go under env shift b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        let lo = value lo in
        trips v (List.init (max 0 (value hi - lo)) (fun k -> lo + k)) b
    | ForRangeDown (v, hi, b) ->
        let n = value hi in
        trips v (List.init n (fun k -> n - 1 - k)) b
    | Ite (c, a, b) ->
        let holds = Wires_in_range.holds env c in
        if holds || every_arm then go under env shift a;
        if (not holds) || every_arm then go under env shift b
    | Cond (c, b) -> go ((record c, true) :: under) env shift b
    | CondNot (c, b) -> go ((record c, false) :: under) env shift b
    | Embed (e, b) -> go under env (shift + value e) b
    | Call (name, args, at) ->
        let g = Option.get (find_gadget file name) in
        let shift = shift + match at with MapId -> 0 | MapShift e -> value e in
        go under (List.map2 (fun v e -> (v, value e)) g.gparams args @ params) shift g.gbody
    | ParityC (v, n, read, mask, written) ->
        let parity =
          List.filter_map
            (fun k ->
              let env = (v, k) :: env in
              if Wires_in_range.holds env mask then Some (Index_range.value env read.cidx) else None)
            (List.init (value n) Fun.id)
        in
        seen := { under; what = MeasP ([], record written); parity } :: !seen
    | MeasP _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _ | Rot _ ->
        seen := { under; what = placed shift value p; parity = [] } :: !seen
  in
  go [] params 0 (Option.get file.prog_body);
  List.rev !seen

(** The wires of the program that a statement names. *)
let wires { what; _ } : int list =
  let number = function Lit n -> n | _ -> assert false in
  match what with
  | MeasP (axis, _) | FrameP axis | FrameC axis | PpmRot { paxis = axis; _ } ->
      List.filter_map (fun f -> if f.reg = Q then Some (number (fold f.qubit)) else None) axis
  | Meas (q, _) -> [ number q ]
  | _ -> []
