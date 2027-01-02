(* What a call of a gadget uses, for the premise that replaces it (`premise=NAME:GADGET`): every data qubit that the
   gadget and its callees touch and every record band that they write, in the caller's names. An address inside
   loops is a range over them, and it has to grow or shrink with each of their indices. *)

open Gexpr
open Sysc_ir
open Expand_env
module Range = Address_range

type t = { data : Range.set; records : Range.set }

(** The program of the calls. [loops_met] gives each loop an index apart from those around it. *)
type program = { code : Code.block; units : (string, unit_) Hashtbl.t; loops_met : int ref }

let program ~(code : Code.block) (units : unit_ list) : program =
  let by_name = Hashtbl.create 64 in
  List.iter (fun (u : unit_) -> Hashtbl.replace by_name u.uname u) units;
  { code; units = by_name; loops_met = ref 0 }

(* The call [what]; [seen]: the calls inside it that were followed, by their values and the loops of those. *)
type walk = { program : program; what : string; seen : (string, unit) Hashtbl.t; found : t }

(* A place in a unit: what its names stand for, its record frame's base, and the loops around it. *)
type place = {
  unit_name : string;
  depth : int;
  values : (string * idx) list;
  frame : idx;
  loops : Range.loop list;  (** the outermost first *)
}

let refuse (w : walk) fmt = Printf.ksprintf (Sysc_ir.refuse "premise call `%s`: %s" w.what) fmt

(* [e] with every read of a listing table at a number replaced by the entry *)
let rec with_entries (e : idx) : idx =
  match e with
  | Arr (n, i) -> (
      let i = fold (with_entries i) in
      match (i, Hashtbl.find_opt Sys_ast.listing_tables n) with
      | Lit k, Some entries when k >= 0 && k < Array.length entries -> Lit entries.(k)
      | _ -> Arr (n, i))
  | RecBand _ -> e
  | _ -> map_children with_entries e

let value (p : place) (x : idx) : idx = fold (with_entries (subst_env p.values x))

(* The range of an address over the loops around it: its least value and its width. *)
let range (w : walk) (p : place) (address : idx) : idx * int =
  let address = fold address in
  match Range.extremes p.loops address with
  | Error index ->
      refuse w "the address %s in `%s` neither grows nor shrinks with %s" (pp address) p.unit_name index
  | Ok (least, largest) -> (
      match Range.span largest least with
      | Some width -> (least, width)
      | None ->
          refuse w "the address %s in `%s` spans %s, not a number" (pp address) p.unit_name
            (pp (Polynomial_forms.simplify (Sub (largest, least)))))

let touch (w : walk) (p : place) ~(qubits : int) (first : idx) : unit =
  let least, width = range w p first in
  Range.add w.found.data least (width + qubits - 1)

let write (w : walk) (p : place) : band -> unit = function
  | BQ (Rec, first, count) -> (
      let least, width = range w p (Add (p.frame, value p first)) in
      match fold (value p count) with
      | Lit k when k > 0 -> Range.add w.found.records least (width + k - 1)
      | Lit _ -> ()
      | k -> refuse w "a record band of `%s` has width %s, not a number" p.unit_name (pp k))
  | BQ (Syn, _, _) | BI _ | BS _ | BA _ -> ()

(* The place inside a loop; none where the loop has no trip. *)
let inside (w : walk) (p : place) (v : string) (lo : idx) (hi : idx) : place option =
  incr w.program.loops_met;
  let index = Printf.sprintf "%s#%d" v !(w.program.loops_met) in
  match Range.of_loop p.loops { index; start = value p lo; past = value p hi } with
  | Error (bound, outer) ->
      refuse w "the loop over %s in `%s` has the bound %s, which neither grows nor shrinks with %s" v
        p.unit_name (pp bound) outer
  | Ok loop -> (
      match Range.span loop.past loop.start with
      | Some 0 -> None
      | Some _ -> Some { p with values = (v, Var index) :: p.values; loops = p.loops @ [ loop ] }
      | None ->
          refuse w "the loop over %s in `%s` has %s trips, not a number at the call" v p.unit_name
            (pp (Polynomial_forms.simplify (Sub (loop.past, loop.start)))))

(* A call with the same values in the same loops adds nothing. *)
let call_key (p : place) (callee : string) (args : idx list) : string =
  let of_loop (l : Range.loop) =
    if List.exists (mentions l.index) args then [ l.index; pp l.start; pp l.past ] else []
  in
  String.concat ";" ((callee :: List.map pp args) @ List.concat_map of_loop p.loops)

let rec statement (w : walk) (p : place) : prog -> unit = function
  | Skip | Def _ | IDef _ -> ()
  | Seq _ as body -> List.iter (statement w p) (items body)
  | For (v, lo, hi, body) -> Option.iter (fun p -> statement w p body) (inside w p v lo hi)
  | Guard (_, body) | GuardNot (_, body) -> statement w p body
  | Cases (_, arms) -> List.iter (fun (_, body) -> statement w p body) arms
  | Call (name, args) when is_round_helper name -> (
      (* a round of a data block, whose base is the first value; a port's is on the gadget's own ancillas *)
      match (round_helper_info name, args) with
      | Some { hport = false; _ }, base :: _ ->
          touch w p ~qubits:(helper_code w.program.code name).n (value p base)
      | _ -> ())
  | Call (name, args) -> (
      match Hashtbl.find_opt w.program.units name with
      | None -> refuse w "`%s` calls `%s`, which is no unit" p.unit_name name
      | Some callee ->
          let args = List.map (value p) args in
          let key = call_key p name args in
          if not (Hashtbl.mem w.seen key) then begin
            Hashtbl.replace w.seen key ();
            unit_body w callee args ~depth:(p.depth + 1) ~loops:p.loops
          end)
  | Op o ->
      List.iter (function QD x -> touch w p ~qubits:1 (value p x) | QG _ | QA _ | QP _ -> ()) (op_qubits o);
      List.iter (write w p) (op_writes o)

(* [args] in the caller's names, which the indices of [loops] are among *)
and unit_body (w : walk) (u : unit_) (args : idx list) ~(depth : int) ~(loops : Range.loop list) : unit =
  if depth > 64 then refuse w "calls nested deeper than 64";
  if List.compare_lengths args u.uformals <> 0 then
    refuse w "`%s` takes %d values, %d given" u.uname (List.length u.uformals) (List.length args);
  let values = List.combine u.uformals args in
  let frame = Option.value ~default:(Lit 0) (List.assoc_opt qec_rec_frame values) in
  statement w { unit_name = u.uname; depth; values; frame; loops } u.ubody

(** What the call of [callee] with [args] uses. [what]: the call, for a message. *)
let of_call (program : program) ~(what : string) (callee : unit_) (args : idx list) : t =
  let found = { data = Range.empty (); records = Range.empty () } in
  unit_body { program; what; seen = Hashtbl.create 64; found } callee args ~depth:0 ~loops:[];
  found
