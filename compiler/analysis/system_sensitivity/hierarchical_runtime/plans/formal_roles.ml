(* What each gadget of a program does with its formals, read off the program's
   calls. The planners give the bodies and calls of their language; the facts
   are the least ones closed under the calls. *)
open Formalrv_compile
module Names = Walk_costs.Names

(* The variables of a body by what they decide. *)
type roles = {
  deciding : string list;  (** they decide an event or a wire *)
  cells : string list;  (** they occur in the index of a source cell, and place it *)
  stiff : string list;  (** they occur there other than as a plain sum (Unit_keys.rigid_vars) *)
}

(* A call, with the loop variables around it. *)
type call = { callee : string; arguments : Gexpr.idx list; scope : string list }

(* A formal of a gadget: an index, or a family of blocks (.qec only). *)
type formal = Index of string | Family of string

(* ['p] is a program of the language. *)
type 'p gadget = { formals : formal list; program : 'p; roles : roles; calls : call list }
type 'p program = { gadgets : (string, 'p gadget) Hashtbl.t; main : 'p; main_calls : call list }

(* A set of (gadget, name). *)
type facts = (string * string, unit) Hashtbl.t

let holds (facts : facts) gadget x = Hashtbl.mem facts (gadget, x)
let formal_name = function Index x | Family x -> x
let callees calls = Names.of_list (List.map (fun c -> c.callee) calls)

(* [f x a] for each index formal [x] of the callee and its argument [a]. *)
let iter_arguments formals call f =
  List.iter2 (fun formal a -> match formal with Index x -> f x a | Family _ -> ()) formals call.arguments

(* [visit add] again and again, until it adds no fact. *)
let close visit =
  let changed = ref true in
  let add (facts : facts) gadget x =
    if not (holds facts gadget x) then (
      Hashtbl.replace facts (gadget, x) ();
      changed := true)
  in
  while !changed do
    changed := false;
    visit add
  done

(* The facts that the bodies give, before any call. *)
let initial program names =
  let facts : facts = Hashtbl.create 64 in
  Hashtbl.iter
    (fun g gadget -> List.iter (fun x -> Hashtbl.replace facts (g, x) ()) (names gadget.roles))
    program.gadgets;
  facts

(* [carry caller callee x a] for each argument [a] that a gadget passes to the formal [x] of another. *)
let iter_calls program carry =
  Hashtbl.iter
    (fun caller gadget ->
      List.iter
        (fun call ->
          match Hashtbl.find_opt program.gadgets call.callee with
          | Some callee -> iter_arguments callee.formals call (carry caller call.callee)
          | None -> ())
        gadget.calls)
    program.gadgets

(* The formals whose value decides an event or a wire. *)
let deciding ~unknown_tables program =
  let facts = initial program (fun r -> r.deciding) in
  close (fun add ->
      iter_calls program (fun caller callee x a ->
          if holds facts callee x then List.iter (add facts caller) (Unit_keys.key_vars unknown_tables a)));
  facts

(* The formals that place source cells, and those among them that enter a cell's index
   other than as a plain sum. *)
let placing program =
  let places = initial program (fun r -> r.cells) and stiff = initial program (fun r -> r.stiff) in
  close (fun add ->
      iter_calls program (fun caller callee x a ->
          if holds places callee x then begin
            List.iter (add places caller) (Sysc_ir.expr_vars a);
            List.iter (add stiff caller)
              (if holds stiff callee x then Sysc_ir.expr_vars a else Unit_keys.rigid_vars a)
          end));
  (places, stiff)

(* The gadgets that are walked through their own loops and calls: a gadget with
   a timed macro inside, and each gadget of [decompose], which is too large for
   one unit (a timed macro too). *)
let walked ~timed ~decompose program =
  let known = Hashtbl.create 64 in
  let rec has_timed name =
    match Hashtbl.find_opt known name with
    | Some b -> b
    | None ->
        Hashtbl.replace known name false;
        let b =
          List.mem name timed
          ||
          match Hashtbl.find_opt program.gadgets name with
          | Some g -> Names.exists has_timed (callees g.calls)
          | None -> false
        in
        Hashtbl.replace known name b;
        b
  in
  fun name -> (has_timed name && not (List.mem name timed)) || List.mem name decompose
