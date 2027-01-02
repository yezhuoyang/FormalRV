(* The copies of gadgets that the residue pass makes: one for each gadget and what a call establishes about the
   formals that have marks (`Relevant_formals`). *)

open Gexpr
open Qppm_ast
open Residue_facts

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused ("split-residues: " ^ s))) fmt

(** The number in the environment variable [name]: a pass that copies and unrolls must not grow without bound
    on a paper's program (a run without these limits reached 27 GB). *)
let limit (name : string) (default : int) : int =
  Option.value ~default (Option.bind (Sys.getenv_opt name) int_of_string_opt)

let most_copies () = limit "FORMALRV_SPLIT_MAX_COPIES" 256

(* `window-copies`: the parameter point that the copies are made at, and the orbits of the data code (its declared
   symmetry) *)
let point : (string * int) list ref = ref []
let orbits : Surgery_windows.orbits option ref = ref None

(** The gadgets that reach a call of themselves. *)
let recursive (file : qppm_file) : string list =
  let callees name = match find_gadget file name with Some g -> List.map fst (calls g.gbody) | None -> [] in
  let reaches_itself name =
    let rec go seen = function
      | [] -> false
      | g :: rest ->
          String.equal g name || if List.mem g seen then go seen rest else go (g :: seen) (callees g @ rest)
    in
    go [] (callees name)
  in
  List.filter reaches_itself (List.map (fun g -> g.gname) file.gadgets)

type t = {
  file : qppm_file;
  settled : string list;
      (** the gadgets that take no computed value: an argument of theirs is a value only where it is a formal
          passed on or reads none, so that the turns of a recursion end on a copy that exists *)
  relevant : Relevant_formals.t;
  names : (string * Residue_facts.t, string) Hashtbl.t;
  waiting : (string * string * Residue_facts.t) Queue.t;
      (** the copies that are not written yet: its name, the gadget, the facts *)
  mutable log : string list;  (** the last line first *)
}

let create ~(settled : string list) (file : qppm_file) (relevant : Relevant_formals.t) : t =
  { file; settled; relevant; names = Hashtbl.create 32; waiting = Queue.create (); log = [] }

let say (t : t) fmt = Printf.ksprintf (fun s -> t.log <- s :: t.log) fmt

type known = { formal : string; fact : fact; at_point : bool  (** it holds at the parameter point alone *) }

(* the formals of [callee] that hide a name: in its body a parameter of this name is the formal, which the call gives
   another value *)
let hidden (t : t) (s : scope) (callee : string) (args : expr list) : string list =
  let rec go = function
    | formal :: formals, arg :: args ->
        if simplified s arg = Var formal then go (formals, args) else formal :: go (formals, args)
    | formals, _ -> formals
  in
  go (Table_lists.find t.relevant.formals callee, args)

(* an expression of the program's parameters alone *)
let rec of_parameters (t : t) (s : scope) : expr -> bool = function
  | Var v -> List.mem v t.file.params && not (List.mem v s.local)
  | IfLt (a, b, c, d) -> List.for_all (of_parameters t s) [ a; b; c; d ]
  | RecBand _ | Sum _ -> false
  | e -> List.for_all (of_parameters t s) (children e)

(* What a call from [s] establishes about one formal. Of its residues it is the one that decides the remainders by
   every modulus, if that is known, else the one of the largest modulus. *)
let known_of (t : t) (s : scope) ~(hidden : string list) ~(settled : bool) (formal, marks, arg) : known option
    =
  let know ?(at_point = false) fact = Some { formal; fact; at_point } in
  let computed =
    match arg with Var _ -> false | _ -> List.exists (fun v -> Prog.mentions_e v arg) s.local
  in
  let value = not (settled && computed) in
  let arg = simplified s arg in
  let has mark = List.mem mark marks && of_parameters t s arg in
  let at_point =
    if has Relevant_formals.Window then
      Stream_accesses.fold (Prog.subst_e (List.map (fun (x, n) -> (x, Lit n)) !point) arg)
    else arg
  in
  match (arg, at_point) with
  | Lit n, _ when value -> know (Number n)
  | _, Lit n when value -> know ~at_point:true (Number n)
  | _ when value && has Address && not (List.exists (fun x -> Prog.mentions_e x arg) hidden) ->
      know (Parameters arg)
  | _ ->
      let moduli = Relevant_formals.moduli marks in
      let residue k = if k < 2 then None else Option.map (fun r -> Residue (k, r)) (residue s k arg) in
      Option.bind (List.find_map residue (common_modulus moduli :: List.rev moduli)) (know ~at_point:false)

(* Whether the census finds windows of whole orbits in [gadget] with these numbers, or cannot tell: then the copy
   makes the values reach the adder below a long loop that the census does not walk. *)
let has_windows (t : t) (gadget : string) (known : known list) : bool =
  let numbers =
    List.filter_map (function { formal; fact = Number n; _ } -> Some (formal, n) | _ -> None) known
  in
  match !orbits with
  | None -> false
  | Some orbits -> (
      match
        Surgery_windows.census ~complete:true ~only:Surgery_windows.window_letters ~globals:!point orbits
          t.file gadget numbers
      with
      | census -> census.in_windows > 0 || census.unresolved > 0
      (* an index that the census does not read, such as a conditional *)
      | exception Gexpr.Refused _ -> true)

(* the copy of [callee] with these facts: a new one, which waits to be written, or the one that exists *)
let copy (t : t) (callee : string) (facts : Residue_facts.t) (pins : (string * int) list) : string =
  match Hashtbl.find_opt t.names (callee, facts) with
  | Some copy -> copy
  | None ->
      let with_facts = String.concat ", " (List.map (fun fact -> name [ fact ]) facts) in
      if Hashtbl.length t.names >= most_copies () then
        refuse "more than %d copies (FORMALRV_SPLIT_MAX_COPIES); last asked: %s with %s" (most_copies ())
          callee with_facts;
      let copy = callee ^ "__" ^ name facts and origin = Code_layout.origin_of_pre callee in
      Hashtbl.replace t.names (callee, facts) copy;
      Code_layout.pre_clone_origin := (copy, origin) :: !Code_layout.pre_clone_origin;
      Code_layout.clone_origin := (copy, origin) :: !Code_layout.clone_origin;
      Queue.push (copy, callee, facts) t.waiting;
      let values = String.concat ", " (List.map (fun (x, v) -> Printf.sprintf "%s = %d" x v) pins) in
      say t "%s called with %s: copy %s%s" callee with_facts copy
        (if pins = [] then "" else Printf.sprintf " (pinned at the point: %s)" values);
      copy

(** The gadget that a call of [callee] from [s] goes to: [callee], or its copy for what the call establishes.
    A value that holds at the point alone is used only if it gives windows; the copy is then pinned to it. *)
let for_call (t : t) (s : scope) (callee : string) (args : expr list) : string =
  let hidden = hidden t s callee args in
  let settled = List.mem callee t.settled in
  let known =
    List.filter_map (known_of t s ~hidden ~settled) (Relevant_formals.arguments t.relevant callee args)
  in
  let known = List.sort (fun a b -> compare a.formal b.formal) known in
  let known =
    if List.exists (fun k -> k.at_point) known && not (has_windows t (Code_layout.origin_of_pre callee) known)
    then List.filter (fun k -> not k.at_point) known
    else known
  in
  let pins =
    List.filter_map
      (function { formal; fact = Number n; at_point = true } -> Some (formal, n) | _ -> None)
      known
  in
  if known = [] then callee
  else
    let copy = copy t callee (List.map (fun k -> (k.formal, k.fact)) known) pins in
    Copy_pins.add copy pins;
    copy

(** [first ()], or, where it refuses, [second ()] as if the first had not begun: its copies are forgotten. *)
let or_else (first : unit -> 'a) (second : unit -> 'a) : 'a =
  let origins = !Code_layout.pre_clone_origin
  and clones = !Code_layout.clone_origin
  and pins = !Copy_pins.made in
  try first ()
  with Refused _ ->
    Code_layout.pre_clone_origin := origins;
    Code_layout.clone_origin := clones;
    Copy_pins.made := pins;
    second ()

(** The gadgets of the copies, each body by [write]; writing one may ask for more. *)
let write_all (t : t) (write : Residue_facts.t -> gadget -> ast) : gadget list =
  let rec go written =
    match Queue.take_opt t.waiting with
    | None -> List.rev written
    | Some (copy, callee, facts) ->
        let g = Option.get (find_gadget t.file callee) in
        go ({ g with gname = copy; gbody = write facts g } :: written)
  in
  go []
