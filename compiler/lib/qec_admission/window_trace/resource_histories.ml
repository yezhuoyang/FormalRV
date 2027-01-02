(* The operations on each resource of a stage, under names that do not depend on the stage (Qec_window_trace).

   Entry point: [histories]. *)

open Logical_operation
open Operation_places

(* The runs on each resource, latest first: a run is the operations that follow one another on the resource with one
   Pauli letter (any other operation is a run of its own). *)
type t = {
  runs : (string, (char option * string list) list) Hashtbl.t;
  places : (string, place) Hashtbl.t;
  outcomes : (int, string) Hashtbl.t; (* the names of the outcomes so far *)
}

(* an operand or a read as an operation has it: its name, the letter and the signature there *)
type acted = string * char option * string

let push (t : t) ((x, letter, signature) : acted) (text : string) : unit =
  ignore (step t.places x letter signature);
  Hashtbl.replace t.runs x
    (match Hashtbl.find_opt t.runs x with
    | Some ((l, items) :: rest) when letter <> None && l = letter -> (l, text :: items) :: rest
    | Some runs -> (letter, [ text ]) :: runs
    | None -> [ (letter, [ text ]) ])

let operand_name (names : Fresh_names.names) = function
  | OData (f, b, l) -> data_name f b l
  | OFresh (c, off, l) -> Printf.sprintf "fresh %s .%d[%d]" (Hashtbl.find names c) off l
  | OOuter (f, b, l) -> Printf.sprintf "outer %s[%d][%d]" f b l

(* What an operation reads, sorted: its name, negated or not, and whether it is a resource. A condition on the input
   is in the operation's text and is no resource: nothing writes it. *)
let reads_of (t : t) (o : op) : (string * bool * bool) list =
  let name = function
    | ROut i -> (
        match Hashtbl.find_opt t.outcomes i with
        | Some n -> n
        | None -> unsupported "a read of an outcome before its measurement")
    | RSrc c -> "source " ^ c
    | RRec b -> "records " ^ b
    | RIn c -> "input " ^ c
  in
  List.sort compare
    (List.map (fun (r, negated) -> (name r, negated, match r with RIn _ -> false | _ -> true)) o.reads)

let text_of (o : op) ~named ~reads : string =
  let read (x, negated, _) = (if negated then "not " else "") ^ x in
  Printf.sprintf "@%d %s %s%s%s" o.barrier o.kind
    (brief (List.map (fun (x, role) -> role ^ ":" ^ x) named))
    (if reads = [] then "" else " reading " ^ String.concat " " (List.map read reads))
    (match o.writes with Some c -> " into source " ^ c | None -> "")

(* The operands, each once, last first, with the operation's letter and signature there. *)
let operands_of (o : op) ~named : acted list =
  List.fold_left
    (fun acc (x, role) ->
      let l = pauli_letter o role and s = o.kind ^ " " ^ role in
      match acc with
      | (x', l', s') :: rest when x' = x -> (x, (if l = l' then l else None), s' ^ " " ^ role) :: rest
      | _ -> (x, l, s) :: acc)
    [] named

(* The name of an operation's outcome: a resource it acts on and its place there. That is a fresh operand when it has
   one: a data qubit may hold other measurements of its kind and letter in the same run, in an order a cut loop
   changes. *)
let outcome_name (t : t) (o : op) ~(operands : acted list) ~held : string =
  let least = List.rev operands in
  let is_fresh (x, _, _) = String.starts_with ~prefix:"fresh " x in
  let anchor, letter, signature =
    match (List.filter is_fresh least, least, held) with
    | a :: _, _, _ | [], a :: _, _ -> a
    | [], [], x :: _ -> (x, None, o.kind)
    | [], [], [] -> unsupported "a measurement of nothing"
  in
  let start, k = peek t.places anchor letter signature in
  if letter = None then Printf.sprintf "outcome of %s#%d" anchor start
  else Printf.sprintf "outcome of %s#%d.%d %s" anchor start k signature

let add (t : t) (names : Fresh_names.names) (o : op) : unit =
  let named = List.sort compare (List.map (fun (x, role) -> (operand_name names x, role)) o.ops) in
  let reads = reads_of t o in
  let text = text_of o ~named ~reads in
  let operands = operands_of o ~named in
  let held = List.filter_map (fun (x, _, resource) -> if resource then Some x else None) reads in
  let own =
    match o.outcome with
    | None -> []
    | Some i ->
        let name = outcome_name t o ~operands ~held in
        Hashtbl.replace t.outcomes i name;
        [ name ]
  in
  List.iter (fun operand -> push t operand text) operands;
  let written = match o.writes with Some c -> [ "source " ^ c ] | None -> [] in
  List.iter (fun x -> push t (x, None, o.kind) text) (List.sort_uniq compare (held @ own @ written))

let histories (r : run) : (string, (char option * string list) list) Hashtbl.t =
  let ops = List.filter (fun o -> not o.idle) r.ops_ in
  let names = Fresh_names.of_run r ops in
  let t = { runs = Hashtbl.create 4096; places = Hashtbl.create 4096; outcomes = Hashtbl.create 1024 } in
  (* every fresh block is a resource, used or not *)
  List.iter (fun (c, _) -> push t ("fresh " ^ Hashtbl.find names c, None, "created") "created") r.creations;
  List.iter (add t names) ops;
  t.runs
