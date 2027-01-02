(* The names of a stage's fresh blocks, one for each creation, from what is done with them and not from the order
   or the block numbers of the stage.

   First, the operations that pair one of a creation's blocks with a data qubit: their kind and letters, the qubit,
   and the operations before the run they are in on it (not their place inside the run, which a cut loop changes for
   the measurements of one letter on a shared control).  Then, while that tells more creations apart, the operations
   a creation shares with other creations, under those creations' names (the two ancillas of a fix-up: one meets a
   control every trip measures, the other its own target).  Creations left with one name are numbered in the order
   they are created.

   Entry point: [of_run]. *)

open Logical_operation
open Operation_places

type names = (int, string) Hashtbl.t

(* a fresh qubit as an operation names it: its creation, the block of its band, its label and the letter *)
type fresh = int * int * int * string

let fresh_of (o : op) : fresh list =
  List.filter_map
    (fun (x, role) -> match x with OFresh (c, off, l) -> Some (c, off, l, role) | _ -> None)
    o.ops

(* For each creation, the operations that pair one of its blocks with a data qubit; and the operations that act on
   several creations, latest first. *)
let meetings (ops : op list) : (int, string list) Hashtbl.t * (string * fresh list) list =
  let count : (string, place) Hashtbl.t = Hashtbl.create 1024 in
  let pairs = Hashtbl.create 256 and shared = ref [] in
  List.iter
    (fun o ->
      let datas =
        List.filter_map
          (fun (x, role) -> match x with OData (f, b, l) -> Some (data_name f b l, role) | _ -> None)
          o.ops
      in
      let at =
        List.map
          (fun (d, role) ->
            let start, _ = step count d (pauli_letter o role) (o.kind ^ " " ^ role) in
            Printf.sprintf "%s %s#%d" role d start)
          datas
      in
      let fresh = fresh_of o in
      if at <> [] && fresh <> [] then begin
        let at = brief at in
        List.iter
          (fun (c, off, l, role) ->
            Table_lists.add pairs c (Printf.sprintf "%s: %d.%d %s with %s" o.kind off l role at))
          fresh
      end;
      if List.length (List.sort_uniq compare (List.map (fun (c, _, _, _) -> c) fresh)) > 1 then
        shared := (o.kind, fresh) :: !shared)
    ops;
  (pairs, !shared)

let digest l = Digest.to_hex (Digest.string (String.concat "\n" (List.sort compare l)))

(* how many names there are *)
let distinct (names : names) : int =
  let seen = Hashtbl.create 256 in
  Hashtbl.iter (fun _ n -> Hashtbl.replace seen n ()) names;
  Hashtbl.length seen

(* Each name with the operations its creation shares with others, under the names so far: again, at most [rounds]
   times, while that gives more names than the [told] before. *)
let rec refine (names : names) ~creations ~shared ~rounds ~told : unit =
  if rounds > 0 && told < List.length creations then begin
    let beside : (int, string list) Hashtbl.t = Hashtbl.create 256 in
    List.iter
      (fun (kind, fresh) ->
        List.iter
          (fun (c, off, l, role) ->
            let others =
              List.filter_map
                (fun (c', off', l', role') ->
                  if c' = c then None
                  else Some (Printf.sprintf "%s .%d[%d] %s" (Hashtbl.find names c') off' l' role'))
                fresh
            in
            Table_lists.add beside c
              (Printf.sprintf "%s: %d.%d %s beside %s" kind off l role
                 (String.concat " " (List.sort compare others))))
          fresh)
      shared;
    let next =
      List.map
        (fun (c, kind) ->
          let name = Hashtbl.find names c in
          match Table_lists.find beside c with
          | [] -> (c, name)
          | l -> (c, Printf.sprintf "%s {%s}" kind (digest (name :: l))))
        creations
    in
    List.iter (fun (c, n) -> Hashtbl.replace names c n) next;
    let now = distinct names in
    if now > told then refine names ~creations ~shared ~rounds:(rounds - 1) ~told:now
  end

(* The creations that share a name get numbers, in the order they are created. *)
let number_repeated (names : names) ~creations : unit =
  let many : (string, int) Hashtbl.t = Hashtbl.create 256
  and seen : (string, int) Hashtbl.t = Hashtbl.create 256 in
  let count table n =
    let k = Option.value ~default:0 (Hashtbl.find_opt table n) in
    Hashtbl.replace table n (k + 1);
    k
  in
  List.iter (fun (c, _) -> ignore (count many (Hashtbl.find names c))) creations;
  List.iter
    (fun (c, _) ->
      let n = Hashtbl.find names c in
      if Hashtbl.find many n > 1 then Hashtbl.replace names c (Printf.sprintf "%s #%d" n (count seen n)))
    creations

(** The names of the creations of [r]; [ops] are its operations that are compared. *)
let of_run (r : run) (ops : op list) : names =
  let pairs, shared = meetings ops in
  let names = Hashtbl.create 256 in
  List.iter
    (fun (c, kind) ->
      Hashtbl.replace names c (Printf.sprintf "%s {%s}" kind (digest (Table_lists.find pairs c))))
    r.creations;
  refine names ~creations:r.creations ~shared ~rounds:8 ~told:(distinct names);
  number_repeated names ~creations:r.creations;
  names
