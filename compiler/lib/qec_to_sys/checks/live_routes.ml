(* The live routes of a unit, each with the keys of its qubits, indexed by key and by the group of a key (its text
   before the first `:`, a group element's key being `g:index`). A gate's covering route, and the routes that a
   request, a release or a new route ends, are then found without scanning every live route: a round helper of a
   yoked LP code keeps thousands live at once, and list scans take 137 s of C4 per check of it, three checks per
   compile. *)

module Ids = Set.Make (Int)
module Routes = Map.Make (Int)
module Names = Map.Make (String)

type t = { keys_of : string list Routes.t; by_key : Ids.t Names.t; by_group : Ids.t Names.t; next : int }

let none = { keys_of = Routes.empty; by_key = Names.empty; by_group = Names.empty; next = 0 }
let group_of_key key = Option.map (String.sub key 0) (String.index_opt key ':')
let ids_of index name = Option.value ~default:Ids.empty (Names.find_opt name index)

(* [change] the entry of each of a route's keys in both indices. *)
let index_keys change keys routes =
  {
    routes with
    by_key = List.fold_left change routes.by_key keys;
    by_group = List.fold_left change routes.by_group (List.filter_map group_of_key keys);
  }

let add routes keys =
  let id = routes.next in
  let put index name = Names.add name (Ids.add id (ids_of index name)) index in
  { (index_keys put keys routes) with keys_of = Routes.add id keys routes.keys_of; next = id + 1 }

let remove routes ids =
  let one id routes =
    match Routes.find_opt id routes.keys_of with
    | None -> routes
    | Some keys ->
        let drop index name =
          let left = Ids.remove id (ids_of index name) in
          if Ids.is_empty left then Names.remove name index else Names.add name left index
        in
        { (index_keys drop keys routes) with keys_of = Routes.remove id routes.keys_of }
  in
  Ids.fold one ids routes

let union ids_of_name names =
  List.fold_left (fun ids name -> Ids.union ids (ids_of_name name)) Ids.empty names

(* The routes that hold one of [keys] end. *)
let end_at_keys routes keys = remove routes (union (ids_of routes.by_key) keys)

(* The routes that hold a qubit of one of [groups] end. A group name with a `:` (none is) is not in the index, so
   every route is read for it. *)
let end_at_groups routes groups =
  let of_group group =
    if not (String.contains group ':') then ids_of routes.by_group group
    else
      let inside = String.starts_with ~prefix:(group ^ ":") in
      Routes.fold
        (fun id keys ids -> if List.exists inside keys then Ids.add id ids else ids)
        routes.keys_of Ids.empty
  in
  remove routes (union of_group groups)

(* A live route holds both keys. *)
let cover routes a b =
  let with_b = ids_of routes.by_key b in
  Ids.exists (fun id -> Ids.mem id with_b) (ids_of routes.by_key a)
