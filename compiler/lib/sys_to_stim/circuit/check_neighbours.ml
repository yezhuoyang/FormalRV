(* Where the repeated checks of a circuit stand: the qubits that each check's ladder touches, and the checks
   that meet.  A check is known by its role, a qubit by its physical name. *)

type name = string * int

type t = {
  ladder : (int, name list) Hashtbl.t;  (** role -> the qubits its ladder touched *)
  near : (int, name list) Hashtbl.t;
      (** role -> its ladder's qubits and the one it measures: a strip qubit's readout meets the checks that
          touched the strip *)
  touching : (name, int list) Hashtbl.t;  (** qubit -> the roles near it *)
  in_ladders : (name, unit) Hashtbl.t;  (** the qubits that some check's ladder touched *)
  neighbours : (int, int list) Hashtbl.t;
      (** kept until a new role touches a qubit (a code whose checks meet dozens of others, LP24's, asks for
          them thousands of times a round) *)
}

let create () : t =
  {
    ladder = Hashtbl.create 256;
    near = Hashtbl.create 256;
    touching = Hashtbl.create 1024;
    in_ladders = Hashtbl.create 1024;
    neighbours = Hashtbl.create 1024;
  }

let found table key = Option.value ~default:[] (Hashtbl.find_opt table key)
let known (t : t) (role : int) : bool = Hashtbl.mem t.ladder role
let ladder (t : t) (role : int) : name list = found t.ladder role

(* a check qubit is one that no ladder touches *)
let in_ladder (t : t) (name : name) : bool = Hashtbl.mem t.in_ladders name

let add (t : t) (role : int) ~(own : name) (ladder : name list) : unit =
  Hashtbl.replace t.ladder role ladder;
  List.iter (fun name -> Hashtbl.replace t.in_ladders name ()) ladder;
  let near = List.sort_uniq compare (own :: ladder) in
  Hashtbl.replace t.near role near;
  List.iter
    (fun name ->
      let roles = found t.touching name in
      List.iter (Hashtbl.remove t.neighbours) roles;
      Hashtbl.replace t.touching name (role :: roles))
    near

(* the other roles whose qubits meet this one's *)
let neighbours (t : t) (role : int) : int list =
  match Hashtbl.find_opt t.neighbours role with
  | Some roles -> roles
  | None ->
      let roles =
        List.concat_map (found t.touching) (found t.near role)
        |> List.sort_uniq compare
        |> List.filter (( <> ) role)
      in
      Hashtbl.replace t.neighbours role roles;
      roles
