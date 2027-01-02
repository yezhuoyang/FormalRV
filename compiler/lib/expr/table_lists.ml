(* Hash tables whose values are lists, the last entry first. *)

let find (table : ('k, 'a list) Hashtbl.t) (key : 'k) : 'a list =
  Option.value ~default:[] (Hashtbl.find_opt table key)

let add (table : ('k, 'a list) Hashtbl.t) (key : 'k) (entry : 'a) : unit =
  Hashtbl.replace table key (entry :: find table key)
