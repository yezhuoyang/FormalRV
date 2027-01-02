(* The data blocks of a QEC stage as the walk's wires, and instances moved to other blocks.

   Block [g] in the order of first use is wire 2g; the odd wires are the logical ancillas of a unit. *)

(** family, index *)
type block = string * int

type t = {
  numbers : (block, int) Hashtbl.t;
  blocks : (int, block) Hashtbl.t;
  moved : (int * int, int) Hashtbl.t;  (** an instance moved by a number of blocks *)
}

let create () = { numbers = Hashtbl.create 4096; blocks = Hashtbl.create 4096; moved = Hashtbl.create 1024 }
let count t = Hashtbl.length t.numbers

(* A new plan makes its instances anew; the blocks keep their wires. *)
let restart t = Hashtbl.reset t.moved

let wire t block =
  match Hashtbl.find_opt t.numbers block with
  | Some number -> 2 * number
  | None ->
      let number = count t in
      Hashtbl.add t.numbers block number;
      Hashtbl.add t.blocks number block;
      2 * number

let move t lp instance by =
  if by = 0 then instance
  else
    match Hashtbl.find_opt t.moved (instance, by) with
    | Some moved -> moved
    | None ->
        let moved =
          Unit_forms.relabel lp instance (fun w ->
              let family, index = Hashtbl.find t.blocks (w / 2) in
              wire t (family, index + by))
        in
        Hashtbl.add t.moved (instance, by) moved;
        moved
