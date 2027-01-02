(* Under a layout a file's data register is several families of blocks, each of its own code: every gadget takes one
   formal a family, and every call passes them. *)

open Gexpr
open Qec_ast

(** [file] with its data family [fam] bound family by family. *)
let bind (layout : Code_layout.family list) ~(fam : string) (file : qec_file) : qec_file =
  match Code_layout.block_families layout with
  | [] -> file
  | first :: others ->
      let extra = List.map (fun (b : Code_layout.block_family) -> Var b.bname) others in
      let rec calls = function Call (name, args) -> Call (name, args @ extra) | p -> map_bodies calls p in
      let formals own =
        List.map
          (function
            | FFam (_, _, name) when name = fam -> FFam (first.bcode.name, first.bblocks, name) | x -> x)
          own
        @ List.tl (Code_layout.formals layout)
      in
      let gadgets =
        List.map (fun g -> { g with gformals = formals g.gformals; gbody = calls g.gbody }) file.gadgets
      in
      { file with body = calls file.body; gadgets }

(** The outcome bits that the bound file states: the bound read from its text, where that is larger. A compile
    in one run and one from the printed file then agree, loops included. *)
let with_read_bits (file : qec_file) : qec_file =
  let read =
    Compile_profile.stage "qec assemble: totals" (fun () -> Qec_totals.totals_env file.gadgets file.body)
  in
  let declared = Option.value file.prog_c ~default:file.ftotals.t_bits in
  { file with ftotals = { file.ftotals with t_bits = Qec_totals.max_idx declared read.t_bits } }
