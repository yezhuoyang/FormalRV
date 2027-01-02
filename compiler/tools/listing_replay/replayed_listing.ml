(* The listing that a replay checks, and the units that a switch names: `*` is every unit, `a,b` are these;
   `program` stands for the program. *)

open Formalrv_compile

type t = { checked : Listing_report.listing_inputs; file : Sys_ast.sys_file }

let switch_on name = Sys.getenv_opt name = Some "1"
let names text = String.split_on_char ',' text

let all_units (l : t) : string list =
  "program" :: List.map (fun (g : Sys_ast.gadget) -> g.gname) l.file.gadgets

let units_named (l : t) (text : string) : string list = if text = "*" then all_units l else names text
let durations (l : t) = Operation_durations.on_machine l.checked.lmachine

(* the value of [run ()] and the seconds it took *)
let timed (run : unit -> 'a) : 'a * float =
  let started = Unix.gettimeofday () in
  let result = run () in
  (result, Unix.gettimeofday () -. started)
