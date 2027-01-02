(* The system that an opened window binds to its blocks: every slot's part, and the bridges on every new check. *)

open Sysc_ir
open Expand_env

type t = {
  system : Qec_ast.surgery_system;
  parts : Qec_ast.surgery_part array;  (** by slot *)
  bridges : (int * int, int list) Hashtbl.t;  (** the window's bridges on new check (slot, index) *)
}

let declared (e : env) (what : string) (select : Qec_ast.surgery_decl -> 'a option) : 'a =
  match List.find_map select !Window_slots.file_surgery with
  | Some x -> x
  | None -> refuse "%s: %s is not declared" e.unit_name what

let system_named e name : Qec_ast.surgery_system =
  declared e (Printf.sprintf "system `%s`" name) (function
    | Qec_ast.SSystem s when s.sname = name -> Some s
    | _ -> None)

let part_named e name : Qec_ast.surgery_part =
  declared e (Printf.sprintf "part `%s`" name) (function
    | Qec_ast.SPart p when p.pname = name -> Some p
    | _ -> None)

let parts_of e ~wname (s : Qec_ast.surgery_system) (slots : int) : Qec_ast.surgery_part array =
  let bound = Array.make slots None in
  let bind part slot =
    if slot < 0 || slot >= slots || bound.(slot) <> None then
      refuse "%s: window `%s`: slot %d of system `%s` is outside its %d bound blocks or bound twice"
        e.unit_name wname slot s.sname slots;
    bound.(slot) <- Some part
  in
  let row = function
    | Qec_ast.SrSlot (lo, hi, name) ->
        let part = part_named e name in
        for slot = lo to hi - 1 do
          bind part slot
        done
    | _ -> ()
  in
  List.iter row s.srows;
  let of_slot i = function
    | Some part -> part
    | None -> refuse "%s: window `%s`: slot %d has no part" e.unit_name wname i
  in
  Array.mapi of_slot bound

let bridges_of e ~wname (s : Qec_ast.surgery_system) : (int * int, int list) Hashtbl.t =
  let on = Hashtbl.create 8 in
  let row = function
    | Qec_ast.SrBridge (b, checks) ->
        if b < 0 || b >= s.sbridges then
          refuse "%s: window `%s`: bridge %d outside %d" e.unit_name wname b s.sbridges;
        let join check =
          Hashtbl.replace on check (b :: Option.value ~default:[] (Hashtbl.find_opt on check))
        in
        List.iter join checks
    | _ -> ()
  in
  List.iter row s.srows;
  on

let bind (e : env) ~(wname : string) ~(system : string) ~(slots : int) : t =
  let system = system_named e system in
  let parts = parts_of e ~wname system slots in
  { system; parts; bridges = bridges_of e ~wname system }

(* A thickened window: its system has flux rows, checks on the bridges that several slots share. *)
let thickened (s : Qec_ast.surgery_system) : bool =
  List.exists (function Qec_ast.SrFlux _ -> true | _ -> false) s.srows

(* The new checks of a part: sign, data site, part ancilla *)
let new_checks (part : Qec_ast.surgery_part) =
  List.filter_map
    (function Qec_ast.PrNew (neg, site, ancs) -> Some (neg, site, ancs) | _ -> None)
    part.prows
