(* The certified canonical extractor of a code, for products of one letter. *)

open Sysc_ir
open Expand_env

let memo : (string * Qppm_ast.pkind, Lp_extractor.t option) Hashtbl.t = Hashtbl.create 2

(* The cyclic symmetry that the file declares for the code: it names the lift size and the canonical labels. *)
let symmetry_of (code : Code.block) =
  List.find_map
    (function Qec_ast.SSym s when s.Qec_ast.ycode = code.name -> Some s | _ -> None)
    !Window_slots.file_surgery

let build (code : Code.block) (letter : Qppm_ast.pkind) (symmetry : Qec_ast.code_symmetry) :
    Lp_extractor.t option =
  match Lp_extractor.build ~lift:symmetry.yorder ~labels:(symmetry.ystride * symmetry.yorder) code letter with
  | exception Lp_extractor.Refused _ -> None
  | extractor -> (
      match Lp_extractor.certify extractor with
      | Ok () -> Some extractor
      | Error why ->
          refuse "the extractor of `%s` for %s products is refused by its certificate: %s" code.name
            (Qppm_ast.pkind_pretty letter) why)

let find (e : env) (letter : Qppm_ast.pkind) : Lp_extractor.t option =
  let key = (e.code.name, letter) in
  match Hashtbl.find_opt memo key with
  | Some known -> known
  | None ->
      let extractor = Option.bind (symmetry_of e.code) (build e.code letter) in
      Hashtbl.replace memo key extractor;
      extractor

let reset () = Hashtbl.reset memo
