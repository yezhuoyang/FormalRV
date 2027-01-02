(* The slots of a merge as its statements call them: one call of a round unit for each slot in a round. *)

open Gexpr
open Sysc_ir
open Fragment_simulation
open Expand_extractor
module Names = Extractor_names

type t = {
  emitted : ext_emitted;
  what : string; (* the merge, for messages *)
  merge : ext_merge;
  extractor : Lp_extractor.t;
  operands : Names.substitution array; (* of each slot's call *)
  run : int; (* the slots run: all, or the first three of more than four *)
}

let count t = Array.length t.merge.xm_slots
let all_run t = t.run = count t
let unit_certificate name = List.find_opt (fun c -> c.xc_unit = name) !extractor_certs

(* Edge [e] of slot [s]; the bridges come after the edges of every slot. *)
let edge_of (merge : ext_merge) s e =
  Names.of_group [] merge.xm_group (Lit ((s * Array.length merge.xm_ext.edges) + e))

let edge t = edge_of t.merge
let bridge t b = edge t (count t) b

(* The slot whose edges a call names. *)
let slot_of (merge : ext_merge) (operands : Names.substitution) =
  let first = "A:" ^ Names.index [] (List.assoc "pbase" operands) in
  List.find_opt (fun s -> edge_of merge s 0 = first) (List.init (Array.length merge.xm_slots) Fun.id)

(* Data qubit [i] of slot [s]. *)
let data t s i =
  let port = Expand_operands.is_port t.merge.xm_slots.(s).xs_factor in
  (if port then "A:" else "D:") ^ Names.index [] (Add (List.assoc "dbase" t.operands.(s), Lit i))

let operands_of_call ~what sub name args : Names.substitution =
  let u = Hashtbl.find Expand_env.dispatch_units name in
  try List.combine u.uformals (List.map (Names.close sub) args)
  with Invalid_argument _ -> mismatch "%s: a call of `%s` with the wrong number of operands" what name

(* The calls of one round, by slot. *)
let calls_of ~what (merge : ext_merge) (rounds : prog) =
  let calls = Hashtbl.create 8 in
  let rec find sub (p : prog) =
    match p with
    | Seq _ -> List.iter (find sub) (Sysc_ir.items p)
    | For (v, lo, _, b) -> find ((v, lo) :: sub) b
    | Call (name, args) when Option.is_some (unit_certificate name) -> (
        let operands = operands_of_call ~what sub name args in
        match slot_of merge operands with
        | Some s when not (Hashtbl.mem calls s) -> Hashtbl.replace calls s (name, operands)
        | _ ->
            mismatch "%s: a call of `%s` on edges that are no slot's, or a slot called twice in a round" what
              name)
    | _ -> ()
  in
  find [] rounds;
  calls

let of_emitted (emitted : ext_emitted) : t =
  let what = Printf.sprintf "%s: the merge `%s`" emitted.xe_unit emitted.xe_name in
  let merge = emitted.xe_merge in
  let slots = Array.length merge.xm_slots in
  let calls = calls_of ~what merge emitted.xe_rounds in
  if Hashtbl.length calls <> slots then
    mismatch "%s: %d of its %d slots are called in a round" what (Hashtbl.length calls) slots;
  let operands =
    Array.mapi
      (fun s (slot : ext_slot) ->
        let name, operands = Hashtbl.find calls s in
        if name <> slot.xs_unit then
          mismatch "%s: slot %d calls `%s`, its unit is `%s`" what s name slot.xs_unit;
        operands)
      merge.xm_slots
  in
  { emitted; what; merge; extractor = merge.xm_ext; operands; run = (if slots <= 4 then slots else 3) }
