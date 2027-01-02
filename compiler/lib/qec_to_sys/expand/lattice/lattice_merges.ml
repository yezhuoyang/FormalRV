(* Lattice surgery: the merge. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

(* H on every qubit of the turned fixed factors *)
let turn (e : env) (m : Lattice_records.merge) : prog list =
  let qubits = List.init m.construction.codes.(0).n Fun.id in
  let of_block b f =
    if m.turned.(b) then List.map (fun q -> Op (G1 ("H", block_qubit e f q))) qubits else []
  in
  List.concat (List.mapi of_block (Array.to_list m.fixed))

(* The strip or bus: its units, its qubits, and those of a segment *)
let ancilla (e : env) ~(merge : string) (c : Lattice_choice.construction) fixed (fan : Qec_ast.fan option) :
    Lattice_records.units * idx * int =
  match c.surgery.bus with
  | None -> (Lattice_strip.units e ~merge c.surgery fixed c.turned, Lit c.surgery.w, 0)
  | Some bus ->
      let x = Lattice_bus.make e ~merge c.surgery bus in
      let family = match (fan, c.unread) with Some fan, Some unread -> Some (fan, unread) | _ -> None in
      let size =
        match family with
        | None -> Lit (Seam_surgery.anc_size c.surgery)
        | Some (fan, _) ->
            let members = fold (Sub (fan.fhi, fan.flo)) in
            fold (Add (Mul (Add (Lit (Array.length fixed), members), Lit x.segment), Lit x.past))
      in
      (Lattice_bus.units x fixed family, size, x.segment)

(** [folded]: the conditions of held frames that flip the product. *)
let expand (e : env) (c : Lattice_choice.construction) ~(folded : band list) (target : Qec_ast.ltarget)
    (m : Qec_ast.merged_blk) : prog =
  let rounds = rounds_of e in
  require_width "canonical surgery ancilla" m.manc (Lit 1);
  require_width "canonical surgery outcomes" m.mout (Lit (2 * rounds));
  let helper_group, helper_offset = anc_group e m.manc in
  let fixed = Array.of_list target in
  let units, size, segment = ancilla e ~merge:(fresh e "seam") c fixed m.mfan in
  let group = fresh e "strip" in
  let merge : Lattice_records.merge =
    {
      construction = c.surgery;
      fixed;
      fan = m.mfan;
      turned = c.turned;
      group;
      size;
      segment;
      units;
      outcome = m.mout;
      folded;
      syndrome = None;
      raw = None;
      decodes = [];
    }
  in
  Merge_bands.open_seam e target m ~lattice:merge ~helper:(QG (helper_group, helper_offset)) ~rounds;
  seq_all (turn e merge @ [ Def (group, size, GPhys) ])
