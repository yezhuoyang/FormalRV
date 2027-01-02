(* The round units of a seam strip, between two blocks or along one. The strip is the ancilla of every unit. *)

open Lattice_records

let units (e : Expand_env.env) ~(merge : string) (t : Seam_surgery.t) (fixed : Qec_ast.lfactor array)
    (turned : bool array) : Lattice_records.units =
  let two = Array.length fixed = 2 in
  let port b = Expand_operands.is_port fixed.(b) in
  let named suffix _ =
    let blocks = if not two then "1" else if turned.(1) then "2H" else "2" in
    Printf.sprintf "seamRound_%s_%s%s_%s" t.codes.(0).name blocks (Code.pauli_pretty t.letter) suffix
  in
  let unit blocks ~own ~bands ~suffix rows =
    let homes = List.map (fun b -> (Lattice_unit.home t b, port b)) blocks in
    let part = (Seam_surgery.anc_base t, t.w) in
    lazy (Lattice_unit.use e ~merge t { homes; own; part; segment = 0; bands; rows; name = named suffix })
  in
  let of_block b tag = (if port b then "port_" else "") ^ tag in
  let own b = Lattice_unit.rows_of t [ Own b ] and faces b = Lattice_unit.rows_of t [ Face b ] in
  let separate role b tag rows =
    let own = match role with Own _ -> true | Faces _ -> false in
    if rows = [] then None
    else Some (role, unit [ b ] ~own ~bands:[ ("cbase", List.length rows) ] ~suffix:(of_block b tag) rows)
  in
  let merged b =
    let own = own b and faces = faces b in
    if own = [] || faces = [] then None
    else
      let bands = [ ("cbase", List.length own); ("cbase2", List.length faces) ] in
      Some
        (unit [ b ] ~own:true ~bands
           ~suffix:(of_block b (if b = 0 then "Ablock" else "Bblock"))
           (own @ faces))
  in
  (* one call a round, layered as one round of the merged patch; the blocks' units run one after another otherwise, as they
     share the strip *)
  let pair () =
    if own 0 = [] || own 1 = [] then None
    else
      let faces = faces 0 @ faces 1 in
      let bands =
        [ ("cbase", List.length (own 0)); ("cbaseB", List.length (own 1)); ("cbase2", List.length faces) ]
      in
      let suffix = "pair" ^ (if port 0 then "_portA" else "") ^ if port 1 then "_portB" else "" in
      Some (unit [ 0; 1 ] ~own:true ~bands ~suffix (own 0 @ own 1 @ faces))
  in
  let of_blocks of_block = List.filter_map of_block (if two then [ (0, "A"); (1, "B") ] else [ (0, "A") ]) in
  {
    separate =
      of_blocks (fun (b, tag) -> separate (Own b) b tag (own b))
      @ of_blocks (fun (b, tag) -> separate (Faces b) b (tag ^ "new") (faces b));
    merged = Array.init (Array.length fixed) merged;
    pair = (if two then pair () else None);
    members = None;
    tail = None;
  }
