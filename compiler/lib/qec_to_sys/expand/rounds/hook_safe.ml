(* Hook-safe ladders (docs/design/STIM_LER_EXPORT.md, "Hook order").

   A fault on a check's ancilla between two of its gates spreads the check's Pauli onto the data qubits the ladder has
   still to reach (a hook).  After two gates of a weight-4 face that is a pair of data qubits, and when the pair lies along
   a logical of the same Pauli, hooks build that logical from half as many faults: the d = 27 rounds compiled in declared
   order measure 14 against Z̄ (Stim's shortest graph-like error), their Z checks laddering one row's two sites last while
   Z̄ runs along a row.  A face's ladder therefore takes last two sites that lie across its Pauli's logical: one column when
   that logical runs along a row of the tile, one row when it runs along a column (the N and Z orders of a surface patch).
   Read from the declaration alone, as `Code.faces_of_tiles` reads tiles: the tile width is one whose faces the checks are,
   and the direction is where the code's declared logicals of the check's Pauli meet a tile, in two or more sites of one
   row or of one column.  A check that is not a weight-4 face, has mixed letters or a sign, or whose Pauli's logicals run
   in no single direction keeps its declared order.  The gates of one check commute, so the order changes no measured
   operator: C2 and L1 compare each check's simulated outcome and are unchanged.

   Keeping the two pairs of a ladder apart costs steps: a round is its checks one after another, so on a data qubit the
   gates of one Pauli wait for the other's, and with every ladder split one step more (GE2021's machine, d = 27: 1,125 ns
   instead of 1,075 ns; d = 5 unchanged, d = 7 25 ns).  Neither a uniform choice per Pauli (the textbook schedules) nor
   reordering the last checks first removed it; the textbook four-step round interleaves X and Z checks in no order of the
   checks, which C2 and L1 refuse. *)

(* The sites of a face in tiles of width [w], first the two of one column (a logical along a row) or of one row *)
let face_order ~(w : int) direction (sites : int list) : int list =
  let base = List.fold_left min max_int sites / (w * w) * (w * w) in
  let key site =
    let row = (site - base) / w and column = (site - base) mod w in
    if direction = `Row then (column, row) else (row, column)
  in
  List.sort (fun a b -> compare (key a) (key b)) (List.sort compare sites)

(* The checks in hook-safe ladder order, each with whether its order was set here *)
let ladders (code : Code.block) (checks : Code.oper list) : (Code.oper * bool) list =
  match Code.face_width code.n checks with
  | None -> List.map (fun h -> (h, false)) checks
  | Some w ->
      let along_x = Code.logical_direction code ~w Code.PX
      and along_z = Code.logical_direction code ~w Code.PZ in
      let direction = function Some Code.PX -> along_x | Some Code.PZ -> along_z | _ -> None in
      let ladder (h : Code.oper) =
        let letter = Code.uniform_kind h in
        match (letter, direction letter) with
        | Some letter, Some direction when (not h.negative) && List.length h.sites = 4 ->
            let sites = face_order ~w direction (Code.support h) in
            ({ h with sites = List.map (fun site -> (site, letter)) sites }, true)
        | _ -> (h, false)
      in
      List.map ladder checks
