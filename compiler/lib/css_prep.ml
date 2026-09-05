(* Geometry-independent preparation of an encoded CSS |Y+> on logical qubit 0.

   Input: a validated CSS block with the declared symplectic logical basis, and
   n fresh physical qubits initialized to |0>. Output: Clifford gates preparing

     1 / sqrt(2 |S|) sum_{s in S} (|s> + i |log_x[0] + s>),  S = rowspan(Hx).

   Thus all declared checks have eigenvalue +1, logical Y0 = i X0 Z0 has
   eigenvalue +1, and every other logical Z has eigenvalue +1. The construction
   uses the supplied representatives; it makes no transversal-S assumption.

   Elimination combines X-stabilizers only. The logical row may be reduced by
   stabilizers, but must never be used to change a stabilizer row: doing so would
   change which input coefficient receives the i phase. Redundant checks are
   harmless. In reverse pivot order, each pivot is still zero when its H runs;
   subsequent fanouts add whole rows, preserving this phase bookkeeping. *)

type gate = H of int | S of int | Sdg of int | X of int | Cnot of int * int

let y_plus (block : Code.block) : gate list =
  let fail reason =
    invalid_arg (Printf.sprintf "CSS |Y+> preparation for %s: %s" block.name reason)
  in
  if block.n <= 0 then fail "the physical block must be nonempty";
  if block.k <= 0 then fail "logical qubit 0 is not declared";
  let logical =
    match block.log_x with
    | ({ Code.op_kind = Code.PX; _ } as op) :: _ -> op
    | _ -> fail "logical X0 must be a declared X-type representative"
  in
  (* Packed native words keep elimination practical for large qLDPC blocks. *)
  let word_bits = Sys.int_size - 1 in
  let words = (block.n + word_bits - 1) / word_bits in
  let has row q = row.(q / word_bits) land (1 lsl (q mod word_bits)) <> 0 in
  let of_support support =
    let row = Array.make words 0 in
    List.iter
      (fun q ->
        if q < 0 || q >= block.n then fail "operator support lies outside the block";
        if has row q then fail "operator support contains a duplicate qubit";
        let w = q / word_bits in
        row.(w) <- row.(w) lor (1 lsl (q mod word_bits)))
      support;
    row
  in
  let xor_into row other =
    for w = 0 to words - 1 do row.(w) <- row.(w) lxor other.(w) done
  in
  let basis = Array.make block.n None in
  let reduce row =
    for q = 0 to block.n - 1 do
      if has row q then
        match basis.(q) with Some old -> xor_into row old | None -> ()
    done
  in
  let pivot row =
    let rec find q =
      if q = block.n then None else if has row q then Some q else find (q + 1)
    in
    find 0
  in
  List.iter
    (fun (op : Code.oper) ->
      match op.op_kind with
      | Code.PZ -> ()
      | Code.PY -> fail "CSS stabilizers must be purely X or Z"
      | Code.PX ->
          let row = of_support op.support in
          reduce row;
          (match pivot row with None -> () | Some q -> basis.(q) <- Some row))
    block.stabs;
  let logical_row = of_support logical.support in
  reduce logical_row;
  let logical_pivot =
    match pivot logical_row with
    | None -> fail "logical X0 is a product of X-stabilizers"
    | Some q -> q
  in
  basis.(logical_pivot) <- Some logical_row;
  let result = ref [] in
  (* Prepend rows in increasing pivot order: final execution order is decreasing. *)
  for q = 0 to block.n - 1 do
    match basis.(q) with
    | None -> ()
    | Some row ->
        let fanout = ref [] in
        for target = block.n - 1 downto q + 1 do
          if has row target then fanout := Cnot (q, target) :: !fanout
        done;
        let phase = if q = logical_pivot then [ S q ] else [] in
        result := (H q :: (phase @ !fanout)) @ !result
  done;
  !result
