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

(* Independent translation validation. Pull each required signed observable back
   through the actual word, including CNOT's sign, then check it stabilizes |0^n>.
   This stores one row at a time: no exponentially sized statevector is built.
   As for synthesis, callers supply a code accepted by Code.check_wf. *)
let verify_y_plus (block : Code.block) gates : (unit, string) result =
  let fail fmt = Printf.ksprintf (fun s -> invalid_arg s) fmt in
  try
    if block.n <= 0 || block.k <= 0 || not (Code.is_css block) then
      fail "expected a nonempty positive CSS code with logical qubit 0";
    if List.length block.log_x <> block.k || List.length block.log_z <> block.k then
      fail "logical representative count disagrees with k";
    let address q = if q < 0 || q >= block.n then fail "gate address %d outside block" q in
    List.iter (function
      | H q | S q | Sdg q | X q -> address q
      | Cnot (c,t) -> address c; address t;
          if c=t then fail "CNOT control and target coincide at %d" c) gates;
    let backwards = List.rev gates in
    let row (op : Code.oper) =
      let xs=Array.make block.n false and zs=Array.make block.n false in
      List.iter (fun (q,p) ->
        address q;
        if xs.(q) || zs.(q) then fail "duplicate observable address %d" q;
        xs.(q) <- (p <> Code.PZ); zs.(q) <- (p <> Code.PX)) op.sites;
      xs,zs,op.negative in
    let check name (xs,zs,negative) =
      let sign=ref negative in
      let flip b = if b then sign := not !sign in
      List.iter (function
        | H q -> flip (xs.(q) && zs.(q));
            let x=xs.(q) in xs.(q)<-zs.(q); zs.(q)<-x
        | S q -> (* Backwards through S applies S-dagger. *)
            flip (xs.(q) && not zs.(q)); zs.(q)<-(zs.(q) <> xs.(q))
        | Sdg q -> flip (xs.(q) && zs.(q)); zs.(q)<-(zs.(q) <> xs.(q))
        | X q -> flip zs.(q)
        | Cnot (c,t) ->
            flip (xs.(c) && zs.(t) && not (xs.(t) <> zs.(c)));
            xs.(t)<-(xs.(t) <> xs.(c)); zs.(c)<-(zs.(c) <> zs.(t))) backwards;
      if !sign then fail "%s pulls back with negative sign" name;
      if Array.exists Fun.id xs then fail "%s pulls back to an X/Y observable" name in
    List.iteri (fun i op -> check (Printf.sprintf "stabilizer %d" i) (row op)) block.stabs;
    let lx=List.hd block.log_x and lz=List.hd block.log_z in
    if Code.uniform_kind lx <> Some Code.PX || Code.uniform_kind lz <> Some Code.PZ then
      fail "logical Y0 requires the declared X-type and Z-type representatives";
    let xs,_,nx=row lx and _,zs,nz=row lz in
    let overlap=ref 0 in
    for q=0 to block.n-1 do if xs.(q) && zs.(q) then incr overlap done;
    if !overlap mod 2 <> 1 then fail "logical X0 and Z0 do not anticommute";
    (* i X0 Z0: each overlapping XZ contributes -i; three overlaps give -Y...Y. *)
    check "logical Y0" (xs,zs,(nx <> nz) <> (!overlap mod 4 = 3));
    List.iteri (fun i op -> check (Printf.sprintf "spectator logical Z%d" (i+1)) (row op))
      (List.tl block.log_z);
    Ok ()
  with Invalid_argument message -> Error message

let y_plus_uncached (block : Code.block) : gate list =
  let fail reason =
    invalid_arg (Printf.sprintf "CSS |Y+> preparation for %s: %s" block.name reason)
  in
  if block.n <= 0 then fail "the physical block must be nonempty";
  if block.k <= 0 then fail "logical qubit 0 is not declared";
  if not (Code.is_css block) then
    fail "the CSS encoder needs positive uniform X/Z rows; a mixed or signed declaration has no Hx/Hz pair";
  let logical =
    match block.log_x with
    | op :: _ when Code.uniform_kind op = Some Code.PX && not op.Code.negative -> op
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
      match Code.uniform_kind op with
      | Some Code.PZ -> ()
      | Some Code.PX ->
          let row = of_support (Code.support op) in
          reduce row;
          (match pivot row with None -> () | Some q -> basis.(q) <- Some row)
      | _ -> fail "CSS stabilizers must be purely X or Z")
    block.stabs;
  let logical_row = of_support (Code.support logical) in
  reduce logical_row;
  let logical_pivot =
    match pivot logical_row with
    | None -> fail "logical X0 is a product of X-stabilizers"
    | Some q -> q
  in
  basis.(logical_pivot) <- Some logical_row;
  if Sys.getenv_opt "FORMALRV_RREF_ENCODER" = Some "1" then begin
    (* Scratch FORMALRV_RREF_ENCODER=1: full reduction.  Every stabilizer pivot is cleared from every other
       stabilizer row and from the logical row (the logical row never reduces a stabilizer row, so the i
       phase stays on logical X0).  Then no stabilizer pivot is ever a CNOT target, every CNOT goes from a
       pivot into a non-pivot qubit or into the logical pivot, and all of them commute except that the
       logical pivot's own fan-out must precede the CNOTs into it.  All H (and the logical S) come first,
       while every pivot is still |0>; the CNOTs are packed into layers by greedy matching. *)
    let stab_pivots = List.filter (fun q -> q <> logical_pivot && basis.(q) <> None) (List.init block.n Fun.id) in
    List.iter (fun p ->
      let prow = Option.get basis.(p) in
      Array.iteri (fun q r -> match r with
        | Some row when q <> p && has row p -> xor_into row prow
        | _ -> ()) basis) stab_pivots;
    let is_pivot = Array.map (fun r -> r <> None) basis in
    let edges = ref [] in
    Array.iteri (fun q r -> match r with
      | None -> ()
      | Some row ->
          for t = block.n - 1 downto 0 do
            if t <> q && has row t then begin
              if is_pivot.(t) && t <> logical_pivot then
                fail "full reduction left a stabilizer pivot as a target";
              edges := (q, t) :: !edges
            end
          done) basis;
    let first = List.map (fun q -> H q) (List.filter (fun q -> is_pivot.(q)) (List.init block.n Fun.id))
                @ [ S logical_pivot ] in
    let busy = Array.make block.n (-1) in
    let pending = ref (List.rev !edges) and out = ref [] and layer = ref 0 in
    let lp_out_left = ref (List.length (List.filter (fun (c, _) -> c = logical_pivot) !edges)) in
    while !pending <> [] do
      let rest = ref [] in
      List.iter (fun (c, t) ->
        let blocked = t = logical_pivot && !lp_out_left > 0 in
        if busy.(c) = !layer || busy.(t) = !layer || blocked then rest := (c, t) :: !rest
        else begin
          busy.(c) <- !layer; busy.(t) <- !layer;
          out := Cnot (c, t) :: !out
        end) !pending;
      lp_out_left := List.length (List.filter (fun (c, _) -> c = logical_pivot) !rest);
      pending := List.rev !rest;
      incr layer
    done;
    let gates = first @ List.rev !out in
    match verify_y_plus block gates with
    | Ok () -> gates
    | Error reason -> fail ("full-reduction encoder failed signed validation: " ^ reason)
  end else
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
  (match verify_y_plus block !result with
   | Ok () -> !result
   | Error reason -> fail ("emitted encoder failed signed validation: " ^ reason))

(* The complete signed code is the key, not just its name or distance. Encoder
   construction and its independent signed check are independent of call sites,
   physical addresses and machine timing. Verify this immutable circuit once. *)
let y_plus_cache : (Code.block, gate list) Hashtbl.t = Hashtbl.create 8
let y_plus block = match Hashtbl.find_opt y_plus_cache block with
  | Some gates -> gates
  | None -> let gates=y_plus_uncached block in
      Hashtbl.add y_plus_cache block gates; gates

(* ASAP layers of an encoder word.  A gate's layer is one more than the latest
   layer on any of its qubits, so every qubit sees its gates in the original
   order and the gates inside one layer act on disjoint qubits.  The layered
   word therefore equals the original one; callers still re-verify it. *)
let asap_layers (block : Code.block) (gates : gate list) : gate list list =
  let ready = Array.make block.n 0 in
  let placed = List.map (fun g ->
    let qs = match g with H q | S q | Sdg q | X q -> [q] | Cnot (a, b) -> [a; b] in
    let layer = 1 + List.fold_left (fun m q -> max m ready.(q)) 0 qs in
    List.iter (fun q -> ready.(q) <- layer) qs;
    (layer, g)) gates in
  let depth = Array.fold_left max 0 ready in
  let buckets = Array.make (depth + 1) [] in
  List.iter (fun (layer, g) -> buckets.(layer) <- g :: buckets.(layer)) placed;
  Array.to_list buckets |> List.tl |> List.map List.rev
