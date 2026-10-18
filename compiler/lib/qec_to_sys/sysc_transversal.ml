(* Transversal logical gates (docs/design/TRANSVERSAL_GATES.md): which codes admit them, certified.

   A code admits `transversal G` when the physical layer of G maps every check of the blocks onto
   an element of the blocks' check group, sign included, and every logical row onto the row the
   logical gate gives, times an element of that group, sign included.  The layer conjugates each
   signed row with the stabilizer simulator's row rules (`Sysc_stab.apply_row`, the rules the
   template checker C2 runs) and relabels its qubits where the layer moves them; membership in the
   check group is decided by Gaussian elimination over GF(2) on the generators, the product of the
   generators used carrying its sign (`Sysc_stab.rowmul`).  A finite check of the declared code,
   independent of any program: a code the check refuses is never given a transversal layer.

   The gates and their logical actions, on every logical i of the blocks:
     CX  (two blocks, control first)  X̄c -> X̄c X̄t   Z̄c -> Z̄c   X̄t -> X̄t   Z̄t -> Z̄c Z̄t
     CZ  (two blocks)                  X̄a -> X̄a Z̄b   Z̄a -> Z̄a   X̄b -> Z̄a X̄b   Z̄b -> Z̄b
     XCX (two blocks)                  X̄a -> X̄a   Z̄a -> Z̄a X̄b   X̄b -> X̄b   Z̄b -> X̄a Z̄b
     H   (one block)                   X̄ -> Z̄   Z̄ -> X̄
     S   (one block)                   X̄ -> Ȳ = i X̄ Z̄   Z̄ -> Z̄          Sdg: X̄ -> -Ȳ   Z̄ -> Z̄
   A two-block gate pairs qubit i of one block with qubit i of the other.  CX holds on every CSS code
   with positive rows.  CZ is realised directly where that pairing works (a self-dual code), else,
   when the code declares H̄ and admits CX, as H̄ on the second block, CX, H̄⁻¹ on it (`Via_h`); XCX
   (Stim's name: X on the target when the control is |->) is always H̄ on the FIRST block, CX, H̄⁻¹
   on it.  The layout the relabelling of H̄ moved is restored within the gate.  A single-block gate is the
   code's declared one (`Code.tgate`, a `gate` row of its `codes:` block): its physical ops and its
   relabelling. *)

module S = Sysc_stab

let two_block = [ "CX"; "CZ"; "XCX" ]
let single_block = [ "H"; "S"; "Sdg" ]

(* How a certified gate is realised physically. *)
type realisation =
  | Direct                       (* the layer of the gate's physical op on paired qubits *)
  | Declared of Code.tgate       (* a single-block gate: the code's declared ops and relabelling *)
  | Via_h of int * Code.tgate    (* H̄ on block 0 or 1, CX, H̄⁻¹ on it: CZ (block 1), XCX (block 0) *)

(* The signed row of a code row placed at [offset] in a register of [n] qubits. *)
let row_of (n : int) (offset : int) (o : Code.oper) : S.row =
  let r = S.pauli_row n (List.map (fun (q, p) -> (q + offset, p)) o.Code.sites) in
  if o.Code.negative then r.S.s <- S.aflip r.S.s;
  r

let product (n : int) (rows : S.row list) : S.row =
  let acc = S.pauli_row n [] in
  List.iter (fun r -> S.rowmul n acc r) rows;
  acc

(* i a b, for anticommuting a and b (Ȳ = i X̄ Z̄): the product's phase is odd, so i times it is real. *)
let times_i (n : int) (a : S.row) (b : S.row) : S.row =
  ignore n;
  let h = S.copy_row b in
  let e = (((S.phase_sum a h + 1) mod 4) + 4) mod 4 in
  if e <> 0 && e <> 2 then invalid_arg "transversal check: i X̄ Z̄ of commuting logicals";
  let s = S.axor h.S.s a.S.s in
  h.S.s <- (if e = 2 then S.aflip s else s);
  S.xor_into h.S.x a.S.x; S.xor_into h.S.z a.S.z;
  h

let negated (r : S.row) : S.row = let r = S.copy_row r in r.S.s <- S.aflip r.S.s; r

let is_identity (n : int) (r : S.row) =
  let rec go q = q >= n || (not (S.get r.S.x q) && not (S.get r.S.z q) && go (q + 1)) in
  go 0

(* The first set bit of a row's (x | z) vector, over 2n positions. *)
let pivot (n : int) (r : S.row) : int option =
  let rec go q =
    if q >= 2 * n then None
    else if (if q < n then S.get r.S.x q else S.get r.S.z (q - n)) then Some q
    else go (q + 1) in
  go 0

let bit (n : int) (r : S.row) (q : int) =
  if q < n then S.get r.S.x q else S.get r.S.z (q - n)

(* A reduced basis of the group the generators span, each element a product of generators with
   its sign: an element added later has a zero at every earlier pivot. *)
let basis (n : int) (gens : S.row list) : (int * S.row) list =
  List.fold_left (fun acc g ->
    let r = S.copy_row g in
    List.iter (fun (p, b) -> if bit n r p then S.rowmul n r b) acc;
    match pivot n r with
    | None -> acc
    | Some p -> acc @ [ (p, r) ]) [] gens

(* Whether [p] (signed) is an element of the group the basis spans, with the same sign. *)
let member (n : int) (b : (int * S.row) list) (p : S.row) : bool =
  let r = S.copy_row p in
  match List.iter (fun (q, g) -> if bit n r q then S.rowmul n r g) b with
  | exception Invalid_argument _ -> false        (* an imaginary phase: p anticommutes with the group *)
  | () -> is_identity n r && r.S.s = S.aconst false

let conjugate (gates : S.rgate array) (r : S.row) : S.row =
  let r = S.copy_row r in
  Array.iter (fun g -> S.apply_row g r) gates;
  r

(* The relabelling of the block at [offset] of a row: the qubit at offset + q becomes the qubit at
   offset + r.(q). *)
let relabel (n : int) (offset : int) (r : int array) (row : S.row) : S.row =
  let o = S.pauli_row n [] in
  o.S.s <- row.S.s;
  for q = 0 to n - 1 do
    let q' = if q >= offset && q < offset + Array.length r then offset + r.(q - offset) else q in
    if S.get row.S.x q then S.set o.S.x q' true;
    if S.get row.S.z q then S.set o.S.z q' true
  done;
  o

let op_gates (offset : int) ((o, qs) : string * int list) : S.rgate list =
  match qs with
  | [ q ] -> S.rgates1 o (offset + q)
  | [ a; b ] -> S.rgates2 o (offset + a) (offset + b)
  | _ -> invalid_arg ("transversal check: op " ^ o ^ " of arity " ^ string_of_int (List.length qs))

let inverse_op ((o, qs) : string * int list) =
  ((match o with "S" -> "Sdg" | "Sdg" -> "S" | o -> o), qs)

(* A declared gate on the block at [offset] of an [n]-qubit row: its ops, then its relabelling. *)
let apply_tgate (n : int) (offset : int) (g : Code.tgate) (row : S.row) : S.row =
  let row = conjugate (Array.of_list (List.concat_map (op_gates offset) g.Code.tops)) row in
  match g.Code.trelabel with None -> row | Some r -> relabel n offset r row

let invert_relabel (r : int array) = let v = Array.make (Array.length r) 0 in Array.iteri (fun q p -> v.(p) <- q) r; v

(* Whether [layer] maps every generator into the group the generators span and every claimed row
   onto its claim times an element of that group. *)
let certify_map ~(n : int) ~(gens : S.row list) ~(claims : (string * S.row * S.row) list)
    ~(what : string) (layer : S.row -> S.row) : (unit, string) result =
  let group = basis n gens in
  (* the image of a row must be the claimed row times an element of the check group: the product
     of the claimed row and the image (a Hermitian Pauli is its own inverse) is that element *)
  let maps (image : S.row) (claimed : S.row) =
    let q = S.copy_row image in
    match S.rowmul n q claimed with
    | exception Invalid_argument _ -> false
    | () -> member n group q in
  if List.exists (fun c -> not (member n group (layer c))) gens then
    Error (Printf.sprintf "%s does not preserve the checks" what)
  else
    match List.find_opt (fun (_, r, claimed) -> not (maps (layer r) claimed)) claims with
    | Some (label, _, _) -> Error (Printf.sprintf "%s does not act as claimed on %s" what label)
    | None -> Ok ()

let logicals_declared (code : Code.block) =
  List.length code.Code.log_x = code.Code.k && List.length code.Code.log_z = code.Code.k

(* The claims of a two-block gate on [code], every logical i. *)
let two_block_claims (code : Code.block) (n : int) (gate : string) =
  let n0 = code.Code.n in
  let rows offset l = List.map (row_of n offset) l in
  let xa = rows 0 code.Code.log_x and za = rows 0 code.Code.log_z in
  let xb = rows n0 code.Code.log_x and zb = rows n0 code.Code.log_z in
  List.concat (List.init code.Code.k (fun i ->
    let xa = List.nth xa i and za = List.nth za i and xb = List.nth xb i and zb = List.nth zb i in
    match gate with
    | "CX" -> [ ("X̄ of the control", xa, product n [ xa; xb ]); ("Z̄ of the control", za, za)
              ; ("X̄ of the target", xb, xb); ("Z̄ of the target", zb, product n [ za; zb ]) ]
    | "XCX" -> [ ("X̄ of the control", xa, xa); ("Z̄ of the control", za, product n [ za; xb ])
               ; ("X̄ of the target", xb, xb); ("Z̄ of the target", zb, product n [ xa; zb ]) ]
    | _ -> [ ("X̄ of the first block", xa, product n [ xa; zb ]); ("Z̄ of the first block", za, za)
           ; ("X̄ of the second block", xb, product n [ za; xb ]); ("Z̄ of the second block", zb, zb) ]))

let pairing (n0 : int) (phys : string) : S.rgate array =
  Array.of_list (List.concat (List.init n0 (fun i -> S.rgates2 phys i (n0 + i))))

(* The physical ops of a two-block gate realised as [r], in order, on a register of 2 n0 qubits
   (block A at 0..n0-1, B at n0..2n0-1): exactly what P2 emits (`Sysc_expand.expand_transversal`),
   and what the certificate of a gate through H̄ conjugates, so the certified map is the emitted
   one.  No qubit moves: H̄'s relabelling gives the content of qubit q the label r(q), so code
   qubit r(q) is then held by q, and [pos.(j)] is the qubit of the H̄ block holding code qubit j;
   the CX pairs code qubit j of A with code qubit j of B; H̄⁻¹ restores the layout, or Error. *)
let two_block_ops (n0 : int) (gate : string) (r : realisation) : ((string * int list) list, string) result =
  match r with
  | Direct -> Ok (List.init n0 (fun i -> ((match gate with "CX" -> "CNOT" | g -> g), [ i; n0 + i ])))
  | Declared _ -> Error "a single-block gate has no two-block layer"
  | Via_h (side, h) ->
      let pos = Array.init n0 Fun.id in
      let relabel_by (r : int array) = let was = Array.copy pos in Array.iteri (fun q _ -> pos.(r.(q)) <- was.(q)) r in
      let layer ops = List.map (fun (g, qs) -> (g, List.map (fun q -> (side * n0) + pos.(q)) qs)) ops in
      let at k j = (k * n0) + (if k = side then pos.(j) else j) in
      let first = layer h.Code.tops in
      Option.iter relabel_by h.Code.trelabel;
      let pairs = List.init n0 (fun j -> ("CNOT", [ at 0 j; at 1 j ])) in
      Option.iter (fun r -> relabel_by (invert_relabel r)) h.Code.trelabel;
      let last = layer (List.rev_map inverse_op h.Code.tops) in
      if pos <> Array.init n0 Fun.id then Error "H̄ and H̄⁻¹ do not restore the block's layout"
      else Ok (first @ pairs @ last)

(* The certificate of a two-block gate on [code], with the realisation certified. *)
let certify_two (code : Code.block) (gate : string) : (realisation, string) result =
  let n0 = code.Code.n in
  let n = 2 * n0 in
  let gens = List.map (row_of n 0) code.Code.stabs @ List.map (row_of n n0) code.Code.stabs in
  let claims = two_block_claims code n gate in
  let what = Printf.sprintf "transversal %s on code `%s`" gate code.Code.name in
  (* XCX has no physical pairing of its own: it is H̄ on the control, CX, H̄⁻¹ *)
  let direct = if gate = "XCX" then Error (what ^ ": no physical XCX layer")
    else certify_map ~n ~gens ~claims ~what
        (conjugate (pairing n0 (match gate with "CX" -> "CNOT" | g -> g))) in
  let via_h side e =
    match List.find_opt (fun (g : Code.tgate) -> g.Code.tname = "H") code.Code.tgates with
    | None -> Error (e ^ ", and the code declares no H̄ to realise it through CX")
    | Some h ->
        (match two_block_ops n0 gate (Via_h (side, h)) with
         | Error e2 -> Error (e ^ "; " ^ e2)
         | Ok ops ->
             let layer = conjugate (Array.of_list (List.concat_map (op_gates 0) ops)) in
             (match certify_map ~n ~gens ~claims ~what:(what ^ " as H̄, CX, H̄⁻¹") layer with
              | Ok () -> Ok (Via_h (side, h))
              | Error e2 -> Error (e ^ "; " ^ e2))) in
  match direct, gate with
  | Ok (), _ -> Ok Direct
  | Error e, "CZ" -> via_h 1 e
  | Error e, "XCX" -> via_h 0 e
  | Error e, _ -> Error e

(* The certificate of a declared single-block gate on [code]. *)
let certify_single (code : Code.block) (gate : string) : (realisation, string) result =
  match List.find_opt (fun (g : Code.tgate) -> g.Code.tname = gate) code.Code.tgates with
  | None -> Error (Printf.sprintf "code `%s` declares no transversal %s" code.Code.name gate)
  | Some g ->
      let n = code.Code.n in
      let gens = List.map (row_of n 0) code.Code.stabs in
      let xs = List.map (row_of n 0) code.Code.log_x and zs = List.map (row_of n 0) code.Code.log_z in
      let claims = List.concat (List.init code.Code.k (fun i ->
        let x = List.nth xs i and z = List.nth zs i in
        match gate with
        | "H" -> [ ("X̄", x, z); ("Z̄", z, x) ]
        | "S" -> [ ("X̄", x, times_i n x z); ("Z̄", z, z) ]
        | _ -> [ ("X̄", x, negated (times_i n x z)); ("Z̄", z, z) ])) in
      (match certify_map ~n ~gens ~claims ~what:(Printf.sprintf "the declared transversal %s of code `%s`" gate code.Code.name)
               (apply_tgate n 0 g) with
       | Ok () -> Ok (Declared g)
       | Error e -> Error e)

(* keyed by the code itself, not its name: two declarations of one name (one with gates, one
   without) are two codes *)
let memo : (Code.block * string, (realisation, string) result) Hashtbl.t = Hashtbl.create 8
let reset () =
  Hashtbl.reset memo

(* How [code] realises `transversal [gate]`, certified, or why it does not. *)
let realise (code : Code.block) (gate : string) : (realisation, string) result =
  let key = (code, gate) in
  match Hashtbl.find_opt memo key with
  | Some r -> r
  | None ->
      let r =
        if not (logicals_declared code) then
          Error (Printf.sprintf "code `%s` does not declare one X and one Z logical per logical qubit" code.Code.name)
        else if List.mem gate two_block then (try certify_two code gate with Invalid_argument m -> Error m)
        else if List.mem gate single_block then (try certify_single code gate with Invalid_argument m -> Error m)
        else Error (Printf.sprintf "no transversal gate `%s` (CX, CZ, XCX, H, S, Sdg)" gate) in
      Hashtbl.replace memo key r; r

(* Whether [code] admits `transversal [gate]`. *)
let admits (code : Code.block) (gate : string) : (unit, string) result =
  Result.map (fun _ -> ()) (realise code gate)
