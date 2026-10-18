(* Transversal logical gates (docs/design/TRANSVERSAL_GATES.md): which codes admit them, certified.

   A code admits `transversal G` when the physical layer of G maps every check of the blocks onto
   an element of the blocks' check group, sign included, and every logical row onto the row the
   logical gate gives, times an element of that group, sign included.  The layer conjugates each
   signed row with the stabilizer simulator's row rules (`Sysc_stab.apply_row`, the rules the
   template checker C2 runs); membership in the check group is decided by Gaussian elimination
   over GF(2) on the generators, the product of the generators used carrying its sign
   (`Sysc_stab.rowmul`).  A finite check of the declared code, independent of any program: a
   code the check refuses is never given a transversal layer.

   Two-block gates use the identity pairing, qubit i of the first block with qubit i of the second
   (both blocks have the one code).  Their logical actions, on every logical i of the blocks:
     CX (control first)   X̄c -> X̄c X̄t   Z̄c -> Z̄c   X̄t -> X̄t   Z̄t -> Z̄c Z̄t
     CZ                   X̄a -> X̄a Z̄b   Z̄a -> Z̄a   X̄b -> Z̄a X̄b   Z̄b -> Z̄b
   CX holds on every CSS code with positive rows; CZ on the codes whose X and Z logicals and checks
   correspond (a self-dual code), which the check decides.  Single-block gates need a declared
   qubit permutation (stage 2 of the design) and are refused here. *)

let two_block = [ "CX"; "CZ" ]

(* The signed row of a code row placed at [offset] in a register of [n] qubits. *)
let row_of (n : int) (offset : int) (o : Code.oper) : Sysc_stab.row =
  let r = Sysc_stab.pauli_row n (List.map (fun (q, p) -> (q + offset, p)) o.Code.sites) in
  if o.Code.negative then r.Sysc_stab.s <- Sysc_stab.aflip r.Sysc_stab.s;
  r

let product (n : int) (rows : Sysc_stab.row list) : Sysc_stab.row =
  let acc = Sysc_stab.pauli_row n [] in
  List.iter (fun r -> Sysc_stab.rowmul n acc r) rows;
  acc

let is_identity (n : int) (r : Sysc_stab.row) =
  let rec go q = q >= n || (not (Sysc_stab.get r.Sysc_stab.x q) && not (Sysc_stab.get r.Sysc_stab.z q) && go (q + 1)) in
  go 0

(* The first set bit of a row's (x | z) vector, over 2n positions. *)
let pivot (n : int) (r : Sysc_stab.row) : int option =
  let rec go q =
    if q >= 2 * n then None
    else if (if q < n then Sysc_stab.get r.Sysc_stab.x q else Sysc_stab.get r.Sysc_stab.z (q - n)) then Some q
    else go (q + 1) in
  go 0

let bit (n : int) (r : Sysc_stab.row) (q : int) =
  if q < n then Sysc_stab.get r.Sysc_stab.x q else Sysc_stab.get r.Sysc_stab.z (q - n)

(* A reduced basis of the group the generators span, each element a product of generators with
   its sign: an element added later has a zero at every earlier pivot. *)
let basis (n : int) (gens : Sysc_stab.row list) : (int * Sysc_stab.row) list =
  List.fold_left (fun acc g ->
    let r = Sysc_stab.copy_row g in
    List.iter (fun (p, b) -> if bit n r p then Sysc_stab.rowmul n r b) acc;
    match pivot n r with
    | None -> acc
    | Some p -> acc @ [ (p, r) ]) [] gens

(* Whether [p] (signed) is an element of the group the basis spans, with the same sign. *)
let member (n : int) (b : (int * Sysc_stab.row) list) (p : Sysc_stab.row) : bool =
  let r = Sysc_stab.copy_row p in
  match List.iter (fun (q, g) -> if bit n r q then Sysc_stab.rowmul n r g) b with
  | exception Invalid_argument _ -> false        (* an imaginary phase: p anticommutes with the group *)
  | () -> is_identity n r && r.Sysc_stab.s = Sysc_stab.aconst false

let conjugate (gates : Sysc_stab.rgate array) (r : Sysc_stab.row) : Sysc_stab.row =
  let r = Sysc_stab.copy_row r in
  Array.iter (fun g -> Sysc_stab.apply_row g r) gates;
  r

(* The certificate of a two-block gate on [code], or the reason it fails. *)
let certify (code : Code.block) (gate : string) : (unit, string) result =
  let n0 = code.Code.n and k = code.Code.k in
  let n = 2 * n0 in
  let phys = match gate with "CX" -> "CNOT" | g -> g in
  let gates = Array.of_list (List.concat (List.init n0 (fun i -> Sysc_stab.rgates2 phys i (n0 + i)))) in
  let rows offset l = List.map (row_of n offset) l in
  let checks = rows 0 code.Code.stabs @ rows n0 code.Code.stabs in
  let group = basis n checks in
  let xa = rows 0 code.Code.log_x and za = rows 0 code.Code.log_z in
  let xb = rows n0 code.Code.log_x and zb = rows n0 code.Code.log_z in
  if List.length code.Code.log_x <> k || List.length code.Code.log_z <> k then
    Error (Printf.sprintf "code `%s` does not declare one X and one Z logical per logical qubit" code.Code.name)
  else
  (* the image of a row must be the claimed row times an element of the check group: the product
     of the claimed row and the image (a Hermitian Pauli is its own inverse) is that element *)
  let maps (image : Sysc_stab.row) (claimed : Sysc_stab.row) =
    let q = Sysc_stab.copy_row image in
    match Sysc_stab.rowmul n q claimed with
    | exception Invalid_argument _ -> false
    | () -> member n group q in
  let bad_check = List.find_opt (fun c -> not (member n group (conjugate gates c))) checks in
  match bad_check with
  | Some _ -> Error (Printf.sprintf "transversal %s does not preserve the checks of code `%s`" gate code.Code.name)
  | None ->
      let claims = List.concat (List.init k (fun i ->
        let xa = List.nth xa i and za = List.nth za i and xb = List.nth xb i and zb = List.nth zb i in
        match gate with
        | "CX" -> [ ("X̄ of the control", xa, product n [ xa; xb ]); ("Z̄ of the control", za, za)
                  ; ("X̄ of the target", xb, xb); ("Z̄ of the target", zb, product n [ za; zb ]) ]
        | _ -> [ ("X̄ of the first block", xa, product n [ xa; zb ]); ("Z̄ of the first block", za, za)
               ; ("X̄ of the second block", xb, product n [ za; xb ]); ("Z̄ of the second block", zb, zb) ])) in
      match List.find_opt (fun (_, r, claimed) -> not (maps (conjugate gates r) claimed)) claims with
      | Some (what, _, _) ->
          Error (Printf.sprintf "transversal %s on code `%s` does not act as logical %s on %s" gate code.Code.name gate what)
      | None -> Ok ()

let memo : (string * string, (unit, string) result) Hashtbl.t = Hashtbl.create 8
let reset () =
  Hashtbl.reset memo

(* Whether [code] admits `transversal [gate]` (two-block gates on blocks of [code]). *)
let admits (code : Code.block) (gate : string) : (unit, string) result =
  if not (List.mem gate two_block) then
    Error (Printf.sprintf "transversal %s on one block needs a declared qubit permutation (not yet supported)" gate)
  else
    let key = (code.Code.name, gate) in
    match Hashtbl.find_opt memo key with
    | Some r -> r
    | None ->
        let r = try certify code gate with Invalid_argument m -> Error ("transversal check: " ^ m) in
        Hashtbl.replace memo key r; r
