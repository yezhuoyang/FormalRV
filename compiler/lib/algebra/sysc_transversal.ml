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
   (Stim's name: X on the target when the control is |->) is always H̄ on the first block, CX, H̄⁻¹
   on it.  The layout the relabelling of H̄ moved is restored within the gate.  A single-block gate is the
   code's declared one (`Code.tgate`, a `gate` row of its `codes:` block): its physical ops and its
   relabelling. *)

module S = Sysc_stab

let two_block = [ "CX"; "CZ"; "XCX" ]
let single_block = [ "H"; "S"; "Sdg" ]

(* How a certified gate is realised physically. *)
type realisation =
  | Direct (* the layer of the gate's physical op on paired qubits *)
  | Declared of Code.tgate (* a single-block gate: the code's declared ops and relabelling *)
  | Via_h of int * Code.tgate (* H̄ on block 0 or 1, CX, H̄⁻¹ on it: CZ (block 1), XCX (block 0) *)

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
  S.xor_into h.S.x a.S.x;
  S.xor_into h.S.z a.S.z;
  h

let negated (r : S.row) : S.row =
  let r = S.copy_row r in
  r.S.s <- S.aflip r.S.s;
  r

let is_identity (n : int) (r : S.row) =
  let rec go q = q >= n || ((not (S.get r.S.x q)) && (not (S.get r.S.z q)) && go (q + 1)) in
  go 0

(* The first set bit of a row's (x | z) vector, over 2n positions. *)
let pivot (n : int) (r : S.row) : int option =
  let rec go q =
    if q >= 2 * n then None
    else if if q < n then S.get r.S.x q else S.get r.S.z (q - n) then Some q
    else go (q + 1)
  in
  go 0

let bit (n : int) (r : S.row) (q : int) = if q < n then S.get r.S.x q else S.get r.S.z (q - n)

(* A reduced basis of the group the generators span, each element a product of generators with
   its sign: an element added later has a zero at every earlier pivot. *)
let basis (n : int) (gens : S.row list) : (int * S.row) list =
  List.fold_left
    (fun acc g ->
      let r = S.copy_row g in
      List.iter (fun (p, b) -> if bit n r p then S.rowmul n r b) acc;
      match pivot n r with None -> acc | Some p -> acc @ [ (p, r) ])
    [] gens

(* Whether [p] (signed) is an element of the group the basis spans, with the same sign. *)
let member (n : int) (b : (int * S.row) list) (p : S.row) : bool =
  let r = S.copy_row p in
  match List.iter (fun (q, g) -> if bit n r q then S.rowmul n r g) b with
  | exception Invalid_argument _ -> false (* an imaginary phase: p anticommutes with the group *)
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

let inverse_op ((o, qs) : string * int list) = ((match o with "S" -> "Sdg" | "Sdg" -> "S" | o -> o), qs)

(* A declared gate on the block at [offset] of an [n]-qubit row: its ops, then its relabelling. *)
let apply_tgate (n : int) (offset : int) (g : Code.tgate) (row : S.row) : S.row =
  let row = conjugate (Array.of_list (List.concat_map (op_gates offset) g.Code.tops)) row in
  match g.Code.trelabel with None -> row | Some r -> relabel n offset r row

let invert_relabel (r : int array) =
  let v = Array.make (Array.length r) 0 in
  Array.iteri (fun q p -> v.(p) <- q) r;
  v

(* Whether [layer] maps every generator into the group the generators span and every claimed row
   onto its claim times an element of that group. *)
let certify_map ~(n : int) ~(gens : S.row list) ~(claims : (string * S.row * S.row) list) ~(what : string)
    (layer : S.row -> S.row) : (unit, string) result =
  let group = basis n gens in
  (* the image of a row must be the claimed row times an element of the check group: the product
     of the claimed row and the image (a Hermitian Pauli is its own inverse) is that element *)
  let maps (image : S.row) (claimed : S.row) =
    let q = S.copy_row image in
    match S.rowmul n q claimed with exception Invalid_argument _ -> false | () -> member n group q
  in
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
  List.concat
    (List.init code.Code.k (fun i ->
         let xa = List.nth xa i and za = List.nth za i and xb = List.nth xb i and zb = List.nth zb i in
         match gate with
         | "CX" ->
             [
               ("X̄ of the control", xa, product n [ xa; xb ]);
               ("Z̄ of the control", za, za);
               ("X̄ of the target", xb, xb);
               ("Z̄ of the target", zb, product n [ za; zb ]);
             ]
         | "XCX" ->
             [
               ("X̄ of the control", xa, xa);
               ("Z̄ of the control", za, product n [ za; xb ]);
               ("X̄ of the target", xb, xb);
               ("Z̄ of the target", zb, product n [ xa; zb ]);
             ]
         | _ ->
             [
               ("X̄ of the first block", xa, product n [ xa; zb ]);
               ("Z̄ of the first block", za, za);
               ("X̄ of the second block", xb, product n [ za; xb ]);
               ("Z̄ of the second block", zb, zb);
             ]))

let pairing (n0 : int) (phys : string) : S.rgate array =
  Array.of_list (List.concat (List.init n0 (fun i -> S.rgates2 phys i (n0 + i))))

(* The physical ops of a two-block gate realised as [r], in order, on a register of 2 n0 qubits
   (block A at 0..n0-1, B at n0..2n0-1): exactly what P2 emits (`Expand_states.expand_transversal`),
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
      let relabel_by (r : int array) =
        let was = Array.copy pos in
        Array.iteri (fun q _ -> pos.(r.(q)) <- was.(q)) r
      in
      let layer ops = List.map (fun (g, qs) -> (g, List.map (fun q -> (side * n0) + pos.(q)) qs)) ops in
      let at k j = (k * n0) + if k = side then pos.(j) else j in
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
  let direct =
    if gate = "XCX" then Error (what ^ ": no physical XCX layer")
    else
      certify_map ~n ~gens ~claims ~what (conjugate (pairing n0 (match gate with "CX" -> "CNOT" | g -> g)))
  in
  let via_h side e =
    match List.find_opt (fun (g : Code.tgate) -> g.Code.tname = "H") code.Code.tgates with
    | None -> Error (e ^ ", and the code declares no H̄ to realise it through CX")
    | Some h -> (
        match two_block_ops n0 gate (Via_h (side, h)) with
        | Error e2 -> Error (e ^ "; " ^ e2)
        | Ok ops -> (
            let layer = conjugate (Array.of_list (List.concat_map (op_gates 0) ops)) in
            match certify_map ~n ~gens ~claims ~what:(what ^ " as H̄, CX, H̄⁻¹") layer with
            | Ok () -> Ok (Via_h (side, h))
            | Error e2 -> Error (e ^ "; " ^ e2)))
  in
  match (direct, gate) with
  | Ok (), _ -> Ok Direct
  | Error e, "CZ" -> via_h 1 e
  | Error e, "XCX" -> via_h 0 e
  | Error e, _ -> Error e

(* The certificate of a declared single-block gate on [code]. *)
let certify_single (code : Code.block) (gate : string) : (realisation, string) result =
  match List.find_opt (fun (g : Code.tgate) -> g.Code.tname = gate) code.Code.tgates with
  | None -> Error (Printf.sprintf "code `%s` declares no transversal %s" code.Code.name gate)
  | Some g -> (
      let n = code.Code.n in
      let gens = List.map (row_of n 0) code.Code.stabs in
      let xs = List.map (row_of n 0) code.Code.log_x and zs = List.map (row_of n 0) code.Code.log_z in
      let claims =
        List.concat
          (List.init code.Code.k (fun i ->
               let x = List.nth xs i and z = List.nth zs i in
               match gate with
               | "H" -> [ ("X̄", x, z); ("Z̄", z, x) ]
               | "S" -> [ ("X̄", x, times_i n x z); ("Z̄", z, z) ]
               | _ -> [ ("X̄", x, negated (times_i n x z)); ("Z̄", z, z) ]))
      in
      match
        certify_map ~n ~gens ~claims
          ~what:(Printf.sprintf "the declared transversal %s of code `%s`" gate code.Code.name)
          (apply_tgate n 0 g)
      with
      | Ok () -> Ok (Declared g)
      | Error e -> Error e)

(* keyed by the code itself, not its name: two declarations of one name (one with gates, one
   without) are two codes *)
let memo : (Code.block * string, (realisation, string) result) Hashtbl.t = Hashtbl.create 8

(* For a block laid over logical rows of another code (the last section): the reduced basis of
   the group the checks of the cover (at 0) and of the data block (after it) generate, and the
   certified pairs of a cover, a data code, a letter and the rows. *)
let cover_groups : (Code.block * Code.block, (int * S.row) list) Hashtbl.t = Hashtbl.create 4

let cover_memo :
    (Code.block * Code.block * Code.pauli * int list, ((int * int) list, string) result) Hashtbl.t =
  Hashtbl.create 64

(* The same for a cover laid over the union of rows (the last section). *)
let union_memo :
    (Code.block * Code.block * Code.pauli * int list, ((int * int) list, string) result) Hashtbl.t =
  Hashtbl.create 16

let reset () =
  Hashtbl.reset memo;
  Hashtbl.reset cover_groups;
  Hashtbl.reset cover_memo;
  Hashtbl.reset union_memo

(* How [code] realises `transversal [gate]`, certified, or why it does not. *)
let realise (code : Code.block) (gate : string) : (realisation, string) result =
  let key = (code, gate) in
  match Hashtbl.find_opt memo key with
  | Some r -> r
  | None ->
      let r =
        if not (logicals_declared code) then
          Error
            (Printf.sprintf "code `%s` does not declare one X and one Z logical per logical qubit"
               code.Code.name)
        else if List.mem gate two_block then try certify_two code gate with Invalid_argument m -> Error m
        else if List.mem gate single_block then
          try certify_single code gate with Invalid_argument m -> Error m
        else Error (Printf.sprintf "no transversal gate `%s` (CX, CZ, XCX, H, S, Sdg)" gate)
      in
      Hashtbl.replace memo key r;
      r

(* Whether [code] admits `transversal [gate]`. *)
let admits (code : Code.block) (gate : string) : (unit, string) result =
  Result.map (fun _ -> ()) (realise code gate)

(* A block and a logical product of a block of another code

   `transversal CX F[e] X[G[b][j1]] ..` and `transversal CX Z[G[b][j1]] .. F[e]`
   (docs/design/COVER_ACCESS_PROPOSAL.md, A).  The cover F[e] is a block of a code with one logical
   qubit; the rows are distinct declared logical rows of one letter of one block of the other code.
   With s_0 < .. < s_(m-1) the support of the rows' product, the layer is one CNOT a pair: from
   cover qubit i onto data qubit s_i for an X product, from s_i onto cover qubit i for a Z product.
   A cover may be longer than the support: its qubits from m on are in no pair (rows of
   different weights then take blocks of one code).

   Certified as a two-block gate is, on the register cover (its qubits first) then data:
     T1  the cover's code has at least m qubits and one logical qubit; the rows are positive, of
         the one letter and distinct;
     T2  the layer maps every check of the two blocks into the group their checks generate;
     T3  it maps every declared logical row of the two blocks onto its image under the CX between
         the cover's logical qubit and every listed one, times an element of that group.
   A check or row that meets no qubit of a pair is its own image, so only the ones that do are
   conjugated. *)

(* The support of the product of the rows [labels] of letter [letter] of [data], increasing. *)
let product_support (data : Code.block) (letter : Code.pauli) (labels : int list) : (int list, string) result
    =
  let name = Code.pauli_pretty letter in
  let rows = match letter with Code.PX -> data.Code.log_x | Code.PZ -> data.Code.log_z | Code.PY -> [] in
  if letter = Code.PY then Error "a covered product has the letter X or Z"
  else if labels = [] then Error "a covered product names no logical row"
  else if List.length (List.sort_uniq compare labels) <> List.length labels then
    Error (Printf.sprintf "a covered product names a logical row of code `%s` twice" data.Code.name)
  else
    match List.find_opt (fun l -> l < 0 || l >= List.length rows) labels with
    | Some l -> Error (Printf.sprintf "code `%s` declares no logical %s row %d" data.Code.name name l)
    | None -> (
        match
          List.find_opt
            (fun l ->
              let o = List.nth rows l in
              o.Code.negative || Code.uniform_kind o <> Some letter)
            labels
        with
        | Some l ->
            Error
              (Printf.sprintf "logical %s row %d of code `%s` is not a positive product of %s alone" name l
                 data.Code.name name)
        | None ->
            let odd = Hashtbl.create 64 in
            List.iter
              (fun l ->
                List.iter
                  (fun q -> if Hashtbl.mem odd q then Hashtbl.remove odd q else Hashtbl.replace odd q ())
                  (Code.support (List.nth rows l)))
              labels;
            Ok (List.sort compare (Hashtbl.fold (fun q () acc -> q :: acc) odd [])))

let cover_group (cover : Code.block) (data : Code.block) =
  match Hashtbl.find_opt cover_groups (cover, data) with
  | Some g -> g
  | None ->
      let m = cover.Code.n in
      let n = m + data.Code.n in
      let g = basis n (List.map (row_of n 0) cover.Code.stabs @ List.map (row_of n m) data.Code.stabs) in
      Hashtbl.replace cover_groups (cover, data) g;
      g

(* [pairs]: with [None] covering qubit i meets the i-th qubit of the product's support; with
   [Some place] the qubit s of that support meets covering qubit [place s] (a cover laid over more
   than this product, below). *)
let certify_cover ?(place : (int -> int) option) (cover : Code.block) (data : Code.block)
    (letter : Code.pauli) (labels : int list) : ((int * int) list, string) result =
  let what =
    Printf.sprintf "transversal CX between a block of `%s` and logical %s rows of `%s`" cover.Code.name
      (Code.pauli_pretty letter) data.Code.name
  in
  if not (logicals_declared cover && logicals_declared data) then
    Error (what ^ ": a code does not declare one X and one Z logical per logical qubit")
  else if cover.Code.k <> 1 then
    Error (Printf.sprintf "%s: the covering code has %d logical qubits, not one" what cover.Code.k)
  else
    match product_support data letter labels with
    | Error e -> Error (what ^ ": " ^ e)
    | Ok support when List.length support > cover.Code.n ->
        Error
          (Printf.sprintf "%s: the product's support has %d qubits and the covering code %d" what
             (List.length support) cover.Code.n)
    | Ok support ->
        let m = cover.Code.n in
        let n = m + data.Code.n in
        let pairs =
          match place with
          | None -> List.mapi (fun i s -> (i, s)) support
          | Some place -> List.map (fun s -> (place s, s)) support
        in
        let gates =
          Array.of_list
            (List.concat_map
               (fun (i, s) ->
                 if letter = Code.PX then S.rgates2 "CNOT" i (m + s) else S.rgates2 "CNOT" (m + s) i)
               pairs)
        in
        let layer = conjugate gates in
        let group = cover_group cover data in
        let paired = Hashtbl.create m in
        List.iter (fun s -> Hashtbl.replace paired s ()) support;
        let meets (o : Code.oper) = List.exists (fun (q, _) -> Hashtbl.mem paired q) o.Code.sites in
        let maps image claimed =
          let q = S.copy_row image in
          match S.rowmul n q claimed with exception Invalid_argument _ -> false | () -> member n group q
        in
        let checks =
          List.map (row_of n 0) cover.Code.stabs
          @ List.filter_map (fun c -> if meets c then Some (row_of n m c) else None) data.Code.stabs
        in
        if List.exists (fun c -> not (member n group (layer c))) checks then
          Error (what ^ " does not preserve the checks")
        else begin
          let cx = row_of n 0 (List.hd cover.Code.log_x) and cz = row_of n 0 (List.hd cover.Code.log_z) in
          let row rows l = row_of n m (List.nth rows l) in
          let listed_x = List.map (row data.Code.log_x) labels
          and listed_z = List.map (row data.Code.log_z) labels in
          (* X product: the cover is the control.  Z product: the cover is the target. *)
          let cover_claims =
            if letter = Code.PX then
              [ ("X̄ of the cover", cx, product n (cx :: listed_x)); ("Z̄ of the cover", cz, cz) ]
            else [ ("X̄ of the cover", cx, cx); ("Z̄ of the cover", cz, product n (cz :: listed_z)) ]
          in
          (* CX from the cover (an X product): X̄_l is fixed, and Z̄_l -> Z̄_cover Z̄_l for a listed l.
             CX onto the cover (a Z product): Z̄_l is fixed, and X̄_l -> X̄_l X̄_cover for a listed l. *)
          let data_claims =
            List.concat
              (List.init data.Code.k (fun l ->
                   let listed = List.mem l labels in
                   let claim label (o : Code.oper) moved partner =
                     if not (meets o) then []
                     else
                       let r = row_of n m o in
                       [
                         ( Printf.sprintf "%s of logical %d" label l,
                           r,
                           if listed && moved then product n [ partner; r ] else r );
                       ]
                   in
                   claim "X̄" (List.nth data.Code.log_x l) (letter = Code.PZ) cx
                   @ claim "Z̄" (List.nth data.Code.log_z l) (letter = Code.PX) cz))
          in
          match
            List.find_opt (fun (_, r, claimed) -> not (maps (layer r) claimed)) (cover_claims @ data_claims)
          with
          | Some (label, _, _) -> Error (Printf.sprintf "%s does not act as claimed on %s" what label)
          | None -> Ok pairs
        end

(* The pairs (cover qubit, data qubit) of the layer of `transversal CX` between a block of [cover]
   and the product of the rows [labels] of letter [letter] of a block of [data], certified, or why
   the two codes do not admit it. *)
let realise_cover (cover : Code.block) (data : Code.block) (letter : Code.pauli) (labels : int list) :
    ((int * int) list, string) result =
  let key = (cover, data, letter, List.sort compare labels) in
  match Hashtbl.find_opt cover_memo key with
  | Some r -> r
  | None ->
      let r = try certify_cover cover data letter labels with Invalid_argument m -> Error m in
      Hashtbl.replace cover_memo key r;
      r

(* A block laid over the union of rows

   `transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j(v)]]`
   (docs/design/COVER_ACCESS_PROPOSAL.md, D).  With q_0 < q_1 < .. the union of the supports of the
   rows [labels], covering qubit i is paired with q_i whatever the masks, and the layer of a
   selection is the pairs whose data qubit an odd number of the selected rows hold.

   Certified row by row: each row alone, through its own pairs of that pairing, passes T1 to T3.
   Every selection then does.  The layer of a selection is the product of its rows' layers, a pair
   two of them share cancelling; the image of a check or of a logical row under it is its image
   under each in turn, and the claimed images multiply the same way: the CX from the cover onto a
   product of rows is the product of the CXs onto each. *)

(* The union of the supports of the rows [labels] of letter [letter] of [data], increasing. *)
let union_support (data : Code.block) (letter : Code.pauli) (labels : int list) : (int list, string) result =
  let rec all acc = function
    | [] -> Ok (List.sort_uniq compare acc)
    | l :: rest -> (
        match product_support data letter [ l ] with Ok s -> all (s @ acc) rest | Error e -> Error e)
  in
  if List.length (List.sort_uniq compare labels) <> List.length labels then
    Error (Printf.sprintf "a covered family names a logical row of code `%s` twice" data.Code.name)
  else if labels = [] then Error "a covered family has no member"
  else all [] labels

(* The pairs (cover qubit, data qubit) of a block of [cover] laid over the union of the rows
   [labels] of letter X of a block of [data], every row certified through its pairs, or why not. *)
let realise_cover_union (cover : Code.block) (data : Code.block) (letter : Code.pauli) (labels : int list) :
    ((int * int) list, string) result =
  let key = (cover, data, letter, List.sort compare labels) in
  match Hashtbl.find_opt union_memo key with
  | Some r -> r
  | None ->
      let r =
        if letter <> Code.PX then Error "a block is laid over a family of X rows"
        else
          match union_support data letter labels with
          | Error e -> Error e
          | Ok union when List.length union > cover.Code.n ->
              Error
                (Printf.sprintf "the union of the family's rows has %d qubits and the covering code `%s` %d"
                   (List.length union) cover.Code.name cover.Code.n)
          | Ok union ->
              let position = Hashtbl.create (List.length union) in
              List.iteri (fun i q -> Hashtbl.replace position q i) union;
              let place q = Hashtbl.find position q in
              let rec rows = function
                | [] -> Ok (List.mapi (fun i q -> (i, q)) union)
                | l :: rest -> (
                    match
                      try certify_cover ~place cover data letter [ l ] with Invalid_argument m -> Error m
                    with
                    | Ok _ -> rows rest
                    | Error e -> Error (Printf.sprintf "row %d: %s" l e))
              in
              rows labels
      in
      Hashtbl.replace union_memo key r;
      r

(* The weight of the heaviest logical row of [letter] of [code], when every such row is a positive
   product of that letter alone (the rows a block can be laid over); None otherwise. *)
let heaviest_row (code : Code.block) (letter : Code.pauli) : int option =
  let rows = match letter with Code.PX -> code.Code.log_x | Code.PZ -> code.Code.log_z | Code.PY -> [] in
  if
    rows = []
    || List.exists (fun (o : Code.oper) -> o.Code.negative || Code.uniform_kind o <> Some letter) rows
  then None
  else Some (List.fold_left (fun m (o : Code.oper) -> max m (List.length o.Code.sites)) 0 rows)

(* The repetition code on a chain of [m] qubits whose links carry the letter other than [letter]:
   the cover of a product of [letter] rows.  Its logical operator of [letter] is the whole chain
   and the other one its first qubit; on a CSS code with positive rows it passes [certify_cover]
   for every product of that length (a check of the other letter meets the product's support
   evenly, and an even string on a chain is a product of its links). *)
let chain_cover (letter : Code.pauli) (m : int) : Code.block =
  let link = match letter with Code.PX -> Code.PZ | _ -> Code.PX in
  let whole = Code.uniform letter (List.init m Fun.id) and first = Code.uniform link [ 0 ] in
  {
    Code.name = Printf.sprintf "Chain%d%s" m (Code.pauli_pretty link);
    n = m;
    k = 1;
    d = m;
    stabs = List.init (m - 1) (fun i -> Code.uniform link [ i; i + 1 ]);
    log_x = [ (if letter = Code.PX then whole else first) ];
    log_z = [ (if letter = Code.PX then first else whole) ];
    phases = [];
    tgates = [];
  }
