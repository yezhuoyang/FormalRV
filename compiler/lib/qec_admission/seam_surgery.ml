(* Lattice surgery between planar surface-code patches: the seam strip (docs/design/STIM_LER_EXPORT.md,
   "Lattice surgery").

   A product L̄_A L̄_B of logicals of letter L (Z or X) of two blocks of planar codes, or L̄_A alone, is
   measured through a strip of w new qubits laid along the logicals.  Everything is read from the
   declarations: w is the codes' face width (Code.face_width, one w x w patch each) and each block's strip
   side runs along its logical of letter L (Code.logical_direction): A's last line faces the strip, B's
   first line faces it from the other side.  B may be a block of another code of the same width, the
   Hadamard view of A's for a mixed product (every letter exchanged: B's logical of the other letter
   becomes one of letter L, along its columns); the two interfaces alternate oppositely, as one merged
   patch's faces do, so B is attached mirrored along the strip when its boundary checks sit at A's
   positions.  Along each interface the faces alternate:
   - where the block declares a weight-2 check of the other letter on its boundary line, that check is
     deformed: it takes the other letter on the two strip qubits beside it;
   - between those, a new check of letter L covers the block's two boundary qubits and the two strip qubits
     beside them; at the two ends one of each, kept only when the alternation makes the end face letter L.
   With one block the strip's far side is letter L on the strip alone: on each pair the deformed checks
   take, and on the qubits no pair covers.
   The strip is prepared in the other letter's eigenbasis (|+> for a Z product), so the deformed checks keep
   their values; the new checks are random, and with A's checks of letter L they multiply to the product,
   which every merged round therefore measures.  The split reads the strip in the other letter's basis: with
   the last round's deformed checks those outcomes are checked, and for two blocks their parity along one line
   of the strip is the byproduct: the joint logical Ō_A Ō_B of the other letter is conserved only together
   with the other letter on that line, so L̄_A is applied in the frame on its parity.

   [certify] checks, over the merged index space (A's data, B's data, the strip): every two rows commute;
   the product rows multiply to the product; the rows measure nothing else on the data: the merged group's
   elements without strip support lie in the span of the blocks' checks and the product, and contain the
   product (the blocks' boundary checks of the other letter are in it only deformed, until the split's
   readout restores them); for two blocks, the joint logical of the other letter with the byproduct line
   commutes with every row.

   Entry points: [build], [certify], [hadamard]. *)

module SA = Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

type t = {
  code : Code.block;                  (* A's code *)
  code_b : Code.block option;         (* B's code; None: one block *)
  w : int;                            (* face width: n = w * w data qubits a block *)
  letter : Code.pauli;                (* L: the product's letter *)
  rows : Code.oper array;             (* A's checks, B's checks (deformed where they meet the strip), new checks *)
  owner : (int * int) option array;   (* a block's row: (block 0 or 1, declared check index); None: a new check *)
  product : int list;                 (* rows whose outcomes multiply to the product: A's and new ones, never B's *)
  byproduct : int list;               (* strip qubits whose readout parity applies L̄_A in the frame (two blocks) *)
  coords : int -> int * int;          (* merged index -> (across, along): A 0..w-1, strip w, B w+1..2w *)
}

let other = function Code.PX -> Code.PZ | Code.PZ -> Code.PX | Code.PY -> refuse "a Y product has no seam strip"

let swap = function Code.PX -> Code.PZ | Code.PZ -> Code.PX | p -> p

(* A code with every letter exchanged: the code of its blocks after H on every qubit. *)
let hadamard (c : Code.block) : Code.block =
  let sw (o : Code.oper) = { o with Code.sites = List.map (fun (q, p) -> (q, swap p)) o.Code.sites } in
  { c with Code.name = c.Code.name ^ "_H"; stabs = List.map sw c.Code.stabs
         ; log_x = List.map sw c.Code.log_z; log_z = List.map sw c.Code.log_x; phases = []; tgates = [] }

let blocks t = if t.code_b = None then 1 else 2

(* merged index space: A's data [0, n), B's data [n, 2n) when there is a B, then the strip *)
let strip_base t = blocks t * t.code.Code.n
let nq t = strip_base t + t.w
let strip t j = strip_base t + j

(* a planar block's geometry for the letter's logical: width, (across, along) of a local qubit and back *)
let geometry (code : Code.block) (letter : Code.pauli) =
  let n = code.Code.n in
  let w = match Code.face_width n code.Code.stabs with
    | Some w when w * w = n -> w
    | _ -> refuse "code `%s` is not one planar patch of faces" code.Code.name in
  if code.Code.k <> 1 then refuse "code `%s` carries %d logicals; the seam strip is for one" code.Code.name code.Code.k;
  let dir = match Code.logical_direction code ~w letter with
    | Some d -> d
    | None -> refuse "code `%s`: its %s logical runs in no single direction" code.Code.name (Code.pauli_pretty letter) in
  let uv q = let r = q / w and c = q mod w in if dir = `Row then (r, c) else (c, r) in
  let q_of u v = if dir = `Row then (u * w) + v else (v * w) + u in
  (w, uv, q_of)

let build ?(b : Code.block option) (code : Code.block) (letter : Code.pauli) : t =
  let n = code.Code.n in
  let o = other letter in
  let w, uv_a, q_a = geometry code letter in
  let geo_b = Option.map (fun cb ->
      if cb.Code.n <> n then refuse "codes `%s` and `%s` differ in size" code.Code.name cb.Code.name;
      let wb, uv, q = geometry cb letter in
      if wb <> w then refuse "codes `%s` and `%s` differ in width" code.Code.name cb.Code.name;
      (cb, uv, q)) b in
  let nblocks = if b = None then 1 else 2 in
  let sb = nblocks * n in
  let strip_q j = sb + j in
  (* along one block's boundary line u0: b -> the declared weight-2 check of the other letter on {b-1, b} *)
  let boundary (c : Code.block) uv u0 =
    let t = Hashtbl.create 16 in
    List.iteri (fun i (h : Code.oper) ->
      if Code.uniform_kind h = Some o && List.length h.Code.sites = 2
         && List.for_all (fun (q, _) -> fst (uv q) = u0) h.Code.sites then begin
        match List.sort compare (List.map (fun (q, _) -> snd (uv q)) h.Code.sites) with
        | [ a; bb ] when bb = a + 1 -> Hashtbl.replace t bb i
        | _ -> refuse "code `%s`: boundary check %d is not two neighbours" c.Code.name i
      end) c.Code.stabs;
    t in
  (* the faces of one interface: b in [0, w] with its letter; the inner ones alternate *)
  let interface (c : Code.block) (deformed : (int, int) Hashtbl.t) =
    let inner bb = if Hashtbl.mem deformed bb then o else letter in
    for bb = 1 to w - 2 do
      if inner bb = inner (bb + 1) then refuse "code `%s`: the faces along a boundary do not alternate" c.Code.name
    done;
    List.init (w + 1) (fun bb ->
      if bb >= 1 && bb <= w - 1 then (bb, inner bb)
      else (bb, other (inner (if bb = 0 then 1 else w - 1)))) in
  let along_pair bb = List.filter (fun v -> v >= 0 && v < w) [ bb - 1; bb ] in
  let deform_with (c : Code.block) off (deformed : (int, int) Hashtbl.t) =
    let extra = Hashtbl.create 16 in
    Hashtbl.iter (fun bb i -> Hashtbl.replace extra i (List.map (fun v -> (strip_q v, o)) (along_pair bb))) deformed;
    List.mapi (fun i (h : Code.oper) ->
      { h with Code.sites = List.map (fun (q, p) -> (q + off, p)) h.Code.sites
                            @ Option.value ~default:[] (Hashtbl.find_opt extra i) }) c.Code.stabs in
  let da = boundary code uv_a (w - 1) in
  (* the two interfaces alternate oppositely, as one merged patch's faces do: when B's boundary checks sit at
     A's positions along the strip, B is attached mirrored (v -> w - 1 - v; positions are bookkeeping, not
     movement) *)
  let geo_b = Option.map (fun (cb, uv, q) ->
      let parity t = Hashtbl.fold (fun bb _ acc -> bb land 1 :: acc) t [] |> List.sort_uniq compare in
      if parity (boundary cb uv 0) = parity da && Hashtbl.length da > 0 then
        (cb, (fun x -> let u, v = uv x in (u, w - 1 - v)), (fun u v -> q u (w - 1 - v)))
      else (cb, uv, q)) geo_b in
  let a_rows = deform_with code 0 da in
  let near = List.filter_map (fun (bb, l) -> if l <> letter then None else
      Some { Code.negative = false
           ; sites = List.map (fun v -> (q_a (w - 1) v, letter)) (along_pair bb)
                     @ List.map (fun v -> (strip_q v, letter)) (along_pair bb) }) (interface code da) in
  let b_rows, far = match geo_b with
    | Some (cb, uv_b, q_b) ->
        let db = boundary cb uv_b 0 in
        ( deform_with cb n db,
          List.filter_map (fun (bb, l) -> if l <> letter then None else
            Some { Code.negative = false
                 ; sites = List.map (fun v -> (strip_q v, letter)) (along_pair bb)
                           @ List.map (fun v -> (n + q_b 0 v, letter)) (along_pair bb) }) (interface cb db) )
    | None ->
        (* the far side: letter L on each pair the deformed checks take, and on each qubit no pair covers *)
        let pairs = Hashtbl.fold (fun bb _ acc -> along_pair bb :: acc) da [] in
        let covered = List.concat pairs in
        ( [],
          List.map (fun vs -> { Code.negative = false; sites = List.map (fun v -> (strip_q v, letter)) vs })
            (List.sort compare pairs @ List.filter_map (fun v -> if List.mem v covered then None else Some [ v ])
                                         (List.init w Fun.id)) ) in
  let rows = Array.of_list (a_rows @ b_rows @ near @ far) in
  let ns = List.length code.Code.stabs and nsb = List.length b_rows in
  let owner = Array.init (Array.length rows) (fun i ->
      if i < ns then Some (0, i) else if i < ns + nsb then Some (1, i - ns) else None) in
  let nq = sb + w in
  let supp (h : Code.oper) = List.map fst h.Code.sites in
  let logical (c : Code.block) (l : Code.pauli) = match Code.logical_support c l 0 with
    | [] -> refuse "code `%s` declares no %s logical" c.Code.name (Code.pauli_pretty l)
    | s -> s in
  let target = logical code letter
               @ (match geo_b with Some (cb, _, _) -> List.map (fun q -> q + n) (logical cb letter) | None -> []) in
  (* A's checks and the new ones: B's own rows stay out of the product, so it never reads them *)
  let cands = List.filter (fun i -> Code.uniform_kind rows.(i) = Some letter && not (i >= ns && i < ns + nsb))
      (List.init (Array.length rows) Fun.id) in
  let nc = List.length cands in
  let cand = Array.of_list cands in
  let eq = Array.init nq (fun _ -> SA.bv nc) in
  Array.iteri (fun k i -> List.iter (fun q -> SA.flip eq.(q) k) (supp rows.(i))) cand;
  let product = match (SA.solver nc (Array.to_list eq)).SA.solve target with
    | Some x -> List.map (fun k -> cand.(k)) (SA.ones nc x)
    | None -> refuse "code `%s`: the strip's checks do not measure the product" code.Code.name in
  (* two blocks: the byproduct line, strip qubits S with Ō_A Ō_B (other letter on S) commuting with every L row *)
  let byproduct = match geo_b with
    | None -> []
    | Some (cb, _, _) ->
        let joint = logical code o @ List.map (fun q -> q + n) (logical cb o) in
        let lrows = List.filter (fun i -> Code.uniform_kind rows.(i) = Some letter) (List.init (Array.length rows) Fun.id) in
        let strip_bits i = let bits = SA.bv w in
          List.iter (fun q -> if q >= sb then SA.flip bits (q - sb)) (supp rows.(i)); bits in
        let rhs = List.filter_map (fun (t, i) ->
            if List.length (List.filter (fun q -> List.mem q joint) (supp rows.(i))) land 1 = 1 then Some t else None)
            (List.mapi (fun t i -> (t, i)) lrows) in
        (match (SA.solver w (List.map strip_bits lrows)).SA.solve rhs with
         | Some x -> SA.ones w x
         | None -> refuse "code `%s`: no line of the strip conserves the joint %s logical" code.Code.name (Code.pauli_pretty o)) in
  let coords i =
    if i < n then uv_a i
    else if i < sb then (match geo_b with
        | Some (_, uv_b, _) -> let u, v = uv_b (i - n) in (u + w + 1, v)
        | None -> (0, 0))
    else (w, i - sb) in
  { code; code_b = b; w; letter; rows; owner; product; byproduct; coords }

(* The checks of [build], independently: commutation, the product, exactness, the byproduct. *)
let certify (t : t) : unit =
  let n = t.code.Code.n and nq = nq t and sb = strip_base t in
  let ps = Array.map (SA.of_oper nq) t.rows in
  Array.iteri (fun i p -> for j = i + 1 to Array.length ps - 1 do
      if not (SA.commute p ps.(j)) then refuse "rows %d and %d anticommute" i j done) ps;
  let lift off (h : Code.oper) = { h with Code.sites = List.map (fun (q, p) -> (q + off, p)) h.Code.sites } in
  let logical (c : Code.block) l off = SA.of_oper nq (lift off (List.hd (if l = Code.PX then c.Code.log_x else c.Code.log_z))) in
  let target = logical t.code t.letter 0 in
  (match t.code_b with Some cb -> SA.mul_into target (logical cb t.letter n) | None -> ());
  let prod = SA.mk nq in
  List.iter (fun i -> SA.mul_into prod ps.(i)) t.product;
  if not (Bytes.equal prod.SA.x target.SA.x && Bytes.equal prod.SA.z target.SA.z) then
    refuse "the product rows do not multiply to the product";
  (* exactness: the merged group without strip support lies in the blocks' checks and the product, and holds
     the product *)
  let strip_cols = List.concat_map (fun j -> [ sb + j; nq + sb + j ]) (List.init t.w Fun.id) in
  let merged = SA.eliminate_on (Array.to_list (Array.map (SA.row_bits nq) ps)) strip_cols in
  let expected = List.map (fun h -> SA.row_bits nq (SA.of_oper nq (lift 0 h))) t.code.Code.stabs
                 @ (match t.code_b with
                    | Some cb -> List.map (fun h -> SA.row_bits nq (SA.of_oper nq (lift n h))) cb.Code.stabs
                    | None -> [])
                 @ [ SA.row_bits nq target ] in
  let r_m = SA.rank merged (2 * nq) and r_e = SA.rank expected (2 * nq) and r_u = SA.rank (merged @ expected) (2 * nq) in
  if r_u <> r_e then
    refuse "the strip measures more than the product (ranks: merged %d, expected %d, both %d)" r_m r_e r_u;
  if SA.rank (SA.row_bits nq target :: merged) (2 * nq) <> r_m then refuse "the merged rounds do not measure the product";
  (* two blocks: the joint logical of the other letter with the strip line commutes with every row *)
  match t.code_b with
  | None -> ()
  | Some cb ->
      let o = other t.letter in
      let joint = logical t.code o 0 in
      SA.mul_into joint (logical cb o n);
      List.iter (fun j -> SA.add_letter joint (strip t j) o) t.byproduct;
      Array.iteri (fun i p -> if not (SA.commute p joint) then refuse "the conserved joint logical anticommutes with row %d" i) ps
