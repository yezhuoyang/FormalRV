(* Lattice surgery between two planar surface-code patches: the seam strip (docs/design/STIM_LER_EXPORT.md,
   "Lattice surgery").

   A product L̄_A L̄_B of same-letter logicals (L = Z or X) of two blocks of one planar code is measured
   through a strip of w new qubits laid between the blocks.  Everything is read from the declaration: w is
   the code's face width (Code.face_width, one w x w patch) and the strip runs along L̄
   (Code.logical_direction).  With L̄ along rows, A's last row faces the strip from above and B's first row
   from below; along columns the same with rows and columns exchanged.  Along each interface the faces
   alternate:
   - where the block declares a weight-2 check of the other letter on its boundary line, that check is
     deformed: it takes the other letter on the two strip qubits beside it;
   - between those, a new check of letter L covers the block's two boundary qubits and the two strip qubits
     beside them; at the two ends one of each, kept only when the alternation makes the end face letter L.
   The strip is prepared in the other letter's eigenbasis (|+> for a Z product), so the deformed checks keep
   their values.  The new checks are random; their product with the blocks' L checks is the product, which
   every merged round therefore measures.  The split reads the strip in the other letter's basis.  With the
   last round's deformed checks those outcomes are checked, and their parity along one line of the strip is
   the byproduct: the joint logical Ō_A Ō_B of the other letter is conserved only together with the other
   letter on that line, so L̄_A is applied in the frame on its parity.

   [certify] checks, over the merged index space (A's data, B's data, the strip): every two rows commute;
   the product rows multiply to L̄_A L̄_B; the rows measure nothing else on the data: the merged group's
   elements without strip support lie in the span of the blocks' checks and the product, and contain the
   product (the blocks' boundary checks of the other letter are in it only deformed, until the split's
   readout restores them); the joint logical of the other letter, with the byproduct line, commutes with
   every row.

   Entry points: [build], [certify]. *)

module SA = Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

type t = {
  code : Code.block;
  w : int;                            (* face width: n = w * w data qubits a block *)
  letter : Code.pauli;                (* L: the product's letter *)
  rows : Code.oper array;             (* A's checks, B's checks (deformed where they meet the strip), new checks *)
  owner : (int * int) option array;   (* a block's row: (block 0 or 1, declared check index); None: a new check *)
  product : int list;                 (* rows whose outcomes multiply to L̄_A L̄_B: A's and new ones, never B's *)
  byproduct : int list;               (* strip qubits whose readout parity applies L̄_A in the frame *)
  coords : int -> int * int;          (* merged index -> (across, along): A 0..w-1, strip w, B w+1..2w *)
}

let other = function Code.PX -> Code.PZ | Code.PZ -> Code.PX | Code.PY -> refuse "a Y product has no seam strip"

(* merged index space: A's data [0, n), B's data [n, 2n), strip [2n, 2n + w) *)
let nq t = (2 * t.code.Code.n) + t.w
let strip t j = (2 * t.code.Code.n) + j

let build (code : Code.block) (letter : Code.pauli) : t =
  let n = code.Code.n in
  let w = match Code.face_width n code.Code.stabs with
    | Some w when w * w = n -> w
    | _ -> refuse "code `%s` is not one planar patch of faces" code.Code.name in
  if code.Code.k <> 1 then refuse "code `%s` carries %d logicals; the seam strip is for one" code.Code.name code.Code.k;
  let dir = match Code.logical_direction code ~w letter with
    | Some d -> d
    | None -> refuse "code `%s`: its %s logical runs in no single direction" code.Code.name (Code.pauli_pretty letter) in
  let o = other letter in
  (* (across, along) of a block-local qubit, and back *)
  let uv q = let r = q / w and c = q mod w in if dir = `Row then (r, c) else (c, r) in
  let q_of u v = if dir = `Row then (u * w) + v else (v * w) + u in
  let stabs = Array.of_list code.Code.stabs in
  let ns = Array.length stabs in
  (* along one block's boundary line u0: b -> the declared weight-2 check of the other letter on {b-1, b} *)
  let boundary u0 =
    let t = Hashtbl.create 16 in
    Array.iteri (fun i (h : Code.oper) ->
      if Code.uniform_kind h = Some o && List.length h.Code.sites = 2
         && List.for_all (fun (q, _) -> fst (uv q) = u0) h.Code.sites then begin
        match List.sort compare (List.map (fun (q, _) -> snd (uv q)) h.Code.sites) with
        | [ a; b ] when b = a + 1 -> Hashtbl.replace t b i
        | _ -> refuse "code `%s`: boundary check %d is not two neighbours" code.Code.name i
      end) stabs;
    t in
  (* the faces of one interface: b in [0, w] with its letter; the inner ones alternate *)
  let interface (deformed : (int, int) Hashtbl.t) =
    let inner b = if Hashtbl.mem deformed b then o else letter in
    for b = 1 to w - 2 do
      if inner b = inner (b + 1) then refuse "code `%s`: the faces along a boundary do not alternate" code.Code.name
    done;
    List.init (w + 1) (fun b ->
      if b >= 1 && b <= w - 1 then (b, inner b)
      else (b, other (inner (if b = 0 then 1 else w - 1)))) in
  let along_pair b = List.filter (fun v -> v >= 0 && v < w) [ b - 1; b ] in
  let da = boundary (w - 1) and db = boundary 0 in
  let ia = interface da and ib = interface db in
  let strip_q j = (2 * n) + j in
  let deform_with block_off (deformed : (int, int) Hashtbl.t) =
    let extra = Hashtbl.create 16 in
    Hashtbl.iter (fun b i -> Hashtbl.replace extra i (List.map (fun v -> (strip_q v, o)) (along_pair b))) deformed;
    Array.to_list (Array.mapi (fun i (h : Code.oper) ->
      { h with Code.sites = List.map (fun (q, p) -> (q + block_off, p)) h.Code.sites
                            @ Option.value ~default:[] (Hashtbl.find_opt extra i) }) stabs) in
  let a_rows = deform_with 0 da and b_rows = deform_with n db in
  let new_rows =
    List.filter_map (fun (b, l) -> if l <> letter then None else
      Some { Code.negative = false
           ; sites = List.map (fun v -> (q_of (w - 1) v, letter)) (along_pair b)
                     @ List.map (fun v -> (strip_q v, letter)) (along_pair b) }) ia
    @ List.filter_map (fun (b, l) -> if l <> letter then None else
      Some { Code.negative = false
           ; sites = List.map (fun v -> (strip_q v, letter)) (along_pair b)
                     @ List.map (fun v -> (n + q_of 0 v, letter)) (along_pair b) }) ib in
  let rows = Array.of_list (a_rows @ b_rows @ new_rows) in
  let owner = Array.init (Array.length rows) (fun i ->
      if i < ns then Some (0, i) else if i < 2 * ns then Some (1, i - ns) else None) in
  let nq = (2 * n) + w in
  let supp (h : Code.oper) = List.map fst h.Code.sites in
  (* the product: rows of letter L whose supports add up to L̄_A L̄_B *)
  let logical (l : Code.pauli) = match Code.logical_support code l 0 with
    | [] -> refuse "code `%s` declares no %s logical" code.Code.name (Code.pauli_pretty l)
    | s -> s in
  let target = logical letter @ List.map (fun q -> q + n) (logical letter) in
  (* A's checks and the new ones: B's own rows stay out of the product, so it never reads them *)
  let cands = List.filter (fun i -> Code.uniform_kind rows.(i) = Some letter && not (i >= ns && i < 2 * ns))
      (List.init (Array.length rows) Fun.id) in
  let nc = List.length cands in
  let cand = Array.of_list cands in
  let eq = Array.init nq (fun _ -> SA.bv nc) in
  Array.iteri (fun k i -> List.iter (fun q -> SA.flip eq.(q) k) (supp rows.(i))) cand;
  let product = match (SA.solver nc (Array.to_list eq)).SA.solve target with
    | Some x -> List.map (fun k -> cand.(k)) (SA.ones nc x)
    | None -> refuse "code `%s`: the strip's checks do not measure the product" code.Code.name in
  (* the byproduct line: strip qubits S with Ō_A Ō_B (other letter on S) commuting with every L row *)
  let joint = logical o @ List.map (fun q -> q + n) (logical o) in
  let lrows = List.filter (fun i -> Code.uniform_kind rows.(i) = Some letter) (List.init (Array.length rows) Fun.id) in
  let strip_bits i = let b = SA.bv w in
    List.iter (fun q -> if q >= 2 * n then SA.flip b (q - (2 * n))) (supp rows.(i)); b in
  let rhs = List.filter_map (fun (t, i) ->
      if List.length (List.filter (fun q -> List.mem q joint) (supp rows.(i))) land 1 = 1 then Some t else None)
      (List.mapi (fun t i -> (t, i)) lrows) in
  let byproduct = match (SA.solver w (List.map strip_bits lrows)).SA.solve rhs with
    | Some x -> SA.ones w x
    | None -> refuse "code `%s`: no line of the strip conserves the joint %s logical" code.Code.name (Code.pauli_pretty o) in
  let coords i =
    if i < n then uv i
    else if i < 2 * n then (let u, v = uv (i - n) in (u + w + 1, v))
    else (w, i - (2 * n)) in
  { code; w; letter; rows; owner; product; byproduct; coords }

(* The checks of [build], independently: commutation, the product, exactness, the byproduct. *)
let certify (t : t) : unit =
  let n = t.code.Code.n and nq = nq t in
  let ps = Array.map (SA.of_oper nq) t.rows in
  Array.iteri (fun i p -> for j = i + 1 to Array.length ps - 1 do
      if not (SA.commute p ps.(j)) then refuse "rows %d and %d anticommute" i j done) ps;
  let lift off (h : Code.oper) = { h with Code.sites = List.map (fun (q, p) -> (q + off, p)) h.Code.sites } in
  let logical l off = SA.of_oper nq (lift off (List.hd (if l = Code.PX then t.code.Code.log_x else t.code.Code.log_z))) in
  let target = logical t.letter 0 in
  SA.mul_into target (logical t.letter n);
  let prod = SA.mk nq in
  List.iter (fun i -> SA.mul_into prod ps.(i)) t.product;
  if not (Bytes.equal prod.SA.x target.SA.x && Bytes.equal prod.SA.z target.SA.z) then
    refuse "the product rows do not multiply to the product";
  (* exactness: the merged group without strip support lies in the blocks' checks and the product, and holds
     the product *)
  let strip_cols = List.concat_map (fun j -> [ (2 * n) + j; nq + (2 * n) + j ]) (List.init t.w Fun.id) in
  let merged = SA.eliminate_on (Array.to_list (Array.map (SA.row_bits nq) ps)) strip_cols in
  let expected = List.map (fun h -> SA.row_bits nq (SA.of_oper nq (lift 0 h))) t.code.Code.stabs
                 @ List.map (fun h -> SA.row_bits nq (SA.of_oper nq (lift n h))) t.code.Code.stabs
                 @ [ SA.row_bits nq target ] in
  let r_m = SA.rank merged (2 * nq) and r_e = SA.rank expected (2 * nq) and r_u = SA.rank (merged @ expected) (2 * nq) in
  if r_u <> r_e then
    refuse "the strip measures more than the product (ranks: merged %d, expected %d, both %d)" r_m r_e r_u;
  if SA.rank (SA.row_bits nq target :: merged) (2 * nq) <> r_m then refuse "the merged rounds do not measure the product";
  (* the byproduct: the joint logical of the other letter with the strip line commutes with every row *)
  let o = other t.letter in
  let joint = logical o 0 in
  SA.mul_into joint (logical o n);
  List.iter (fun j -> SA.add_letter joint (strip t j) o) t.byproduct;
  Array.iteri (fun i p -> if not (SA.commute p joint) then refuse "the conserved joint logical anticommutes with row %d" i) ps
