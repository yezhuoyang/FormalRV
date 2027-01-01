(* Lattice surgery between planar surface-code patches: the seam strip and the bus
   (docs/design/STIM_LER_EXPORT.md, "Lattice surgery").

   The strip.  A product L̄_A L̄_B of logicals of letter L (Z or X) of two blocks of planar codes, or L̄_A
   alone, is measured through a strip of w new qubits laid along the logicals.  Everything is read from the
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
   with the other letter on that line, so L̄_B is applied in the frame on its parity.

   The bus, for a product of any number of blocks.  A strip along several blocks would measure the products
   of neighbouring blocks as well; the bus is a patch of new qubits w rows deep along all of them, its outer
   edges of letter L (an L string ends there), so the blocks' logicals meet only through the bus and only
   their product is a check.  Each block faces the bus with the line of its declared logical of letter L (a
   boundary line; then the product reads no block's own checks), in a segment of its own: g columns of gap,
   then the block's w columns; g more columns follow the last block.  The bus is indexed column by column
   (qubit (r, c) at c * depth + r), so each segment is one range.  The faces are a checkerboard over the bus
   and the blocks' facing lines, aligned with the first block's boundary checks (a block whose checks sit at
   the other parity is attached mirrored; the width is odd and a segment even, so every segment is laid out
   alike):
   - along a block, the faces are its interface as on the strip: its weight-2 boundary checks deformed by
     the other letter on the bus qubits beside them, new faces of letter L between them and at its end where
     the alternation makes the end face L;
   - elsewhere a face of letter L is kept on whatever bus qubits it covers (the edges of letter L), and one
     of the other letter only when it covers four;
   - a block the product does not read (a fan member whose mask is 0) leaves its columns' near edge of
     letter L, the bus's own.
   Every bus qubit then lies on an even number of faces of letter L, so all of them multiply to the
   product of the read blocks' logicals.  The bus is prepared and read like the strip.  The byproduct of
   block b is the parity of a line from the first block's segment to b's: a riser in each of the two
   segments (one shape a block, solved here) joined along row [run_row] of the segments between; L̄_b is
   applied on it.  The bus's rows are laddered with the last two sites diagonal, so a hook advances an
   error string along neither axis (strings of letter L run both along the bus and across it); the
   blocks' own rows keep the hook-safe order.

   [part] says which round unit a row belongs to: a block's own checks, its faces with the strip or bus, a
   bus segment's faces, the faces past the last segment, or the near edge along a block not read.

   [certify] checks, over the merged index space (the blocks' data, then the strip or bus): every two rows
   commute; the product rows multiply to the product; the rows measure nothing else on the data: the merged
   group's elements without ancilla support lie in the span of the read blocks' checks and the product, and
   contain the product (a block's boundary checks of the other letter are in it only deformed, until the
   split's readout restores them); the merged code keeps exactly the read blocks' logicals but one (no
   logical lives on the ancilla); each byproduct line, with the joint logical of the other letter of the
   first block and its own, commutes with every row.

   Entry points: [build], [bus], [certify], [hadamard]. *)

module SA = Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

type part =
  | Own of int (* block b's declared checks, deformed where they meet the ancilla *)
  | Face of int (* the new checks between block b and the ancilla *)
  | Edge of int (* bus: the near edge along block b when the product does not read it *)
  | Seg of int (* bus: the faces whose right column lies in segment s *)
  | Tail (* bus: the faces past the last segment *)

type bus = {
  depth : int; (* rows *)
  gap : int; (* columns before each block's, and after the last *)
  segs : int; (* one a block *)
  run_row : int; (* the row along which the byproduct lines cross segments *)
  riser : int list array; (* a read block's riser: ancilla indices less its segment's first *)
}

type t = {
  codes : Code.block array; (* each block's code: in a mixed product, the Hadamard view *)
  coupled : bool array; (* the blocks the product reads (every one, on a strip) *)
  w : int; (* face width: n = w * w data qubits a block *)
  letter : Code.pauli; (* L: the product's letter *)
  rows : Code.oper array; (* sites in ladder order *)
  part : part array;
  product : int list; (* rows whose outcomes multiply to the product *)
  byproduct : (int * int list) list;
      (* (b, S): Ō_0 Ō_b with the other letter on ancilla S is conserved;
                                         L̄_b goes in the frame on the parity of S *)
  coords : int -> int * int; (* merged index -> (across, along) *)
  bus : bus option;
}

let other = function
  | Code.PX -> Code.PZ
  | Code.PZ -> Code.PX
  | Code.PY -> refuse "a Y product has no seam strip"

let swap = function Code.PX -> Code.PZ | Code.PZ -> Code.PX | p -> p

(* A code with every letter exchanged: the code of its blocks after H on every qubit. *)
let hadamard (c : Code.block) : Code.block =
  let sw (o : Code.oper) = { o with Code.sites = List.map (fun (q, p) -> (q, swap p)) o.Code.sites } in
  {
    c with
    Code.name = c.Code.name ^ "_H";
    stabs = List.map sw c.Code.stabs;
    log_x = List.map sw c.Code.log_z;
    log_z = List.map sw c.Code.log_x;
    phases = [];
    tgates = [];
  }

let blocks t = Array.length t.codes

(* merged index space: the blocks' data, block b at [b n, (b + 1) n), then the strip or bus *)
let anc_base t = blocks t * t.codes.(0).Code.n
let anc_size t = match t.bus with None -> t.w | Some b -> b.depth * ((b.segs * (b.gap + t.w)) + b.gap)
let nq t = anc_base t + anc_size t

(* a planar block's geometry for the letter's logical: width, (across, along) of a local qubit and back *)
let geometry (code : Code.block) (letter : Code.pauli) =
  let n = code.Code.n in
  let w =
    match Code.face_width n code.Code.stabs with
    | Some w when w * w = n -> w
    | _ -> refuse "code `%s` is not one planar patch of faces" code.Code.name
  in
  if code.Code.k <> 1 then
    refuse "code `%s` carries %d logicals; the seam strip is for one" code.Code.name code.Code.k;
  let dir =
    match Code.logical_direction code ~w letter with
    | Some d -> d
    | None ->
        refuse "code `%s`: its %s logical runs in no single direction" code.Code.name
          (Code.pauli_pretty letter)
  in
  let uv q =
    let r = q / w and c = q mod w in
    if dir = `Row then (r, c) else (c, r)
  in
  let q_of u v = if dir = `Row then (u * w) + v else (v * w) + u in
  (w, uv, q_of)

(* along one block's line u0: b -> the declared weight-2 check of letter [o] on the neighbours {b-1, b} *)
let boundary (c : Code.block) uv u0 (o : Code.pauli) =
  let t = Hashtbl.create 16 in
  List.iteri
    (fun i (h : Code.oper) ->
      if
        Code.uniform_kind h = Some o
        && List.length h.Code.sites = 2
        && List.for_all (fun (q, _) -> fst (uv q) = u0) h.Code.sites
      then begin
        match List.sort compare (List.map (fun (q, _) -> snd (uv q)) h.Code.sites) with
        | [ a; bb ] when bb = a + 1 -> Hashtbl.replace t bb i
        | _ -> refuse "code `%s`: boundary check %d is not two neighbours" c.Code.name i
      end)
    c.Code.stabs;
  t

(* the parity of a boundary's checks: every inner position of one parity carries one, none of the other *)
let alternation (c : Code.block) (deformed : (int, int) Hashtbl.t) (w : int) : int =
  let p = if Hashtbl.mem deformed 1 then 1 else 0 in
  for bb = 1 to w - 1 do
    if Hashtbl.mem deformed bb <> (bb land 1 = p) then
      refuse "code `%s`: the faces along a boundary do not alternate" c.Code.name
  done;
  p

(* A row's sites in ladder order.  [diag]: the last two a diagonal pair when the row has one, so a hook
   (the check's letter on the two sites a fault on its ancilla after two gates still reaches) advances an
   error string along neither axis.  Otherwise hook-safe along the axes: a row of the product's letter
   last across that letter's logical (which runs along the second coordinate), the others last along it. *)
let ladder ~(coords : int -> int * int) ~(letter : Code.pauli) ~(diag : bool) (h : Code.oper) : Code.oper =
  if diag then begin
    let near (a, _) (b, _) =
      let u1, v1 = coords a and u2, v2 = coords b in
      abs (u1 - u2) = 1 && abs (v1 - v2) = 1
    in
    match
      List.find_map (fun x -> Option.map (fun y -> (x, y)) (List.find_opt (near x) h.Code.sites)) h.Code.sites
    with
    | Some (((qa, _) as a), ((qb, _) as b)) ->
        { h with Code.sites = List.filter (fun (q, _) -> q <> qa && q <> qb) h.Code.sites @ [ a; b ] }
    | None -> h
  end
  else begin
    let key (q, _) =
      let u, v = coords q in
      if Code.uniform_kind h = Some letter then (v, u) else (u, v)
    in
    { h with Code.sites = List.sort (fun a b -> compare (key a) (key b)) h.Code.sites }
  end

let supp (h : Code.oper) = List.map fst h.Code.sites
let lift off (h : Code.oper) = { h with Code.sites = List.map (fun (q, p) -> (q + off, p)) h.Code.sites }

let logical_of (c : Code.block) (l : Code.pauli) =
  match Code.logical_support c l 0 with
  | [] -> refuse "code `%s` declares no %s logical" c.Code.name (Code.pauli_pretty l)
  | s -> s

(* rows of [cands] whose product is letter L on [target] (merged indices) *)
let solve_product ~name (rows : Code.oper array) ~nq (cands : int list) (target : int list) : int list =
  let nc = List.length cands in
  let cand = Array.of_list cands in
  let eq = Array.init nq (fun _ -> SA.bv nc) in
  Array.iteri (fun k i -> List.iter (fun q -> SA.flip eq.(q) k) (supp rows.(i))) cand;
  match (SA.solver nc (Array.to_list eq)).SA.solve target with
  | Some x -> List.map (fun k -> cand.(k)) (SA.ones nc x)
  | None -> refuse "code `%s`: the new checks do not measure the product" name

(* ancilla qubits S with [ob] (letter [o] on merged indices) and [o] on S anticommuting, among [lrows],
   exactly with [target]; S drawn from ancilla indices [var] maps into [0, m) *)
let solve_line ~(rows : Code.oper array) ~(lrows : int list) ~(ob : int list) ~(target : int list) ~(m : int)
    ~(var : int -> int option) : int list option =
  let eqs =
    List.map
      (fun j ->
        let bits = SA.bv m in
        List.iter (fun q -> match var q with Some x -> SA.flip bits x | None -> ()) (supp rows.(j));
        bits)
      lrows
  in
  let rhs =
    List.filter_map
      (fun (t, j) ->
        let odd = List.length (List.filter (fun q -> List.mem q ob) (supp rows.(j))) land 1 = 1 in
        if odd <> List.mem j target then Some t else None)
      (List.mapi (fun t j -> (t, j)) lrows)
  in
  Option.map (SA.ones m) ((SA.solver m eqs).SA.solve rhs)

let build ?(b : Code.block option) (code : Code.block) (letter : Code.pauli) : t =
  let n = code.Code.n in
  let o = other letter in
  let w, uv_a, q_a = geometry code letter in
  let geo_b =
    Option.map
      (fun cb ->
        if cb.Code.n <> n then refuse "codes `%s` and `%s` differ in size" code.Code.name cb.Code.name;
        let wb, uv, q = geometry cb letter in
        if wb <> w then refuse "codes `%s` and `%s` differ in width" code.Code.name cb.Code.name;
        (cb, uv, q))
      b
  in
  let nblocks = if b = None then 1 else 2 in
  let sb = nblocks * n in
  let strip_q j = sb + j in
  (* the faces of one interface: b in [0, w] with its letter; the inner ones alternate *)
  let interface (c : Code.block) (deformed : (int, int) Hashtbl.t) =
    let inner bb = if Hashtbl.mem deformed bb then o else letter in
    ignore (alternation c deformed w);
    List.init (w + 1) (fun bb ->
        if bb >= 1 && bb <= w - 1 then (bb, inner bb) else (bb, other (inner (if bb = 0 then 1 else w - 1))))
  in
  let along_pair bb = List.filter (fun v -> v >= 0 && v < w) [ bb - 1; bb ] in
  let deform_with (c : Code.block) off (deformed : (int, int) Hashtbl.t) =
    let extra = Hashtbl.create 16 in
    Hashtbl.iter
      (fun bb i -> Hashtbl.replace extra i (List.map (fun v -> (strip_q v, o)) (along_pair bb)))
      deformed;
    List.mapi
      (fun i (h : Code.oper) ->
        {
          h with
          Code.sites =
            List.map (fun (q, p) -> (q + off, p)) h.Code.sites
            @ Option.value ~default:[] (Hashtbl.find_opt extra i);
        })
      c.Code.stabs
  in
  let da = boundary code uv_a (w - 1) o in
  (* the two interfaces alternate oppositely, as one merged patch's faces do: when B's boundary checks sit at
     A's positions along the strip, B is attached mirrored (v -> w - 1 - v; positions are bookkeeping, not
     movement) *)
  let geo_b =
    Option.map
      (fun (cb, uv, q) ->
        let parity t = Hashtbl.fold (fun bb _ acc -> (bb land 1) :: acc) t [] |> List.sort_uniq compare in
        if parity (boundary cb uv 0 o) = parity da && Hashtbl.length da > 0 then
          ( cb,
            (fun x ->
              let u, v = uv x in
              (u, w - 1 - v)),
            fun u v -> q u (w - 1 - v) )
        else (cb, uv, q))
      geo_b
  in
  let a_rows = deform_with code 0 da in
  let near =
    List.filter_map
      (fun (bb, l) ->
        if l <> letter then None
        else
          Some
            {
              Code.negative = false;
              sites =
                List.map (fun v -> (q_a (w - 1) v, letter)) (along_pair bb)
                @ List.map (fun v -> (strip_q v, letter)) (along_pair bb);
            })
      (interface code da)
  in
  let b_rows, far =
    match geo_b with
    | Some (cb, uv_b, q_b) ->
        let db = boundary cb uv_b 0 o in
        ( deform_with cb n db,
          List.filter_map
            (fun (bb, l) ->
              if l <> letter then None
              else
                Some
                  {
                    Code.negative = false;
                    sites =
                      List.map (fun v -> (strip_q v, letter)) (along_pair bb)
                      @ List.map (fun v -> (n + q_b 0 v, letter)) (along_pair bb);
                  })
            (interface cb db) )
    | None ->
        (* the far side: letter L on each pair the deformed checks take, and on each qubit no pair covers *)
        let pairs = Hashtbl.fold (fun bb _ acc -> along_pair bb :: acc) da [] in
        let covered = List.concat pairs in
        ( [],
          List.map
            (fun vs -> { Code.negative = false; sites = List.map (fun v -> (strip_q v, letter)) vs })
            (List.sort compare pairs
            @ List.filter_map (fun v -> if List.mem v covered then None else Some [ v ]) (List.init w Fun.id)
            ) )
  in
  let coords i =
    if i < n then uv_a i
    else if i < sb then
      match geo_b with
      | Some (_, uv_b, _) ->
          let u, v = uv_b (i - n) in
          (u + w + 1, v)
      | None -> (0, 0)
    else (w, i - sb)
  in
  let rows = Array.of_list (List.map (ladder ~coords ~letter ~diag:false) (a_rows @ b_rows @ near @ far)) in
  let ns = List.length code.Code.stabs and nsb = List.length b_rows in
  let part =
    Array.init (Array.length rows) (fun i ->
        if i < ns then Own 0
        else if i < ns + nsb then Own 1
        else if List.exists (fun q -> q >= n && q < sb) (supp rows.(i)) then Face 1
        else Face 0)
  in
  let nq = sb + w in
  let target =
    logical_of code letter
    @ match geo_b with Some (cb, _, _) -> List.map (fun q -> q + n) (logical_of cb letter) | None -> []
  in
  (* A's checks and the new ones: B's own rows stay out of the product, so it never reads them *)
  let product =
    solve_product ~name:code.Code.name rows ~nq
      (List.filter
         (fun i -> Code.uniform_kind rows.(i) = Some letter && part.(i) <> Own 1)
         (List.init (Array.length rows) Fun.id))
      target
  in
  (* two blocks: the byproduct line, strip qubits S with Ō_A Ō_B (other letter on S) commuting with every L row *)
  let byproduct =
    match geo_b with
    | None -> []
    | Some (cb, _, _) -> (
        let lrows =
          List.filter
            (fun i -> Code.uniform_kind rows.(i) = Some letter)
            (List.init (Array.length rows) Fun.id)
        in
        match
          solve_line ~rows ~lrows
            ~ob:(logical_of code o @ List.map (fun q -> q + n) (logical_of cb o))
            ~target:[] ~m:w
            ~var:(fun q -> if q >= sb then Some (q - sb) else None)
        with
        | Some s -> [ (1, s) ]
        | None ->
            refuse "code `%s`: no line of the strip conserves the joint %s logical" code.Code.name
              (Code.pauli_pretty o))
  in
  {
    codes = (match b with Some cb -> [| code; cb |] | None -> [| code |]);
    coupled = Array.make nblocks true;
    w;
    letter;
    rows;
    part;
    product;
    byproduct;
    coords;
    bus = None;
  }

(* The bus along [codes] (block b's code, the Hadamard view for a factor of the other letter); [coupled]:
   the blocks the product reads, the first always. *)
let bus ?(coupled : bool array option) (codes : Code.block array) (letter : Code.pauli) : t =
  let k = Array.length codes in
  if k = 0 then refuse "a bus needs a block";
  let coupled =
    match coupled with
    | Some c when Array.length c = k -> c
    | Some _ -> invalid_arg "Seam_surgery.bus"
    | None -> Array.make k true
  in
  if not coupled.(0) then refuse "a bus's first block is always read";
  let o = other letter in
  let n = codes.(0).Code.n in
  let geo =
    Array.map
      (fun (c : Code.block) ->
        if c.Code.n <> n then refuse "codes `%s` and `%s` differ in size" codes.(0).Code.name c.Code.name;
        let w, uv, q_of = geometry c letter in
        let sup = logical_of c letter in
        let u_l =
          match List.sort_uniq compare (List.map (fun q -> fst (uv q)) sup) with
          | [ u ] when (u = 0 || u = w - 1) && List.length sup = w -> u
          | _ ->
              refuse "code `%s`: its %s logical is not one boundary line" c.Code.name
                (Code.pauli_pretty letter)
        in
        let bnd = boundary c uv u_l o in
        (w, uv, q_of, u_l, bnd, alternation c bnd w))
      codes
  in
  let w =
    let w, _, _, _, _, _ = geo.(0) in
    w
  in
  Array.iter (fun (w', _, _, _, _, _) -> if w' <> w then refuse "the bus's codes differ in width") geo;
  if w land 1 = 0 || w < 3 then refuse "a bus along blocks of width %d (it needs an odd width, at least 3)" w;
  let p0 =
    let _, _, _, _, _, p = geo.(0) in
    p
  in
  let mirror = Array.map (fun (_, _, _, _, _, p) -> p <> p0) geo in
  let depth = w and gap = 1 and run_row = 1 in
  let segw = gap + w in
  let cols = (k * segw) + gap in
  let phi = (gap + p0) land 1 in
  let base = k * n in
  let bq r c = base + (c * depth) + r in
  let s_of i = (i * segw) + gap in
  (* a column's block and its offset in the block's columns *)
  let block_col x =
    if x < 0 || x >= k * segw then None
    else
      let i = x / segw and lc = x mod segw in
      if lc < gap then None else Some (i, lc - gap)
  in
  let facing i off =
    let _, _, q_of, u_l, _, _ = geo.(i) in
    (i * n) + q_of u_l (if mirror.(i) then w - 1 - off else off)
  in
  let letter_at r c = if (r + c + phi) land 1 = 0 then o else letter in
  let bus_support r c =
    List.filter_map
      (fun (r', c') -> if r' >= 0 && r' < depth && c' >= 0 && c' < cols then Some (bq r' c') else None)
      [ (r - 1, c - 1); (r - 1, c); (r, c - 1); (r, c) ]
  in
  let faces = ref [] and deform = Array.make k [] in
  for c = 0 to cols do
    for r = 0 to depth do
      let busq = bus_support r c in
      let l = letter_at r c in
      let face part sites = faces := (part, { Code.negative = false; sites }) :: !faces in
      (* a near-edge face along a block: inside its columns (true) or at one of its ends *)
      let near =
        if r > 0 then None
        else
          match (block_col (c - 1), block_col c) with
          | Some (i, _), Some (j, _) when i = j -> Some (i, true)
          | Some (i, _), _ -> Some (i, false)
          | _, Some (j, _) -> Some (j, false)
          | None, None -> None
      in
      match near with
      | Some (i, _) when not coupled.(i) ->
          if l = letter then face (Edge i) (List.map (fun q -> (q, letter)) busq)
      | Some (i, true) when l = o -> (
          let off = c - s_of i in
          let bb = if mirror.(i) then w - off else off in
          let _, _, _, _, bnd, _ = geo.(i) in
          match Hashtbl.find_opt bnd bb with
          | Some ci -> deform.(i) <- (ci, List.map (fun q -> (q, o)) busq) :: deform.(i)
          | None -> refuse "code `%s`: no boundary check where the bus needs one" codes.(i).Code.name)
      | Some (i, _) ->
          if l = letter then begin
            let blockq =
              List.filter_map
                (fun x ->
                  match block_col x with Some (j, off) when j = i -> Some (facing i off) | _ -> None)
                [ c - 1; c ]
            in
            face (Face i) (List.map (fun q -> (q, letter)) (blockq @ busq))
          end
      | None ->
          if busq <> [] && (l = letter || List.length busq = 4) then
            face (if c < k * segw then Seg (c / segw) else Tail) (List.map (fun q -> (q, l)) busq)
    done
  done;
  let coords q =
    if q >= base then
      let a = q - base in
      (a mod depth, a / depth)
    else
      let i = q / n in
      let _, uv, _, u_l, _, _ = geo.(i) in
      let u, v = uv (q - (i * n)) in
      (-1 - abs (u - u_l), s_of i + if mirror.(i) then w - 1 - v else v)
  in
  let own =
    List.concat
      (List.init k (fun i ->
           if not coupled.(i) then []
           else
             List.mapi
               (fun ci (h : Code.oper) ->
                 let h = lift (i * n) h in
                 ( Own i,
                   {
                     h with
                     Code.sites = h.Code.sites @ Option.value ~default:[] (List.assoc_opt ci deform.(i));
                   } ))
               codes.(i).Code.stabs))
  in
  (* the faces by part (a block's, then the segments' in order, then the tail's), each part's letter-L rows first *)
  let rank = function Own i -> (0, i) | Face i | Edge i -> (1, i) | Seg s -> (2, s) | Tail -> (3, 0) in
  let faces =
    List.stable_sort
      (fun (pa, ha) (pb, hb) ->
        compare (rank pa, Code.uniform_kind ha <> Some letter) (rank pb, Code.uniform_kind hb <> Some letter))
      (List.rev !faces)
  in
  let all = own @ faces in
  let rows =
    Array.of_list
      (List.map
         (fun (_, h) -> ladder ~coords ~letter ~diag:(List.exists (fun q -> q >= base) (supp h)) h)
         all)
  in
  let part = Array.of_list (List.map fst all) in
  let nq = base + (depth * cols) in
  let ids = List.init (Array.length rows) Fun.id in
  let is_new i = match part.(i) with Own _ -> false | _ -> true in
  let lrows = List.filter (fun i -> Code.uniform_kind rows.(i) = Some letter) ids in
  let lnew = List.filter is_new lrows in
  let target =
    List.concat
      (List.init k (fun i ->
           if coupled.(i) then List.map (fun q -> q + (i * n)) (logical_of codes.(i) letter) else []))
  in
  let product = solve_product ~name:codes.(0).Code.name rows ~nq lnew target in
  if List.sort compare product <> lnew then
    refuse "the bus's faces of letter %s do not multiply to the product" (Code.pauli_pretty letter);
  (* block i's riser: bus qubits R of its segment with Ō_i and the other letter on R anticommuting, among the
     rows of letter L, exactly with the face at the segment's first column beside row [run_row], where the
     row runs between segments end *)
  let riser i =
    let t0 = i * segw in
    let r_end = if letter_at run_row t0 = letter then run_row else run_row + 1 in
    let want = List.sort compare (bus_support r_end t0) in
    let fstar =
      match List.filter (fun j -> is_new j && List.sort compare (supp rows.(j)) = want) lrows with
      | [ j ] -> j
      | _ -> refuse "the bus has no face where segment %d's riser ends" i
    in
    let var q =
      let a = q - base in
      if q >= base && a / depth >= t0 && a / depth < t0 + segw then Some (a - (t0 * depth)) else None
    in
    match
      solve_line ~rows ~lrows
        ~ob:(List.map (fun q -> q + (i * n)) (logical_of codes.(i) o))
        ~target:[ fstar ] ~m:(segw * depth) ~var
    with
    | Some s -> s
    | None -> refuse "code `%s`: no riser in segment %d" codes.(i).Code.name i
  in
  let risers = Array.init k (fun i -> if coupled.(i) then riser i else []) in
  let xor a b = List.filter (fun x -> not (List.mem x b)) a @ List.filter (fun x -> not (List.mem x a)) b in
  let byproduct =
    List.filter_map
      (fun i ->
        if i = 0 || not coupled.(i) then None
        else
          let t_i = i * segw in
          let run = List.init t_i (fun c -> (c * depth) + run_row) in
          Some
            ( i,
              List.sort compare (xor (xor risers.(0) run) (List.map (fun a -> a + (t_i * depth)) risers.(i)))
            ))
      (List.init k Fun.id)
  in
  {
    codes;
    coupled;
    w;
    letter;
    rows;
    part;
    product;
    byproduct;
    coords;
    bus = Some { depth; gap; segs = k; run_row; riser = risers };
  }

(* The checks of [build] and [bus], independently: commutation, the product, exactness, the logicals kept,
   the byproducts. *)
let certify (t : t) : unit =
  let n = t.codes.(0).Code.n and nq = nq t and ab = anc_base t in
  let ps = Array.map (SA.of_oper nq) t.rows in
  Array.iteri
    (fun i p ->
      for j = i + 1 to Array.length ps - 1 do
        if not (SA.commute p ps.(j)) then refuse "rows %d and %d anticommute" i j
      done)
    ps;
  let logical (c : Code.block) l off =
    SA.of_oper nq (lift off (List.hd (if l = Code.PX then c.Code.log_x else c.Code.log_z)))
  in
  let read = List.filter (fun i -> t.coupled.(i)) (List.init (blocks t) Fun.id) in
  let target = SA.mk nq in
  List.iter (fun i -> SA.mul_into target (logical t.codes.(i) t.letter (i * n))) read;
  let prod = SA.mk nq in
  List.iter (fun i -> SA.mul_into prod ps.(i)) t.product;
  if not (Bytes.equal prod.SA.x target.SA.x && Bytes.equal prod.SA.z target.SA.z) then
    refuse "the product rows do not multiply to the product";
  (* exactness: the merged group without ancilla support lies in the read blocks' checks and the product,
     and holds the product *)
  let anc_cols = List.concat_map (fun j -> [ ab + j; nq + ab + j ]) (List.init (anc_size t) Fun.id) in
  let all = Array.to_list (Array.map (SA.row_bits nq) ps) in
  let merged = SA.eliminate_on all anc_cols in
  let expected =
    List.concat_map
      (fun i -> List.map (fun h -> SA.row_bits nq (SA.of_oper nq (lift (i * n) h))) t.codes.(i).Code.stabs)
      read
    @ [ SA.row_bits nq target ]
  in
  let r_m = SA.rank merged (2 * nq)
  and r_e = SA.rank expected (2 * nq)
  and r_u = SA.rank (merged @ expected) (2 * nq) in
  if r_u <> r_e then
    refuse "the ancilla measures more than the product (ranks: merged %d, expected %d, both %d)" r_m r_e r_u;
  if SA.rank (SA.row_bits nq target :: merged) (2 * nq) <> r_m then
    refuse "the merged rounds do not measure the product";
  (* the merged code keeps the read blocks' logicals but one: no logical lives on the ancilla *)
  let kept = (List.length read * n) + anc_size t - SA.rank all (2 * nq) in
  if kept <> List.length read - 1 then
    refuse "the merged code keeps %d logicals, not %d (a logical on the ancilla)" kept (List.length read - 1);
  (* each byproduct line, with the first block's and its own logical of the other letter, commutes with every row *)
  let o = other t.letter in
  List.iter
    (fun (b, line) ->
      let joint = logical t.codes.(0) o 0 in
      SA.mul_into joint (logical t.codes.(b) o (b * n));
      List.iter (fun j -> SA.add_letter joint (ab + j) o) line;
      Array.iteri
        (fun i p ->
          if not (SA.commute p joint) then
            refuse "the conserved joint logical of block %d anticommutes with row %d" b i)
        ps)
    t.byproduct
