(* GF(2) bit rows and Pauli strings with a Z4 phase, shared by the high-rate surgery certificate
   (Qec_surgery_certificate) and its generator (Surgery_generator). The generator is not trusted: the
   certificate re-derives everything it checks from the declared code and the printed rows. *)
(* Pauli strings over nq qubits: i^e X^x Z^z *)
type ps = { x : Bytes.t; z : Bytes.t; mutable e : int }

let mk nq = { x = Bytes.make ((nq + 7) / 8) '\000'; z = Bytes.make ((nq + 7) / 8) '\000'; e = 0 }
let get b i = (Char.code (Bytes.get b (i / 8)) lsr (i mod 8)) land 1 = 1
let flip b i = Bytes.set b (i / 8) (Char.chr (Char.code (Bytes.get b (i / 8)) lxor (1 lsl (i mod 8))))

let popcount64 v =
  let v = Int64.sub v (Int64.logand (Int64.shift_right_logical v 1) 0x5555555555555555L) in
  let v =
    Int64.add (Int64.logand v 0x3333333333333333L)
      (Int64.logand (Int64.shift_right_logical v 2) 0x3333333333333333L)
  in
  let v = Int64.logand (Int64.add v (Int64.shift_right_logical v 4)) 0x0F0F0F0F0F0F0F0FL in
  Int64.to_int (Int64.shift_right_logical (Int64.mul v 0x0101010101010101L) 56)

let popcount_and a b =
  let n = Bytes.length a in
  let w = n / 8 and c = ref 0 in
  for i = 0 to w - 1 do
    c := !c + popcount64 (Int64.logand (Bytes.get_int64_le a (8 * i)) (Bytes.get_int64_le b (8 * i)))
  done;
  for i = 8 * w to n - 1 do
    let v = ref (Char.code (Bytes.get a i) land Char.code (Bytes.get b i)) in
    while !v <> 0 do
      incr c;
      v := !v land (!v - 1)
    done
  done;
  !c

let xor_into a b =
  let n = Bytes.length a in
  let w = n / 8 in
  for i = 0 to w - 1 do
    Bytes.set_int64_le a (8 * i) (Int64.logxor (Bytes.get_int64_le a (8 * i)) (Bytes.get_int64_le b (8 * i)))
  done;
  for i = 8 * w to n - 1 do
    Bytes.set a i (Char.chr (Char.code (Bytes.get a i) lxor Char.code (Bytes.get b i)))
  done

let copy p = { x = Bytes.copy p.x; z = Bytes.copy p.z; e = p.e }

(* p := p * q *)
let mul_into p q =
  p.e <- (p.e + q.e + (2 * popcount_and p.z q.x)) land 3;
  xor_into p.x q.x;
  xor_into p.z q.z

let commute p q = (popcount_and p.x q.z + popcount_and p.z q.x) land 1 = 0

let add_letter p q (l : Code.pauli) =
  (* multiply on the right by the single-qubit Pauli l at q: i^e X^x Z^z . X_q picks up (-1)^{z_q} *)
  match l with
  | Code.PX ->
      if get p.z q then p.e <- (p.e + 2) land 3;
      flip p.x q
  | Code.PZ -> flip p.z q
  | Code.PY ->
      p.e <- (p.e + 1 + if get p.z q then 2 else 0) land 3;
      flip p.x q;
      flip p.z q

let of_oper nq (o : Code.oper) =
  let p = mk nq in
  List.iter (fun (q, l) -> add_letter p q l) o.sites;
  if o.negative then p.e <- (p.e + 2) land 3;
  p

let code_pauli = function Qppm_ast.X -> Code.PX | Qppm_ast.Y -> Code.PY | Qppm_ast.Z -> Code.PZ

(* The letter of a Pauli string at a qubit. *)
let letter_at p q =
  match (get p.x q, get p.z q) with
  | true, false -> Some Qppm_ast.X
  | false, true -> Some Qppm_ast.Z
  | true, true -> Some Qppm_ast.Y
  | false, false -> None

let equal p q = p.e = q.e && Bytes.equal p.x q.x && Bytes.equal p.z q.z

let zero_on p lo hi =
  let ok = ref true in
  for i = lo to hi - 1 do
    if get p.x i || get p.z i then ok := false
  done;
  !ok

let oper_of_ps nq p =
  let sites =
    List.filter_map
      (fun q ->
        match (get p.x q, get p.z q) with
        | false, false -> None
        | true, false -> Some (q, Code.PX)
        | false, true -> Some (q, Code.PZ)
        | true, true -> Some (q, Code.PY))
      (List.init nq Fun.id)
  in
  let ys = List.length (List.filter (fun (_, p) -> p = Code.PY) sites) in
  match (p.e - ys) land 3 with
  | 0 -> { Code.negative = false; sites }
  | 2 -> { Code.negative = true; sites }
  | _ -> invalid_arg "non-Hermitian Pauli cannot be an explicit check"

(* GF(2) rank of bit rows (x then z), optionally eliminating chosen columns first *)
let row_bits nq p =
  let b = Bytes.make (((2 * nq) + 7) / 8) '\000' in
  for i = 0 to nq - 1 do
    if get p.x i then flip b i;
    if get p.z i then flip b (nq + i)
  done;
  b

(* rows that remain after eliminating every pivot found in [cols]: the subspace zero on [cols] *)
let eliminate_on (rows : Bytes.t list) (cols : int list) : Bytes.t list =
  let rows = ref (List.map Bytes.copy rows) in
  List.iter
    (fun c ->
      match List.partition (fun r -> get r c) !rows with
      | [], _ -> ()
      | piv :: others, rest ->
          List.iter (fun r -> xor_into r piv) others;
          rows := others @ rest)
    cols;
  !rows

let rank (rows : Bytes.t list) (ncols : int) : int =
  let rows = ref (List.map Bytes.copy rows) and r = ref 0 in
  for c = 0 to ncols - 1 do
    match List.partition (fun row -> get row c) !rows with
    | [], _ -> ()
    | piv :: others, rest ->
        List.iter (fun row -> xor_into row piv) others;
        rows := others @ rest;
        incr r
  done;
  !r

(* the product of declared logical rows of a code, as a Pauli string on its n data qubits (+ padding) *)
let logical_row (code : Code.block) (l : Qppm_ast.pkind) (i : int) =
  let rows = match l with Qppm_ast.X -> code.log_x | _ -> code.log_z in
  if i >= List.length rows then
    failwith
      (Printf.sprintf "logical row %s[%d] is not declared by code `%s`" (Qppm_ast.pkind_pretty l) i code.name);
  List.nth rows i

let product_of_rows nq code ops =
  let p = mk nq in
  List.iter
    (fun (l, i) ->
      match l with
      | Qppm_ast.Y ->
          (* Y_i = i X_i Z_i on the logical level *)
          mul_into p (of_oper nq (logical_row code Qppm_ast.X i));
          mul_into p (of_oper nq (logical_row code Qppm_ast.Z i));
          p.e <- (p.e + 1) land 3
      | l -> mul_into p (of_oper nq (logical_row code l i)))
    ops;
  p

(* Bit vectors over m positions, row reduction, null spaces and a factored solver (shared by the generator
   and the certificate) *)
let bv m = Bytes.make ((m + 7) / 8) '\000'

let bits_of m l =
  let b = bv m in
  List.iter (fun i -> flip b i) l;
  b

let ones m b = List.filter (fun i -> get b i) (List.init m (fun i -> i))
let dot a b = popcount_and a b land 1

(* The first set bit at or after position [from]. *)
let first_from (b : Bytes.t) from =
  let size = 8 * Bytes.length b in
  let rec go i =
    if i >= size then None
    else if i land 7 = 0 && Bytes.get b (i / 8) = '\000' then go (i + 8)
    else if get b i then Some i
    else go (i + 1)
  in
  go from

let first_one b = first_from b 0

(* The columns of a matrix of [m] columns, given by its rows. *)
let columns m (rows : Bytes.t array) : Bytes.t array =
  let columns = Array.init m (fun _ -> bv (Array.length rows)) in
  Array.iteri (fun j row -> List.iter (fun i -> flip columns.(i) j) (ones m row)) rows;
  columns

(* A growing basis: [reduce] clears the leading bit of every kept vector; [add] keeps a vector that is
   independent of them, and tells whether it is. *)
type echelon = { reduce : Bytes.t -> Bytes.t; add : Bytes.t -> bool }

let echelon () : echelon =
  let basis = ref [] in
  let reduce v =
    let v = Bytes.copy v in
    List.iter (fun (w, lead) -> if get v lead then xor_into v w) !basis;
    v
  in
  let add v =
    let v = reduce v in
    match first_one v with
    | Some lead ->
        basis := !basis @ [ (v, lead) ];
        true
    | None -> false
  in
  { reduce; add }

(* Reduced row echelon form with each row's combination of the input rows tracked. *)
let rref m (rows : Bytes.t list) : (Bytes.t * Bytes.t * int) list * Bytes.t list =
  let nr = List.length rows in
  let work = List.mapi (fun i r -> (Bytes.copy r, bits_of nr [ i ])) rows in
  let pivots = ref [] and rest = ref work in
  for c = 0 to m - 1 do
    match List.partition (fun (r, _) -> get r c) !rest with
    | [], _ -> ()
    | (pr, pc) :: others, others' ->
        List.iter
          (fun (r, t) ->
            xor_into r pr;
            xor_into t pc)
          others;
        List.iter
          (fun (r, t, _) ->
            if get r c then (
              xor_into r pr;
              xor_into t pc))
          !pivots;
        pivots := (pr, pc, c) :: !pivots;
        rest := others @ others'
  done;
  (List.rev !pivots, List.map snd (List.filter (fun (r, _) -> ones m r = []) !rest))

(* A basis of the null space { u : M u = 0 } of the matrix with the given rows, over m columns. *)
let null_space m (rows : Bytes.t list) : Bytes.t list =
  let piv, _ = rref m rows in
  let pcols = List.map (fun (_, _, c) -> c) piv in
  List.filter_map
    (fun f ->
      if List.mem f pcols then None
      else begin
        let u = bits_of m [ f ] in
        List.iter (fun (r, _, c) -> if get r f then flip u c) piv;
        Some u
      end)
    (List.init m (fun i -> i))

(* A factored solver for x . a_t = b_t (t < T, a_t over m positions): one elimination, then each right-hand
   side, given as the set of t with b_t = 1, costs only its own weight.  [solve] gives None when the right-hand
   side is inconsistent (free variables are 0); [parity] gives the consistency parities, zero exactly when it is
   consistent, and is linear in the right-hand side. *)
type solver = { rank : int; nz : int; solve : int list -> Bytes.t option; parity : int list -> Bytes.t }

let solver m (rows : Bytes.t list) : solver =
  let nt = List.length rows in
  let piv, zero = rref m rows in
  let np = List.length piv and nz = List.length zero in
  let pcol = Array.of_list (List.map (fun (_, _, c) -> c) piv) in
  (* transposed combinations: for each t, the pivots (and the zero rows) whose combination contains t *)
  let ct = Array.init nt (fun _ -> bv np) and zt = Array.init nt (fun _ -> bv nz) in
  List.iteri (fun p (_, comb, _) -> List.iter (fun t -> flip ct.(t) p) (ones nt comb)) piv;
  List.iteri (fun j comb -> List.iter (fun t -> flip zt.(t) j) (ones nt comb)) zero;
  let parity rhs =
    let zacc = bv nz in
    List.iter (fun t -> xor_into zacc zt.(t)) rhs;
    zacc
  in
  let solve rhs =
    if ones nz (parity rhs) <> [] then None
    else begin
      let acc = bv np in
      List.iter (fun t -> xor_into acc ct.(t)) rhs;
      let x = bv m in
      List.iter (fun p -> flip x pcol.(p)) (ones np acc);
      Some x
    end
  in
  { rank = np; nz; solve; parity }

(* Repeated deformations of one parent multiply distinct edge Z factors into
   one row. Duplicate pairs are malformed, not silently canceled. *)
let group_deformations ~checks ~ancilla pairs =
  if checks < 0 || ancilla < 0 then invalid_arg "negative deformation dimension";
  let grouped = Array.make checks [] in
  List.iter
    (fun (i, k) ->
      if i < 0 || i >= checks then invalid_arg "deformation parent index out of range";
      if k < 0 || k >= ancilla then invalid_arg "deformation ancilla index out of range";
      if List.mem k grouped.(i) then invalid_arg "duplicate parent/ancilla deformation pair";
      grouped.(i) <- k :: grouped.(i))
    pairs;
  Array.map (List.sort compare) grouped

(* Graph-edge Z readouts obey the cycle parities. A spanning tree recovers
   vertex potentials with root zero; the product of vertex data Paulis along
   each tree cut restores their signs. Shared with the Pinnacle component.
   Parallel edges and loops retain their original indices; loops need no
   correction. This constructs recovery, not a codespace certificate. *)
let graph_recovery ~data_qubits ~(vertex_data : Code.oper array) ~edges =
  let width = Array.length vertex_data in
  if data_qubits < 0 || width = 0 then invalid_arg "empty graph recovery";
  Array.iter
    (fun (op : Code.oper) ->
      List.iter
        (fun (q, _) -> if q < 0 || q >= data_qubits then invalid_arg "graph recovery data index out of range")
        op.sites)
    vertex_data;
  List.iter
    (fun (a, b) ->
      if a < 0 || a >= width || b < 0 || b >= width then
        invalid_arg "graph recovery vertex index out of range")
    edges;
  let parents = Array.make width (-1) and tree_edges = Array.make width (-1) in
  parents.(0) <- 0;
  let queue = Queue.create () in
  Queue.add 0 queue;
  while not (Queue.is_empty queue) do
    let v = Queue.take queue in
    List.iteri
      (fun e (a, b) ->
        let next = if a = v then b else if b = v then a else -1 in
        if next >= 0 && parents.(next) = -1 then begin
          parents.(next) <- v;
          tree_edges.(next) <- e;
          Queue.add next queue
        end)
      edges
  done;
  if Array.exists (( = ) (-1)) parents then invalid_arg "disconnected graph recovery";
  let corrections = Array.init (List.length edges) (fun _ -> mk data_qubits) in
  for v = 1 to width - 1 do
    let letter = of_oper data_qubits vertex_data.(v) and u = ref v in
    while !u <> 0 do
      mul_into corrections.(tree_edges.(!u)) letter;
      u := parents.(!u)
    done
  done;
  Array.to_list corrections

type graph_frame = { preserved : ps list; readout_masks : int list list; corrections : ps list }

(* Lift the complete logical centralizer through the graph's incidence. The
   caller checks these witnesses against its actual merged rows and decoder
   contract; this is the construction `Pinnacle_code.split_frame` uses. *)
let graph_frame ~(code : Code.block) ~target ~vertex_data ~edges =
  let n = code.n and edge_count = List.length edges in
  let logical = List.map (of_oper n) (code.log_x @ code.log_z) in
  let target = of_oper n target in
  let anti =
    List.mapi (fun j row -> (j, row)) logical
    |> List.filter_map (fun (j, row) -> if commute target row then None else Some j)
  in
  let product coefficients =
    let p = mk n in
    List.iteri (fun j row -> if get coefficients j then mul_into p row) logical;
    p.e <- popcount_and p.x p.z land 3;
    p
  in
  let preserved = List.map product (null_space (2 * code.k) [ bits_of (2 * code.k) anti ]) in
  let incidence =
    Array.to_list
      (Array.mapi
         (fun v _ ->
           bits_of edge_count
             (List.mapi (fun e (a, b) -> (e, a = v <> (b = v))) edges
             |> List.filter_map (fun (e, yes) -> if yes then Some e else None)))
         vertex_data)
  in
  let sol = solver edge_count incidence in
  let readout_masks =
    List.map
      (fun row ->
        let flips =
          Array.to_list (Array.mapi (fun v op -> (v, not (commute row (of_oper n op)))) vertex_data)
          |> List.filter_map (fun (v, yes) -> if yes then Some v else None)
        in
        match sol.solve flips with
        | Some z -> ones edge_count z
        | None -> invalid_arg "graph centralizer row has no edge lift")
      preserved
  in
  { preserved; readout_masks; corrections = graph_recovery ~data_qubits:n ~vertex_data ~edges }
