(* Generator of high-rate surgery windows (owner decisions 2026-10-06; design
   FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery, revision 4, sections 2.2-2.4).

   Given a declared code and a set of commuting products of its declared logical rows, all on ONE block, it
   builds the `part` (and a one-slot `system`) of the support construction, one layer:
   - Q: the union of the products' supports; each qubit of Q must carry one Pauli letter L_q in every product
     that touches it (letter consistency), else the set is refused;
   - E: the base checks that anticommute with L_q at some q of Q; one ancilla qubit a_s for each;
   - new check N_q = L_q at q, times X on {a_s : s anticommutes with L_q at q}, times X on the logical-check
     qubits whose row contains q;
   - deformed check s x Z(a_s) for s in E; every other base check kept;
   - logical checks (bridge qubits inside the part): the kernel K of the E-incidence holds logical classes
     outside the span of the products; one ancilla qubit per dimension of K / W, with a row rho vanishing on W,
     so that the window measures exactly the products (lemma, step 3);
   - frame rows `by R z`: R runs over a basis of the operators (products of declared rows) that commute with the
     products, one row per independent flip pattern.
   NOT TRUSTED: Qec_surgery_certificate re-derives and checks every row it prints.  Weights are a cost, never
   a refusal (revision 4); fault tolerance is out of scope. *)
open Qec_ast
open Surgery_algebra

exception Refused of string
let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

(* bit vectors over m positions *)
let bv m = Bytes.make ((m + 7) / 8) '\000'
let bits_of m l = let b = bv m in List.iter (fun i -> flip b i) l; b
let ones m b = List.filter (fun i -> get b i) (List.init m (fun i -> i))
let dot a b = popcount_and a b land 1

(* Reduced row echelon form with each row's combination of the input rows tracked. *)
let rref m (rows : Bytes.t list) : (Bytes.t * Bytes.t * int) list * Bytes.t list =
  let nr = List.length rows in
  let work = List.mapi (fun i r -> (Bytes.copy r, bits_of nr [ i ])) rows in
  let pivots = ref [] and rest = ref work in
  for c = 0 to m - 1 do
    match List.partition (fun (r, _) -> get r c) !rest with
    | [], _ -> ()
    | (pr, pc) :: others, others' ->
        List.iter (fun (r, t) -> xor_into r pr; xor_into t pc) others;
        List.iter (fun (r, t, _) -> if get r c then (xor_into r pr; xor_into t pc)) !pivots;
        pivots := (pr, pc, c) :: !pivots;
        rest := others @ others'
  done;
  (List.rev !pivots, List.map snd (List.filter (fun (r, _) -> ones m r = []) !rest))

(* A basis of the null space { u : M u = 0 } of the matrix with the given rows, over m columns. *)
let null_space m (rows : Bytes.t list) : Bytes.t list =
  let piv, _ = rref m rows in
  let pcols = List.map (fun (_, _, c) -> c) piv in
  List.filter_map (fun f ->
      if List.mem f pcols then None
      else begin
        let u = bits_of m [ f ] in
        List.iter (fun (r, _, c) -> if get r f then flip u c) piv;
        Some u
      end) (List.init m (fun i -> i))

(* A factored solver for x . a_t = b_t (t < T, a_t over m positions): one elimination, then each right-hand
   side, given as the set of t with b_t = 1, costs only its own weight.  Returns the rank and the solve function
   (None when the right-hand side is inconsistent); free variables are 0. *)
let solver m (rows : Bytes.t list) : int * (int list -> Bytes.t option) =
  let nt = List.length rows in
  let piv, zero = rref m rows in
  let np = List.length piv and nz = List.length zero in
  let pcol = Array.of_list (List.map (fun (_, _, c) -> c) piv) in
  (* transposed combinations: for each t, the pivots (and the zero rows) whose combination contains t *)
  let ct = Array.init nt (fun _ -> bv np) and zt = Array.init nt (fun _ -> bv nz) in
  List.iteri (fun p (_, comb, _) -> List.iter (fun t -> flip ct.(t) p) (ones nt comb)) piv;
  List.iteri (fun j comb -> List.iter (fun t -> flip zt.(t) j) (ones nt comb)) zero;
  let solve rhs =
    let acc = bv np and zacc = bv nz in
    List.iter (fun t -> xor_into acc ct.(t); xor_into zacc zt.(t)) rhs;
    if ones nz zacc <> [] then None
    else begin
      let x = bv m in
      List.iter (fun p -> flip x pcol.(p)) (ones np acc);
      Some x
    end in
  (np, solve)

let letter_at (p : ps) q = match get p.x q, get p.z q with
  | true, false -> Some Qppm_ast.X | false, true -> Some Qppm_ast.Z | true, true -> Some Qppm_ast.Y | _ -> None
let anticommutes l1 l2 = l1 <> l2

type window = { part : surgery_part; system : surgery_system }

let generate ~(name : string) (code : Code.block) (products : (Qppm_ast.pkind * int) list list) : window =
  let n = code.n in
  let strings = List.map (product_of_rows n code) products in
  List.iteri (fun i p -> List.iteri (fun j q -> if i < j && not (commute p q) then
      refuse "products %d and %d anticommute" i j) strings) strings;
  (* Q and the letters *)
  let letter = Array.make n None in
  List.iteri (fun j p -> for q = 0 to n - 1 do
      match letter_at p q, letter.(q) with
      | None, _ -> ()
      | Some l, None -> letter.(q) <- Some l
      | Some l, Some l' when l = l' -> ()
      | Some _, Some _ -> refuse "letter conflict at data qubit %d (product %d): the set must be split by letter" q j
    done) strings;
  let qs = Array.of_list (List.filter (fun q -> letter.(q) <> None) (List.init n (fun q -> q))) in
  let nq_ = Array.length qs in
  let qpos = Array.make n (-1) in Array.iteri (fun i q -> qpos.(q) <- i) qs;
  let lq q = Option.get letter.(q) in
  (* E, and for each check of E the Q positions where it anticommutes, read from the check's own sites *)
  let anti_positions (p : ps) (sites : int list) =
    List.sort_uniq compare (List.filter_map (fun q ->
        if q < n && qpos.(q) >= 0 then
          match letter_at p q with Some l when anticommutes l (lq q) -> Some qpos.(q) | _ -> None
        else None) sites) in
  let anti_of = List.mapi (fun i (o : Code.oper) -> (i, anti_positions (of_oper n o) (List.map fst o.sites))) code.stabs in
  let e_anti = List.filter (fun (_, l) -> l <> []) anti_of in
  let e = List.map fst e_anti in
  let ne = List.length e in
  let eidx = Hashtbl.create ne in List.iteri (fun a s -> Hashtbl.add eidx s a) e;
  let erows = List.map (fun (_, l) -> bits_of nq_ l) e_anti in
  let kernel = null_space nq_ erows in
  (* class vectors: anticommutation with every declared logical row; linear in the letters on Q *)
  let lrows = code.log_x @ code.log_z in
  let nl = List.length lrows in
  let qcls = Array.init nq_ (fun _ -> bv nl) in
  List.iteri (fun j (o : Code.oper) ->
      List.iter (fun i -> flip qcls.(i) j) (anti_positions (of_oper n o) (List.map fst o.sites))) lrows;
  let cls_of_positions l = let c = bv nl in List.iter (fun i -> xor_into c qcls.(i)) l; c in
  let span_s, _ = rref nl (List.map (fun p ->
      cls_of_positions (List.filter_map (fun q -> if letter_at p q <> None then Some qpos.(q) else None) (Array.to_list qs))) strings) in
  let residual v = let v = Bytes.copy v in List.iter (fun (r, _, c) -> if get v c then xor_into v r) span_s; v in
  let res = List.map (fun u -> residual (cls_of_positions (ones nq_ u))) kernel in
  let rb, _ = rref nl res in
  let nb = List.length rb in
  (* coordinates of each kernel vector's residual in the residual basis *)
  let coord v = let v = Bytes.copy v and c = bv nb in
    List.iteri (fun i (r, _, col) -> if get v col then (xor_into v r; flip c i)) rb; c in
  let coords = Array.of_list (List.map coord res) in
  let _, ksolve = solver nq_ kernel in
  let rhos = Array.init nb (fun i ->
      match ksolve (List.filter (fun t -> get coords.(t) i) (List.init (Array.length coords) (fun t -> t))) with
      | Some x -> x | None -> refuse "no logical-check row for class %d (internal)" i) in
  let a = ne + nb in
  (* rows: the ancilla qubits of each Q position *)
  let anc = Array.make nq_ [] in
  List.iteri (fun k (_, l) -> List.iter (fun i -> anc.(i) <- k :: anc.(i)) l) e_anti;
  Array.iteri (fun k r -> List.iter (fun i -> anc.(i) <- (ne + k) :: anc.(i)) (ones nq_ r)) rhos;
  let anc = Array.map (List.sort compare) anc in
  let news = Array.to_list (Array.mapi (fun i q -> PrNew (false, Some (lq q, q), anc.(i))) qs) in
  let deforms = List.map (fun s -> PrDeform (s, Hashtbl.find eidx s)) e in
  let gives = List.mapi (fun j (ops, p) ->
      let u = List.filter (fun q -> letter_at p q <> None) (Array.to_list qs) in
      let prod = mk n in List.iter (fun q -> add_letter prod q (code_pauli (lq q))) u;
      let neg = if equal prod p then false
        else if Bytes.equal prod.x p.x && Bytes.equal prod.z p.z && (prod.e - p.e) land 3 = 2 then true
        else refuse "product %d: the new checks give it up to a phase i (Y factors); not supported" j in
      PrGives (j, neg, ops, List.map (fun q -> qpos.(q)) u, [])) (List.combine products strings) in
  (* frame rows: z . d(q) = f(q) on Q, one elimination of the incidence for all rows *)
  let rk, fsolve = solver a (Array.to_list (Array.map (fun l -> bits_of a l) anc)) in
  (* frame rows on the commutant C of the products, in labels over the 2k declared rows (X rows, then Z rows):
     one row for each independent f_v, v in a basis of C; products of rows count (revision 3, E1) *)
  let k = code.k in
  let lab = Array.of_list (List.init k (fun i -> (Qppm_ast.X, i)) @ List.init k (fun i -> (Qppm_ast.Z, i))) in
  let lrow = Array.of_list (code.log_x @ code.log_z) in
  let lstr = Array.map (of_oper n) lrow in
  let f_row = Array.mapi (fun j (o : Code.oper) -> bits_of nq_ (anti_positions lstr.(j) (List.map fst o.sites))) lrow in
  let eqs = List.map (fun p -> bits_of (2 * k) (List.filter (fun j -> not (commute lstr.(j) p)) (List.init (2 * k) (fun j -> j)))) strings in
  let basis = ref [] in
  let reduce v = List.iter (fun (w, c) -> if get v c then xor_into v w) !basis; v in
  let bys = List.filter_map (fun u ->
      let js = ones (2 * k) u in
      let fv = bv nq_ in List.iter (fun j -> xor_into fv f_row.(j)) js;
      let flipped = ones nq_ fv in
      let red = reduce fv in
      match ones nq_ red with
      | [] -> None
      | c :: _ ->
          basis := !basis @ [ (red, c) ];
          (match fsolve flipped with
           | Some z -> Some (PrBy (List.map (fun j -> lab.(j)) js, ones a z))
           | None -> refuse "no frame row for a preserved operator (internal)"))
      (null_space (2 * k) eqs) in
  let part = { pname = name; pcode = code.name; psites = nq_; pancilla = a; pcokernel = a - rk
             ; prows = (PrInit (0, a) :: news) @ deforms @ gives @ bys @ [ PrRead (0, a) ] } in
  let system = { sname = name ^ "Sys"; smeasures = List.length products; sbridges = 0
               ; srows = SrSlot (0, 1, name) :: List.mapi (fun j _ -> SrProduct (j, [ (0, j) ])) products } in
  { part; system }
