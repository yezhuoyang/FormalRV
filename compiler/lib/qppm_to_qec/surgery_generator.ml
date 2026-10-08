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
   - a frame row `by R z` for every declared logical row R that commutes with the products and is flipped.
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

(* Solve x . a_t = rhs_t for all t (a_t over m positions); None if inconsistent. *)
let solve m (eqs : (Bytes.t * bool) list) : Bytes.t option =
  let rows = List.map (fun (a, r) -> let b = bv (m + 1) in
                        List.iter (fun i -> flip b i) (ones m a); if r then flip b m; b) eqs in
  let piv, _ = rref (m + 1) rows in
  if List.exists (fun (_, _, c) -> c = m) piv then None
  else begin
    let x = bv m in
    List.iter (fun (r, _, c) -> if get r m then flip x c) piv;
    Some x
  end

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
  let qs = List.filter (fun q -> letter.(q) <> None) (List.init n (fun q -> q)) in
  let nq_ = List.length qs in
  let qpos = Hashtbl.create nq_ in List.iteri (fun i q -> Hashtbl.add qpos q i) qs;
  let lq q = Option.get letter.(q) in
  (* E *)
  let base = List.map (of_oper n) code.stabs in
  let anti s q = match letter_at s q with Some l -> anticommutes l (lq q) | None -> false in
  let e = List.filter_map (fun (i, s) -> if List.exists (anti s) qs then Some i else None) (List.mapi (fun i s -> (i, s)) base) in
  let ne = List.length e in
  let eidx = Hashtbl.create ne in List.iteri (fun a s -> Hashtbl.add eidx s a) e;
  (* E-incidence rows over Q *)
  let erows = List.map (fun s -> bits_of nq_ (List.filter_map (fun q -> if anti (List.nth base s) q then Some (Hashtbl.find qpos q) else None) qs)) e in
  let kernel = null_space nq_ erows in
  (* class vectors: anticommutation with every declared logical row *)
  let lrows = List.map (of_oper n) (code.log_x @ code.log_z) in
  let nl = List.length lrows in
  let cls (p : ps) = bits_of nl (List.filter_map (fun (i, r) -> if commute p r then None else Some i) (List.mapi (fun i r -> (i, r)) lrows)) in
  let op_of u = let p = mk n in List.iter (fun i -> add_letter p (List.nth qs i) (code_pauli (lq (List.nth qs i)))) (ones nq_ u); p in
  let span_s, _ = rref nl (List.map cls strings) in
  let residual v = let v = Bytes.copy v in List.iter (fun (r, _, c) -> if get v c then xor_into v r) span_s; v in
  let res = List.map (fun u -> residual (cls (op_of u))) kernel in
  let rb, _ = rref nl res in
  let nb = List.length rb in
  (* coordinates of each kernel vector's residual in the residual basis *)
  let coord v = let v = Bytes.copy v and c = bv nb in
    List.iteri (fun i (r, _, col) -> if get v col then (xor_into v r; flip c i)) rb; c in
  let coords = List.map coord res in
  let rhos = List.init nb (fun i ->
      match solve nq_ (List.map2 (fun u c -> (u, get c i)) kernel coords) with
      | Some x -> x | None -> refuse "no logical-check row for class %d (internal)" i) in
  let a = ne + nb in
  (* rows *)
  let anc_of q =
    let i = Hashtbl.find qpos q in
    List.filter_map (fun s -> if anti (List.nth base s) q then Some (Hashtbl.find eidx s) else None) e
    @ List.filter_map (fun (k, r) -> if get r i then Some (ne + k) else None) (List.mapi (fun k r -> (k, r)) rhos) in
  let news = List.map (fun q -> PrNew (false, Some (lq q, q), List.sort compare (anc_of q))) qs in
  let deforms = List.map (fun s -> PrDeform (s, Hashtbl.find eidx s)) e in
  let gives = List.mapi (fun j (ops, p) ->
      let u = List.filter (fun q -> letter_at p q <> None) qs in
      let prod = mk n in List.iter (fun q -> add_letter prod q (code_pauli (lq q))) u;
      let neg = if equal prod p then false
        else if Bytes.equal prod.x p.x && Bytes.equal prod.z p.z && (prod.e - p.e) land 3 = 2 then true
        else refuse "product %d: the new checks give it up to a phase i (Y factors); not supported" j in
      PrGives (j, neg, ops, List.map (Hashtbl.find qpos) u, [])) (List.combine products strings) in
  (* frame rows *)
  let dvec q = bits_of a (anc_of q) in
  let bys = List.filter_map (fun (l, i) ->
      let r = product_of_rows n code [ (l, i) ] in
      if not (List.for_all (commute r) strings) then None
      else begin
        let f q = match letter_at r q with Some lr -> anticommutes lr (lq q) | None -> false in
        if not (List.exists f qs) then None
        else match solve a (List.map (fun q -> (dvec q, f q)) qs) with
          | Some z -> Some (PrBy ([ (l, i) ], ones a z))
          | None -> refuse "no frame row for %s[%d] (internal)" (Qppm_ast.pkind_pretty l) i
      end) (List.init code.k (fun i -> (Qppm_ast.X, i)) @ List.init code.k (fun i -> (Qppm_ast.Z, i))) in
  let inc = List.map (fun q -> dvec q) qs in
  let rk, _ = rref a inc in
  let part = { pname = name; pcode = code.name; psites = nq_; pancilla = a; pcokernel = a - List.length rk
             ; prows = (PrInit (0, a) :: news) @ deforms @ gives @ bys @ [ PrRead (0, a) ] } in
  let system = { sname = name ^ "Sys"; smeasures = List.length products; sbridges = 0
               ; srows = SrSlot (0, 1, name) :: List.mapi (fun j _ -> SrProduct (j, [ (0, j) ])) products } in
  { part; system }
