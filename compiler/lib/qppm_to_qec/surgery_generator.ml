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
  let parity rhs = let zacc = bv nz in List.iter (fun t -> xor_into zacc zt.(t)) rhs; zacc in
  let solve rhs =
    if ones nz (parity rhs) <> [] then None
    else begin
      let acc = bv np in
      List.iter (fun t -> xor_into acc ct.(t)) rhs;
      let x = bv m in
      List.iter (fun p -> flip x pcol.(p)) (ones np acc);
      Some x
    end in
  { rank = np; nz; solve; parity }

let letter_at (p : ps) q = match get p.x q, get p.z q with
  | true, false -> Some Qppm_ast.X | false, true -> Some Qppm_ast.Z | true, true -> Some Qppm_ast.Y | _ -> None
let anticommutes l1 l2 = l1 <> l2

type window = { part : surgery_part; system : surgery_system }

(* What the system generator needs from one slot's part, beyond its text. Positions are Q positions, which are
   also the indices of the part's new checks. *)
type built = {
  window : window;
  nq : int;                                  (* |Q| *)
  a : int;                                   (* ancilla qubits of the part *)
  anc : int list array;                      (* the part ancilla of each new check *)
  kfull : Bytes.t list;                      (* a basis of the kernel of the part's whole incidence *)
  qcls : Bytes.t array;                      (* class of the letter at each position, over the 2k labels *)
  f_row : Bytes.t array;                     (* per label: the positions where that declared row is flipped *)
  lstr : ps array;                           (* the declared rows, X rows then Z rows *)
  halves : ps list;                          (* the part's products (gives strings) *)
  fsolver : solver;                          (* z . d(q) = f(q) over the part ancilla *)
  ksolver : solver;                          (* rho . u = value(u) over the kernel basis *)
}

(* A declared symmetry of the code (phase 0b, Y5): a permutation [perm] of the data qubits, of order [order], that
   maps checks to checks, and the permutation [label] it induces on the 2k labels (X rows, then Z rows): the row
   of label (label j) is perm applied to the row of label j, as an operator, or label j = j for a row whose class
   is fixed.  With a symmetry, a window whose products are single labels closed under [label] is generated
   equivariantly: the logical-check and frame rows of a label orbit are one seed row moved by perm; the rows of
   a fixed label are averaged over the group (the order is odd), so the whole part is invariant. *)
type shift = { perm : int array; order : int; label : int array; sym_name : string; stride : int }
(* [sym_name] and [stride]: the `.qec` symmetry declaration this shift is (`symmetry NAME of CODE shift=order
   labels=stride`), used to print the part's rows as families; [perm] and [label] must be its maps. *)

(* the symmetry as it acts on one generated part: Q positions, part ancilla, base checks *)
type part_symmetry = { pos : int array; anc_perm : int array; checks : int array }

let rec build ?shift ~(name : string) (code : Code.block) (products : (Qppm_ast.pkind * int) list list) : built =
  let b, _ = build_sym ?shift ~name code products in b

and build_sym ?shift ~(name : string) (code : Code.block) (products : (Qppm_ast.pkind * int) list list) : built * part_symmetry option =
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
  (* the declared rows (X rows, then Z rows), their flip patterns on Q, and the class of each letter of Q *)
  let k = code.k in
  let lab = Array.of_list (List.init k (fun i -> (Qppm_ast.X, i)) @ List.init k (fun i -> (Qppm_ast.Z, i))) in
  let lrow = Array.of_list (code.log_x @ code.log_z) in
  let lstr = Array.map (of_oper n) lrow in
  let f_row = Array.mapi (fun j (o : Code.oper) -> bits_of nq_ (anti_positions lstr.(j) (List.map fst o.sites))) lrow in
  let nl = 2 * k in
  let qcls = Array.init nq_ (fun _ -> bv nl) in
  Array.iteri (fun j f -> List.iter (fun i -> flip qcls.(i) j) (ones nq_ f)) f_row;
  let cls_of_positions l = let c = bv nl in List.iter (fun i -> xor_into c qcls.(i)) l; c in
  (* the symmetry, when one is given: positions, checks and labels it permutes; refused unless the window is
     invariant and its products are single labels *)
  let sym = match shift with
    | None -> None
    | Some sh ->
        let pos = Array.map (fun q -> let q' = sh.perm.(q) in
                              if qpos.(q') < 0 || letter.(q') <> letter.(q) then refuse "the window is not invariant under the shift (data qubit %d)" q;
                              qpos.(q')) qs in
        let key (o : Code.oper) = List.sort compare (List.map (fun (q, l) -> (q, l)) o.sites) in
        let idx = Hashtbl.create 4096 in
        List.iteri (fun i o -> Hashtbl.replace idx (key o) i) code.stabs;
        let checks = Array.of_list (List.mapi (fun i (o : Code.oper) ->
            match Hashtbl.find_opt idx (List.sort compare (List.map (fun (q, l) -> (sh.perm.(q), l)) o.sites)) with
            | Some j -> j | None -> refuse "the shift does not map check %d to a check" i) code.stabs) in
        let plabel = List.map (function
            | [ (Qppm_ast.X, i) ] -> i | [ (Qppm_ast.Z, i) ] -> k + i
            | _ -> refuse "with a shift, every product must be one declared row") products in
        List.iter (fun j -> if not (List.mem sh.label.(j) plabel) then refuse "the products are not closed under the shift (label %d)" j) plabel;
        Some (sh, pos, checks, plabel) in
  let permute_pos (pos : int array) v = let w = bv nq_ in List.iter (fun i -> flip w pos.(i)) (ones nq_ v); w in
  let ks = solver nq_ kernel in
  let kcls = Array.of_list (List.map (fun u -> cls_of_positions (ones nq_ u)) kernel) in
  (* logical-check rows, and (with a symmetry) the label orbit each one belongs to *)
  let rhos, rho_orbit = match sym with
    | None ->
        let span_s, _ = rref nl (List.map (fun p ->
            cls_of_positions (List.filter_map (fun q -> if letter_at p q <> None then Some qpos.(q) else None) (Array.to_list qs))) strings) in
        let residual v = let v = Bytes.copy v in List.iter (fun (r, _, c) -> if get v c then xor_into v r) span_s; v in
        let res = Array.to_list (Array.map residual kcls) in
        let rb, _ = rref nl res in
        let nb = List.length rb in
        (* coordinates of each kernel vector's residual in the residual basis *)
        let coord v = let v = Bytes.copy v and c = bv nb in
          List.iteri (fun i (r, _, col) -> if get v col then (xor_into v r; flip c i)) rb; c in
        let coords = Array.of_list (List.map coord res) in
        (Array.init nb (fun i ->
             match ks.solve (List.filter (fun t -> get coords.(t) i) (List.init (Array.length coords) (fun t -> t))) with
             | Some x -> x | None -> refuse "no logical-check row for class %d (internal)" i), [||])
    | Some (sh, pos, _, _) ->
        (* one functional per label of the commutant: [L(u) anticommutes with that row]; together they vanish
           exactly on the products' span when the products are single rows *)
        let commutant = List.filter (fun j -> List.for_all (commute lstr.(j)) strings) (List.init nl (fun j -> j)) in
        let seen = Array.make nl false and out = ref [] in
        List.iter (fun j0 ->
            if not seen.(j0) then begin
              let rec orbit j acc = if seen.(j) then List.rev acc else (seen.(j) <- true; orbit sh.label.(j) (j :: acc)) in
              let members = orbit j0 [] in
              if List.length members <> 1 && List.length members <> sh.order then
                refuse "label %d has an orbit of %d under the shift (1 or %d supported)" j0 (List.length members) sh.order;
              let nt = Array.length kcls in
              let values j = bits_of nt (List.filter (fun t -> get kcls.(t) j) (List.init nt (fun t -> t))) in
              (* the orbit's functionals on the kernel span an invariant space; of rank 1 it is spanned by their sum
                 (nonzero: the orbit is transitive and odd), and one invariant row replaces the family *)
              let vals = List.map values members in
              let r = List.length (fst (rref nt vals)) in
              let members, rhs =
                if r = 1 && List.length members > 1 then begin
                  let sum = bv nt in List.iter (fun v -> xor_into sum v) vals;
                  ([ j0 ], ones nt sum)
                end else (members, ones nt (List.hd vals)) in
              if r > 0 then begin
                let seed = match ks.solve rhs with Some x -> x | None -> refuse "no logical-check row for label %d (internal)" j0 in
                match members with
                | [ _ ] ->
                    (* a fixed label: the group average is an invariant solution (the order is odd) *)
                    let acc = bv nq_ and cur = ref seed in
                    for _ = 1 to sh.order do xor_into acc !cur; cur := permute_pos pos !cur done;
                    out := (acc, (j0, 0)) :: !out
                | _ ->
                    let cur = ref seed in
                    List.iteri (fun s _ -> out := (!cur, (j0, s)) :: !out; cur := permute_pos pos !cur) members
              end
            end) commutant;
        (* canonical layout: the rows of label orbits first (block-cyclic ancilla), the fixed ones last *)
        let l = List.rev !out in
        let count = Hashtbl.create 16 in
        List.iter (fun (_, (j0, _)) -> Hashtbl.replace count j0 (1 + Option.value ~default:0 (Hashtbl.find_opt count j0))) l;
        let orbit, fixed = List.partition (fun (_, (j0, _)) -> Hashtbl.find count j0 > 1) l in
        let l = orbit @ fixed in
        (Array.of_list (List.map fst l), Array.of_list (List.map snd l)) in
  let nb = Array.length rhos in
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
  let fs = solver a (Array.to_list (Array.map (fun l -> bits_of a l) anc)) in
  (* the symmetry on the part ancilla: E by the check permutation, a logical check of a label orbit to the next *)
  let part_sym = match sym with
    | None -> None
    | Some (_, pos, checks, _) ->
        let anc_perm = Array.make a 0 in
        List.iteri (fun ai s -> match Hashtbl.find_opt eidx checks.(s) with
            | Some ai' -> anc_perm.(ai) <- ai'
            | None -> refuse "the window is not invariant under the shift (check %d leaves E)" s) e;
        let where = Hashtbl.create nb in
        Array.iteri (fun r key -> Hashtbl.replace where key (ne + r)) rho_orbit;
        Array.iteri (fun r (j0, s) ->
            anc_perm.(ne + r) <- (match Hashtbl.find_opt where (j0, s + 1) with
                | Some r' -> r' | None -> (match Hashtbl.find_opt where (j0, 0) with Some r' -> r' | None -> ne + r))) rho_orbit;
        Some { pos; anc_perm; checks } in
  let bys = match sym, part_sym with
    | Some (sh, _, _, _), Some ps ->
        (* one row per flipped label of the commutant: a seed per label orbit, moved by the symmetry *)
        let commutant = List.filter (fun j -> List.for_all (commute lstr.(j)) strings) (List.init nl (fun j -> j)) in
        let seen = Array.make nl false and out = ref [] in
        let move z = let w = bv a in List.iter (fun i -> flip w ps.anc_perm.(i)) (ones a z); w in
        List.iter (fun j0 ->
            if not seen.(j0) then begin
              let rec orbit j acc = if seen.(j) then List.rev acc else (seen.(j) <- true; orbit sh.label.(j) (j :: acc)) in
              let members = orbit j0 [] in
              let solve j = match fs.solve (ones nq_ f_row.(j)) with
                | Some z -> z | None -> refuse "no frame row for label %d (internal)" j in
              if ones nq_ f_row.(j0) <> [] then
                match members with
                | [ j ] -> out := PrBy ([ lab.(j) ], ones a (solve j)) :: !out
                | _ -> let cur = ref (solve j0) in
                    List.iter (fun j -> out := PrBy ([ lab.(j) ], ones a !cur) :: !out; cur := move !cur) members
            end) commutant;
        List.rev !out
    | _ ->
        (* frame rows on the commutant C of the products, in labels over the 2k declared rows: one row for each
           independent f_v, v in a basis of C; products of rows count (revision 3, E1) *)
        let eqs = List.map (fun p -> bits_of nl (List.filter (fun j -> not (commute lstr.(j) p)) (List.init nl (fun j -> j)))) strings in
        let basis = ref [] in
        let reduce v = List.iter (fun (w, c) -> if get v c then xor_into v w) !basis; v in
        List.filter_map (fun u ->
            let js = ones nl u in
            let fv = bv nq_ in List.iter (fun j -> xor_into fv f_row.(j)) js;
            let flipped = ones nq_ fv in
            let red = reduce fv in
            match ones nq_ red with
            | [] -> None
            | c :: _ ->
                basis := !basis @ [ (red, c) ];
                (match fs.solve flipped with
                 | Some z -> Some (PrBy (List.map (fun j -> lab.(j)) js, ones a z))
                 | None -> refuse "no frame row for a preserved operator (internal)"))
          (null_space nl eqs) in
  (* with a symmetry: the cyclic bounds of the layout. Ancilla: E and the label-orbit logical checks. Gives: the
     leading run of products that the shift maps to the product m places on, in blocks of the order *)
  let family = match sym with
    | None -> None
    | Some (sh, _, _, plabel) ->
        let m = sh.order in
        let orbit_rows = Array.fold_left (fun acc (j0, _) -> if Array.exists (fun (j, s) -> j = j0 && s > 0) rho_orbit then acc + 1 else acc) 0 rho_orbit in
        let pl = Array.of_list plabel in
        let rec run b = if (b + 1) * m > Array.length pl then b * m
          else if List.for_all (fun s -> pl.(b * m + s) = (let rec it x t = if t = 0 then x else it sh.label.(x) (t - 1) in it pl.(b * m) s))
                    (List.init m (fun s -> s)) && sh.label.(pl.(b * m)) <> pl.(b * m) then run (b + 1) else b * m in
        Some (sh.sym_name, ne + orbit_rows, run 0) in
  let part = { pname = name; pcode = code.name; psites = nq_; pancilla = a; pcokernel = a - fs.rank
             ; prows = (PrInit (0, a) :: news) @ deforms @ gives @ bys @ [ PrRead (0, a) ]
             ; pfamily = family } in
  let system = { sname = name ^ "Sys"; smeasures = List.length products; sbridges = 0
               ; srows = SrSlot (0, 1, name) :: List.mapi (fun j _ -> SrProduct (j, [ (0, j) ])) products
               ; sfamily = Option.map (fun (y, _, g) -> (y, g)) family } in
  (* the kernel of the whole incidence (E and the logical checks) and its solver, for bridges *)
  let kfull = null_space nq_ (erows @ Array.to_list rhos) in
  ({ window = { part; system }; nq = nq_; a; anc; kfull; qcls; f_row; lstr; halves = strings; fsolver = fs
   ; ksolver = solver nq_ kfull }, part_sym)

let generate ~name code products = (build ~name code products).window

(* ---- bridged systems: products across bound blocks (design 2.3 step 4, 2.4 items 4-5) ----
   Each slot gets an unbridged part that measures its half-products (the factors of the products on that block),
   so its data-only group is exactly the span of those halves.  The bridges are a basis of the functionals on
   H = sum over slots of span(halves) that vanish on the system's products (and on the dependencies among the
   halves of a slot): dim H - dim span(products) of them, t for t two-body products on disjoint factors.  Bridge
   b has an X site in the new checks of slot s on the support of a row rho_(b,s) with rho . u = lambda_b(class u)
   on the kernel of the part.  System frame rows cover the operators of the joint commutant that span several
   slots; single-slot ones are covered by the parts' own rows. *)
type system_window = { parts : surgery_part list; bsystem : surgery_system }

let generate_system ~(name : string) (codes : Code.block list) (products : (int * Qppm_ast.pkind * int) list list)
  : system_window =
  let codes = Array.of_list codes in
  let ns = Array.length codes in
  (* the halves of every slot, in first-appearance order, and each product as (slot, half) references *)
  let halves = Array.make ns [] in
  let half s ops =
    let rec find i = function [] -> None | h :: r -> if h = ops then Some i else find (i + 1) r in
    match find 0 halves.(s) with
    | Some i -> i
    | None -> halves.(s) <- halves.(s) @ [ ops ]; List.length halves.(s) - 1 in
  let refs = List.mapi (fun j factors ->
      if factors = [] then refuse "product %d is empty" j;
      List.iter (fun (s, _, _) -> if s < 0 || s >= ns then refuse "product %d names slot %d of %d" j s ns) factors;
      let slots = List.sort_uniq compare (List.map (fun (s, _, _) -> s) factors) in
      List.map (fun s -> (s, half s (List.filter_map (fun (s', l, i) -> if s' = s then Some (l, i) else None) factors))) slots)
      products in
  Array.iteri (fun s h -> if h = [] then refuse "slot %d carries no factor of any product" s) halves;
  let b = Array.mapi (fun s c -> build ~name:(Printf.sprintf "%sS%d" name s) c halves.(s)) codes in
  let hstr s g = List.nth b.(s).halves g in
  (* the system's products commute: the anticommuting halves on common slots are even in number *)
  List.iteri (fun j r -> List.iteri (fun j' r' -> if j < j' then begin
      let odd = List.fold_left (fun acc (s, g) -> match List.assoc_opt s r' with
          | Some g' -> acc <> not (commute (hstr s g) (hstr s g')) | None -> acc) false r in
      if odd then refuse "products %d and %d anticommute" j j' end) refs) refs;
  (* H: one coordinate per (slot, half) *)
  let hoff = Array.make (ns + 1) 0 in
  Array.iteri (fun s h -> hoff.(s + 1) <- hoff.(s) + List.length h) halves;
  let ht = hoff.(ns) in
  let pvec = List.map (fun r -> bits_of ht (List.map (fun (s, g) -> hoff.(s) + g) r)) refs in
  (* per slot: the halves' classes in echelon form with their combinations, the dependencies among them *)
  let hcls = Array.mapi (fun s bs ->
      let nl = Array.length bs.lstr in
      List.map (fun p -> bits_of nl (List.filter (fun j -> not (commute bs.lstr.(j) p)) (List.init nl (fun j -> j)))) bs.halves) b in
  let hech = Array.mapi (fun s cl -> rref (Array.length b.(s).lstr) cl) hcls in
  let relations = List.concat (Array.to_list (Array.mapi (fun s (_, zero) ->
      List.map (fun comb -> bits_of ht (List.map (fun g -> hoff.(s) + g) (ones (List.length halves.(s)) comb))) zero) hech)) in
  let lambdas = Array.of_list (null_space ht (pvec @ relations)) in
  let nbr = Array.length lambdas in
  (* bridge rows per slot: rho_(b,s) . u = lambda_b(coordinates of class u) on the part's kernel basis *)
  let bridge_pos = Array.make_matrix nbr ns [] in
  Array.iteri (fun s bs ->
      let piv, _ = fst hech.(s), () in
      let nh = List.length halves.(s) in
      let coords = List.map (fun u ->
          let c = bv (Array.length bs.lstr) in
          List.iter (fun i -> xor_into c bs.qcls.(i)) (ones bs.nq u);
          let co = bv nh in
          List.iter (fun (r, comb, col) -> if get c col then (xor_into c r; xor_into co comb)) piv;
          if ones (Array.length bs.lstr) c <> [] then refuse "slot %d: a kernel class outside the halves (internal)" s;
          co) bs.kfull in
      Array.iteri (fun bi lam ->
          let value co = List.fold_left (fun acc g -> acc <> get lam (hoff.(s) + g)) false (ones nh co) in
          let rhs = List.concat (List.mapi (fun t co -> if value co then [ t ] else []) coords) in
          match bs.ksolver.solve rhs with
          | Some rho -> bridge_pos.(bi).(s) <- ones bs.nq rho
          | None -> refuse "slot %d: no row for bridge %d (internal)" s bi) lambdas) b;
  (* system frame rows: the joint commutant, cross-slot vectors only *)
  let loff = Array.make (ns + 1) 0 in
  Array.iteri (fun s bs -> loff.(s + 1) <- loff.(s) + Array.length bs.lstr) b;
  let lt = loff.(ns) in
  let qoff = Array.make (ns + 1) 0 in
  Array.iteri (fun s bs -> qoff.(s + 1) <- qoff.(s) + bs.nq) b;
  let qt = qoff.(ns) in
  let slot_of_label l = let rec go s = if l < loff.(s + 1) then s else go (s + 1) in go 0 in
  let eqs = List.map (fun r ->
      bits_of lt (List.concat_map (fun (s, g) ->
          List.filter_map (fun j -> if commute b.(s).lstr.(j) (hstr s g) then None else Some (loff.(s) + j))
            (List.init (Array.length b.(s).lstr) (fun j -> j))) r)) refs in
  let piv, _ = rref lt eqs in
  let pcols = List.map (fun (_, _, c) -> c) piv in
  let cross = List.filter_map (fun f ->
      if List.mem f pcols || not (List.exists (fun (r, _, _) -> get r f) piv) then None
      else begin
        let u = bits_of lt [ f ] in
        List.iter (fun (r, _, c) -> if get r f then flip u c) piv;
        let ls = ones lt u in
        if List.length (List.sort_uniq compare (List.map slot_of_label ls)) > 1 then Some ls else None
      end) (List.init lt (fun i -> i)) in
  (* z on the bridges first (the slots' consistency parities), then each slot's own ancilla *)
  let zoff = Array.make (ns + 1) 0 in
  Array.iteri (fun s bs -> zoff.(s + 1) <- zoff.(s) + bs.fsolver.nz) b;
  let pb = Array.init nbr (fun bi -> let v = bv zoff.(ns) in
    Array.iteri (fun s bs -> List.iter (fun j -> flip v (zoff.(s) + j)) (ones bs.fsolver.nz (bs.fsolver.parity bridge_pos.(bi).(s)))) b; v) in
  let bsolve = solver nbr (List.init zoff.(ns) (fun j -> bits_of nbr (List.filter (fun bi -> get pb.(bi) j) (List.init nbr (fun bi -> bi))))) in
  let basis = ref [] in
  let reduce v = List.iter (fun (w, c) -> if get v c then xor_into v w) !basis; v in
  let label l = let s = slot_of_label l in let j = l - loff.(s) and k = Array.length b.(s).lstr / 2 in
    if j < k then (s, Qppm_ast.X, j) else (s, Qppm_ast.Z, j - k) in
  let sbys = List.filter_map (fun ls ->
      let fs = Array.init ns (fun s -> bv b.(s).nq) in
      List.iter (fun l -> let s = slot_of_label l in xor_into fs.(s) b.(s).f_row.(l - loff.(s))) ls;
      let joint = bv qt in
      Array.iteri (fun s f -> List.iter (fun i -> flip joint (qoff.(s) + i)) (ones b.(s).nq f)) fs;
      let red = reduce joint in
      match ones qt red with
      | [] -> None
      | c :: _ ->
          basis := !basis @ [ (red, c) ];
          let par = bv zoff.(ns) in
          Array.iteri (fun s bs -> List.iter (fun j -> flip par (zoff.(s) + j)) (ones bs.fsolver.nz (bs.fsolver.parity (ones bs.nq fs.(s))))) b;
          let zb = match bsolve.solve (ones zoff.(ns) par) with
            | Some z -> ones nbr z | None -> refuse "no bridge part of a system frame row (internal)" in
          let bits = List.concat (Array.to_list (Array.mapi (fun s bs ->
              let rhs = bits_of bs.nq (ones bs.nq fs.(s)) in
              List.iter (fun bi -> List.iter (fun i -> flip rhs i) bridge_pos.(bi).(s)) zb;
              match bs.fsolver.solve (ones bs.nq rhs) with
              | Some z -> List.map (fun k -> SbAnc (s, k)) (ones bs.a z)
              | None -> refuse "no slot part of a system frame row (internal)") b)) in
          Some (SrBy (List.map label ls, bits @ List.map (fun bi -> SbBridge bi) zb)))
      cross in
  let parts = Array.to_list (Array.map (fun bs -> bs.window.part) b) in
  let srows =
    List.init ns (fun s -> SrSlot (s, s + 1, b.(s).window.part.pname))
    @ List.mapi (fun j r -> SrProduct (j, r)) refs
    @ List.init nbr (fun bi -> SrBridge (bi, List.concat (List.init ns (fun s -> List.map (fun i -> (s, i)) bridge_pos.(bi).(s)))))
    @ sbys in
  { parts; bsystem = { sname = name ^ "Sys"; smeasures = List.length products; sbridges = nbr; srows; sfamily = None } }
