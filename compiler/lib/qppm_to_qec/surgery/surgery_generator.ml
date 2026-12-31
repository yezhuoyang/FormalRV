(* Generator of high-rate surgery windows.

   Given a declared code and a set of commuting products of its declared logical rows, all on one block, it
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
   Not trusted: Qec_surgery_certificate re-derives and checks every row it prints.  Weights are a cost, never
   a refusal (revision 4); fault tolerance is out of scope. *)
open Qec_ast
open Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

let letter_at (p : ps) q =
  match (get p.x q, get p.z q) with
  | true, false -> Some Qppm_ast.X
  | false, true -> Some Qppm_ast.Z
  | true, true -> Some Qppm_ast.Y
  | _ -> None

let anticommutes l1 l2 = l1 <> l2

type window = { part : surgery_part; system : surgery_system }

(* What the system generator needs from one slot's part, beyond its text. Positions are Q positions, which are
   also the indices of the part's new checks. *)
type built = {
  window : window;
  nq : int; (* |Q| *)
  a : int; (* ancilla qubits of the part *)
  anc : int list array; (* the part ancilla of each new check *)
  kfull : Bytes.t list; (* a basis of the kernel of the part's whole incidence *)
  qcls : Bytes.t array; (* class of the letter at each position, over the 2k labels *)
  f_row : Bytes.t array; (* per label: the positions where that declared row is flipped *)
  lstr : ps array; (* the declared rows, X rows then Z rows *)
  halves : ps list; (* the part's products (gives strings) *)
  fsolver : solver; (* z . d(q) = f(q) over the part ancilla *)
  ksolver : solver; (* rho . u = value(u) over the kernel basis *)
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

let rec build ?shift ~(name : string) (code : Code.block) (products : (Qppm_ast.pkind * int) list list) :
    built =
  let b, _ = build_sym ?shift ~name code products in
  b

and build_sym ?shift ~(name : string) (code : Code.block) (products : (Qppm_ast.pkind * int) list list) :
    built * part_symmetry option =
  let n = code.n in
  let strings = List.map (product_of_rows n code) products in
  List.iteri
    (fun i p ->
      List.iteri
        (fun j q -> if i < j && not (commute p q) then refuse "products %d and %d anticommute" i j)
        strings)
    strings;
  (* Q and the letters *)
  let letter = Array.make n None in
  List.iteri
    (fun j p ->
      for q = 0 to n - 1 do
        match (letter_at p q, letter.(q)) with
        | None, _ -> ()
        | Some l, None -> letter.(q) <- Some l
        | Some l, Some l' when l = l' -> ()
        | Some _, Some _ ->
            refuse "letter conflict at data qubit %d (product %d): the set must be split by letter" q j
      done)
    strings;
  let qs = Array.of_list (List.filter (fun q -> letter.(q) <> None) (List.init n (fun q -> q))) in
  let nq_ = Array.length qs in
  let qpos = Array.make n (-1) in
  Array.iteri (fun i q -> qpos.(q) <- i) qs;
  let lq q = Option.get letter.(q) in
  (* E, and for each check of E the Q positions where it anticommutes, read from the check's own sites *)
  let anti_positions (p : ps) (sites : int list) =
    List.sort_uniq compare
      (List.filter_map
         (fun q ->
           if q < n && qpos.(q) >= 0 then
             match letter_at p q with Some l when anticommutes l (lq q) -> Some qpos.(q) | _ -> None
           else None)
         sites)
  in
  let anti_of =
    List.mapi (fun i (o : Code.oper) -> (i, anti_positions (of_oper n o) (List.map fst o.sites))) code.stabs
  in
  let e_anti = List.filter (fun (_, l) -> l <> []) anti_of in
  let e = List.map fst e_anti in
  let ne = List.length e in
  let eidx = Hashtbl.create ne in
  List.iteri (fun a s -> Hashtbl.add eidx s a) e;
  let erows = List.map (fun (_, l) -> bits_of nq_ l) e_anti in
  let kernel = null_space nq_ erows in
  (* the declared rows (X rows, then Z rows), their flip patterns on Q, and the class of each letter of Q *)
  let k = code.k in
  let lab = Array.of_list (List.init k (fun i -> (Qppm_ast.X, i)) @ List.init k (fun i -> (Qppm_ast.Z, i))) in
  let lrow = Array.of_list (code.log_x @ code.log_z) in
  let lstr = Array.map (of_oper n) lrow in
  let f_row =
    Array.mapi (fun j (o : Code.oper) -> bits_of nq_ (anti_positions lstr.(j) (List.map fst o.sites))) lrow
  in
  let nl = 2 * k in
  let qcls = Array.init nq_ (fun _ -> bv nl) in
  Array.iteri (fun j f -> List.iter (fun i -> flip qcls.(i) j) (ones nq_ f)) f_row;
  let cls_of_positions l =
    let c = bv nl in
    List.iter (fun i -> xor_into c qcls.(i)) l;
    c
  in
  (* the symmetry, when one is given: positions, checks and labels it permutes; refused unless the window is
     invariant and its products are single labels *)
  let sym =
    match shift with
    | None -> None
    | Some sh ->
        let pos =
          Array.map
            (fun q ->
              let q' = sh.perm.(q) in
              if qpos.(q') < 0 || letter.(q') <> letter.(q) then
                refuse "the window is not invariant under the shift (data qubit %d)" q;
              qpos.(q'))
            qs
        in
        let key (o : Code.oper) = List.sort compare (List.map (fun (q, l) -> (q, l)) o.sites) in
        let idx = Hashtbl.create 4096 in
        List.iteri (fun i o -> Hashtbl.replace idx (key o) i) code.stabs;
        let checks =
          Array.of_list
            (List.mapi
               (fun i (o : Code.oper) ->
                 match
                   Hashtbl.find_opt idx
                     (List.sort compare (List.map (fun (q, l) -> (sh.perm.(q), l)) o.sites))
                 with
                 | Some j -> j
                 | None -> refuse "the shift does not map check %d to a check" i)
               code.stabs)
        in
        let plabel =
          List.map
            (function
              | [ (Qppm_ast.X, i) ] -> i
              | [ (Qppm_ast.Z, i) ] -> k + i
              | _ -> refuse "with a shift, every product must be one declared row")
            products
        in
        List.iter
          (fun j ->
            if not (List.mem sh.label.(j) plabel) then
              refuse "the products are not closed under the shift (label %d)" j)
          plabel;
        Some (sh, pos, checks, plabel)
  in
  let permute_pos (pos : int array) v =
    let w = bv nq_ in
    List.iter (fun i -> flip w pos.(i)) (ones nq_ v);
    w
  in
  let ks = solver nq_ kernel in
  let kcls = Array.of_list (List.map (fun u -> cls_of_positions (ones nq_ u)) kernel) in
  (* logical-check rows, and (with a symmetry) the label orbit each one belongs to *)
  let rhos, rho_orbit =
    match sym with
    | None ->
        let span_s, _ =
          rref nl
            (List.map
               (fun p ->
                 cls_of_positions
                   (List.filter_map
                      (fun q -> if letter_at p q <> None then Some qpos.(q) else None)
                      (Array.to_list qs)))
               strings)
        in
        let residual v =
          let v = Bytes.copy v in
          List.iter (fun (r, _, c) -> if get v c then xor_into v r) span_s;
          v
        in
        let res = Array.to_list (Array.map residual kcls) in
        let rb, _ = rref nl res in
        let nb = List.length rb in
        (* coordinates of each kernel vector's residual in the residual basis *)
        let coord v =
          let v = Bytes.copy v and c = bv nb in
          List.iteri
            (fun i (r, _, col) ->
              if get v col then (
                xor_into v r;
                flip c i))
            rb;
          c
        in
        let coords = Array.of_list (List.map coord res) in
        ( Array.init nb (fun i ->
              match
                ks.solve
                  (List.filter (fun t -> get coords.(t) i) (List.init (Array.length coords) (fun t -> t)))
              with
              | Some x -> x
              | None -> refuse "no logical-check row for class %d (internal)" i),
          [||] )
    | Some (sh, pos, _, _) ->
        (* one functional per label of the commutant: [L(u) anticommutes with that row]; together they vanish
           exactly on the products' span when the products are single rows *)
        let commutant =
          List.filter (fun j -> List.for_all (commute lstr.(j)) strings) (List.init nl (fun j -> j))
        in
        let seen = Array.make nl false and out = ref [] in
        List.iter
          (fun j0 ->
            if not seen.(j0) then begin
              let rec orbit j acc =
                if seen.(j) then List.rev acc
                else (
                  seen.(j) <- true;
                  orbit sh.label.(j) (j :: acc))
              in
              let members = orbit j0 [] in
              if List.length members <> 1 && List.length members <> sh.order then
                refuse "label %d has an orbit of %d under the shift (1 or %d supported)" j0
                  (List.length members) sh.order;
              let nt = Array.length kcls in
              let values j = bits_of nt (List.filter (fun t -> get kcls.(t) j) (List.init nt (fun t -> t))) in
              (* the orbit's functionals on the kernel span an invariant space; of rank 1 it is spanned by their sum
                 (nonzero: the orbit is transitive and odd), and one invariant row replaces the family *)
              let vals = List.map values members in
              let r = List.length (fst (rref nt vals)) in
              let members, rhs =
                if r = 1 && List.length members > 1 then begin
                  let sum = bv nt in
                  List.iter (fun v -> xor_into sum v) vals;
                  ([ j0 ], ones nt sum)
                end
                else (members, ones nt (List.hd vals))
              in
              if r > 0 then begin
                let seed =
                  match ks.solve rhs with
                  | Some x -> x
                  | None -> refuse "no logical-check row for label %d (internal)" j0
                in
                match members with
                | [ _ ] ->
                    (* a fixed label: the group average is an invariant solution (the order is odd) *)
                    let acc = bv nq_ and cur = ref seed in
                    for _ = 1 to sh.order do
                      xor_into acc !cur;
                      cur := permute_pos pos !cur
                    done;
                    out := (acc, (j0, 0)) :: !out
                | _ ->
                    let cur = ref seed in
                    List.iteri
                      (fun s _ ->
                        out := (!cur, (j0, s)) :: !out;
                        cur := permute_pos pos !cur)
                      members
              end
            end)
          commutant;
        (* canonical layout: the rows of label orbits first (block-cyclic ancilla), the fixed ones last *)
        let l = List.rev !out in
        let count = Hashtbl.create 16 in
        List.iter
          (fun (_, (j0, _)) ->
            Hashtbl.replace count j0 (1 + Option.value ~default:0 (Hashtbl.find_opt count j0)))
          l;
        let orbit, fixed = List.partition (fun (_, (j0, _)) -> Hashtbl.find count j0 > 1) l in
        let l = orbit @ fixed in
        (Array.of_list (List.map fst l), Array.of_list (List.map snd l))
  in
  let nb = Array.length rhos in
  let a = ne + nb in
  (* rows: the ancilla qubits of each Q position *)
  let anc = Array.make nq_ [] in
  List.iteri (fun k (_, l) -> List.iter (fun i -> anc.(i) <- k :: anc.(i)) l) e_anti;
  Array.iteri (fun k r -> List.iter (fun i -> anc.(i) <- (ne + k) :: anc.(i)) (ones nq_ r)) rhos;
  let anc = Array.map (List.sort compare) anc in
  let news = Array.to_list (Array.mapi (fun i q -> PrNew (false, Some (lq q, q), anc.(i))) qs) in
  let deforms = List.map (fun s -> PrDeform (s, Hashtbl.find eidx s)) e in
  let gives =
    List.mapi
      (fun j (ops, p) ->
        let u = List.filter (fun q -> letter_at p q <> None) (Array.to_list qs) in
        let prod = mk n in
        List.iter (fun q -> add_letter prod q (code_pauli (lq q))) u;
        let neg =
          if equal prod p then false
          else if Bytes.equal prod.x p.x && Bytes.equal prod.z p.z && (prod.e - p.e) land 3 = 2 then true
          else refuse "product %d: the new checks give it up to a phase i (Y factors); not supported" j
        in
        PrGives (j, neg, ops, List.map (fun q -> qpos.(q)) u, []))
      (List.combine products strings)
  in
  (* frame rows: z . d(q) = f(q) on Q, one elimination of the incidence for all rows *)
  let fs = solver a (Array.to_list (Array.map (fun l -> bits_of a l) anc)) in
  (* the symmetry on the part ancilla: E by the check permutation, a logical check of a label orbit to the next *)
  let part_sym =
    match sym with
    | None -> None
    | Some (_, pos, checks, _) ->
        let anc_perm = Array.make a 0 in
        List.iteri
          (fun ai s ->
            match Hashtbl.find_opt eidx checks.(s) with
            | Some ai' -> anc_perm.(ai) <- ai'
            | None -> refuse "the window is not invariant under the shift (check %d leaves E)" s)
          e;
        let where = Hashtbl.create nb in
        Array.iteri (fun r key -> Hashtbl.replace where key (ne + r)) rho_orbit;
        Array.iteri
          (fun r (j0, s) ->
            anc_perm.(ne + r) <-
              (match Hashtbl.find_opt where (j0, s + 1) with
              | Some r' -> r'
              | None -> ( match Hashtbl.find_opt where (j0, 0) with Some r' -> r' | None -> ne + r)))
          rho_orbit;
        Some { pos; anc_perm; checks }
  in
  let bys =
    match (sym, part_sym) with
    | Some (sh, _, _, _), Some ps ->
        (* one row per flipped label of the commutant: a seed per label orbit, moved by the symmetry *)
        let commutant =
          List.filter (fun j -> List.for_all (commute lstr.(j)) strings) (List.init nl (fun j -> j))
        in
        let seen = Array.make nl false and out = ref [] in
        let move z =
          let w = bv a in
          List.iter (fun i -> flip w ps.anc_perm.(i)) (ones a z);
          w
        in
        List.iter
          (fun j0 ->
            if not seen.(j0) then begin
              let rec orbit j acc =
                if seen.(j) then List.rev acc
                else (
                  seen.(j) <- true;
                  orbit sh.label.(j) (j :: acc))
              in
              let members = orbit j0 [] in
              let solve j =
                match fs.solve (ones nq_ f_row.(j)) with
                | Some z -> z
                | None -> refuse "no frame row for label %d (internal)" j
              in
              if ones nq_ f_row.(j0) <> [] then
                match members with
                | [ j ] -> out := PrBy ([ lab.(j) ], ones a (solve j)) :: !out
                | _ ->
                    let cur = ref (solve j0) in
                    List.iter
                      (fun j ->
                        out := PrBy ([ lab.(j) ], ones a !cur) :: !out;
                        cur := move !cur)
                      members
            end)
          commutant;
        List.rev !out
    | _ ->
        (* frame rows on the commutant C of the products, in labels over the 2k declared rows: one row for each
           independent f_v, v in a basis of C; products of rows count (revision 3, E1) *)
        let eqs =
          List.map
            (fun p ->
              bits_of nl (List.filter (fun j -> not (commute lstr.(j) p)) (List.init nl (fun j -> j))))
            strings
        in
        let basis = ref [] in
        let reduce v =
          List.iter (fun (w, c) -> if get v c then xor_into v w) !basis;
          v
        in
        List.filter_map
          (fun u ->
            let js = ones nl u in
            let fv = bv nq_ in
            List.iter (fun j -> xor_into fv f_row.(j)) js;
            let flipped = ones nq_ fv in
            let red = reduce fv in
            match ones nq_ red with
            | [] -> None
            | c :: _ -> (
                basis := !basis @ [ (red, c) ];
                match fs.solve flipped with
                | Some z -> Some (PrBy (List.map (fun j -> lab.(j)) js, ones a z))
                | None -> refuse "no frame row for a preserved operator (internal)"))
          (null_space nl eqs)
  in
  (* with a symmetry: the cyclic bounds of the layout. Ancilla: E and the label-orbit logical checks. Gives: the
     leading run of products that the shift maps to the product m places on, in blocks of the order *)
  let family =
    match sym with
    | None -> None
    | Some (sh, _, _, plabel) ->
        let m = sh.order in
        let orbit_rows =
          Array.fold_left
            (fun acc (j0, _) ->
              if Array.exists (fun (j, s) -> j = j0 && s > 0) rho_orbit then acc + 1 else acc)
            0 rho_orbit
        in
        let pl = Array.of_list plabel in
        let rec run b =
          if (b + 1) * m > Array.length pl then b * m
          else if
            List.for_all
              (fun s ->
                pl.((b * m) + s)
                =
                let rec it x t = if t = 0 then x else it sh.label.(x) (t - 1) in
                it pl.(b * m) s)
              (List.init m (fun s -> s))
            && sh.label.(pl.(b * m)) <> pl.(b * m)
          then run (b + 1)
          else b * m
        in
        Some (sh.sym_name, ne + orbit_rows, run 0)
  in
  let part =
    {
      pname = name;
      pcode = code.name;
      psites = nq_;
      pancilla = a;
      pcokernel = a - fs.rank;
      prows = (PrInit (0, a) :: news) @ deforms @ gives @ bys @ [ PrRead (0, a) ];
      pfamily = family;
    }
  in
  let system =
    {
      sname = name ^ "Sys";
      smeasures = List.length products;
      sbridges = 0;
      srows = SrSlot (0, 1, name) :: List.mapi (fun j _ -> SrProduct (j, [ (0, j) ])) products;
      sfamily = Option.map (fun (y, _, g) -> (y, g)) family;
    }
  in
  (* the kernel of the whole incidence (E and the logical checks) and its solver, for bridges *)
  let kfull = null_space nq_ (erows @ Array.to_list rhos) in
  ( {
      window = { part; system };
      nq = nq_;
      a;
      anc;
      kfull;
      qcls;
      f_row;
      lstr;
      halves = strings;
      fsolver = fs;
      ksolver = solver nq_ kfull;
    },
    part_sym )

let generate ~name code products = (build ~name code products).window

(* Bridged systems: products across bound blocks (design 2.3 step 4, 2.4 items 4-5).
   Each slot gets an unbridged part that measures its half-products (the factors of the products on that block),
   so its data-only group is exactly the span of those halves.  The bridges are a basis of the functionals on
   H = sum over slots of span(halves) that vanish on the system's products (and on the dependencies among the
   halves of a slot): dim H - dim span(products) of them, t for t two-body products on disjoint factors.  Bridge
   b has an X site in the new checks of slot s on the support of a row rho_(b,s) with rho . u = lambda_b(class u)
   on the kernel of the part.  System frame rows cover the operators of the joint commutant that span several
   slots; single-slot ones are covered by the parts' own rows.

   Scale (two-body windows, CainXu: one data block and up to 1,456 CCZ port blocks of LP24). Everything is
   computed in H, never over the labels of all slots together:
   - slots whose code and halves agree share one part, built once (a run of them is one `slot lo[..hi)` row);
     a slot with a [shift] is built in symmetric mode (its rows print as families);
   - a bridge is solved only on the slots where its functional is nonzero;
   - the cross-slot commutant modulo the single-slot ones is { y in H* : y vanishes on the products and the
     relations } (the bridges' functionals): with y = (<v_s, class of half g>), a single-slot operator commuting
     with the products has y = 0. One frame row per basis vector, lifted slot by slot to a label operator v_s
     with those pairings (the certificate checks the same characterisation). *)
type system_window = { parts : surgery_part list; bsystem : surgery_system }

let generate_system ?(shift : int -> shift option = fun _ -> None) ~(name : string) (codes : Code.block list)
    (products : (int * Qppm_ast.pkind * int) list list) : system_window =
  let codes = Array.of_list codes in
  let ns = Array.length codes in
  (* the halves of every slot, in first-appearance order, and each product as (slot, half) references *)
  let halves = Array.make ns [] and nhalves = Array.make ns 0 in
  let half_ix = Array.init ns (fun _ -> Hashtbl.create 4) in
  let half s ops =
    match Hashtbl.find_opt half_ix.(s) ops with
    | Some i -> i
    | None ->
        let i = nhalves.(s) in
        Hashtbl.replace half_ix.(s) ops i;
        halves.(s) <- ops :: halves.(s);
        nhalves.(s) <- i + 1;
        i
  in
  let refs =
    List.mapi
      (fun j factors ->
        if factors = [] then refuse "product %d is empty" j;
        List.iter
          (fun (s, _, _) -> if s < 0 || s >= ns then refuse "product %d names slot %d of %d" j s ns)
          factors;
        let slots = List.sort_uniq compare (List.map (fun (s, _, _) -> s) factors) in
        List.map
          (fun s ->
            (s, half s (List.filter_map (fun (s', l, i) -> if s' = s then Some (l, i) else None) factors)))
          slots)
      products
  in
  Array.iteri (fun s h -> halves.(s) <- List.rev h) halves;
  Array.iteri (fun s h -> if h = [] then refuse "slot %d carries no factor of any product" s) halves;
  (* the parts: one per distinct (code, halves) among the slots without a shift; per slot with one *)
  let made = Hashtbl.create 4 in
  let b =
    Array.mapi
      (fun s c ->
        match shift s with
        | Some sh -> fst (build_sym ~shift:sh ~name:(Printf.sprintf "%sS%d" name s) c halves.(s))
        | None -> (
            let key = (c.Code.name, halves.(s)) in
            match Hashtbl.find_opt made key with
            | Some bs -> bs
            | None ->
                let bs = build ~name:(Printf.sprintf "%sS%d" name s) c halves.(s) in
                Hashtbl.replace made key bs;
                bs))
      codes
  in
  let hstrs = Array.map (fun bs -> Array.of_list bs.halves) b in
  let hstr s g = hstrs.(s).(g) in
  (* the system's products commute: the anticommuting halves on common slots are even in number (a product
     meets the others only on its own slots) *)
  let on_slot = Array.make ns [] in
  List.iteri (fun j r -> List.iter (fun (s, g) -> on_slot.(s) <- (j, g) :: on_slot.(s)) r) refs;
  let odd = Hashtbl.create 16 in
  Array.iteri
    (fun s l ->
      let l = Array.of_list l in
      Array.iteri
        (fun x (j, g) ->
          Array.iteri
            (fun y (j', g') ->
              if x < y && j <> j' && not (commute (hstr s g) (hstr s g')) then begin
                let key = (min j j', max j j') in
                Hashtbl.replace odd key (not (Option.value ~default:false (Hashtbl.find_opt odd key)))
              end)
            l)
        l)
    on_slot;
  Hashtbl.iter (fun (j, j') o -> if o then refuse "products %d and %d anticommute" j j') odd;
  (* H: one coordinate per (slot, half) *)
  let hoff = Array.make (ns + 1) 0 in
  Array.iteri (fun s h -> hoff.(s + 1) <- hoff.(s) + List.length h) halves;
  let ht = hoff.(ns) in
  let slot_of_h = Array.make ht 0 in
  for s = 0 to ns - 1 do
    for i = hoff.(s) to hoff.(s + 1) - 1 do
      slot_of_h.(i) <- s
    done
  done;
  let pvec = List.map (fun r -> bits_of ht (List.map (fun (s, g) -> hoff.(s) + g) r)) refs in
  (* per part (shared by its slots): the halves' classes in echelon form, the dependencies among them, the
     coordinates of each kernel vector's class in the halves, a solver for label vectors of given pairings *)
  let per_part = Hashtbl.create 4 in
  let part_data (bs : built) =
    let key = bs.window.part.pname in
    match Hashtbl.find_opt per_part key with
    | Some d -> d
    | None ->
        let nl = Array.length bs.lstr in
        let cl =
          List.map
            (fun p ->
              bits_of nl (List.filter (fun j -> not (commute bs.lstr.(j) p)) (List.init nl (fun j -> j))))
            bs.halves
        in
        let nh = List.length cl in
        let piv, zero = rref nl cl in
        let coords =
          List.map
            (fun u ->
              let c = bv nl in
              List.iter (fun i -> xor_into c bs.qcls.(i)) (ones bs.nq u);
              let co = bv nh in
              List.iter
                (fun (r, comb, col) ->
                  if get c col then (
                    xor_into c r;
                    xor_into co comb))
                piv;
              if ones nl c <> [] then refuse "part %s: a kernel class outside the halves (internal)" key;
              co)
            bs.kfull
        in
        (* transposed: per half, the kernel vectors whose class contains it *)
        let nk = List.length coords in
        let cols = Array.init nh (fun _ -> bv nk) in
        List.iteri (fun t co -> List.iter (fun g -> flip cols.(g) t) (ones nh co)) coords;
        let d = (nh, zero, cols, solver nl cl) in
        Hashtbl.replace per_part key d;
        d
  in
  let relations =
    List.concat
      (Array.to_list
         (Array.mapi
            (fun s bs ->
              let nh, zero, _, _ = part_data bs in
              List.map (fun comb -> bits_of ht (List.map (fun g -> hoff.(s) + g) (ones nh comb))) zero)
            b))
  in
  let lambdas = Array.of_list (null_space ht (pvec @ relations)) in
  let nbr = Array.length lambdas in
  let lam_slots =
    Array.map (fun lam -> List.sort_uniq compare (List.map (fun i -> slot_of_h.(i)) (ones ht lam))) lambdas
  in
  (* bridge rows: rho_(b,s) . u = lambda_b(coordinates of class u) on the part's kernel basis, on the slots where
     lambda_b is nonzero (elsewhere the bridge has no site) *)
  let bridge_pos = Array.make nbr [] in
  Array.iteri
    (fun bi lam ->
      bridge_pos.(bi) <-
        List.map
          (fun s ->
            let bs = b.(s) in
            let nh, _, cols, _ = part_data bs in
            (* the kernel vectors on which lambda_b is 1: the sum of the columns of the halves it names *)
            let acc = bv (List.length bs.kfull) in
            for g = 0 to nh - 1 do
              if get lam (hoff.(s) + g) then xor_into acc cols.(g)
            done;
            let rhs = ones (List.length bs.kfull) acc in
            match bs.ksolver.solve rhs with
            | Some rho -> (s, ones bs.nq rho)
            | None -> refuse "slot %d: no row for bridge %d (internal)" s bi)
          lam_slots.(bi))
    lambdas;
  let sites bi s = Option.value ~default:[] (List.assoc_opt s bridge_pos.(bi)) in
  (* system frame rows: one per bridge functional, lifted per slot to a label operator with those pairings *)
  let zoff = Array.make (ns + 1) 0 in
  Array.iteri (fun s bs -> zoff.(s + 1) <- zoff.(s) + bs.fsolver.nz) b;
  let pb =
    Array.init nbr (fun bi ->
        let v = bv zoff.(ns) in
        List.iter
          (fun (s, pos) ->
            List.iter (fun j -> flip v (zoff.(s) + j)) (ones b.(s).fsolver.nz (b.(s).fsolver.parity pos)))
          bridge_pos.(bi);
        v)
  in
  let bsolve =
    solver nbr
      (List.init zoff.(ns) (fun j ->
           bits_of nbr (List.filter (fun bi -> get pb.(bi) j) (List.init nbr (fun bi -> bi)))))
  in
  let label s l =
    let k = Array.length b.(s).lstr / 2 in
    if l < k then (s, Qppm_ast.X, l) else (s, Qppm_ast.Z, l - k)
  in
  let sbys =
    List.map
      (fun bi ->
        let lam = lambdas.(bi) in
        (* per slot: the label operator v_s, and the new checks it flips *)
        let lifted =
          List.map
            (fun s ->
              let bs = b.(s) in
              let nh, _, _, lsolve = part_data bs in
              let want = List.filter (fun g -> get lam (hoff.(s) + g)) (List.init nh (fun g -> g)) in
              let v =
                match lsolve.solve want with
                | Some v -> v
                | None -> refuse "slot %d: no operator for frame row %d (internal)" s bi
              in
              let ls = ones (Array.length bs.lstr) v in
              let fs = bv bs.nq in
              List.iter (fun l -> xor_into fs bs.f_row.(l)) ls;
              (s, ls, fs))
            lam_slots.(bi)
        in
        let par = bv zoff.(ns) in
        List.iter
          (fun (s, _, fs) ->
            let bs = b.(s) in
            List.iter
              (fun j -> flip par (zoff.(s) + j))
              (ones bs.fsolver.nz (bs.fsolver.parity (ones bs.nq fs))))
          lifted;
        let zb =
          match bsolve.solve (ones zoff.(ns) par) with
          | Some z -> ones nbr z
          | None -> refuse "no bridge part of a system frame row (internal)"
        in
        (* the slots whose new checks the row's operator or its bridge bits touch *)
        let touched =
          List.sort_uniq compare
            (List.map (fun (s, _, _) -> s) lifted
            @ List.concat_map (fun bi' -> List.map fst bridge_pos.(bi')) zb)
        in
        let bits =
          List.concat_map
            (fun s ->
              let bs = b.(s) in
              let rhs =
                match List.find_opt (fun (s', _, _) -> s' = s) lifted with
                | Some (_, _, fs) -> Bytes.copy fs
                | None -> bv bs.nq
              in
              List.iter (fun bi' -> List.iter (fun i -> flip rhs i) (sites bi' s)) zb;
              match bs.fsolver.solve (ones bs.nq rhs) with
              | Some z -> List.map (fun k -> SbAnc (s, k)) (ones bs.a z)
              | None -> refuse "no slot part of a system frame row (internal)")
            touched
        in
        SrBy
          ( List.concat_map (fun (s, ls, _) -> List.map (label s) ls) lifted,
            bits @ List.map (fun bi' -> SbBridge bi') zb ))
      (List.init nbr (fun bi -> bi))
  in
  (* frame rows whose operator flips no new check say nothing: drop them *)
  let sbys = List.filter (function SrBy (_, []) -> false | _ -> true) sbys in
  (* the parts in slot order, each once; runs of slots binding one part *)
  let pname s = b.(s).window.part.pname in
  let parts =
    List.rev
      (Array.fold_left
         (fun acc bs ->
           if List.exists (fun (p : surgery_part) -> p.pname = bs.window.part.pname) acc then acc
           else bs.window.part :: acc)
         [] b)
  in
  let rec runs s =
    if s >= ns then []
    else
      let rec stop e = if e < ns && pname e = pname s then stop (e + 1) else e in
      let e = stop s in
      SrSlot (s, e, pname s) :: runs e
  in
  let srows =
    runs 0
    @ List.mapi (fun j r -> SrProduct (j, r)) refs
    @ List.init nbr (fun bi ->
          SrBridge (bi, List.concat_map (fun (s, pos) -> List.map (fun i -> (s, i)) pos) bridge_pos.(bi)))
    @ sbys
  in
  {
    parts;
    bsystem =
      { sname = name ^ "Sys"; smeasures = List.length products; sbridges = nbr; srows; sfamily = None };
  }
