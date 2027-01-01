(* The certificate of a whole surgery: the linear system of its parts, solved over sparse vectors. *)

open Qec_ast
open Surgery_algebra
open Surgery_parts

(* Systems and statements *)
(* echelon bases over GF(2): [add] keeps a vector if it is independent, [reduce] clears every pivot *)
let first_one v =
  let rec go i = if i >= 8 * Bytes.length v then None else if get v i then Some i else go (i + 1) in
  go 0

let echelon () =
  let basis = ref [] in
  let reduce v =
    List.iter (fun (w, c) -> if get v c then xor_into v w) !basis;
    v
  in
  let add v =
    let v = reduce (Bytes.copy v) in
    match first_one v with Some c -> basis := !basis @ [ (v, c) ] | None -> ()
  in
  (reduce, add)

let zbits m = Bytes.make ((m + 7) / 8) (Char.chr 0)

(* the flip pattern of a string over a part's new checks *)
let flips_of (v : part_view) (g : ps) =
  let b = zbits (Array.length v.newsv) in
  Array.iteri
    (fun i site -> match site with Some (l, q) -> if anti_at g l q then flip b i | None -> ())
    v.newsv;
  b

(* The system checks work in H, one coordinate per (slot, gives) of the bound parts, never over the labels of all
   slots together: their size is linear in the window (a two-body window binds one data block and up to 1,456
   port blocks of LP24). The reduction is exact, given the part-level checks every bound part passed:
   - A-S4. Every kernel class of a part lies in the span of its gives' classes (part-level A-S4), so it is
     Phi(coordinates), Phi the map from H to the classes over the labels of every slot. Phi is block diagonal
     and its kernel is spanned by the relations among each part's gives' classes, so two subspaces have equal
     images under Phi exactly when they agree modulo the relations: the data-only rows (bridge columns
     eliminated) and the products are compared in H with the relations added to both.
   - A-S6 completeness. With Psi(v) = (<v_s, class of gives g of slot s>), the operators of the label span that
     commute with every product are the lifts of Y = { y in H* : y vanishes on the products and the relations }
     plus ker Psi; ker Psi is a sum of single-slot operators each in its part's commutant, which the part's own
     rows cover (part-level A-S6). So one lift per basis vector of Y is checked against the system rows.
   - A frame row is checked on the slots it touches (its operator, its slot bits, the sites of its bridge bits);
     on every other slot both sides of z . d(q) = f(q) are zero. *)
type part_sys = {
  gpos : (int, int) Hashtbl.t; (* gives index -> position *)
  gnews : Bytes.t array; (* per gives position: the new checks it names *)
  gstr : ps array; (* per gives position: the declared logical string *)
  ncls : int; (* 2k *)
  kernel : (Bytes.t * Bytes.t) list;
      (* kernel basis of the part's incidence, with the coordinates of its class *)
  rels : Bytes.t list; (* relations among the gives' classes, over the positions *)
  lift : int list -> Bytes.t option; (* a label vector pairing to 1 exactly with the given gives positions *)
}

let part_sys (v : part_view) : part_sys =
  let nnew = Array.length v.newsv and nl = Array.length v.lrows in
  let gl = List.filter_map (function PrGives (g, _, _, ns, _) -> Some (g, ns) | _ -> None) v.part.prows in
  let m = List.length gl in
  let gpos = Hashtbl.create (max 1 m) in
  List.iteri (fun i (g, _) -> Hashtbl.replace gpos g i) gl;
  let gnews = Array.of_list (List.map (fun (_, ns) -> bits_of nnew ns) gl) in
  let gcls = Array.of_list (List.map (fun (g, _) -> List.assoc g v.gcls) gl) in
  let piv, zero = rref nl (Array.to_list gcls) in
  (* the class of each new check's letter, then of each kernel vector, as coordinates in the gives *)
  let qcls = Array.init nnew (fun _ -> bv nl) in
  Array.iteri (fun j f -> List.iter (fun i -> flip qcls.(i) j) (ones nnew f)) v.f_row;
  let inc =
    List.init v.part.pancilla (fun k ->
        let r = bv nnew in
        Array.iteri (fun i anc -> if List.mem k anc then flip r i) v.ancv;
        r)
  in
  let kernel =
    List.map
      (fun u ->
        let c = bv nl in
        List.iter (fun i -> xor_into c qcls.(i)) (ones nnew u);
        let co = bv m in
        List.iter
          (fun (r, comb, col) ->
            if get c col then (
              xor_into c r;
              xor_into co comb))
          piv;
        if ones nl c <> [] then
          refuse "part `%s`: a kernel class outside its products (internal: the part-level A-S4 holds)"
            v.part.pname;
        (u, co))
      (null_space nnew inc)
  in
  let sol = solver nl (Array.to_list gcls) in
  (* the solver's answer is verified: it pairs to 1 exactly with [want] *)
  let lift want =
    match sol.solve want with
    | None -> None
    | Some x ->
        if
          List.for_all (fun i -> dot x gcls.(i) = if List.mem i want then 1 else 0) (List.init m (fun i -> i))
        then Some x
        else None
  in
  {
    gpos;
    gnews;
    gstr = Array.of_list (List.map (fun (g, _) -> List.assoc g v.gives) gl);
    ncls = nl;
    kernel;
    rels = zero;
    lift;
  }

(* sparse vectors over the new checks of all slots: (slot, bits) sorted by slot, no all-zero bits *)
let sp_first (v : (int * Bytes.t) list) =
  match v with [] -> None | (sl, b) :: _ -> Option.map (fun i -> (sl, i)) (first_one b)

let sp_xor (a : (int * Bytes.t) list) (b : (int * Bytes.t) list) =
  let rec go a b =
    match (a, b) with
    | [], r | r, [] -> r
    | (sa, xa) :: ra, (sb, xb) :: rb ->
        if sa < sb then (sa, xa) :: go ra b
        else if sb < sa then (sb, xb) :: go a rb
        else
          let x = Bytes.copy xa in
          xor_into x xb;
          if first_one x <> None then (sa, x) :: go ra rb else go ra rb
  in
  go a b

(* the first set bit of b at or after position i *)
let first_from (b : Bytes.t) i =
  let n = Bytes.length b in
  let rec byte k =
    if k >= n then None
    else
      let c = Char.code (Bytes.get b k) in
      if c = 0 then byte (k + 1)
      else
        let rec bit j =
          if j >= 8 then byte (k + 1) else if c land (1 lsl j) <> 0 then Some ((8 * k) + j) else bit (j + 1)
        in
        bit 0
  in
  if i >= 8 * n then None
  else
    let k = i / 8 in
    let c = Char.code (Bytes.get b k) in
    let rec bit j =
      if j >= 8 then byte (k + 1) else if c land (1 lsl j) <> 0 then Some ((8 * k) + j) else bit (j + 1)
    in
    bit (i mod 8)

(* the first set position of a sparse vector at or after (sl, i) *)
let rec sp_next (v : (int * Bytes.t) list) (sl, i) =
  match v with
  | [] -> None
  | (s, b) :: rest -> (
      if s < sl then sp_next rest (sl, i)
      else
        match first_from b (if s = sl then i else 0) with
        | Some j -> Some (s, j)
        | None -> sp_next rest (sl, i))

(* an echelon basis whose rows lead at distinct (slot, bit) positions; [reduce] clears every leading position of a
   vector in one forward scan (the row leading at p changes no position before p) *)
let sp_echelon () =
  let lead = Hashtbl.create 64 in
  let reduce v =
    let rec go v cur =
      match sp_next v cur with
      | None -> v
      | Some ((sl, i) as p) -> (
          match Hashtbl.find_opt lead p with Some r -> go (sp_xor v r) (sl, i + 1) | None -> go v (sl, i + 1))
    in
    go v (min_int, 0)
  in
  let add v =
    let v = reduce v in
    match sp_first v with Some p -> Hashtbl.replace lead p v | None -> ()
  in
  (reduce, add)

let check_system (parts : (string * part_view) list) (s : surgery_system) =
  let slots =
    List.concat_map
      (function
        | SrSlot (lo, hi, p) ->
            if not (List.mem_assoc p parts) then refuse "system `%s`: slot names unknown part `%s`" s.sname p;
            List.init (hi - lo) (fun i -> (lo + i, p))
        | _ -> [])
      s.srows
  in
  let nslots = List.length slots in
  let pname = Array.make nslots "" and seen = Array.make nslots false in
  List.iter
    (fun (j, p) ->
      if j < 0 || j >= nslots || seen.(j) then refuse "system `%s`: slots do not tile [0,%d)" s.sname nslots;
      seen.(j) <- true;
      pname.(j) <- p)
    slots;
  let view = Array.map (fun p -> List.assoc p parts) pname in
  let nnew sl = Array.length view.(sl).newsv in
  let psys = Hashtbl.create 4 in
  let ps_of sl =
    match Hashtbl.find_opt psys pname.(sl) with
    | Some d -> d
    | None ->
        let d = part_sys view.(sl) in
        Hashtbl.replace psys pname.(sl) d;
        d
  in
  let products = List.filter_map (function SrProduct (j, l) -> Some (j, l) | _ -> None) s.srows in
  if List.length products <> s.smeasures then
    refuse "system `%s`: measures=%d but %d products" s.sname s.smeasures (List.length products);
  List.iteri
    (fun i (j, l) ->
      if j <> i then refuse "system `%s`: product[%d] out of order (expected %d)" s.sname j i;
      if l = [] then refuse "system `%s`: product[%d] is empty" s.sname j;
      List.iter
        (fun (sl, g) ->
          if sl < 0 || sl >= nslots then
            refuse "system `%s`: product[%d] names slot %d of %d" s.sname j sl nslots;
          if not (Hashtbl.mem (ps_of sl).gpos g) then
            refuse "system `%s`: product[%d] names %d.gives[%d], which part `%s` does not declare" s.sname j
              sl g pname.(sl))
        l)
    products;
  let gp sl g = Hashtbl.find (ps_of sl).gpos g in
  let prods_on = Array.make nslots [] in
  List.iter (fun (j, l) -> List.iter (fun (sl, g) -> prods_on.(sl) <- (j, g) :: prods_on.(sl)) l) products;
  (* bridge rows (A-S1, A-S5): the sites of each bridge per slot *)
  let nb = s.sbridges in
  let bridges = List.filter_map (function SrBridge (b, l) -> Some (b, l) | _ -> None) s.srows in
  if List.length bridges <> nb then
    refuse "system `%s`: bridges=%d but %d bridge rows" s.sname nb (List.length bridges);
  let bsites = Array.make nb [] in
  List.iteri
    (fun i (b, l) ->
      if b <> i then refuse "system `%s`: bridge[%d] out of order (expected %d)" s.sname b i;
      if l = [] then refuse "system `%s`: bridge[%d] has no site" s.sname b;
      let per = Hashtbl.create 4 in
      List.iter
        (fun (sl, k) ->
          if sl < 0 || sl >= nslots then
            refuse "system `%s`: bridge[%d] names slot %d of %d" s.sname b sl nslots;
          if k < 0 || k >= nnew sl then
            refuse "system `%s`: bridge[%d] names %d.new[%d] of %d" s.sname b sl k (nnew sl);
          (* a thickened part (one with flux rows) is bridged in every layer, so also on its checks without a data site *)
          if
            view.(sl).newsv.(k) = None
            && not (List.exists (function PrFlux _ -> true | _ -> false) view.(sl).part.prows)
          then refuse "system `%s`: bridge[%d] on %d.new[%d], a check without a data site" s.sname b sl k;
          let bits =
            match Hashtbl.find_opt per sl with
            | Some x -> x
            | None ->
                let x = bv (nnew sl) in
                Hashtbl.replace per sl x;
                x
          in
          if get bits k then refuse "system `%s`: bridge[%d] names %d.new[%d] twice" s.sname b sl k;
          flip bits k)
        l;
      bsites.(b) <- List.sort compare (Hashtbl.fold (fun sl x acc -> (sl, x) :: acc) per []))
    bridges;
  let touch = Array.make nslots [] in
  Array.iteri (fun b l -> List.iter (fun (sl, x) -> touch.(sl) <- (b, x) :: touch.(sl)) l) bsites;
  (* A-S2 holds for bridges by form where no flux row names one: a bridge qubit then carries X only, and only in
     new checks. A system flux row (Z on part ancilla of its slot and on bridges) is checked against every new
     check: the ancilla and bridge qubits the two share are even in number. It commutes with the kept, deformed
     and flux rows of the parts, which carry Z or nothing there. *)
  let news_on = Hashtbl.create 4 in
  let on_of sl =
    match Hashtbl.find_opt news_on pname.(sl) with
    | Some t -> t
    | None ->
        let t = Array.make (max 1 view.(sl).part.pancilla) [] in
        Array.iteri (fun i anc -> List.iter (fun k -> t.(k) <- i :: t.(k)) anc) view.(sl).ancv;
        Hashtbl.replace news_on pname.(sl) t;
        t
  in
  List.iteri
    (fun fi -> function
      | SrFlux (o, ancs, bs) ->
          if o < 0 || o >= nslots then
            refuse "system `%s`: flux row %d names slot %d of %d" s.sname fi o nslots;
          if ancs = [] && bs = [] then refuse "system `%s`: flux row %d is empty" s.sname fi;
          if
            List.length (List.sort_uniq compare ancs) <> List.length ancs
            || List.length (List.sort_uniq compare bs) <> List.length bs
          then refuse "system `%s`: flux row %d repeats a qubit" s.sname fi;
          List.iter
            (fun k ->
              if k < 0 || k >= view.(o).part.pancilla then
                refuse "system `%s`: flux row %d names %d.a[%d] outside the part's ancilla" s.sname fi o k)
            ancs;
          List.iter
            (fun b ->
              if b < 0 || b >= nb then
                refuse "system `%s`: flux row %d names bridge[%d] of %d" s.sname fi b nb)
            bs;
          let odd = Hashtbl.create 16 in
          let toggle key =
            if Hashtbl.mem odd key then Hashtbl.remove odd key else Hashtbl.replace odd key ()
          in
          let t = on_of o in
          List.iter (fun k -> List.iter (fun i -> toggle (o, i)) t.(k)) ancs;
          List.iter
            (fun b ->
              List.iter (fun (sl, x) -> List.iter (fun i -> toggle (sl, i)) (ones (nnew sl) x)) bsites.(b))
            bs;
          Hashtbl.iter
            (fun (sl, i) () -> refuse "system `%s`: flux row %d anticommutes with %d.new[%d]" s.sname fi sl i)
            odd
      | _ -> ())
    s.srows;
  (* A-S3, system: the bridge support of every product cancels *)
  timed "  A-S3" @@ fun () ->
  List.iter
    (fun (j, l) ->
      let odd = Hashtbl.create 4 in
      List.iter
        (fun (sl, g) ->
          let gn = (ps_of sl).gnews.(gp sl g) in
          List.iter
            (fun (b, x) ->
              if popcount_and x gn land 1 = 1 then
                Hashtbl.replace odd b (not (Option.value ~default:false (Hashtbl.find_opt odd b))))
            touch.(sl))
        l;
      Hashtbl.iter
        (fun b o -> if o then refuse "system `%s`: product[%d] has support on bridge[%d]" s.sname j b)
        odd)
    products;
  ignore (timed "  part data" (fun () -> Array.iteri (fun sl _ -> ignore (ps_of sl)) view));
  (* H *)
  let hoff = Array.make (nslots + 1) 0 in
  Array.iteri (fun sl _ -> hoff.(sl + 1) <- hoff.(sl) + Hashtbl.length (ps_of sl).gpos) view;
  let ht = hoff.(nslots) in
  let width = ht + nb in
  let shifted sl (x : Bytes.t) w =
    let r = bv w in
    List.iter (fun i -> flip r (hoff.(sl) + i)) (ones (Hashtbl.length (ps_of sl).gpos) x);
    r
  in
  let pvecs w =
    List.map
      (fun (_, l) ->
        let r = bv w in
        List.iter (fun (sl, g) -> flip r (hoff.(sl) + gp sl g)) l;
        r)
      products
  in
  let rels w =
    List.concat (List.init nslots (fun sl -> List.map (fun x -> shifted sl x w) (ps_of sl).rels))
  in
  (* A-S4, system (design 3.4): the data-only part of the merged group is { L(u) : u in the kernel of every part's
     incidence, with zero bridge parity }, times kept checks; its classes must span exactly the products' classes.
     Part-level A-S4 does not imply this: halves on different slots are measured separately without bridges. *)
  let rows =
    timed "  A-S4 rows" @@ fun () ->
    List.concat
      (List.init nslots (fun sl ->
           List.map
             (fun (u, co) ->
               let r = shifted sl co width in
               List.iter (fun (b, x) -> if popcount_and u x land 1 = 1 then flip r (ht + b)) touch.(sl);
               r)
             (ps_of sl).kernel))
  in
  let data_only = timed "  A-S4 eliminate" (fun () -> eliminate_on rows (List.init nb (fun b -> ht + b))) in
  let rl = rels width and pv = pvecs width in
  let r1, r2, r12 =
    timed
      (Printf.sprintf "  A-S4 ranks (%d rows)" (List.length data_only))
      (fun () -> (rank (data_only @ rl) width, rank (pv @ rl) width, rank (data_only @ pv @ rl) width))
  in
  if r1 <> r12 || r2 <> r12 then
    refuse "system `%s`: not exact: the merged system measures %s than its products (ranks %d, %d, %d)"
      s.sname
      (if r1 > r2 then "more" else "less")
      r1 r2 r12;
  (* A-S6, system frame rows, on the slots each touches *)
  let bys = List.filter_map (function SrBy (ops, bits) -> Some (ops, bits) | _ -> None) s.srows in
  if nb = 0 && bys <> [] then refuse "system `%s`: frame rows of a system need bridges > 0" s.sname;
  let part_red = Hashtbl.create 4 in
  let red_of sl =
    match Hashtbl.find_opt part_red pname.(sl) with
    | Some r -> r
    | None ->
        let red, add = echelon () in
        List.iter add view.(sl).by_f;
        Hashtbl.replace part_red pname.(sl) red;
        red
  in
  (* The system echelon eliminates slot by slot in the order of [rank]: the slots fewest frame rows touch first, so a
     slot every row shares (the data block of a two-body window) is eliminated last.  Membership in a span does not
     depend on the order; in slot order a window of 1,456 ports pivoted on the data slot first and every reduction
     filled in across the ports. *)
  let tcount = Array.make nslots 0 in
  List.iter
    (fun (ops, bits) ->
      let sls =
        List.concat_map
          (function
            | SbAnc (sl, _) -> [ sl ] | SbBridge b -> if b >= 0 && b < nb then List.map fst bsites.(b) else [])
          bits
        @ List.map (fun (sl, _, _) -> sl) ops
      in
      List.iter
        (fun sl -> if sl >= 0 && sl < nslots then tcount.(sl) <- tcount.(sl) + 1)
        (List.sort_uniq compare sls))
    bys;
  let rank = Array.make nslots 0 in
  List.iteri
    (fun r sl -> rank.(sl) <- r)
    (List.sort (fun a b -> compare (tcount.(a), a) (tcount.(b), b)) (List.init nslots (fun sl -> sl)));
  let project (per : (int * Bytes.t) list) =
    List.sort
      (fun (a, _) (b, _) -> compare a b)
      (List.filter_map
         (fun (sl, b) ->
           let x = red_of sl (Bytes.copy b) in
           if first_one x = None then None else Some (rank.(sl), x))
         per)
  in
  let sys_reduce, sys_add = sp_echelon () in
  timed "  A-S6 rows" @@ fun () ->
  List.iter
    (fun (ops, bits) ->
      let za = Hashtbl.create 4 and zb = ref [] in
      List.iter
        (function
          | SbAnc (sl, k) ->
              if sl < 0 || sl >= nslots || k < 0 || k >= view.(sl).part.pancilla then
                refuse "system `%s`: frame bit %d.a[%d] out of range" s.sname sl k;
              Hashtbl.replace za sl (k :: Option.value ~default:[] (Hashtbl.find_opt za sl))
          | SbBridge b ->
              if b < 0 || b >= nb then refuse "system `%s`: frame bit bridge[%d] of %d" s.sname b nb;
              zb := b :: !zb)
        bits;
      List.iter
        (fun (sl, _, _) ->
          if sl < 0 || sl >= nslots then refuse "system `%s`: frame row names slot %d of %d" s.sname sl nslots)
        ops;
      let touched =
        List.sort_uniq compare
          (List.map (fun (sl, _, _) -> sl) ops
          @ Hashtbl.fold (fun sl _ acc -> sl :: acc) za []
          @ List.concat_map (fun b -> List.map fst bsites.(b)) !zb)
      in
      let g = Hashtbl.create 4 in
      acc "rows: operators" (fun () ->
          List.iter (fun sl -> Hashtbl.replace g sl (mk view.(sl).nq)) touched;
          List.iter
            (fun (sl, l, i) ->
              mul_into (Hashtbl.find g sl) (product_of_rows view.(sl).nq view.(sl).code [ (l, i) ]))
            ops);
      (* the row commutes with every product (only a product on a touched slot can anticommute with it) *)
      let odd = Hashtbl.create 16 in
      acc "rows: commute with products" (fun () ->
          List.iter
            (fun sl ->
              let gs = Hashtbl.find g sl in
              List.iter
                (fun (j, gi) ->
                  if not (commute gs (ps_of sl).gstr.(gp sl gi)) then
                    Hashtbl.replace odd j (not (Option.value ~default:false (Hashtbl.find_opt odd j))))
                prods_on.(sl))
            touched);
      Hashtbl.iter
        (fun j o -> if o then refuse "system `%s`: a frame row anticommutes with product[%d]" s.sname j)
        odd;
      let fl =
        acc "rows: flips" (fun () ->
            List.map
              (fun sl ->
                let v = view.(sl) in
                let f = flips_of v (Hashtbl.find g sl) in
                let ks = bv v.part.pancilla in
                List.iter (fun k -> flip ks k) (Option.value ~default:[] (Hashtbl.find_opt za sl));
                let bs = List.filter_map (fun b -> List.assoc_opt sl bsites.(b)) !zb in
                Array.iteri
                  (fun i anc ->
                    let lhs =
                      (List.length (List.filter (fun k -> get ks k) anc)
                      + List.length (List.filter (fun x -> get x i) bs))
                      land 1
                      = 1
                    in
                    if lhs <> get f i then
                      refuse "system `%s`: a frame row is wrong at %d.new[%d]" s.sname sl i)
                  v.ancv;
                (sl, f))
              touched)
      in
      acc "rows: echelon" (fun () -> sys_add (project fl)))
    bys;
  acc_report "A-S6 rows";
  (* completeness: one lift per basis vector of Y = { y : y vanishes on the products and the relations } *)
  let ys = acc "completeness: commutant" (fun () -> null_space ht (pvecs ht @ rels ht)) in
  timed "  A-S6 completeness" @@ fun () ->
  List.iteri
    (fun yi y ->
      let per =
        acc "completeness: lifts" (fun () ->
            List.filter_map
              (fun sl ->
                let d = ps_of sl in
                let m = Hashtbl.length d.gpos in
                let want = List.filter (fun i -> get y (hoff.(sl) + i)) (List.init m (fun i -> i)) in
                if want = [] then None
                else
                  match d.lift want with
                  | None ->
                      refuse
                        "system `%s`: no operator with the pairings of commutant vector %d on slot %d \
                         (internal: it vanishes on the relations)"
                        s.sname yi sl
                  | Some x ->
                      let f = bv (nnew sl) in
                      List.iter (fun j -> xor_into f view.(sl).f_row.(j)) (ones d.ncls x);
                      Some (sl, f))
              (List.init nslots (fun sl -> sl)))
      in
      if acc "completeness: reduce" (fun () -> sp_first (sys_reduce (project per))) <> None then
        refuse
          "system `%s`: frame rows incomplete: a preserved operator across slots (commutant vector %d) is \
           flipped and no `by` row covers it"
          s.sname yi)
    ys;
  acc_report "A-S6 completeness";
  (slots, products)
