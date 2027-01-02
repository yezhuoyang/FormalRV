(* Thickened hypergraph surgery for a code with a canonical logical basis: parallel measurement of logically
   disjoint Pauli products on one block (Zheng, Zheng, Jiang and Xu, arXiv:2607.28605v2: Definition
   main-LP-intracolumn-hyerpgraph-surgery, Definition bridging-hypergraph-surgery, Definition
   length-m-thickening, Theorem formal-surgery-distance-preserving).

   A window (Lp_block_window) reads everything from the declared code. A product is a list of X or Z logicals on distinct labels, no
   label in two products. The skeleton hypergraph has
   - a vertex per data qubit in the support of a measured logical row, with that row's letter;
   - a core hyperedge per check that anticommutes with a vertex's letter (the classical code of the column or row,
     punctured to the measured supports);
   - for a product of several labels, augmentation edges of weight 2 between the information vertices (the one
     qubit where a label's X and Z rows meet) of consecutive labels, each in [copies] parallel copies.
   The skeleton is thickened to [layers] layers: a vertex and an edge per layer, a vertical qubit between a
   vertex's consecutive copies, a face per edge and pair of consecutive layers, and a cycle per pair of
   neighbouring parallel copies in each layer. Layer 0 carries the data sites and deforms the code's checks.
   The result is a `part` in the form of Surgery_generator (new checks carry X on ancilla, deformed checks and
   flux rows Z), with its one-slot system; Qec_surgery_certificate checks every row of it.

   [certify] is the list of fault-distance obligations, each computed from the declared part and code: the
   structure (a length-m thickening of its layer-0 skeleton, an elementary connectivity), the absence of
   logical operators on the ancilla (a rank), and the hypotheses of the paper's distance-preservation theorem
   (soundness (t, 1/gamma_A) of the skeleton with m t >= d and m >= gamma_A, or least syndrome weight 2 with
   2 m >= d). The theorem itself and the input distance d are cited, not proved here; nothing about circuit
   noise is claimed.

   Entry points: `Lp_block_window.build`, `Lp_port_window.build` (the windows), [certify]. *)

open Qec_ast
open Surgery_algebra

(* The slots of a star as one part on one code: the blocks side by side, the parts' ancilla slot after slot and
   then the bridge qubits, every row with its indices moved. [certify] reads the obligations of the whole window
   from it. *)
let joint (codes : Code.block array) (st : Lp_port_window.t) : Code.block * surgery_part =
  let slot_part = Array.make (Array.length codes) None in
  List.iter
    (function
      | SrSlot (lo, hi, pn) ->
          for i = lo to hi - 1 do
            slot_part.(i) <- List.find_opt (fun (p : surgery_part) -> p.pname = pn) st.parts
          done
      | _ -> ())
    st.system.srows;
  let parts =
    Array.map
      (function Some p -> p | None -> Measured_products.refuse "joint: a slot without a part")
      slot_part
  in
  let ns = Array.length codes in
  let noff = Array.make (ns + 1) 0
  and aoff = Array.make (ns + 1) 0
  and koff = Array.make (ns + 1) 0
  and newoff = Array.make (ns + 1) 0 in
  let nnew (p : surgery_part) = List.length (List.filter (function PrNew _ -> true | _ -> false) p.prows) in
  for i = 0 to ns - 1 do
    noff.(i + 1) <- noff.(i) + codes.(i).Code.n;
    aoff.(i + 1) <- aoff.(i) + parts.(i).pancilla;
    koff.(i + 1) <- koff.(i) + codes.(i).Code.k;
    newoff.(i + 1) <- newoff.(i) + nnew parts.(i)
  done;
  let shift i (o : Code.oper) =
    { o with Code.sites = List.map (fun (q, pl) -> (q + noff.(i), pl)) o.Code.sites }
  in
  let cat f = List.concat (List.init ns (fun i -> List.map (shift i) (f codes.(i)))) in
  let code =
    {
      Code.name = "joint";
      n = noff.(ns);
      k = koff.(ns);
      d = codes.(0).Code.d;
      stabs = cat (fun c -> c.Code.stabs);
      log_x = cat (fun c -> c.Code.log_x);
      log_z = cat (fun c -> c.Code.log_z);
      phases = [];
      tgates = [];
    }
  in
  let stab_off = Array.make (ns + 1) 0 in
  for i = 0 to ns - 1 do
    stab_off.(i + 1) <- stab_off.(i) + List.length codes.(i).Code.stabs
  done;
  let a_parts = aoff.(ns) in
  let bridged = Hashtbl.create 64 in
  List.iter
    (function
      | SrBridge (b, l) ->
          List.iter
            (fun key ->
              Hashtbl.replace bridged key (b :: Option.value ~default:[] (Hashtbl.find_opt bridged key)))
            l
      | _ -> ())
    st.system.srows;
  let news =
    List.concat
      (List.init ns (fun i ->
           List.mapi
             (fun j r ->
               match r with
               | PrNew (neg, site, anc) ->
                   PrNew
                     ( neg,
                       Option.map (fun (l, q) -> (l, q + noff.(i))) site,
                       List.sort compare
                         (List.map (fun x -> x + aoff.(i)) anc
                         @ List.map
                             (fun b -> a_parts + b)
                             (Option.value ~default:[] (Hashtbl.find_opt bridged (i, j)))) )
               | r -> r)
             (List.filter (function PrNew _ -> true | _ -> false) parts.(i).prows)))
  in
  let deforms =
    List.concat
      (List.init ns (fun i ->
           List.filter_map
             (function PrDeform (c, x) -> Some (PrDeform (c + stab_off.(i), x + aoff.(i))) | _ -> None)
             parts.(i).prows))
  in
  let fluxes =
    List.concat
      (List.init ns (fun i ->
           List.filter_map
             (function PrFlux ks -> Some (PrFlux (List.map (fun x -> x + aoff.(i)) ks)) | _ -> None)
             parts.(i).prows))
    @ List.filter_map
        (function
          | SrFlux (o, ancs, bs) ->
              Some
                (PrFlux
                   (List.sort compare
                      (List.map (fun x -> x + aoff.(o)) ancs @ List.map (fun b -> a_parts + b) bs)))
          | _ -> None)
        st.system.srows
  in
  let gives_of i g =
    List.find_map
      (function PrGives (g', _, ops, ns_, _) when g' = g -> Some (ops, ns_) | _ -> None)
      parts.(i).prows
  in
  let gives =
    List.filter_map
      (function
        | SrProduct (j, l) ->
            let ops, ns_ =
              List.fold_left
                (fun (ops, ns_) (i, g) ->
                  match gives_of i g with
                  | Some (o, n_) ->
                      ( ops @ List.map (fun (lt, sx) -> (lt, sx + koff.(i))) o,
                        ns_ @ List.map (fun x -> x + newoff.(i)) n_ )
                  | None -> Measured_products.refuse "joint: product %d names an undeclared gives" j)
                ([], []) l
            in
            Some (PrGives (j, false, ops, ns_, []))
        | _ -> None)
      st.system.srows
  in
  let a = a_parts + st.system.sbridges in
  ( code,
    {
      pname = st.system.sname;
      pcode = "joint";
      psites = 0;
      pancilla = a;
      pcokernel = 0;
      prows = (PrInit (0, a) :: news) @ deforms @ fluxes @ gives @ [ PrRead (0, a) ];
      pfamily = None;
    } )

(* The obligations of one part *)
type obligation = { oname : string; holds : bool; detail : string }

type report = {
  obligations : obligation list;
  vertex_checks : int;
  ancilla_qubits : int;
  flux_checks : int; (* the thickened chain: |V~|, |E~|, |C~| *)
  check_weight : int;
  qubit_degree : int; (* of the merged code *)
  base_check_weight : int;
  base_qubit_degree : int; (* of the data code *)
  merged_logicals : int;
  r_layers : int;
  r_copies : int;
  r_gamma : int option;
  r_lambda : int;
}

let all_hold (r : report) = List.for_all (fun o -> o.holds) r.obligations

(* The fault-distance obligations of [pt] on [code] at the assumed data-code distance [d]. [can] is the
   canonical structure the code was declared from: it supplies gamma_A (when the pivot block is invertible) and
   the monomial bound on the least syndrome weight. Everything else is read from the part's rows. *)
let certify ?(blocks = 1) ~(d : int) (can : Lp_canonical.canonical) (code : Code.block) (pt : surgery_part) :
    report =
  (* [blocks]: the code is that many blocks of the seed's code side by side (the joint part of a star) *)
  let n = code.Code.n and a = pt.pancilla in
  let n1 = n / blocks and k1 = code.Code.k / blocks in
  let obs = ref [] in
  let ob oname holds detail = obs := { oname; holds; detail } :: !obs in
  let news =
    Array.of_list
      (List.filter_map (function PrNew (neg, site, anc) -> Some (neg, site, anc) | _ -> None) pt.prows)
  in
  let deforms = List.filter_map (function PrDeform (i, k) -> Some (i, k) | _ -> None) pt.prows in
  let fluxes = List.filter_map (function PrFlux ks -> Some ks | _ -> None) pt.prows in
  let gives =
    List.filter_map (function PrGives (g, _, ops, ns, _) -> Some (g, ops, ns) | _ -> None) pt.prows
  in
  let nnew = Array.length news in
  (* O-E: elementary connectivity: one new check per data qubit, one deformation per ancilla and per check *)
  let sites = List.filter_map (fun (_, s, _) -> Option.map snd s) (Array.to_list news) in
  let distinct l = List.length (List.sort_uniq compare l) = List.length l in
  ob "elementary connectivity (Phi_1, Phi_0 of row and column weight 1)"
    (distinct sites && distinct (List.map fst deforms) && distinct (List.map snd deforms))
    (Printf.sprintf "%d data sites, %d deformed checks" (List.length sites) (List.length deforms));
  (* layers: layer 0 holds the data sites; a vertical qubit lies in exactly two new checks, one a layer above *)
  let on = Array.make a [] in
  Array.iteri (fun i (_, _, anc) -> List.iter (fun x -> on.(x) <- i :: on.(x)) anc) news;
  let layer = Array.make nnew (-1) and below = Array.make nnew (-1) in
  let is_vert = Array.make a false in
  let l0 =
    List.filter
      (fun i ->
        let _, s, _ = news.(i) in
        s <> None)
      (List.init nnew Fun.id)
  in
  List.iter (fun i -> layer.(i) <- 0) l0;
  let nv = List.length l0 in
  let frontier = ref l0 and depth = ref 0 and ok_layers = ref (nv > 0) in
  while !frontier <> [] do
    let next = ref [] in
    List.iter
      (fun i ->
        let _, _, anc = news.(i) in
        List.iter
          (fun x ->
            match on.(x) with
            | [ p; q ] ->
                let other = if p = i then q else p in
                let _, s, _ = news.(other) in
                if s = None && layer.(other) < 0 then begin
                  layer.(other) <- !depth + 1;
                  below.(other) <- i;
                  is_vert.(x) <- true;
                  next := other :: !next
                end
            | _ -> ())
          anc)
      !frontier;
    if !next <> [] then (
      incr depth;
      if List.length !next <> nv then ok_layers := false);
    frontier := !next
  done;
  let m = !depth + 1 in
  if Array.exists (fun l -> l < 0) layer then ok_layers := false;
  (* the vertex of a new check: its layer-0 ancestor *)
  let vertex = Array.make nnew (-1) in
  List.iter (fun i -> vertex.(i) <- i) l0;
  let rec root i =
    if vertex.(i) >= 0 then vertex.(i)
    else
      let r = if below.(i) >= 0 then root below.(i) else -1 in
      vertex.(i) <- r;
      r
  in
  Array.iteri (fun i _ -> ignore (root i)) news;
  (* the layer of an edge qubit (not vertical): the common layer of the new checks it lies in *)
  let edge_layer x =
    match on.(x) with
    | [] -> -1
    | i :: rest -> if List.for_all (fun j -> layer.(j) = layer.(i)) rest then layer.(i) else -1
  in
  let edge_set x = List.sort compare (List.map (fun i -> vertex.(i)) on.(x)) in
  let edges = List.filter (fun x -> not is_vert.(x)) (List.init a Fun.id) in
  if List.exists (fun x -> edge_layer x < 0) edges then ok_layers := false;
  (* faces pair an edge with its copy one layer up, through the vertical qubits of its vertices; cycles pair
     parallel edges of one layer *)
  let up = Hashtbl.create 256 and cyc = ref [] and ok_flux = ref true in
  List.iter
    (fun ks ->
      let es = List.filter (fun x -> not is_vert.(x)) ks and vs = List.filter (fun x -> is_vert.(x)) ks in
      match (es, vs) with
      | [ x; y ], [] when edge_layer x = edge_layer y && edge_set x = edge_set y -> cyc := (x, y) :: !cyc
      | [ x; y ], _ ->
          let x, y = if edge_layer x <= edge_layer y then (x, y) else (y, x) in
          let lx = edge_layer x in
          let want =
            List.sort compare
              (List.filter_map
                 (fun i ->
                   if layer.(i) = lx then
                     List.find_opt
                       (fun v -> is_vert.(v) && List.exists (fun j -> layer.(j) = lx + 1) on.(v))
                       (let _, _, anc = news.(i) in
                        anc)
                   else None)
                 on.(x))
          in
          if
            edge_layer y = lx + 1
            && edge_set x = edge_set y
            && List.sort compare vs = want
            && not (Hashtbl.mem up x)
          then Hashtbl.replace up x y
          else ok_flux := false
      | _ -> ok_flux := false)
    fluxes;
  let per_layer l = List.filter (fun x -> edge_layer x = l) edges in
  let layers_same =
    List.for_all (fun l -> List.length (per_layer l) = List.length (per_layer 0)) (List.init m Fun.id)
  in
  let faces_complete = List.for_all (fun x -> edge_layer x = m - 1 || Hashtbl.mem up x) edges in
  ob "length-m thickening of the layer-0 skeleton (every vertex and edge in each layer, every face)"
    (!ok_layers && !ok_flux && layers_same && faces_complete)
    (Printf.sprintf "m = %d layers of %d vertices and %d edges, %d faces, %d cycles" m nv
       (List.length (per_layer 0))
       (Hashtbl.length up) (List.length !cyc));
  (* the skeleton: layer-0 vertices and edges; core edges deform a check, the others are augmentation edges *)
  let core = List.filter (fun x -> List.exists (fun (_, k) -> k = x) deforms) (per_layer 0) in
  let augs = List.filter (fun x -> not (List.mem x core)) (per_layer 0) in
  let stabs = Array.of_list code.Code.stabs in
  let site i =
    let _, s, _ = news.(i) in
    Option.get s
  in
  let core_ok =
    List.for_all
      (fun x ->
        let ci, _ = List.find (fun (_, k) -> k = x) deforms in
        let want =
          List.sort compare
            (List.filter
               (fun i ->
                 let l, q = site i in
                 match Code.letter_at stabs.(ci) q with Some pl -> pl <> code_pauli l | None -> false)
               l0)
        in
        List.sort compare on.(x) = want)
      core
  in
  let all_anti =
    List.for_all
      (fun i ->
        let l, q = site i in
        List.for_all
          (fun ci ->
            match Code.letter_at stabs.(ci) q with
            | Some pl when pl <> code_pauli l -> List.exists (fun (c, _) -> c = ci) deforms
            | _ -> true)
          (List.init (Array.length stabs) Fun.id))
      l0
  in
  ob "core hyperedges are the checks that anticommute with a vertex, each attached to its check"
    (core_ok && all_anti)
    (Printf.sprintf "%d core edges" (List.length core));
  (* information vertices: the meeting qubit of each measured label's X and Z rows *)
  let lx = Array.of_list code.Code.log_x and lz = Array.of_list code.Code.log_z in
  let meet s = List.filter (fun q -> List.mem q (Code.support lx.(s))) (Code.support lz.(s)) in
  let vertex_of_qubit = Hashtbl.create 256 in
  List.iter (fun i -> Hashtbl.replace vertex_of_qubit (snd (site i)) i) l0;
  let kc = Lp_canonical.canonical_count can in
  let info_sets =
    List.map
      (fun (_, ops, _) ->
        List.filter_map
          (fun (_, s) ->
            if s mod k1 < kc then match meet s with [ q ] -> Hashtbl.find_opt vertex_of_qubit q | _ -> None
            else None)
          ops)
      gives
  in
  let info_all = List.concat info_sets in
  let aug_groups = Hashtbl.create 64 in
  List.iter
    (fun x ->
      let key = edge_set x in
      Hashtbl.replace aug_groups key (1 + Option.value ~default:0 (Hashtbl.find_opt aug_groups key)))
    augs;
  let aug_ok =
    Hashtbl.fold
      (fun key _ acc ->
        acc && match key with [ p; q ] -> List.mem p info_all && List.mem q info_all | _ -> false)
      aug_groups true
  in
  let t = Hashtbl.fold (fun _ c acc -> min acc c) aug_groups max_int in
  (* each product's information vertices are joined by its augmentation pairs *)
  let connected set =
    match set with
    | [] | [ _ ] -> true
    | x :: _ ->
        let reach = Hashtbl.create 8 in
        let rec go v =
          if not (Hashtbl.mem reach v) then begin
            Hashtbl.replace reach v ();
            Hashtbl.iter
              (fun key _ ->
                match key with
                | [ p; q ] when p = v && List.mem q set -> go q
                | [ p; q ] when q = v && List.mem p set -> go p
                | _ -> ())
              aug_groups
          end
        in
        go x;
        List.for_all (Hashtbl.mem reach) set
  in
  let cross =
    Hashtbl.fold
      (fun key _ acc ->
        acc
        ||
        match key with
        | [ p; q ] -> not (List.exists (fun set -> List.mem p set && List.mem q set) info_sets)
        | _ -> true)
      aug_groups false
  in
  let cycles_ok =
    Hashtbl.fold
      (fun key c acc ->
        acc
        &&
        (* the copies of a pair in each layer are chained by c - 1 cycles *)
        List.length (List.filter (fun (x, _) -> edge_set x = key) !cyc) = (c - 1) * m)
      aug_groups true
  in
  ob
    "augmentation edges of weight 2 on information vertices, joining each product, in parallel copies with \
     their cycles"
    (aug_ok && (not cross) && List.for_all connected info_sets && cycles_ok && distinct info_all)
    (if Hashtbl.length aug_groups = 0 then "no augmentation edge"
     else Printf.sprintf "%d pairs, least multiplicity t = %d" (Hashtbl.length aug_groups) t);
  (* the classical skeleton: with the code's checks those of the seed, the core edges restricted to the
     vertices that are not information vertices are columns of copies of B(A') *)
  let hx, hz = Lp_canonical.checks can.Lp_canonical.cseed in
  let seed_checks =
    Array.to_list (Array.map (Code.uniform Code.PX) hx) @ Array.to_list (Array.map (Code.uniform Code.PZ) hz)
  in
  let nchk = List.length seed_checks in
  let seed_arr = Array.of_list seed_checks in
  let same_code =
    blocks * nchk = Array.length stabs
    &&
    let ok = ref true in
    Array.iteri
      (fun i (y : Code.oper) ->
        let x = seed_arr.(i mod nchk) and off = i / nchk * n1 in
        if
          List.sort compare (List.map (fun (q, pl) -> (q + off, pl)) x.Code.sites)
          <> List.sort compare y.Code.sites
        then ok := false)
      stabs;
    !ok
  in
  let snd_ = Lp_canonical.soundness can in
  let s = can.Lp_canonical.cseed in
  let nc = Lp_canonical.cols_ s and l = s.Lp_canonical.l in
  (* a vertex that is not an information vertex sits on a pivot fibre of the left block: (p, j) for a Z letter,
     (i, p) for an X letter *)
  let pivot_fibres =
    List.for_all
      (fun i ->
        List.mem i info_all
        ||
        let lt, q = site i in
        let q = q mod n1 in
        q < Lp_canonical.left_qubits s
        &&
        let f = q / l in
        let fa = f / nc and fb = f mod nc in
        match lt with
        | Qppm_ast.Z -> List.mem fa can.Lp_canonical.pivots && List.mem fb can.Lp_canonical.info
        | _ -> List.mem fb can.Lp_canonical.pivots && List.mem fa can.Lp_canonical.info)
      l0
  in
  let monomial = Array.for_all (Array.for_all (fun p -> List.length p = 1)) s.Lp_canonical.a in
  let no_aug = Hashtbl.length aug_groups = 0 in
  let lambda = if monomial && Lp_canonical.rows_ s >= 2 && (no_aug || t >= 2) then 2 else 1 in
  ob
    "the declared code is the seed's code and the other vertices lie on pivot fibres (the skeleton is the \
     punctured classical code)"
    (same_code && pivot_fibres)
    (Printf.sprintf "seed %s, pivots {%s}" s.Lp_canonical.sname
       (String.concat "," (List.map string_of_int can.Lp_canonical.pivots)));
  (* no logical operator on the ancilla: the merged code keeps k - (measured operators) logical qubits *)
  let nq = n + a in
  let grouped = group_deformations ~checks:(Array.length stabs) ~ancilla:a deforms in
  let base_rows =
    Array.to_list
      (Array.mapi
         (fun i (o : Code.oper) ->
           { o with Code.sites = o.Code.sites @ List.map (fun x -> (n + x, Code.PZ)) grouped.(i) })
         stabs)
  in
  let new_rows =
    Array.to_list
      (Array.map
         (fun (neg, st, anc) ->
           {
             Code.negative = neg;
             sites =
               (match st with Some (lt, q) -> [ (q, code_pauli lt) ] | None -> [])
               @ List.map (fun x -> (n + x, Code.PX)) anc;
           })
         news)
  in
  let flux_rows =
    List.map (fun ks -> { Code.negative = false; sites = List.map (fun x -> (n + x, Code.PZ)) ks }) fluxes
  in
  let merged = base_rows @ new_rows @ flux_rows in
  let rank, consistent = Code.symplectic_analysis nq merged in
  let merged_k = nq - rank in
  ob "no logical operator on the ancilla (merged logical qubits = k - measured operators)"
    (consistent && merged_k = code.Code.k - List.length gives)
    (Printf.sprintf "merged code [[%d, %d]], data code k = %d, %d operators measured" nq merged_k code.Code.k
       (List.length gives));
  (* the theorem's numeric hypotheses *)
  (match snd_.Lp_canonical.gamma with
  | Some g ->
      let t_eff = if no_aug then max_int else t in
      ob
        "Theorem formal-surgery-distance-preserving (ii): soundness (t, 1/gamma_A), m t >= d and m >= gamma_A"
        (same_code && pivot_fibres && m >= g && (t_eff = max_int || m * t_eff >= d))
        (Printf.sprintf "gamma_A = %d, m = %d, t = %s, d = %d" g m
           (if t_eff = max_int then "unbounded (no augmentation)" else string_of_int t_eff)
           d)
  | None ->
      ob "Theorem formal-surgery-distance-preserving (iii): least syndrome weight lambda with m lambda >= d"
        (same_code && pivot_fibres && m * lambda >= d)
        (Printf.sprintf "lambda >= %d (monomial seed: %b), m = %d, d = %d" lambda monomial m d));
  (* the merged code's degrees *)
  let deg = Array.make nq 0 in
  List.iter (fun (o : Code.oper) -> List.iter (fun (q, _) -> deg.(q) <- deg.(q) + 1) o.Code.sites) merged;
  let wmax rows = List.fold_left (fun acc (o : Code.oper) -> max acc (List.length o.Code.sites)) 0 rows in
  let bdeg = Array.make n 0 in
  Array.iter (fun (o : Code.oper) -> List.iter (fun (q, _) -> bdeg.(q) <- bdeg.(q) + 1) o.Code.sites) stabs;
  {
    obligations = List.rev !obs;
    vertex_checks = nnew;
    ancilla_qubits = a;
    flux_checks = List.length fluxes;
    check_weight = wmax merged;
    qubit_degree = Array.fold_left max 0 deg;
    base_check_weight = wmax code.Code.stabs;
    base_qubit_degree = Array.fold_left max 0 bdeg;
    merged_logicals = merged_k;
    r_layers = m;
    r_copies = (if no_aug then 0 else t);
    r_gamma = snd_.Lp_canonical.gamma;
    r_lambda = lambda;
  }
