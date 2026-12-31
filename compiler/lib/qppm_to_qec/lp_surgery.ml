(* Thickened hypergraph surgery for a code with a canonical logical basis: parallel measurement of logically
   disjoint Pauli products on one block (Zheng, Zheng, Jiang and Xu, arXiv:2607.28605v2: Definition
   main-LP-intracolumn-hyerpgraph-surgery, Definition bridging-hypergraph-surgery, Definition
   length-m-thickening, Theorem formal-surgery-distance-preserving).

   [build] reads everything from the declared code. A product is a list of X or Z logicals on distinct labels, no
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

   Entry points: [build], [certify]. *)
open Qec_ast
open Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

type built = {
  part : surgery_part;
  system : surgery_system;
  vertices : int; (* skeleton vertices *)
  core : int; (* core hyperedges *)
  aug : int; (* augmentation edges, copies counted *)
  layers : int;
  copies : int;
  extra : (Qppm_ast.pkind * int) list list; (* declared rows the window measures beside the products *)
  info_vertex : (int * int) list; (* measured label -> its information vertex *)
  ext_faces : (int list * (int * int) list) list;
      (* with external labels: the faces that hold an external information vertex, as part ancilla and the
         (label, layer) vertical qubits a system supplies as bridges *)
}

let letter_code = code_pauli

(* The window of [products] on one block of [code]. *)
let build ?kc ?(external_ : int list = []) ~(name : string) ~(layers : int) ~(copies : int)
    (code : Code.block) (products : (Qppm_ast.pkind * int) list list) : built =
  if layers < 1 then refuse "%s: %d layers" name layers;
  if copies < 1 then refuse "%s: %d copies" name copies;
  let n = code.Code.n and k = code.Code.k in
  (* [kc]: the canonical labels are those below it (the residual pairs of a code with k > r^2 l come after) *)
  let kc = match kc with Some c -> c | None -> k in
  let lx = Array.of_list code.Code.log_x and lz = Array.of_list code.Code.log_z in
  let seen = Hashtbl.create 64 in
  List.iteri
    (fun j p ->
      if p = [] then refuse "%s: product %d is empty" name j;
      List.iter
        (fun (l, s) ->
          if l = Qppm_ast.Y then
            refuse
              "%s: product %d has a Y factor (the one-way permutation of the paper's Lemma \
               hypergraph-intertwining-one-way is not built)"
              name j;
          if s < 0 || s >= k then refuse "%s: product %d names label %d of %d" name j s k;
          if Hashtbl.mem seen s then
            refuse "%s: label %d is in two factors: the products are not logically disjoint" name s;
          Hashtbl.replace seen s l)
        p)
    products;
  let row (l, s) = match l with Qppm_ast.X -> lx.(s) | _ -> lz.(s) in
  (* the information qubit of a label: the one qubit where its X and Z rows meet *)
  let info s =
    let xs = Code.support lx.(s) in
    match List.filter (fun q -> List.mem q xs) (Code.support lz.(s)) with
    | [ q ] -> q
    | l ->
        refuse "%s: the X and Z rows of label %d meet on %d qubits (a canonical basis meets on one)" name s
          (List.length l)
  in
  let info_of = Hashtbl.create 64 in
  List.iter (fun p -> List.iter (fun (_, s) -> Hashtbl.replace info_of s (info s)) p) products;
  (* The vertices. A measured row of letter L lies in one column (Z) or row (X) of the code: the canonical rows
     of letter L that share qubits with it, transitively. The vertices of that column are all its qubits but the
     information qubits of the labels not measured there: the classical code of the column, punctured on the
     unmeasured information coordinates and on nothing else (the paper's remark after Lemma
     monomial-matrix-no-ancilla-logical: a puncture that keeps the rank of the incidence leaves no logical
     operator on the ancilla). *)
  let letter = Array.make n None in
  let set q l s =
    match letter.(q) with
    | None -> letter.(q) <- Some l
    | Some l' when l' = l -> ()
    | Some _ ->
        refuse "%s: data qubit %d carries X in one measured column and Z in another (label %d)" name q s
  in
  let by_qubit l =
    let t = Array.make n [] in
    for s = 0 to kc - 1 do
      List.iter (fun q -> t.(q) <- s :: t.(q)) (Code.support (row (l, s)))
    done;
    t
  in
  let tz = lazy (by_qubit Qppm_ast.Z) and tx = lazy (by_qubit Qppm_ast.X) in
  let done_ = Hashtbl.create 16 in
  List.iter
    (fun p ->
      List.iter
        (fun (l, s) ->
          if s >= kc then List.iter (fun q -> set q l s) (Code.support (row (l, s)))
          else if not (Hashtbl.mem done_ (l, s)) then begin
            let t = Lazy.force (if l = Qppm_ast.X then tx else tz) in
            let comp = Hashtbl.create 64 and queue = Queue.create () in
            Hashtbl.replace comp s ();
            Queue.add s queue;
            while not (Queue.is_empty queue) do
              let u = Queue.pop queue in
              List.iter
                (fun q ->
                  List.iter
                    (fun u' ->
                      if not (Hashtbl.mem comp u') then (
                        Hashtbl.replace comp u' ();
                        Queue.add u' queue))
                    t.(q))
                (Code.support (row (l, u)))
            done;
            let unmeasured = Hashtbl.create 64 in
            Hashtbl.iter
              (fun u () ->
                Hashtbl.replace done_ (l, u) ();
                if Hashtbl.find_opt seen u <> Some l then Hashtbl.replace unmeasured (info u) ())
              comp;
            Hashtbl.iter
              (fun u () ->
                List.iter
                  (fun q -> if not (Hashtbl.mem unmeasured q) then set q l s)
                  (Code.support (row (l, u))))
              comp
          end)
        p)
    products;
  let qs = Array.of_list (List.filter (fun q -> letter.(q) <> None) (List.init n Fun.id)) in
  let nv = Array.length qs in
  let qpos = Array.make n (-1) in
  Array.iteri (fun i q -> qpos.(q) <- i) qs;
  let lq q = Option.get letter.(q) in
  (* an information vertex belongs to its label alone among the measured rows *)
  let count = Array.make n 0 in
  List.iter
    (fun p -> List.iter (fun f -> List.iter (fun q -> count.(q) <- count.(q) + 1) (Code.support (row f))) p)
    products;
  Hashtbl.iter
    (fun s q ->
      if count.(q) <> 1 then
        refuse "%s: the information qubit %d of label %d lies in %d measured rows" name q s count.(q))
    info_of;
  (* core hyperedges: the checks that anticommute with a vertex's letter *)
  let stabs = Array.of_list code.Code.stabs in
  let core = ref [] in
  Array.iteri
    (fun i (o : Code.oper) ->
      let anti =
        List.sort_uniq compare
          (List.filter_map
             (fun (q, pl) -> if qpos.(q) >= 0 && pl <> letter_code (lq q) then Some qpos.(q) else None)
             o.Code.sites)
      in
      if anti <> [] then core := (i, anti) :: !core)
    stabs;
  let core = Array.of_list (List.rev !core) in
  let ne = Array.length core in
  (* augmentation: consecutive labels of a product, [copies] parallel edges each *)
  let pairs =
    List.concat_map
      (fun p ->
        let rec go = function
          | (_, s) :: ((_, s') :: _ as rest) ->
              (qpos.(Hashtbl.find info_of s), qpos.(Hashtbl.find info_of s')) :: go rest
          | _ -> []
        in
        go p)
      products
  in
  let pairs = Array.of_list pairs in
  let np = Array.length pairs in
  let na = np * copies in
  (* the kernel of the skeleton is the products' span, or that and declared rows supported on the vertices *)
  let product_vec p =
    let v = bv nv in
    List.iter (fun f -> List.iter (fun q -> flip v qpos.(q)) (Code.support (row f))) p;
    v
  in
  let skeleton =
    Array.to_list (Array.map (fun (_, anti) -> bits_of nv anti) core)
    @ Array.to_list (Array.map (fun (a, b) -> bits_of nv [ a; b ]) pairs)
  in
  let kernel = Lp_canonical.kernel nv skeleton in
  let pvecs = List.map product_vec products in
  List.iteri
    (fun j v ->
      if List.exists (fun r -> dot r v = 1) skeleton then
        refuse "%s: product %d is not in the kernel of the skeleton (internal)" name j)
    pvecs;
  let reduce, add, _ = Lp_canonical.echelon nv in
  List.iter (fun v -> if not (add v) then refuse "%s: the products are dependent" name) pvecs;
  let extra = ref [] in
  if List.length kernel > List.length products then begin
    (* declared rows outside the products whose support lies on vertices of their letter: candidates for the rest *)
    let cand =
      List.concat
        (List.init k (fun s ->
             if Hashtbl.mem seen s then []
             else
               List.filter
                 (fun (l, s) -> List.for_all (fun q -> qpos.(q) >= 0 && lq q = l) (Code.support (row (l, s))))
                 [ (Qppm_ast.X, s); (Qppm_ast.Z, s) ]))
    in
    List.iter
      (fun f ->
        let v = product_vec [ f ] in
        if List.for_all (fun r -> dot r v = 0) skeleton && add v then extra := [ f ] :: !extra)
      cand;
    List.iter
      (fun u ->
        if Lp_canonical.weight nv (reduce u) <> 0 then
          refuse
            "%s: the measured supports carry a codeword that is neither a product nor a declared row: the \
             window would measure an operator it cannot name"
            name)
      kernel
  end;
  let extra = List.rev !extra in
  let gives_ops = products @ extra in
  let gives_vecs = pvecs @ List.map product_vec extra in
  (* [external_]: labels whose information vertex is joined to another block by a system's bridges. Its vertical
     qubits and the faces that hold them are the system's (bridge qubits and system flux rows), so that every
     row stays in one slot; the part has neither. *)
  let ext_of = Hashtbl.create 8 in
  List.iter
    (fun sx ->
      match Hashtbl.find_opt info_of sx with
      | Some q -> Hashtbl.replace ext_of qpos.(q) sx
      | None -> refuse "%s: external label %d is not measured" name sx)
    external_;
  if external_ <> [] && np > 0 then refuse "%s: a part with external labels measures single labels only" name;
  let is_ext v = Hashtbl.mem ext_of v in
  let vidx = Array.make nv (-1) in
  let nvv = ref 0 in
  for v = 0 to nv - 1 do
    if not (is_ext v) then (
      vidx.(v) <- !nvv;
      incr nvv)
  done;
  let nvv = !nvv in
  (* the ancilla: per layer the core edges then the augmentation edges; then the vertical qubits *)
  let m = layers in
  let per = ne + na in
  let core_q e l = (l * per) + e and aug_q g l = (l * per) + ne + g in
  let vert_q v l = (m * per) + (l * nvv) + vidx.(v) in
  let a = (m * per) + ((m - 1) * nvv) in
  let at_vertex = Array.make nv [] in
  (* skeleton edges (core index, or ne + aug index) at each vertex *)
  Array.iteri (fun e (_, anti) -> List.iter (fun v -> at_vertex.(v) <- e :: at_vertex.(v)) anti) core;
  Array.iteri
    (fun pi (x, y) ->
      for c = 0 to copies - 1 do
        let g = ne + (pi * copies) + c in
        at_vertex.(x) <- g :: at_vertex.(x);
        at_vertex.(y) <- g :: at_vertex.(y)
      done)
    pairs;
  let new_index v l = (l * nv) + v in
  let anc_of v l =
    List.sort compare
      (List.map (fun e -> (l * per) + e) at_vertex.(v)
      @ (if l >= 1 && not (is_ext v) then [ vert_q v (l - 1) ] else [])
      @ if l <= m - 2 && not (is_ext v) then [ vert_q v l ] else [])
  in
  let news =
    List.concat
      (List.init m (fun l ->
           List.init nv (fun v ->
               PrNew (false, (if l = 0 then Some (lq qs.(v), qs.(v)) else None), anc_of v l))))
  in
  let deforms = Array.to_list (Array.mapi (fun e (i, _) -> PrDeform (i, core_q e 0)) core) in
  let edge_vertices x =
    if x < ne then snd core.(x)
    else
      let p, q = pairs.((x - ne) / copies) in
      [ p; q ]
  in
  let all_faces =
    List.concat
      (List.init
         (max 0 (m - 1))
         (fun l ->
           List.init per (fun x ->
               let vs = edge_vertices x in
               ( List.sort compare
                   ([ (l * per) + x; ((l + 1) * per) + x ]
                   @ List.filter_map (fun v -> if is_ext v then None else Some (vert_q v l)) vs),
                 List.filter_map (fun v -> Option.map (fun sx -> (sx, l)) (Hashtbl.find_opt ext_of v)) vs ))))
  in
  let faces = List.filter_map (fun (ks, ext) -> if ext = [] then Some (PrFlux ks) else None) all_faces in
  let ext_faces = List.filter (fun (_, ext) -> ext <> []) all_faces in
  let cycles =
    List.concat
      (List.init m (fun l ->
           List.concat
             (List.init np (fun pi ->
                  List.init (copies - 1) (fun c ->
                      PrFlux [ aug_q ((pi * copies) + c) l; aug_q ((pi * copies) + c + 1) l ])))))
  in
  let gives =
    List.mapi
      (fun j (ops, v) ->
        PrGives
          ( j,
            false,
            ops,
            List.concat (List.init m (fun l -> List.map (fun x -> new_index x l) (ones nv v))),
            [] ))
      (List.combine gives_ops gives_vecs)
  in
  (* frame rows: for a basis of the declared-row products that commute with what is measured, the readout bits
     z with z . anc(new check) = [the operator anticommutes with that check's data letter] *)
  let nl = 2 * k in
  let lab j = if j < k then (Qppm_ast.X, j) else (Qppm_ast.Z, j - k) in
  let nnew = m * nv in
  let f_row =
    Array.init nl (fun j ->
        let o = row (lab j) in
        let b = bv nnew in
        List.iter
          (fun (q, pl) -> if qpos.(q) >= 0 && pl <> letter_code (lq q) then flip b qpos.(q))
          o.Code.sites;
        b)
  in
  let measured = List.map (fun ops -> product_of_rows n code ops) gives_ops in
  let lstr = Array.init nl (fun j -> of_oper n (row (lab j))) in
  let eqs =
    List.map
      (fun p -> bits_of nl (List.filter (fun j -> not (commute lstr.(j) p)) (List.init nl Fun.id)))
      measured
  in
  let inc = List.concat (List.init m (fun l -> List.init nv (fun v -> bits_of a (anc_of v l)))) in
  let fs = lazy (solver a inc) in
  let freduce, fadd, _ = Lp_canonical.echelon nnew in
  ignore freduce;
  let bys =
    List.filter_map
      (fun u ->
        let js = ones nl u in
        let fv = bv nnew in
        List.iter (fun j -> xor_into fv f_row.(j)) js;
        if not (fadd fv) then None
        else begin
          let flipped = ones nnew fv in
          (* two information vertices joined by an augmentation pair: one of its layer-0 copies *)
          let direct =
            match flipped with
            | [ x; y ] ->
                let rec find pi =
                  if pi >= np then None
                  else
                    let p, q = pairs.(pi) in
                    if (p = x && q = y) || (p = y && q = x) then Some [ aug_q (pi * copies) 0 ]
                    else find (pi + 1)
                in
                find 0
            | _ -> None
          in
          match direct with
          | Some bits -> Some (PrBy (List.map lab js, bits))
          | None -> (
              match (Lazy.force fs).solve flipped with
              | Some z -> Some (PrBy (List.map lab js, ones a z))
              | None -> refuse "%s: no frame row for a preserved operator (internal)" name)
        end)
      (null_space nl eqs)
  in
  let rank_inc = Lp_canonical.rank_of a inc in
  let part =
    {
      pname = name;
      pcode = code.Code.name;
      psites = nv;
      pancilla = a;
      pcokernel = a - rank_inc;
      prows = (PrInit (0, a) :: news) @ deforms @ faces @ cycles @ gives @ bys @ [ PrRead (0, a) ];
      pfamily = None;
    }
  in
  let system =
    {
      sname = name ^ "Sys";
      smeasures = List.length gives_ops;
      sbridges = 0;
      srows = SrSlot (0, 1, name) :: List.mapi (fun j _ -> SrProduct (j, [ (0, j) ])) gives_ops;
      sfamily = None;
    }
  in
  {
    part;
    system;
    vertices = nv;
    core = ne;
    aug = na;
    layers = m;
    copies;
    extra;
    info_vertex = Hashtbl.fold (fun sx q acc -> (sx, qpos.(q)) :: acc) info_of [];
    ext_faces;
  }

(* A product of a data block's label with a port block's label, for several ports at once *)
type star = {
  parts : surgery_part list; (* the data part, then one part per distinct port factor *)
  ssystem : surgery_system; (* slot 0 the data block, slot j + 1 the port block of product j *)
  bridges : int;
  sextra : (int * (Qppm_ast.pkind * int)) list;
      (* declared rows a slot's window measures beside the products,
                                                     in the order of the system's products after the first [np] *)
}

(* The window measuring, for each j, the product of a factor on the data block and a factor on a port block:
   product j is its data factor, the port block it names (0, 1, ..: slot 1, 2, .. of the system) and its factor
   there.  A port block may hold the factors of several products, on different labels.  Each slot's part is its
   own thickened gadget for its factors alone; the two information vertices of a product are joined, in every
   layer, by [copies] parallel bridge qubits. The vertical qubits of those two vertices are bridge qubits too, and
   the faces and cycles that hold bridge qubits are flux rows of the system, each in the round of one slot: the
   faces of a bridge and the cycles of its copies with the port's, the faces of a slot's core edges through an
   information vertex with that slot's.  Two port blocks with the same factors in the same order have one part. *)
let build_ports ?kc ?port_kc ~(name : string) ~(layers : int) ~(copies : int) (data : Code.block)
    (port : Code.block) (products : ((Qppm_ast.pkind * int) * (int * (Qppm_ast.pkind * int))) list) : star =
  let m = layers and t = copies in
  let np = List.length products in
  if np = 0 then refuse "%s: no product" name;
  let dpart =
    build ?kc
      ~external_:(List.map (fun ((_, sx), _) -> sx) products)
      ~name:(name ^ "D") ~layers ~copies data
      (List.map (fun (d, _) -> [ d ]) products)
  in
  let products = Array.of_list products in
  let slot j = fst (snd products.(j)) and pfac j = snd (snd products.(j)) in
  let nslots = 1 + Array.fold_left (fun acc (_, (sl, _)) -> max acc sl) (-1) products in
  (* the factors of each port block, in the order of the products *)
  let facs = Array.make nslots [] in
  Array.iteri
    (fun j _ ->
      if slot j < 0 then refuse "%s: product %d names port block %d" name j (slot j);
      facs.(slot j) <- pfac j :: facs.(slot j))
    products;
  let facs = Array.map List.rev facs in
  Array.iteri (fun sl l -> if l = [] then refuse "%s: port block %d has no product" name sl) facs;
  let pkinds = List.sort_uniq compare (Array.to_list facs) in
  let pparts =
    List.mapi
      (fun i fl ->
        ( fl,
          build ?kc:port_kc ~external_:(List.map snd fl) ~name:(Printf.sprintf "%sP%d" name i) ~layers ~copies
            port
            (List.map (fun f -> [ f ]) fl) ))
      pkinds
  in
  let pb sl = List.assoc facs.(sl) pparts in
  (* product j's factor is the gives [gof j] of its port block's part *)
  let gof j =
    let rec at i = function
      | f :: r -> if f = pfac j then i else at (i + 1) r
      | [] -> refuse "%s: internal" name
    in
    at 0 facs.(slot j)
  in
  (* the declared rows a slot's own window measures beside its factors (the pivot-only codewords of a seed whose
     pivot block is not invertible): products of the system on that slot alone, after the bridged ones. A part's
     gives rows are its factors, then these. *)
  let one what = function
    | [ f ] -> f
    | _ -> refuse "%s: %s also measures a product of declared rows (internal)" name what
  in
  let extras =
    List.mapi (fun e ops -> (0, np + e, one "the data block's window" ops)) dpart.extra
    @ List.concat
        (List.init nslots (fun sl ->
             List.mapi
               (fun e ops -> (sl + 1, List.length facs.(sl) + e, one "a port block's window" ops))
               (pb sl).extra))
  in
  (* bridge ids of product j: the data vertex's vertical qubits, its copies layer by layer, the port's vertical
     qubits *)
  let stride = (m * t) + (2 * (m - 1)) in
  let vd j l = (j * stride) + l in
  let aug j i l = (j * stride) + (m - 1) + (l * t) + i in
  let vp j l = (j * stride) + (m - 1) + (m * t) + l in
  let nb = np * stride in
  let dnew j l =
    let (_, sx), _ = products.(j) in
    (l * dpart.vertices) + List.assoc sx dpart.info_vertex
  in
  let pnew j l =
    let _, sx = pfac j in
    let b = pb (slot j) in
    (l * b.vertices) + List.assoc sx b.info_vertex
  in
  let bridge_rows =
    List.concat
      (List.init np (fun j ->
           List.concat
             (List.init m (fun l ->
                  List.init t (fun i -> (aug j i l, [ (0, dnew j l); (slot j + 1, pnew j l) ]))))
           @ List.init (m - 1) (fun l -> (vd j l, [ (0, dnew j l); (0, dnew j (l + 1)) ]))
           @ List.init (m - 1) (fun l -> (vp j l, [ (slot j + 1, pnew j l); (slot j + 1, pnew j (l + 1)) ]))))
  in
  let bridge_rows = List.sort compare bridge_rows in
  let of_label = Hashtbl.create 16 and of_port = Hashtbl.create 16 in
  Array.iteri
    (fun j ((_, sx), (sl, (_, px))) ->
      Hashtbl.replace of_label sx j;
      Hashtbl.replace of_port (sl, px) j)
    products;
  let flux =
    (* the data block's core faces through its information vertices *)
    List.map
      (fun (ks, ext) ->
        SrFlux (0, ks, List.sort compare (List.map (fun (sx, l) -> vd (Hashtbl.find of_label sx) l) ext)))
      dpart.ext_faces
    @ List.concat
        (List.init nslots (fun sl ->
             (* a port block's core faces through its information vertices, then for each of its products the bridge's
           faces and the cycles of its copies *)
             List.map
               (fun (ks, ext) ->
                 SrFlux
                   ( sl + 1,
                     ks,
                     List.sort compare (List.map (fun (px, l) -> vp (Hashtbl.find of_port (sl, px)) l) ext) ))
               (pb sl).ext_faces
             @ List.concat
                 (List.init np (fun j ->
                      if slot j <> sl then []
                      else
                        List.concat
                          (List.init (m - 1) (fun l ->
                               List.init t (fun i ->
                                   SrFlux
                                     ( sl + 1,
                                       [],
                                       List.sort compare [ aug j i l; aug j i (l + 1); vd j l; vp j l ] ))))
                        @ List.concat
                            (List.init m (fun l ->
                                 List.init (t - 1) (fun i ->
                                     SrFlux (sl + 1, [], [ aug j i l; aug j (i + 1) l ]))))))))
  in
  let anti = function Qppm_ast.Z -> Qppm_ast.X | _ -> Qppm_ast.Z in
  let bys =
    List.init np (fun j ->
        let (dl, ds), (sl, (pl, ps)) = products.(j) in
        SrBy ([ (0, anti dl, ds); (sl + 1, anti pl, ps) ], [ SbBridge (aug j 0 0) ]))
  in
  (* slots: the data part, then runs of port slots with one part *)
  let pname sl = (pb sl).part.pname in
  let rec runs sl =
    if sl >= nslots then []
    else
      let rec stop e = if e < nslots && pname e = pname sl then stop (e + 1) else e in
      let e = stop sl in
      SrSlot (sl + 1, e + 1, pname sl) :: runs e
  in
  let srows =
    (SrSlot (0, 1, dpart.part.pname) :: runs 0)
    @ List.init np (fun j -> SrProduct (j, [ (0, j); (slot j + 1, gof j) ]))
    @ List.mapi (fun i (sl, g, _) -> SrProduct (np + i, [ (sl, g) ])) extras
    @ List.map (fun (b, l) -> SrBridge (b, l)) bridge_rows
    @ flux @ bys
  in
  {
    parts = dpart.part :: List.map (fun (_, b) -> b.part) pparts;
    ssystem =
      { sname = name ^ "Sys"; smeasures = np + List.length extras; sbridges = nb; srows; sfamily = None };
    bridges = nb;
    sextra = List.map (fun (sl, _, f) -> (sl, f)) extras;
  }

(* a port block a product: product j with the block j *)
let build_star ?kc ?port_kc ~(name : string) ~(layers : int) ~(copies : int) (data : Code.block)
    (port : Code.block) (products : ((Qppm_ast.pkind * int) * (Qppm_ast.pkind * int)) list) : star =
  build_ports ?kc ?port_kc ~name ~layers ~copies data port (List.mapi (fun j (d, f) -> (d, (j, f))) products)

(* The slots of a star as one part on one code: the blocks side by side, the parts' ancilla slot after slot and
   then the bridge qubits, every row with its indices moved. [certify] reads the obligations of the whole window
   from it. *)
let joint (codes : Code.block array) (st : star) : Code.block * surgery_part =
  let slot_part = Array.make (Array.length codes) None in
  List.iter
    (function
      | SrSlot (lo, hi, pn) ->
          for i = lo to hi - 1 do
            slot_part.(i) <- List.find_opt (fun (p : surgery_part) -> p.pname = pn) st.parts
          done
      | _ -> ())
    st.ssystem.srows;
  let parts = Array.map (function Some p -> p | None -> refuse "joint: a slot without a part") slot_part in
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
    st.ssystem.srows;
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
        st.ssystem.srows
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
                  | None -> refuse "joint: product %d names an undeclared gives" j)
                ([], []) l
            in
            Some (PrGives (j, false, ops, ns_, []))
        | _ -> None)
      st.ssystem.srows
  in
  let a = a_parts + st.ssystem.sbridges in
  ( code,
    {
      pname = st.ssystem.sname;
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
                 match Code.letter_at stabs.(ci) q with Some pl -> pl <> letter_code l | None -> false)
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
            | Some pl when pl <> letter_code l -> List.exists (fun (c, _) -> c = ci) deforms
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
               (match st with Some (lt, q) -> [ (q, letter_code lt) ] | None -> [])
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
