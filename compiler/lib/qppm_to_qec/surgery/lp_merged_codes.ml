(* The merged code of a surgery on lifted-product codes: one block, several ports, a star. *)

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
