(* The canonical extractor of a canonical lifted-product code: one fixed ancilla graph that measures any product of
   the canonical logicals of one letter on a block, by masking its connections to the data (Zheng, Zheng, Jiang
   and Xu, arXiv:2607.28605v2: Definition lp-column-canonical-extractor, the masking stated after it, Lemma
   LP-extractor-symmetric-case for the X letter).

   [build] reads the declared code and its lift size. A line is a row (X) or a column (Z) of the left block that
   holds canonical logical rows of the letter; the checks of the other letter restricted to a line are the seed's
   classical code.
   - A vertex per fibre and position, v = fibre * l + position: on line k it is the data qubit site.(k).(v), the
     same vertex on every line (the paper's transversal identification).
   - Edges: each check of the other letter that meets a line is broken into its cyclically adjacent pairs of
     qubits, the fibres in order and the terms of one fibre by exponent, so that the check closes into a cycle
     (cycle-graphification, Eq. extractor_partial_1). The checks of the lines at one seed row and position share
     their edges.
   - Flux rows: the cycles of the checks, then whole orbits of cycles under the shift until the cycle space is
     spanned: each time the orbit that adds most to the span, first among the shortest cycles through the edges,
     then among the cycles of a spanning tree (the paper's set is over-complete and R-linear too; its cycles
     beyond the checks' are not listed for any code, and it counts nine orbits on [[468, 36, 20]] where ten are
     taken here).
   - Masking, for a product of labels S. The data site of vertex v on line k is connected when an odd number of
     the labels of S hold it (site_labels). A check's edge j is connected when an odd number of the first j + 1 of
     its qubits are connected: the path matching from the check's first qubit. Both are parities of the labels'
     selection bits, so the masked rows are linear in the mask.

   The rows, in Surgery_generator's letters: a vertex check carries the letter on its connected data sites and X
   on its edges; a deformed check Z on its connected edges; a flux row Z on a cycle's edges. The product of the
   vertex checks is the product of the selected logicals, and the graph is connected, so nothing else of the data
   is measured.

   Not the paper's: the paper connects the lighter of a check's two path matchings (at most half its qubits); that
   choice is not a parity of the selection bits, and the listing's classical operations are parities, so a check
   takes up to all but one of its edges here. Soundness boosting (Step 3) is not done: the paper lists no added
   edge for [[468, 36, 20]]; a graph that is not connected is refused.

   [certify] does not trust [build]: it recomputes, from the rows alone, that the flux rows are cycles spanning the
   cycle space of a connected graph and that at each single label, at no label and at every label the connected
   sites are the product's support and every check of the code commutes with every vertex check. The rows being
   parities of the mask, that covers every mask.

   Entry points: [build], [certify], [rows], [resolved]. *)
open Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

type check = {
  cindex : int; (* the code's check, in declared order *)
  cline : int; (* the line it meets, an index of [lines] *)
  cterms : int array (* its qubits on the line as vertices, in the cycle's order *);
  cedges : int array (* edge j joins terms j and j + 1, the last one the last term and the first *);
  cguards : int array;
}
(* the guard of edge j (an index of [guards]), -1: never connected *)

type t = {
  code : Code.block;
  letter : Qppm_ast.pkind;
  lift : int;
  cols : int;
  rows : int; (* l, and the seed's n and m *)
  labels : int; (* the products are over the labels below it *)
  lines : int array;
  site : int array array (* site.(k).(v): the data qubit of vertex v on line k *);
  site_guard : int array array (* its guard, -1: a qubit no label holds *);
  guards : int list array (* a guard: the labels whose selection bits it is the parity of *);
  edges : (int * int) array;
  checks : check array;
  flux : int list array (* cycles, as edges *);
  orbits : int;
}
(* the flux rows that are whole orbits of the shift, in orbits *)

let vertices (x : t) = x.cols * x.lift

let isqrt x =
  if x < 0 then None
  else
    let r = int_of_float (sqrt (float_of_int x)) in
    List.find_opt (fun r -> r >= 0 && r * r = x) [ r - 1; r; r + 1 ]

(* the symmetric difference of two sorted lists *)
let rec sym a b =
  match (a, b) with
  | [], l | l, [] -> l
  | x :: xs, y :: ys -> if x = y then sym xs ys else if x < y then x :: sym xs b else y :: sym a ys

(* a set of vectors over F2 kept in echelon form: [add] is true when the vector is independent of those before *)
type span = { width : int; mutable pivots : (int * Bytes.t) list; mutable rank : int }

let span width = { width; pivots = []; rank = 0 }

(* [v] less the rows of the span, and its first bit when one is left *)
let reduced (s : span) (v : Bytes.t) : Bytes.t * int option =
  let v = Bytes.copy v in
  List.iter (fun (p, row) -> if get v p then xor_into v row) (List.rev s.pivots);
  let rec first i = if i >= s.width then None else if get v i then Some i else first (i + 1) in
  (v, first 0)

let independent (s : span) (v : Bytes.t) : bool = snd (reduced s v) <> None

let add (s : span) (v : Bytes.t) : bool =
  match reduced s v with
  | _, None -> false
  | v, Some p ->
      s.pivots <- (p, v) :: s.pivots;
      s.rank <- s.rank + 1;
      true

let build ~(lift : int) ~(labels : int) (code : Code.block) (letter : Qppm_ast.pkind) : t =
  let l = lift in
  let other =
    match letter with
    | Qppm_ast.X -> Code.PZ
    | Qppm_ast.Z -> Code.PX
    | Qppm_ast.Y -> refuse "%s: an extractor is built for X or Z products" code.Code.name
  in
  let stabs = Array.of_list code.Code.stabs in
  let nx = Array.fold_left (fun a h -> if Code.uniform_kind h = Some Code.PX then a + 1 else a) 0 stabs in
  if l < 1 || code.Code.n mod l <> 0 || nx mod l <> 0 then
    refuse "%s: %d qubits and %d X checks are not multiples of the lift size %d" code.Code.name code.Code.n nx
      l;
  (* n^2 + m^2 fibres of qubits and m n of X checks *)
  let s = code.Code.n / l and p = nx / l in
  let n, m =
    match (isqrt (s + (2 * p)), isqrt (s - (2 * p))) with
    | Some a, Some b when b >= 1 && (a + b) mod 2 = 0 -> ((a + b) / 2, (a - b) / 2)
    | _ ->
        refuse "%s: not laid out as a lifted product (n^2 + m^2 fibres of qubits, m n of X checks)"
          code.Code.name
  in
  let lrow = Array.of_list (match letter with Qppm_ast.X -> code.Code.log_x | _ -> code.Code.log_z) in
  if labels < 1 || labels > Array.length lrow then
    refuse "%s: %d canonical labels of %d logicals" code.Code.name labels (Array.length lrow);
  let left = n * n * l in
  let line_of what q =
    if q >= left then refuse "%s: %s is not on the left block" code.Code.name what;
    let f = q / l in
    match letter with Qppm_ast.X -> f / n | _ -> f mod n
  in
  let lines =
    Array.of_list
      (List.sort_uniq compare
         (List.init labels (fun i ->
              let what = Printf.sprintf "logical %s[%d]" (Qppm_ast.pkind_pretty letter) i in
              match Code.support lrow.(i) with
              | [] -> refuse "%s: %s is empty" code.Code.name what
              | q :: rest ->
                  let a = line_of what q in
                  List.iter
                    (fun q' ->
                      if line_of what q' <> a then refuse "%s: %s lies on two lines" code.Code.name what)
                    rest;
                  a)))
  in
  let nv = n * l in
  let site =
    Array.map
      (fun a ->
        Array.init nv (fun v ->
            let f = v / l and t = v mod l in
            match letter with Qppm_ast.X -> (((a * n) + f) * l) + t | _ -> (((f * n) + a) * l) + t))
      lines
  in
  let vertex_of = Hashtbl.create (2 * nv) in
  Array.iteri (fun k row -> Array.iteri (fun v q -> Hashtbl.replace vertex_of q (k, v)) row) site;
  let site_labels = Array.map (fun row -> Array.map (fun _ -> []) row) site in
  for i = labels - 1 downto 0 do
    List.iter
      (fun q ->
        let k, v = Hashtbl.find vertex_of q in
        site_labels.(k).(v) <- i :: site_labels.(k).(v))
      (Code.support lrow.(i))
  done;
  (* guards, one per set of labels *)
  let guard_ids = Hashtbl.create 1024 and guards = ref [] in
  let guard_of = function
    | [] -> -1
    | ls -> (
        match Hashtbl.find_opt guard_ids ls with
        | Some g -> g
        | None ->
            let g = Hashtbl.length guard_ids in
            Hashtbl.replace guard_ids ls g;
            guards := ls :: !guards;
            g)
  in
  let site_guard = Array.map (Array.map guard_of) site_labels in
  (* the checks of the other letter on the lines, and the edges of their cycles *)
  let edges = ref [] and nedges = ref 0 in
  let cycles = Hashtbl.create 1024 and cycle_order = ref [] in
  let checks = ref [] in
  Array.iteri
    (fun ci (h : Code.oper) ->
      if Code.uniform_kind h = Some other then begin
        let on = List.filter_map (fun q -> Hashtbl.find_opt vertex_of q) (Code.support h) in
        match on with
        | [] -> ()
        | (k, _) :: _ ->
            if List.exists (fun (k', _) -> k' <> k) on then
              refuse "%s: check %d meets two lines" code.Code.name ci;
            let pos = (if other = Code.PX then ci else ci - nx) mod l in
            let key v = (v / l, (((pos - (v mod l)) mod l) + l) mod l) in
            let terms = Array.of_list (List.sort (fun a b -> compare (key a) (key b)) (List.map snd on)) in
            let len = Array.length terms in
            if len < 2 then refuse "%s: check %d meets its line in one qubit" code.Code.name ci;
            let ids =
              match Hashtbl.find_opt cycles terms with
              | Some ids -> ids
              | None ->
                  let ids =
                    Array.init len (fun j ->
                        edges := (terms.(j), terms.((j + 1) mod len)) :: !edges;
                        incr nedges;
                        !nedges - 1)
                  in
                  Hashtbl.replace cycles terms ids;
                  cycle_order := terms :: !cycle_order;
                  ids
            in
            let prefix = ref [] in
            let cguards =
              Array.init len (fun j ->
                  prefix := sym !prefix site_labels.(k).(terms.(j));
                  if j = len - 1 then begin
                    if !prefix <> [] then
                      refuse "%s: check %d meets a canonical logical oddly" code.Code.name ci;
                    -1
                  end
                  else guard_of !prefix)
            in
            checks := { cindex = ci; cline = k; cterms = terms; cedges = ids; cguards } :: !checks
      end)
    stabs;
  let edges = Array.of_list (List.rev !edges) and checks = Array.of_list (List.rev !checks) in
  let ne = Array.length edges in
  if ne = 0 then refuse "%s: no check of the other letter meets a line" code.Code.name;
  (* connected, or the product of a component's vertex checks would be measured too *)
  let adj = Array.make nv [] in
  Array.iteri
    (fun e (a, b) ->
      adj.(a) <- (e, b) :: adj.(a);
      adj.(b) <- (e, a) :: adj.(b))
    edges;
  let bfs ?(without = -1) src =
    let via = Array.make nv (-2) in
    via.(src) <- -1;
    let q = Queue.create () in
    Queue.add src q;
    while not (Queue.is_empty q) do
      let a = Queue.pop q in
      List.iter
        (fun (e, b) ->
          if e <> without && via.(b) = -2 then begin
            via.(b) <- e;
            Queue.add b q
          end)
        (List.rev adj.(a))
    done;
    via
  in
  let tree = bfs 0 in
  if Array.exists (fun e -> e = -2) tree then
    refuse "%s: the extractor's graph is not connected (the paper's Step 3 would add edges; not done)"
      code.Code.name;
  (* the path of [via] from a vertex back to its source, as edges *)
  let path via v =
    let rec go v acc =
      match via.(v) with
      | -1 -> acc
      | e ->
          let a, b = edges.(e) in
          go (if a = v then b else a) (e :: acc)
    in
    go v []
  in
  let shift_vertex v = (v / l * l) + (((v mod l) + 1) mod l) in
  let edge_of = Hashtbl.create (2 * ne) in
  Array.iteri (fun e ab -> Hashtbl.add edge_of ab e) edges;
  (* an edge's image under the shift: the same place of the shifted cycle *)
  let shifted = Array.make ne (-1) in
  Hashtbl.iter
    (fun terms ids ->
      match Hashtbl.find_opt cycles (Array.map shift_vertex terms) with
      | Some ids' -> Array.iteri (fun j e -> shifted.(e) <- ids'.(j)) ids
      | None -> ())
    cycles;
  let symmetric = Array.for_all (fun e -> e >= 0) shifted in
  let target = ne - nv + 1 in
  let sp = span ne and flux = ref [] and orbits = ref 0 in
  let take es =
    let independent = add sp (bits_of ne es) in
    flux := List.sort compare es :: !flux;
    independent
  in
  (* the checks' own cycles, every one (over-complete, as the paper's set) *)
  List.iter (fun terms -> ignore (take (Array.to_list (Hashtbl.find cycles terms)))) (List.rev !cycle_order);
  if symmetric then orbits := Hashtbl.length cycles / l;
  (* orbits of shortest cycles through the edges: each time the orbit that adds most to the span *)
  if symmetric then begin
    let orbit cyc =
      List.rev
        (snd
           (List.fold_left
              (fun (c, acc) _ -> (List.map (fun x -> shifted.(x)) c, c :: acc))
              (cyc, []) (List.init l Fun.id)))
    in
    let shortest =
      List.filter_map
        (fun e ->
          let a, b = edges.(e) in
          let via = bfs ~without:e a in
          if via.(b) = -2 then None else Some (e :: path via b))
        (List.init ne Fun.id)
    in
    (* then of the cycles of a spanning tree, for the part of the cycle space the short cycles leave *)
    let of_tree =
      List.filter_map
        (fun e ->
          let a, b = edges.(e) in
          if tree.(a) = e || tree.(b) = e then None
          else Some (e :: sym (List.sort compare (path tree a)) (List.sort compare (path tree b))))
        (List.init ne Fun.id)
    in
    let gain cyc =
      let probe = { width = ne; pivots = sp.pivots; rank = sp.rank } in
      List.iter (fun c -> ignore (add probe (bits_of ne c))) (orbit cyc);
      probe.rank - sp.rank
    in
    let rec grow candidates =
      if sp.rank < target then
        match
          List.fold_left
            (fun best cyc ->
              let g = gain cyc in
              match best with Some (g', _) when g' >= g -> best | _ -> if g > 0 then Some (g, cyc) else best)
            None candidates
        with
        | Some (_, cyc) ->
            List.iter (fun c -> ignore (take c)) (orbit cyc);
            incr orbits;
            grow candidates
        | None -> ()
    in
    grow shortest;
    grow of_tree
  end;
  (* what is left of the cycle space, by the cycles of a spanning tree *)
  Array.iteri
    (fun e (a, b) ->
      if sp.rank < target && tree.(a) <> e && tree.(b) <> e then begin
        let cyc = e :: sym (List.sort compare (path tree a)) (List.sort compare (path tree b)) in
        if independent sp (bits_of ne cyc) then ignore (take cyc)
      end)
    edges;
  if sp.rank <> target then
    refuse "%s: the cycles found span %d of the %d dimensions of the cycle space" code.Code.name sp.rank
      target;
  {
    code;
    letter;
    lift = l;
    cols = n;
    rows = m;
    labels;
    lines;
    site;
    site_guard;
    guards = Array.of_list (List.rev !guards);
    edges;
    checks;
    flux = Array.of_list (List.rev !flux);
    orbits = !orbits;
  }

(* The rows *)

(* A row of the merged code on one block: its sites, each connected always or under a guard. Data qubit q is q,
   edge e is n + e (the part-ancilla convention of a window's round unit); a bridge site is added by the caller. *)
type row = { sites : (int * Code.pauli) list; guarded : (int * int) list (* qubit, guard *) }

let letter_pauli (x : t) = code_pauli x.letter

(* the incident edges of each vertex *)
let incident (x : t) : int list array =
  let inc = Array.make (vertices x) [] in
  Array.iteri
    (fun e (a, b) ->
      inc.(a) <- e :: inc.(a);
      inc.(b) <- e :: inc.(b))
    x.edges;
  Array.map List.rev inc

(* The rows of a round: the code's checks in declared order (deformed), the vertex checks, the flux rows. *)
let rows (x : t) : row array * row array * row array =
  let n = x.code.Code.n in
  let deform = Hashtbl.create 1024 in
  Array.iter
    (fun c ->
      Array.iteri (fun j g -> if g >= 0 then Hashtbl.add deform c.cindex (n + c.cedges.(j), g)) c.cguards)
    x.checks;
  let sorted l = List.sort (fun (a, _) (b, _) -> compare a b) l in
  let base =
    Array.of_list
      (List.mapi
         (fun ci (h : Code.oper) ->
           let gs = List.sort compare (Hashtbl.find_all deform ci) in
           { sites = sorted (h.Code.sites @ List.map (fun (q, _) -> (q, Code.PZ)) gs); guarded = gs })
         x.code.Code.stabs)
  in
  let inc = incident x and p = letter_pauli x in
  let vertex =
    Array.init (vertices x) (fun v ->
        let data =
          List.filter_map
            (fun k -> if x.site_guard.(k).(v) >= 0 then Some (x.site.(k).(v), x.site_guard.(k).(v)) else None)
            (List.init (Array.length x.lines) Fun.id)
        in
        {
          sites = sorted (List.map (fun (q, _) -> (q, p)) data @ List.map (fun e -> (n + e, Code.PX)) inc.(v));
          guarded = sorted data;
        })
  in
  let flux = Array.map (fun es -> { sites = List.map (fun e -> (n + e, Code.PZ)) es; guarded = [] }) x.flux in
  (base, vertex, flux)

(* the guards' values at a set of labels *)
let guard_values (x : t) (mask : bool array) : bool array =
  Array.map (fun ls -> List.fold_left (fun a i -> a <> mask.(i)) false ls) x.guards

(* a row at a set of labels: its connected sites *)
let resolved (x : t) (mask : bool array) (r : row) : Code.oper =
  let v = guard_values x mask in
  {
    Code.negative = false;
    sites =
      List.filter
        (fun (q, _) -> match List.assoc_opt q r.guarded with Some g -> v.(g) | None -> true)
        r.sites;
  }

(* What the readout of the edges corrects

   The conjugate row of a logical of the block (its Z row, for an X product) anticommutes with the vertex check of
   every connected site it meets: a selected label's at the one site where its two rows meet, a residual logical's
   wherever its row crosses a line. Times Z on the edges of a path from a root vertex to each such vertex it
   commutes with every vertex check but, when the sites are odd in number, the root's; the products of the
   conjugates that commute with the measured product are kept through the merge in that form. The edges are read
   in Z at the end, and each conjugate is then off by the parity of its paths' readouts. The correction is the
   logical's own row of the product's letter, once for each site its conjugate meets: under that site's guard and
   the parity of the readouts on the path to its vertex. *)

(* for each logical of the block, the sites its conjugate row meets: (vertex, guard) *)
let conjugate_sites (x : t) : (int * int) list array =
  let conj = Array.of_list (match x.letter with Qppm_ast.X -> x.code.Code.log_z | _ -> x.code.Code.log_x) in
  let where = Hashtbl.create 1024 in
  Array.iteri
    (fun k row ->
      Array.iteri
        (fun v q -> if x.site_guard.(k).(v) >= 0 then Hashtbl.replace where q (v, x.site_guard.(k).(v)))
        row)
    x.site;
  Array.map (fun (r : Code.oper) -> List.filter_map (fun q -> Hashtbl.find_opt where q) (Code.support r)) conj

(* the edges of a shortest path from [root] to each vertex *)
let paths (x : t) ~(root : int) : int list array =
  let nv = vertices x in
  let adj = Array.make nv [] in
  Array.iteri
    (fun e (a, b) ->
      adj.(a) <- (e, b) :: adj.(a);
      adj.(b) <- (e, a) :: adj.(b))
    x.edges;
  let via = Array.make nv None in
  let seen = Array.make nv false in
  seen.(root) <- true;
  let q = Queue.create () in
  Queue.add root q;
  while not (Queue.is_empty q) do
    let a = Queue.pop q in
    List.iter
      (fun (e, b) ->
        if not seen.(b) then begin
          seen.(b) <- true;
          via.(b) <- Some (e, a);
          Queue.add b q
        end)
      (List.rev adj.(a))
  done;
  Array.init nv (fun v ->
      let rec go v acc = match via.(v) with None -> acc | Some (e, a) -> go a (e :: acc) in
      go v [])

(* The certificate *)

(* The rows at one set of labels: the vertex checks' data sites are the product's support, and every check of the
   code commutes with every vertex check. Read from [rows]. *)
let check_mask (x : t) (mask : bool array) : string option =
  let n = x.code.Code.n and nv = vertices x in
  let base, vertex, _ = rows x in
  let p = letter_pauli x in
  let lrow = Array.of_list (match x.letter with Qppm_ast.X -> x.code.Code.log_x | _ -> x.code.Code.log_z) in
  let want = bv n in
  Array.iteri (fun i on -> if on then List.iter (fun q -> flip want q) (Code.support lrow.(i))) mask;
  let got = bv n in
  let ancilla = Hashtbl.create 64 in
  let owner = Hashtbl.create (2 * nv) in
  let fail = ref None in
  Array.iteri
    (fun v r ->
      List.iter
        (fun (q, l) ->
          if q < n then begin
            if l <> p then
              fail := Some (Printf.sprintf "vertex %d carries another letter on data qubit %d" v q);
            if Hashtbl.mem owner q then
              fail := Some (Printf.sprintf "data qubit %d is a site of two vertex checks" q);
            Hashtbl.replace owner q v;
            flip got q
          end
          else begin
            if l <> Code.PX then
              fail := Some (Printf.sprintf "vertex %d carries no X on ancilla %d" v (q - n));
            Hashtbl.replace ancilla (q - n) (v :: Option.value ~default:[] (Hashtbl.find_opt ancilla (q - n)))
          end)
        (resolved x mask r).Code.sites)
    vertex;
  Hashtbl.iter
    (fun e vs ->
      if List.length vs <> 2 then
        fail := Some (Printf.sprintf "ancilla %d is in %d vertex checks" e (List.length vs)))
    ancilla;
  if !fail = None && not (Bytes.equal want got) then
    fail := Some "the vertex checks' data sites are not the product's support";
  (* a check against the vertex checks: an odd overlap on the data of a vertex, or an odd number of its edges *)
  Array.iteri
    (fun ci r ->
      if !fail = None then begin
        let odd = Hashtbl.create 16 in
        let toggle v = if Hashtbl.mem odd v then Hashtbl.remove odd v else Hashtbl.replace odd v () in
        List.iter
          (fun (q, l) ->
            if q < n then match Hashtbl.find_opt owner q with Some v when l <> p -> toggle v | _ -> ()
            else if l <> Code.PX then
              List.iter toggle (Option.value ~default:[] (Hashtbl.find_opt ancilla (q - n))))
          (resolved x mask r).Code.sites;
        if Hashtbl.length odd > 0 then
          fail :=
            Some
              (Printf.sprintf "check %d anticommutes with the check of vertex %d" ci
                 (Hashtbl.fold (fun v () _ -> v) odd 0))
      end)
    base;
  !fail

let certify (x : t) : (unit, string) result =
  let nv = vertices x and ne = Array.length x.edges in
  try
    let _, vertex, flux = rows x in
    let n = x.code.Code.n in
    (* the graph, from the vertex rows: an ancilla in two of them is an edge *)
    let ends = Array.make ne [] in
    Array.iteri
      (fun v r -> List.iter (fun (q, _) -> if q >= n then ends.(q - n) <- v :: ends.(q - n)) r.sites)
      vertex;
    let ends =
      Array.mapi
        (fun e -> function [ a; b ] -> (a, b) | _ -> refuse "ancilla %d is not an edge of two vertices" e)
        ends
    in
    let parent = Array.init nv Fun.id in
    let rec find a =
      if parent.(a) = a then a
      else
        let r = find parent.(a) in
        parent.(a) <- r;
        r
    in
    Array.iter (fun (a, b) -> parent.(find a) <- find b) ends;
    if Array.exists (fun v -> find v <> find 0) (Array.init nv Fun.id) then
      refuse "the graph is not connected";
    Array.iteri
      (fun i r ->
        let deg = Hashtbl.create 16 in
        List.iter
          (fun (q, l) ->
            if q < n || l <> Code.PZ then refuse "flux row %d is not Z on ancilla alone" i;
            let a, b = ends.(q - n) in
            List.iter
              (fun v -> if Hashtbl.mem deg v then Hashtbl.remove deg v else Hashtbl.replace deg v ())
              [ a; b ])
          r.sites;
        if Hashtbl.length deg > 0 then refuse "flux row %d is not a cycle" i)
      flux;
    let rank =
      Surgery_algebra.rank
        (Array.to_list (Array.map (fun r -> bits_of ne (List.map (fun (q, _) -> q - n) r.sites)) flux))
        ne
    in
    if rank <> ne - nv + 1 then
      refuse "the flux rows have rank %d; the cycle space has dimension %d" rank (ne - nv + 1);
    let at what mask = match check_mask x mask with Some m -> refuse "at %s: %s" what m | None -> () in
    at "no label" (Array.make x.labels false);
    at "every label" (Array.make x.labels true);
    for i = 0 to x.labels - 1 do
      at (Printf.sprintf "label %d" i) (Array.init x.labels (fun j -> j = i))
    done;
    Ok ()
  with Refused m -> Error m

(* Figures, for the paper's table *)
type figures = {
  fvertices : int;
  fedges : int;
  fflux : int;
  forbits : int;
  fguards : int;
  fdegree : int; (* the graph's largest vertex degree *)
  fvertex_weight : int; (* the heaviest vertex check: its data sites and edges *)
  fcheck_added : int; (* the most edges a check may take (the path matching from its first qubit) *)
  fcheck_paper : int; (* half its qubits on the line: the paper's lighter matching *)
  fcheck_weight : int; (* the heaviest deformed check *)
  fflux_weight : int; (* the longest cycle *)
  fguard_labels : int;
}
(* the most labels a guard is the parity of *)

let figures (x : t) : figures =
  let base, vertex, flux = rows x in
  let most f a = Array.fold_left (fun m r -> max m (f r)) 0 a in
  {
    fvertices = vertices x;
    fedges = Array.length x.edges;
    fflux = Array.length x.flux;
    forbits = x.orbits;
    fguards = Array.length x.guards;
    fdegree = most List.length (incident x);
    fvertex_weight = most (fun r -> List.length r.sites) vertex;
    fcheck_added = most (fun c -> Array.length c.cterms - 1) x.checks;
    fcheck_paper = most (fun c -> Array.length c.cterms / 2) x.checks;
    fcheck_weight = most (fun r -> List.length r.sites) base;
    fflux_weight = most (fun r -> List.length r.sites) flux;
    fguard_labels = most List.length x.guards;
  }
