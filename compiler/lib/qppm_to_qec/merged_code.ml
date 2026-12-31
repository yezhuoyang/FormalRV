(* A merged-code generator for single-product qLDPC surgery by gauging a logical operator
   (Williamson and Yoder, "Low-overhead fault-tolerant quantum computation by gauging logical
   operators", cited by Cain–Xu 2026 as their Ref. [86]; the graph form of Cross et al., Ref. [49]).

   Given a CSS code and a logical operator L of one Pauli type with support V:
   - the graph G has a vertex per qubit of V; each check of the other type meets V in an even set,
     which is paired up in order, and each pair is an edge (one new qubit per distinct pair); the
     components of G are then joined in a chain, and `expand` extra random edges per vertex may be
     added, which only raises the graph's expansion;
   - a Gauss check A_v per vertex: L's letter on v and on every edge at v (L's type);
   - each check of the other type gets the other letter on the edges of its pairing (deformed);
   - a flux check of the other type per cycle of a fundamental cycle basis of a spanning forest.
   The product of the Gauss checks is L, since every edge has two ends.  So measuring the merged
   checks measures L.  This module builds the merged code and checks what can be checked exactly:
   every X check commutes with every Z check, the Gauss product is L, and the merged code keeps
   k - 1 logical qubits.  Its distance is only estimated, from above (`distance_upper`: random
   information sets, as the QDistRnd package the paper used does); no lower bound is proved here,
   and the paper's own condition (a boundary Cheeger constant of at least one) is not checked.
   Not trusted and not used by any lowering: a probe of what the paper leaves unspecified. *)
open Surgery_algebra

type kind = KX | KZ

(* a CSS code as sparse rows: each row the sorted qubits it acts on *)
type css = { n : int; hx : int list array; hz : int list array }

let sorted_support (o : Code.oper) = List.sort_uniq compare (List.map fst o.Code.sites)

let of_block (b : Code.block) : css =
  let xs = ref [] and zs = ref [] in
  List.iter
    (fun (o : Code.oper) ->
      match Code.uniform_kind o with
      | Some Code.PX -> xs := sorted_support o :: !xs
      | Some Code.PZ -> zs := sorted_support o :: !zs
      | _ -> invalid_arg (Printf.sprintf "code %s is not CSS: a check of mixed letters" b.Code.name))
    b.Code.stabs;
  { n = b.Code.n; hx = Array.of_list (List.rev !xs); hz = Array.of_list (List.rev !zs) }

let logical (b : Code.block) (kind : kind) (i : int) : int list =
  let rows = match kind with KX -> b.Code.log_x | KZ -> b.Code.log_z in
  if i < 0 || i >= List.length rows then invalid_arg (Printf.sprintf "%s has no logical %d" b.Code.name i);
  sorted_support (List.nth rows i)

let same (c : css) = function KX -> c.hx | KZ -> c.hz
let other (c : css) = function KX -> c.hz | KZ -> c.hx

(* Dense rows over n columns *)
let dense n (r : int list) =
  let b = bv n in
  List.iter (fun q -> flip b q) r;
  b

let weight b = popcount_and b b

(* reduced row echelon form, in place: (pivot rows with their pivot column) in column order *)
let rref_cols (cols : int array) (rows : Bytes.t list) : (Bytes.t * int) list =
  let rest = ref rows and piv = ref [] in
  Array.iter
    (fun c ->
      match List.partition (fun r -> get r c) !rest with
      | [], _ -> ()
      | p :: others, others' ->
          List.iter (fun r -> xor_into r p) others;
          List.iter (fun (r, _) -> if get r c then xor_into r p) !piv;
          piv := (p, c) :: !piv;
          rest := others @ others')
    cols;
  List.rev !piv

let rank n (rows : int list array) : int =
  List.length (rref_cols (Array.init n Fun.id) (Array.to_list (Array.map (dense n) rows)))

(* v reduced by a reduced basis: zero exactly when v is in its span *)
let reduce (basis : (Bytes.t * int) list) (v : Bytes.t) : Bytes.t =
  let v = Bytes.copy v in
  List.iter (fun (r, c) -> if get v c then xor_into v r) basis;
  v

let shuffle rng (a : int array) =
  for i = Array.length a - 1 downto 1 do
    let j = Random.State.int rng (i + 1) in
    let t = a.(i) in
    a.(i) <- a.(j);
    a.(j) <- t
  done

(* A lighter representative of L's class: L plus checks of its own type, reduced on random pivot
   sets; the lightest found.  The class is kept, since only checks are added. *)
let lighten ?(trials = 20) ?(seed = 1) (c : css) (kind : kind) (l : int list) : int list =
  let rng = Random.State.make [| seed |] in
  let best = ref (dense c.n l) in
  let rows () = Array.to_list (Array.map (dense c.n) (same c kind)) in
  for _ = 1 to trials do
    let cols = Array.init c.n Fun.id in
    shuffle rng cols;
    let v = reduce (rref_cols cols (rows ())) (dense c.n l) in
    if weight v < weight !best then best := v
  done;
  ones c.n !best

type merged = {
  code : css; (* the merged code: the old qubits, then one per edge *)
  vertices : int array; (* V *)
  edges : (int * int) array; (* vertex positions of each edge qubit *)
  pairing_edges : int; (* edges from the other type's checks *)
  joining_edges : int; (* edges joining components *)
  expansion_edges : int;
  gauss : int list; (* the Gauss checks' row indices in the merged rows of L's type *)
  flux : int; (* flux checks *)
  cycle_weight_max : int;
  tree_edge : int array; (* the spanning forest: each vertex's edge to its parent, -1 at a root *)
  depth : int array;
}

let gauge ?(expand = 0) ?(seed = 1) (c : css) (kind : kind) (l : int list) : merged =
  let vs = Array.of_list l in
  let pos = Hashtbl.create (Array.length vs) in
  Array.iteri (fun i q -> Hashtbl.replace pos q i) vs;
  let edge_ix = Hashtbl.create 64 and edges = ref [] and ne = ref 0 in
  let edge a b =
    let k = (min a b, max a b) in
    match Hashtbl.find_opt edge_ix k with
    | Some e -> e
    | None ->
        let e = !ne in
        Hashtbl.replace edge_ix k e;
        edges := k :: !edges;
        incr ne;
        e
  in
  (* the other type's checks: the pairing of each one's meeting with V *)
  let deform =
    Array.map
      (fun row ->
        let meet = List.filter_map (fun q -> Hashtbl.find_opt pos q) row in
        if List.length meet mod 2 <> 0 then
          invalid_arg "a check meets the logical's support in an odd set: L is not a logical";
        let rec pairs acc = function a :: b :: r -> pairs (edge a b :: acc) r | _ -> List.rev acc in
        pairs [] meet)
      (other c kind)
  in
  let pairing = !ne in
  (* union-find over vertices *)
  let w = Array.length vs in
  let parent = Array.init w Fun.id in
  let rec find x =
    if parent.(x) = x then x
    else
      let r = find parent.(x) in
      parent.(x) <- r;
      r
  in
  let union a b = parent.(find a) <- find b in
  List.iter (fun (a, b) -> union a b) !edges;
  let roots = List.sort_uniq compare (List.init w find) in
  (match roots with
  | r0 :: rs ->
      ignore
        (List.fold_left
           (fun prev r ->
             ignore (edge prev r);
             union prev r;
             r)
           r0 rs)
  | [] -> ());
  let joining = !ne - pairing in
  let rng = Random.State.make [| seed |] in
  for v = 0 to w - 1 do
    for _ = 1 to expand do
      let u = Random.State.int rng w in
      if u <> v then ignore (edge v u)
    done
  done;
  let expansion = !ne - pairing - joining in
  let edges = Array.of_list (List.rev !edges) in
  let nq = c.n + Array.length edges in
  let eq e = c.n + e in
  (* Gauss checks *)
  let at = Array.make w [] in
  Array.iteri
    (fun e (a, b) ->
      at.(a) <- e :: at.(a);
      at.(b) <- e :: at.(b))
    edges;
  let gauss_rows = Array.init w (fun v -> List.sort compare (vs.(v) :: List.map eq at.(v))) in
  (* flux checks: a spanning forest by breadth-first search, one cycle per non-tree edge *)
  let tree_edge = Array.make w (-1) and depth = Array.make w (-1) in
  let adj = Array.make w [] in
  Array.iteri
    (fun e (a, b) ->
      adj.(a) <- (b, e) :: adj.(a);
      adj.(b) <- (a, e) :: adj.(b))
    edges;
  let in_tree = Array.make (Array.length edges) false in
  for s = 0 to w - 1 do
    if depth.(s) < 0 then begin
      depth.(s) <- 0;
      let q = Queue.create () in
      Queue.add s q;
      while not (Queue.is_empty q) do
        let x = Queue.pop q in
        List.iter
          (fun (y, e) ->
            if depth.(y) < 0 then begin
              depth.(y) <- depth.(x) + 1;
              tree_edge.(y) <- e;
              in_tree.(e) <- true;
              Queue.add y q
            end)
          adj.(x)
      done
    end
  done;
  let up x =
    let a, b = edges.(tree_edge.(x)) in
    if a = x then b else a
  in
  let cycle e =
    let a, b = edges.(e) in
    let rec walk a b acc =
      if a = b then acc
      else if depth.(a) >= depth.(b) then walk (up a) b (tree_edge.(a) :: acc)
      else walk a (up b) (tree_edge.(b) :: acc)
    in
    List.sort_uniq compare (e :: walk a b [])
  in
  let cycles =
    List.filter_map
      (fun e -> if in_tree.(e) then None else Some (List.map eq (cycle e)))
      (List.init (Array.length edges) Fun.id)
  in
  let same' = Array.append (same c kind) gauss_rows in
  let other' =
    Array.append
      (Array.mapi (fun i row -> List.sort compare (row @ List.map eq deform.(i))) (other c kind))
      (Array.of_list cycles)
  in
  let code =
    match kind with KX -> { n = nq; hx = same'; hz = other' } | KZ -> { n = nq; hx = other'; hz = same' }
  in
  {
    code;
    vertices = vs;
    edges;
    pairing_edges = pairing;
    joining_edges = joining;
    expansion_edges = expansion;
    gauss = List.init w (fun v -> Array.length (same c kind) + v);
    flux = List.length cycles;
    cycle_weight_max = List.fold_left (fun m r -> max m (List.length r)) 0 cycles;
    tree_edge;
    depth;
  }

(* The merged code's logical basis: every declared pair but the measured one.  A logical of L's type is kept as
   it is (it has no edge support, and commutes with the deformed and flux checks).  A logical of the other type
   meets V in an even set (it commutes with L); that set is the boundary of the tree paths pairing it up, and the
   logical times the other letter on those edges commutes with every Gauss check.  Pairings between the kept
   logicals are those of the base code, since the corrections sit on edges, where L's type has no support. *)
let logical_basis (b : Code.block) (m : merged) (kind : kind) (index : int) : int list list * int list list =
  let n0 = b.Code.n in
  let pos = Hashtbl.create (Array.length m.vertices) in
  Array.iteri (fun i q -> Hashtbl.replace pos q i) m.vertices;
  let up x =
    let a, bb = m.edges.(m.tree_edge.(x)) in
    if a = x then bb else a
  in
  let path a bb =
    let rec walk a bb acc =
      if a = bb then acc
      else if m.depth.(a) >= m.depth.(bb) then walk (up a) bb (m.tree_edge.(a) :: acc)
      else walk a (up bb) (m.tree_edge.(bb) :: acc)
    in
    walk a bb []
  in
  let corrected (l : int list) =
    let meet = List.filter_map (fun q -> Hashtbl.find_opt pos q) l in
    let flips = Hashtbl.create 16 in
    let rec pairs = function
      | a :: bb :: r ->
          List.iter
            (fun e -> if Hashtbl.mem flips e then Hashtbl.remove flips e else Hashtbl.replace flips e ())
            (path a bb);
          pairs r
      | [ _ ] -> invalid_arg "a kept logical meets the measured logical's support in an odd set"
      | [] -> ()
    in
    pairs meet;
    List.sort compare (l @ Hashtbl.fold (fun e () acc -> (n0 + e) :: acc) flips [])
  in
  let keep rows = List.filteri (fun i _ -> i <> index) (List.map sorted_support rows) in
  let lx = keep b.Code.log_x and lz = keep b.Code.log_z in
  match kind with KZ -> (List.map corrected lx, lz) | KX -> (lx, List.map corrected lz)

(* The merged code as a `.qec` codes declaration and a program that extracts it [rounds] times, in the form of
   `FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec`, its witness [rounds].  [d] is
   written as the declaration's repetition count, not a claimed distance. *)
let to_qec ~(name : string) ~(d : int) ~(rounds : int) (b : Code.block) (m : merged) (kind : kind)
    (index : int) : string =
  let mc = m.code in
  let lx, lz = logical_basis b m kind index in
  let buf = Buffer.create (1 lsl 20) in
  let word letter r = String.concat "" (List.map (fun q -> Printf.sprintf "%c[%d]" letter q) r) in
  let checks = Array.length mc.hx + Array.length mc.hz in
  Printf.bprintf buf "params rounds\nwitness rounds=%d\ncodes:\n  %s [[%d,%d,%d]]:\n" rounds name mc.n
    (List.length lx) d;
  Array.iter (fun r -> Printf.bprintf buf "    stab    %s\n" (word 'X' r)) mc.hx;
  Array.iter (fun r -> Printf.bprintf buf "    stab    %s\n" (word 'Z' r)) mc.hz;
  List.iteri (fun i r -> Printf.bprintf buf "    logX[%d] %s\n" i (word 'X' r)) lx;
  List.iteri (fun i r -> Printf.bprintf buf "    logZ[%d] %s\n" i (word 'Z' r)) lz;
  Printf.bprintf buf "program[LogicData: 1, c: 0, ancilla: %d*rounds] (%s[1] LogicData):\n" checks name;
  Printf.bprintf buf
    "  extract LogicData[0][0] rounds=rounds using ancilla[0,%d*rounds) -> syndrome[0,%d*rounds)\n" checks
    checks;
  Printf.bprintf buf "  decode rounds=rounds syndrome[0,%d*rounds)\n" checks;
  Buffer.contents buf

(* every X check commutes with every Z check (sparse: an even overlap for every pair that meets) *)
let commutes (c : css) : bool =
  let by_q = Array.make c.n [] in
  Array.iteri (fun i r -> List.iter (fun q -> by_q.(q) <- i :: by_q.(q)) r) c.hx;
  let ok = ref true in
  Array.iter
    (fun r ->
      let cnt = Hashtbl.create 16 in
      List.iter
        (fun q ->
          List.iter
            (fun i -> Hashtbl.replace cnt i (1 + Option.value ~default:0 (Hashtbl.find_opt cnt i)))
            by_q.(q))
        r;
      Hashtbl.iter (fun _ k -> if k mod 2 <> 0 then ok := false) cnt)
    c.hz;
  !ok

let logicals (c : css) : int = c.n - rank c.n c.hx - rank c.n c.hz

(* the product of the Gauss checks, as a support *)
let gauss_product (m : merged) (kind : kind) : int list =
  let rows = same m.code kind in
  let b = bv m.code.n in
  List.iter (fun i -> List.iter (fun q -> flip b q) rows.(i)) m.gauss;
  ones m.code.n b

let max_weight rows = Array.fold_left (fun m r -> max m (List.length r)) 0 rows

let qubit_degree (c : css) =
  let d = Array.make c.n 0 in
  Array.iter (List.iter (fun q -> d.(q) <- d.(q) + 1)) c.hx;
  Array.iter (List.iter (fun q -> d.(q) <- d.(q) + 1)) c.hz;
  Array.fold_left max 0 d

(* An upper bound on the distance for logicals of [kind]: on random pivot sets, the null-space basis of the
   other type's checks (vectors commuting with them), each tested against the span of [kind]'s own checks;
   the lightest that is not in the span is a logical operator, so its weight bounds the distance from above. *)
let distance_upper ?(trials = 20) ?(seed = 1) ?(candidates = 64) (c : css) (kind : kind) : int option =
  let rng = Random.State.make [| seed |] in
  let checks = other c kind and span = same c kind in
  let span_basis = rref_cols (Array.init c.n Fun.id) (Array.to_list (Array.map (dense c.n) span)) in
  let best = ref None in
  for _ = 1 to trials do
    let cols = Array.init c.n Fun.id in
    shuffle rng cols;
    let piv = rref_cols cols (Array.to_list (Array.map (dense c.n) checks)) in
    let is_piv = Array.make c.n false in
    List.iter (fun (_, p) -> is_piv.(p) <- true) piv;
    (* a free column f's null vector: f and every pivot whose row holds f *)
    let cnt = Array.make c.n 0 in
    List.iter
      (fun (r, _) -> List.iter (fun f -> if not is_piv.(f) then cnt.(f) <- cnt.(f) + 1) (ones c.n r))
      piv;
    let free = List.filter (fun f -> not is_piv.(f)) (List.init c.n Fun.id) in
    let free = List.sort (fun a b -> compare cnt.(a) cnt.(b)) free in
    let rec take k = function [] -> [] | x :: r -> if k = 0 then [] else x :: take (k - 1) r in
    List.iter
      (fun f ->
        let wt = 1 + cnt.(f) in
        if match !best with Some b -> wt < b | None -> true then begin
          let v = bv c.n in
          flip v f;
          List.iter (fun (r, p) -> if get r f then flip v p) piv;
          if weight (reduce span_basis v) <> 0 then best := Some wt
        end)
      (take candidates free)
  done;
  !best

(* The graph's edge expansion h(G) = min over vertex sets S with |S| <= |V|/2 of (edges leaving S)/|S|, bounded
   both ways: below by lambda_2/2 (Cheeger's inequality; lambda_2 the Laplacian's second smallest eigenvalue, from
   cyclic Jacobi rotations in floating point, so exact to rounding), above by the best sweep cut of a Fiedler vector
   (an actual cut, so a true upper bound).  Williamson and Yoder's condition, which the paper cites for the merged
   code's distance, is h(G) >= 1. *)
let expansion_bounds (m : merged) : float * float =
  let w = Array.length m.vertices in
  if w < 2 then (0., 0.)
  else begin
    let adj = Array.make w [] in
    Array.iter
      (fun (a, b) ->
        adj.(a) <- b :: adj.(a);
        adj.(b) <- a :: adj.(b))
      m.edges;
    let a = Array.make_matrix w w 0. in
    Array.iteri
      (fun i ns ->
        a.(i).(i) <- float (List.length ns);
        List.iter (fun j -> a.(i).(j) <- a.(i).(j) -. 1.) ns)
      adj;
    let v = Array.init w (fun i -> Array.init w (fun j -> if i = j then 1. else 0.)) in
    let off () =
      let s = ref 0. in
      for i = 0 to w - 1 do
        for j = 0 to w - 1 do
          if i <> j then s := !s +. (a.(i).(j) *. a.(i).(j))
        done
      done;
      !s
    in
    let sweeps = ref 0 in
    while off () > 1e-18 && !sweeps < 60 do
      incr sweeps;
      for p = 0 to w - 2 do
        for q = p + 1 to w - 1 do
          if abs_float a.(p).(q) > 1e-300 then begin
            let theta = (a.(q).(q) -. a.(p).(p)) /. (2. *. a.(p).(q)) in
            let t = (if theta >= 0. then 1. else -1.) /. (abs_float theta +. sqrt ((theta *. theta) +. 1.)) in
            let c = 1. /. sqrt ((t *. t) +. 1.) in
            let s = t *. c in
            for k = 0 to w - 1 do
              let akp = a.(k).(p) and akq = a.(k).(q) in
              a.(k).(p) <- (c *. akp) -. (s *. akq);
              a.(k).(q) <- (s *. akp) +. (c *. akq)
            done;
            for k = 0 to w - 1 do
              let apk = a.(p).(k) and aqk = a.(q).(k) in
              a.(p).(k) <- (c *. apk) -. (s *. aqk);
              a.(q).(k) <- (s *. apk) +. (c *. aqk)
            done;
            for k = 0 to w - 1 do
              let vkp = v.(k).(p) and vkq = v.(k).(q) in
              v.(k).(p) <- (c *. vkp) -. (s *. vkq);
              v.(k).(q) <- (s *. vkp) +. (c *. vkq)
            done
          end
        done
      done
    done;
    let eig = List.sort (fun i j -> compare a.(i).(i) a.(j).(j)) (List.init w Fun.id) in
    let i2 = List.nth eig 1 in
    let lambda2 = a.(i2).(i2) in
    let x = Array.init w (fun k -> v.(k).(i2)) in
    let order = List.sort (fun p q -> compare x.(p) x.(q)) (List.init w Fun.id) in
    let best = ref infinity in
    List.iter
      (fun order ->
        let inside = Array.make w false and boundary = ref 0 and k = ref 0 in
        List.iter
          (fun u ->
            if !k < w / 2 then begin
              inside.(u) <- true;
              incr k;
              List.iter (fun t -> if inside.(t) then decr boundary else incr boundary) adj.(u);
              best := min !best (float !boundary /. float !k)
            end)
          order)
      [ order; List.rev order ];
    (lambda2 /. 2., !best)
  end
