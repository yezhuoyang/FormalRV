(* Canonical lifted-product codes LP_l(A, A†) and their canonical logical basis (Zheng, Zheng, Jiang and Xu,
   "Logical computation with canonical lifted product codes", arXiv:2607.28605v2).

   A seed is an m x n matrix A over R = F2[x]/(x^l + 1); B = A† is its transpose with x replaced by x^-1. The code
   has n^2 l left qubits q_L(a, b, t) and m^2 l right qubits q_R(c, e, t), X checks (c, b, s) and Z checks (a, e, s)
   (the paper's Eq. main-LP-parity-checks). Every index is fibre * l + position, so the shift t -> t + 1 inside
   each fibre is the code's cyclic automorphism.

   The canonical basis (Definition main-canonical-basis-LP). Choose m pivot columns P of A with
   rank B(A[:, P]) = rank B(A); the other r = n - m columns I are information columns. For i in I the canonical
   codeword u_i is 1 at column i and w_(i,p) at each pivot column p, with A' w_i = A[:, i]. Then, for i, j in I and
   0 <= t < l,
     Zbar(i, j, t) = x^t u_i (x) e_j   on column j of the left block,
     Xbar(i, j, t) = x^t e_i (x) u_j   on row i of the left block,
   and the two meet on the one qubit q_L(i, j, t). The rank condition is the paper's criterion (Theorem
   formal-condition-canonical-LP for odd l, Proposition main-LP-even-lifting-basis and the remark after Theorem
   basis-canonical-product-code in general): the information coordinates extend to an information set of
   ker B(A). When B(A') is invertible the canonical pairs are the whole code (k = r^2 l); otherwise k > r^2 l and
   [residual] completes them to a symplectic basis by elimination over F2, every residual operator commuting with
   every canonical one.

   Nothing here is trusted by a consumer: [block] returns an ordinary Code.block, which Code.check_wf validates
   (commutation, rank, pairing) like any declared code.

   Entry points: [seed], [named], [checks], [canonical], [block], [soundness], [relation]. *)
open Surgery_algebra

exception Refused of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Refused m)) fmt

(* The ring F2[x]/(x^l + 1): a polynomial is its sorted list of exponents *)
type poly = int list

let pnorm l (es : int list) : poly =
  let c = Array.make l false in
  List.iter
    (fun e ->
      let e = ((e mod l) + l) mod l in
      c.(e) <- not c.(e))
    es;
  List.filter (fun e -> c.(e)) (List.init l Fun.id)

type seed = { sname : string; l : int; a : poly array array }

let seed ~name ~l (rows : int list list list) : seed =
  if l < 1 then refuse "seed %s: lift size %d" name l;
  let a = Array.of_list (List.map (fun r -> Array.of_list (List.map (pnorm l) r)) rows) in
  let m = Array.length a in
  if m = 0 then refuse "seed %s: no rows" name;
  let n = Array.length a.(0) in
  Array.iter (fun r -> if Array.length r <> n then refuse "seed %s: ragged rows" name) a;
  if n <= m then refuse "seed %s: %d columns for %d rows (no information column)" name n m;
  { sname = name; l; a }

let rows_ (s : seed) = Array.length s.a
let cols_ (s : seed) = Array.length s.a.(0)

(* The seeds of record. LP24, LP20, LP16 and LPproc are Cain-Xu's monomial seeds as FormalRV/QEC/Instances.lean
   holds them (`A_lp24`, `A_lp20`, `A_lp16`, `A_lpproc`). FormalRV/QEC/FrontendAlgebraic.lean's `liftedProduct`
   lays the circulant of x^e out as the shift by -e (`circulant`: entry (i, j) holds iff j - i is an exponent), so
   its code on A is this module's code on the entrywise conjugate of A, qubit for qubit and check for check:
   [lean_seed] conjugates. The four co-designed codes are the new paper's Eqs. canonical-matrix-C36,
   saturating-C28-matrix, canonical-matrix-C16 and canonical-matrix-C20, with the columns in the paper's order. *)
let lean_seed ~name ~l (exponents : int list list) : seed =
  seed ~name ~l (List.map (List.map (fun e -> [ -e ])) exponents)

let named : (string * seed) list =
  let mono rows = List.map (List.map (fun e -> [ e ])) rows in
  [
    ( "LP24",
      lean_seed ~name:"LP24" ~l:91
        [ [ 57; 75; 42; 80; 7; 67; 27 ]; [ 57; 73; 34; 12; 27; 50; 87 ]; [ 21; 53; 70; 18; 1; 3; 18 ] ] );
    ( "LP20",
      lean_seed ~name:"LP20" ~l:75
        [ [ 0; 71; 73; 68; 33; 50; 47 ]; [ 38; 39; 60; 26; 18; 1; 23 ]; [ 73; 6; 5; 42; 20; 22; 73 ] ] );
    ( "LP16",
      lean_seed ~name:"LP16" ~l:45
        [ [ 29; 21; 31; 15; 37; 25; 27 ]; [ 13; 25; 19; 26; 11; 18; 29 ]; [ 31; 2; 27; 32; 41; 41; 18 ] ] );
    ( "LPproc",
      lean_seed ~name:"LPproc" ~l:33 [ [ 0; 0; 0; 0; 0 ]; [ 0; 14; 19; 11; 26 ]; [ 0; 13; 2; 15; 21 ] ] );
    ("C36", seed ~name:"C36" ~l:36 [ [ [ 0 ]; [ 0; 11; 29 ]; [ 0 ] ]; [ [ 0 ]; []; [ 8; 13; 16; 17 ] ] ]);
    ( "C28",
      seed ~name:"C28" ~l:28
        [
          [ [ 8; 11; 22 ]; [ 18 ]; [ 1 ]; []; [] ];
          [ []; [ 4 ]; []; [ 14; 19 ]; [ 18; 25 ] ];
          [ []; []; [ 12 ]; [ 1; 10 ]; [ 3; 27 ] ];
        ] );
    ( "C16",
      seed ~name:"C16" ~l:16 [ [ [ 11 ]; [ 4; 7 ]; [ 3; 9 ]; [ 0 ] ]; [ [ 8; 11 ]; [ 1 ]; [ 7 ]; [ 5; 15 ] ] ]
    );
    ( "C20",
      seed ~name:"C20" ~l:20
        [
          [ [ 5; 6; 16 ]; []; []; [ 7; 19 ]; [ 1 ] ];
          [ []; [ 7; 8; 17 ]; []; [ 15 ]; [ 1; 4 ] ];
          [ []; []; [ 9; 13; 17 ]; [ 19 ]; [ 10 ] ];
        ] );
    ("toy", seed ~name:"toy" ~l:5 (mono [ [ 0; 0; 0; 0 ]; [ 0; 1; 2; 3 ] ]));
  ]

let find_named (nm : string) : seed =
  match List.find_opt (fun (k, _) -> String.lowercase_ascii k = String.lowercase_ascii nm) named with
  | Some (_, s) -> s
  | None -> refuse "no seed named %s (known: %s)" nm (String.concat ", " (List.map fst named))

(* The code's index space *)
let left_qubits (s : seed) =
  let n = cols_ s in
  n * n * s.l

let qubits (s : seed) =
  let m = rows_ s and n = cols_ s in
  ((n * n) + (m * m)) * s.l

let ql (s : seed) a b t = (((a * cols_ s) + b) * s.l) + (((t mod s.l) + s.l) mod s.l)
let qr (s : seed) c e t = left_qubits s + (((c * rows_ s) + e) * s.l) + (((t mod s.l) + s.l) mod s.l)

(* X check (c, b, pos): A[c][a] on the left fibre (a, b), A*[b][e] on the right fibre (c, e) *)
let x_check (s : seed) c b pos : int list =
  let m = rows_ s and n = cols_ s in
  List.sort compare
    (List.concat (List.init n (fun a -> List.map (fun e -> ql s a b (pos - e)) s.a.(c).(a)))
    @ List.concat (List.init m (fun e -> List.map (fun x -> qr s c e (pos + x)) s.a.(e).(b))))

(* Z check (a, e, pos): the column (a, e) of the boundary map [I (x) B ; A (x) I] *)
let z_check (s : seed) a e pos : int list =
  let m = rows_ s and n = cols_ s in
  List.sort compare
    (List.concat (List.init n (fun b -> List.map (fun x -> ql s a b (pos - x)) s.a.(e).(b)))
    @ List.concat (List.init m (fun c -> List.map (fun x -> qr s c e (pos + x)) s.a.(c).(a))))

(* the checks in declared order: X checks (c, b, pos), then Z checks (a, e, pos), each fibre by fibre *)
let checks (s : seed) : int list array * int list array =
  let m = rows_ s and n = cols_ s and l = s.l in
  ( Array.init (m * n * l) (fun i -> x_check s (i / l / n) (i / l mod n) (i mod l)),
    Array.init (n * m * l) (fun i -> z_check s (i / l / m) (i / l mod m) (i mod l)) )

(* Dense GF(2) elimination on bit rows (in place) *)
(* Gauss-Jordan over the columns [0, ncols): the pivots (column, row), in column order. Rows may be wider than
   ncols; the extra columns ride along. *)
let gauss ncols (rows : Bytes.t array) : (int * int) list =
  let nr = Array.length rows in
  let used = Array.make nr false and piv = ref [] in
  for c = 0 to ncols - 1 do
    let p = ref (-1) in
    (try
       for r = 0 to nr - 1 do
         if (not used.(r)) && get rows.(r) c then (
           p := r;
           raise Exit)
       done
     with Exit -> ());
    if !p >= 0 then begin
      used.(!p) <- true;
      for r = 0 to nr - 1 do
        if r <> !p && get rows.(r) c then xor_into rows.(r) rows.(!p)
      done;
      piv := (c, !p) :: !piv
    end
  done;
  List.rev !piv

let rank_of ncols (rows : Bytes.t list) = List.length (gauss ncols (Array.of_list (List.map Bytes.copy rows)))

(* a basis of { u over ncols : every row . u = 0 } *)
let kernel ncols (rows : Bytes.t list) : Bytes.t list =
  let a = Array.of_list (List.map Bytes.copy rows) in
  let piv = gauss ncols a in
  let is_piv = Array.make ncols false in
  List.iter (fun (c, _) -> is_piv.(c) <- true) piv;
  List.filter_map
    (fun f ->
      if is_piv.(f) then None
      else begin
        let u = bv ncols in
        flip u f;
        List.iter (fun (c, r) -> if get a.(r) f then flip u c) piv;
        Some u
      end)
    (List.init ncols Fun.id)

(* an incremental echelon basis: [add v] keeps v when it is independent of what was kept *)
let echelon ncols =
  let basis = ref [] in
  let reduce v =
    let v = Bytes.copy v in
    List.iter (fun (w, c) -> if get v c then xor_into v w) !basis;
    v
  in
  let first v =
    let rec go i = if i >= ncols then None else if get v i then Some i else go (i + 1) in
    go 0
  in
  let add v =
    let r = reduce v in
    match first r with
    | Some c ->
        basis := !basis @ [ (r, c) ];
        true
    | None -> false
  in
  (reduce, add, fun () -> List.length !basis)

let weight ncols v = List.length (ones ncols v)

(* The binarized seed and the canonical structure *)
(* B(A[:, cols]): rows (c, pos), columns (index of the column in [cols], t): 1 iff A[c][col] holds x^(pos - t) *)
let binarize (s : seed) (cols : int list) : Bytes.t list =
  let m = rows_ s and l = s.l in
  let nc = List.length cols in
  List.init (m * l) (fun i ->
      let c = i / l and pos = i mod l in
      let r = bv (nc * l) in
      List.iteri
        (fun j col -> List.iter (fun e -> flip r ((j * l) + ((((pos - e) mod l) + l) mod l))) s.a.(c).(col))
        cols;
      r)

type canonical = {
  cseed : seed;
  pivots : int list; (* the m pivot columns of A, increasing *)
  info : int list; (* the r information columns, increasing: the logical grid's rows and columns *)
  rank_a : int; (* rank of B(A) *)
  w : poly array array;
      (* w.(i).(j): the canonical codeword of information column info(i) at pivot column pivots(j) *)
  full : bool; (* B(A') is invertible: the canonical pairs are the whole code *)
}

let combinations k (xs : int list) : int list list =
  let rec go k xs =
    if k = 0 then [ [] ]
    else match xs with [] -> [] | x :: r -> List.map (fun c -> x :: c) (go (k - 1) r) @ go k r
  in
  go k xs

(* The canonical codeword of information column [i] over the pivot columns [pv]: a least-weight solution w of
   A' w = A[:, i] among those the solution space offers when it is small, the elimination's own otherwise. None
   when the column is outside the image of A'. *)
let pivot_part (s : seed) (pv : int list) (i : int) : poly array option =
  let m = rows_ s and l = s.l in
  let nc = List.length pv in
  let rhs =
    Array.of_list
      (List.map (fun r -> get r 0) (binarize { s with a = Array.map (fun row -> [| row.(i) |]) s.a } [ 0 ]))
  in
  let width = (nc * l) + 1 in
  let rows =
    Array.of_list
      (List.mapi
         (fun k r ->
           let x = bv width in
           List.iter (fun c -> flip x c) (ones (nc * l) r);
           if rhs.(k) then flip x (nc * l);
           x)
         (binarize s pv))
  in
  ignore m;
  let piv = gauss (nc * l) rows in
  let prow = Hashtbl.create 64 in
  List.iter (fun (_, r) -> Hashtbl.replace prow r ()) piv;
  let consistent = ref true in
  Array.iteri (fun r x -> if (not (Hashtbl.mem prow r)) && get x (nc * l) then consistent := false) rows;
  if not !consistent then None
  else begin
    let x = bv (nc * l) in
    List.iter (fun (c, r) -> if get rows.(r) (nc * l) then flip x c) piv;
    let is_piv = Array.make (nc * l) false in
    List.iter (fun (c, _) -> is_piv.(c) <- true) piv;
    let free = List.filter (fun f -> not is_piv.(f)) (List.init (nc * l) Fun.id) in
    let null =
      List.map
        (fun f ->
          let u = bv (nc * l) in
          flip u f;
          List.iter (fun (c, r) -> if get rows.(r) f then flip u c) piv;
          u)
        free
    in
    let best = ref x in
    if List.length null <= 12 then begin
      let rec walk acc = function
        | [] -> if weight (nc * l) acc < weight (nc * l) !best then best := Bytes.copy acc
        | u :: rest ->
            walk acc rest;
            let acc' = Bytes.copy acc in
            xor_into acc' u;
            walk acc' rest
      in
      walk x null
    end;
    Some (Array.init nc (fun j -> List.filter (fun t -> get !best ((j * l) + t)) (List.init l Fun.id)))
  end

let canonical_at (s : seed) (pv : int list) : canonical option =
  let m = rows_ s and n = cols_ s in
  let all = List.init n Fun.id in
  let rank_a = rank_of (n * s.l) (binarize s all) in
  let rank_p = rank_of (m * s.l) (binarize s pv) in
  if rank_p <> rank_a then None
  else begin
    let info = List.filter (fun c -> not (List.mem c pv)) all in
    let w = List.map (fun i -> pivot_part s pv i) info in
    if List.exists (fun x -> x = None) w then None
    else
      Some
        {
          cseed = s;
          pivots = pv;
          info;
          rank_a;
          w = Array.of_list (List.map Option.get w);
          full = rank_p = m * s.l;
        }
  end

let codeword_weight (c : canonical) i = 1 + Array.fold_left (fun acc p -> acc + List.length p) 0 c.w.(i)

(* The criterion on the exact seed: every choice of m pivot columns with rank B(A') = rank B(A). With [pivots] the
   one choice named; otherwise the admissible choice of least heaviest canonical codeword (then least total weight,
   then first in the order of the combinations). *)
let admissible (s : seed) : canonical list =
  List.filter_map (canonical_at s) (combinations (rows_ s) (List.init (cols_ s) Fun.id))

let canonical ?pivots (s : seed) : (canonical, string) result =
  match pivots with
  | Some pv -> (
      let pv = List.sort_uniq compare pv in
      if List.length pv <> rows_ s then
        Error
          (Printf.sprintf "seed %s: %d pivot columns named for %d rows" s.sname (List.length pv) (rows_ s))
      else
        match canonical_at s pv with
        | Some c -> Ok c
        | None ->
            Error
              (Printf.sprintf
                 "seed %s: rank B(A') < rank B(A) on pivot columns {%s}: the information coordinates are not \
                  in an information set"
                 s.sname
                 (String.concat "," (List.map string_of_int pv))))
  | None -> (
      match admissible s with
      | [] ->
          Error
            (Printf.sprintf
               "seed %s: no choice of %d pivot columns has rank B(A') = rank B(A): the code has no canonical \
                basis"
               s.sname (rows_ s))
      | cs ->
          let key c =
            let ws = List.mapi (fun i _ -> codeword_weight c i) c.info in
            (List.fold_left max 0 ws, List.fold_left ( + ) 0 ws)
          in
          Ok (List.fold_left (fun best c -> if key c < key best then c else best) (List.hd cs) cs))

let grid (c : canonical) = List.length c.info
let canonical_count (c : canonical) = grid c * grid c * c.cseed.l

(* label of the canonical qubit (i, j, t), i and j positions in [info]: one orbit of the shift per (i, j) *)
let label (c : canonical) i j t = (grid c * grid c * t) + ((i * grid c) + j)

let zbar (c : canonical) i j t : int list =
  let s = c.cseed in
  let jb = List.nth c.info j in
  List.sort compare
    (ql s (List.nth c.info i) jb t
    :: List.concat (List.mapi (fun pj p -> List.map (fun e -> ql s p jb (t + e)) c.w.(i).(pj)) c.pivots))

let xbar (c : canonical) i j t : int list =
  let s = c.cseed in
  let ia = List.nth c.info i in
  List.sort compare
    (ql s ia (List.nth c.info j) t
    :: List.concat (List.mapi (fun pj p -> List.map (fun e -> ql s ia p (t + e)) c.w.(j).(pj)) c.pivots))

(* The residual sector *)
let dense nq (supp : int list) = bits_of nq supp

(* The residual pairs of a code with k > r^2 l: X-type and Z-type operators that commute with every check and
   with every canonical operator, independent modulo the checks, in a symplectic basis among themselves. The
   first pairs have the pivot-only codewords of the columns as their Z rows, the next ones those of the rows as
   their X rows (see below); the rest are completed by elimination. *)
let residual (c : canonical) : (int list * int list) list =
  let s = c.cseed in
  let nq = qubits s in
  let hx, hz = checks s in
  let hx = Array.to_list (Array.map (dense nq) hx) and hz = Array.to_list (Array.map (dense nq) hz) in
  let r = grid c in
  let canon f =
    List.concat
      (List.init s.l (fun t ->
           List.concat (List.init r (fun i -> List.init r (fun j -> dense nq (f c i j t))))))
  in
  let k = nq - rank_of nq hx - rank_of nq hz in
  let extra = k - canonical_count c in
  if extra < 0 then refuse "seed %s: %d canonical pairs exceed k = %d" s.sname (canonical_count c) k;
  if extra = 0 then []
  else begin
    (* The codewords of the classical code supported on the pivot columns alone (the kernel of B(A')): on column
       j of the left block they are Z operators of the residual sector, on row i they are X operators of it, and
       the two families have disjoint supports. A window on a whole column or row measures them beside its
       products, so they are declared rows: the Z rows of the first residual pairs and the X rows of the next. *)
    let m = rows_ s and l = s.l in
    let own_x =
      let _, add, _ = echelon nq in
      List.iter (fun v -> ignore (add v)) hx;
      add
    and own_z =
      let _, add, _ = echelon nq in
      List.iter (fun v -> ignore (add v)) hz;
      add
    in
    let pivot_words = kernel (m * l) (binarize s c.pivots) in
    let word place =
      List.filter_map
        (fun kv ->
          let v = bv nq in
          List.iteri
            (fun pj p ->
              for t = 0 to l - 1 do
                if get kv ((pj * l) + t) then flip v (place p t)
              done)
            c.pivots;
          Some v)
        pivot_words
    in
    let seed_z =
      List.filter own_z (List.concat (List.init r (fun j -> word (fun p t -> ql s p (List.nth c.info j) t))))
    and seed_x =
      List.filter own_x (List.concat (List.init r (fun i -> word (fun p t -> ql s (List.nth c.info i) p t))))
    in
    let nz = List.length seed_z and nx = List.length seed_x in
    if nz + nx > extra then
      refuse "seed %s: %d pivot-only codeword operators exceed the %d residual pairs" s.sname (nz + nx) extra;
    (* generic residual operators of each type, the seeded ones first on the Z side *)
    let side own other others_canon first =
      let _, add_own, _ = echelon nq in
      List.iter (fun v -> ignore (add_own v)) own;
      let found = ref [] in
      List.iter
        (fun v ->
          if add_own v then found := v :: !found
          else refuse "seed %s: a pivot-only codeword operator is a product of checks and the others" s.sname)
        first;
      List.iter
        (fun v -> if List.length !found < extra && add_own v then found := v :: !found)
        (kernel nq (other @ others_canon));
      if List.length !found <> extra then
        refuse "seed %s: %d residual operators found, %d expected" s.sname (List.length !found) extra;
      Array.of_list (List.rev !found)
    in
    let zs = side hz hx (canon xbar) seed_z and xg = side hx hz (canon zbar) [] in
    (* small dense matrices over F2 as int arrays of bit rows *)
    let invert (mat : int array) =
      let k = Array.length mat in
      let a = Array.copy mat and inv = Array.init k (fun i -> 1 lsl i) in
      for col = 0 to k - 1 do
        let p = ref col in
        while !p < k && (a.(!p) lsr col) land 1 = 0 do
          incr p
        done;
        if !p = k then refuse "seed %s: the residual pairing is singular" s.sname;
        let t = a.(col) in
        a.(col) <- a.(!p);
        a.(!p) <- t;
        let t = inv.(col) in
        inv.(col) <- inv.(!p);
        inv.(!p) <- t;
        for row = 0 to k - 1 do
          if row <> col && (a.(row) lsr col) land 1 = 1 then (
            a.(row) <- a.(row) lxor a.(col);
            inv.(row) <- inv.(row) lxor inv.(col))
        done
      done;
      inv
    in
    let combine (rows : int array) (vs : Bytes.t array) =
      Array.map
        (fun bits ->
          let v = bv nq in
          Array.iteri (fun i u -> if (bits lsr i) land 1 = 1 then xor_into v u) vs;
          v)
        rows
    in
    (* the X basis dual to zs: xs(r) = sum_a C[r][a] xg(a) with <xs(r), zs(t)> = [r = t], so C is the inverse of
       P[a][t] = <xg(a), zs(t)> *)
    let pmat =
      Array.init extra (fun a ->
          let b = ref 0 in
          for t = 0 to extra - 1 do
            if dot xg.(a) zs.(t) = 1 then b := !b lor (1 lsl t)
          done;
          !b)
    in
    let xs = combine (invert pmat) xg in
    (* on the pairs after the seeded Z rows: a basis change that makes the seeded X operators X rows *)
    let u = extra - nz in
    let seed_x = Array.of_list seed_x in
    let drow v =
      let b = ref 0 in
      for t = 0 to extra - 1 do
        if dot v zs.(t) = 1 then
          if t < nz then
            refuse "seed %s: a pivot-only X operator anticommutes with a pivot-only Z operator" s.sname
          else b := !b lor (1 lsl (t - nz))
      done;
      !b
    in
    let dt = Array.make u 0 in
    Array.iteri (fun i v -> dt.(i) <- drow v) seed_x;
    (* complete the nx rows to an invertible matrix with unit rows *)
    let rank_of_rows rows =
      let a = Array.copy rows and rk = ref 0 in
      for col = 0 to u - 1 do
        let p = ref !rk in
        while !p < Array.length a && (a.(!p) lsr col) land 1 = 0 do
          incr p
        done;
        if !p < Array.length a then begin
          let t = a.(!rk) in
          a.(!rk) <- a.(!p);
          a.(!p) <- t;
          for row = 0 to Array.length a - 1 do
            if row <> !rk && (a.(row) lsr col) land 1 = 1 then a.(row) <- a.(row) lxor a.(!rk)
          done;
          incr rk
        end
      done;
      !rk
    in
    if rank_of_rows (Array.sub dt 0 nx) <> nx then
      refuse "seed %s: the pivot-only X operators are dependent in the residual sector" s.sname;
    let filled = ref nx in
    for e = 0 to u - 1 do
      if !filled < u then begin
        dt.(!filled) <- 1 lsl e;
        if rank_of_rows (Array.sub dt 0 (!filled + 1)) = !filled + 1 then incr filled
      end
    done;
    let dinv = invert dt in
    let xs_u = Array.sub xs nz u and zs_u = Array.sub zs nz u in
    let xs' = combine dt xs_u in
    Array.iteri (fun i v -> xs'.(i) <- v) seed_x;
    (* z'(v) = sum_s Dinv[s][v] zs(s): the transpose of the inverse *)
    let dinv_t =
      Array.init u (fun v ->
          let b = ref 0 in
          for sx = 0 to u - 1 do
            if (dinv.(sx) lsr v) land 1 = 1 then b := !b lor (1 lsl sx)
          done;
          !b)
    in
    let zs' = combine dinv_t zs_u in
    let xs = Array.append (Array.sub xs 0 nz) xs' and zs = Array.append (Array.sub zs 0 nz) zs' in
    let keep_x i = i >= nz && i < nz + nx and keep_z i = i < nz in
    (* For odd l a class on which the shift acts trivially has a fibre-uniform representative: the operator's
       parity on each fibre, spread over the fibre. Among those, the lightest modulo the fibre-uniform checks is
       taken when that search is small. A representative is replaced only when the replacement differs from it
       by a product of checks of its own type, which is checked here. *)
    let m = rows_ s and n = cols_ s and l = s.l in
    let nf = (n * n) + (m * m) in
    let uniform own (fibre_checks : int list list) v =
      if l mod 2 = 0 then v
      else begin
        let f = bv nf in
        for q = 0 to nq - 1 do
          if get v q then flip f (q / l)
        done;
        let rows = List.map (bits_of nf) fibre_checks in
        let basis = List.map (fun (r, _, _) -> r) (fst (rref nf rows)) in
        let best = ref (Bytes.copy f) in
        if List.length basis <= 22 then begin
          let rec walk acc = function
            | [] -> if weight nf acc < weight nf !best then best := Bytes.copy acc
            | u :: rest ->
                walk acc rest;
                let acc' = Bytes.copy acc in
                xor_into acc' u;
                walk acc' rest
          in
          walk f basis
        end;
        let v' = bv nq in
        List.iter
          (fun fi ->
            for t = 0 to l - 1 do
              flip v' ((fi * l) + t)
            done)
          (ones nf !best);
        let reduce, add, _ = echelon nq in
        List.iter (fun r -> ignore (add r)) own;
        let diff = Bytes.copy v in
        xor_into diff v';
        if weight nq (reduce diff) = 0 && weight nq v' < weight nq v then v' else v
      end
    in
    let odd p = List.length p mod 2 = 1 in
    let fx =
      List.concat
        (List.init m (fun c ->
             List.init n (fun b ->
                 List.filter_map
                   (fun a -> if odd s.a.(c).(a) then Some ((a * n) + b) else None)
                   (List.init n Fun.id)
                 @ List.filter_map
                     (fun e -> if odd s.a.(e).(b) then Some ((n * n) + (c * m) + e) else None)
                     (List.init m Fun.id))))
    and fz =
      List.concat
        (List.init n (fun a ->
             List.init m (fun e ->
                 List.filter_map
                   (fun b -> if odd s.a.(e).(b) then Some ((a * n) + b) else None)
                   (List.init n Fun.id)
                 @ List.filter_map
                     (fun c -> if odd s.a.(c).(a) then Some ((n * n) + (c * m) + e) else None)
                     (List.init m Fun.id))))
    in
    List.init extra (fun a ->
        ( ones nq (if keep_x a then xs.(a) else uniform hx fx xs.(a)),
          ones nq (if keep_z a then zs.(a) else uniform hz fz zs.(a)) ))
  end

(* The declared code *)
(* The code as a declared block: X checks then Z checks; logical labels the canonical ones (one orbit of the shift
   per grid cell), then the residual pairs. [d] is the declaration's distance field, which this module does not
   establish. *)
let block ~(name : string) ~(d : int) (c : canonical) : Code.block =
  let s = c.cseed in
  let hx, hz = checks s in
  let r = grid c in
  let canon f =
    List.concat
      (List.init s.l (fun t -> List.concat (List.init r (fun i -> List.init r (fun j -> f c i j t)))))
  in
  let res = residual c in
  {
    Code.name;
    n = qubits s;
    k = canonical_count c + List.length res;
    d;
    stabs =
      Array.to_list (Array.map (Code.uniform Code.PX) hx)
      @ Array.to_list (Array.map (Code.uniform Code.PZ) hz);
    log_x = List.map (Code.uniform Code.PX) (canon xbar @ List.map fst res);
    log_z = List.map (Code.uniform Code.PZ) (canon zbar @ List.map snd res);
    phases = [];
    tgates = [];
  }

let symmetry ~(name : string) ~(code : string) (c : canonical) : Qec_ast.code_symmetry =
  { Qec_ast.yname = name; ycode = code; yorder = c.cseed.l; ystride = grid c * grid c }

(* Soundness data of the column skeleton (Lemma unconditional-soundness-canonical-matrix, Lemma
   monomial-expansion-compute) *)
type soundness = {
  gamma : int option; (* the largest column weight of B(A')^-1, when B(A') is invertible *)
  lambda_lower : int; (* a proved lower bound on the least nonzero syndrome weight of B(A) *)
  lambda_witness : int; (* the weight of an exhibited nonzero syndrome (a single column's), an upper bound *)
}

let soundness (c : canonical) : soundness =
  let s = c.cseed in
  let m = rows_ s and l = s.l in
  let dim = m * l in
  let gamma =
    if not c.full then None
    else begin
      let rows =
        Array.of_list
          (List.mapi
             (fun i r ->
               let x = bv (2 * dim) in
               List.iter (fun cidx -> flip x cidx) (ones dim r);
               flip x (dim + i);
               x)
             (binarize s c.pivots))
      in
      let piv = gauss dim rows in
      (* row r of the reduced matrix holds, right of the bar, row (pivot column) of the inverse; a column of the
         inverse is read down those rows *)
      let colw = Array.make dim 0 in
      List.iter
        (fun (_, r) ->
          for j = 0 to dim - 1 do
            if get rows.(r) (dim + j) then colw.(j) <- colw.(j) + 1
          done)
        piv;
      Some (Array.fold_left max 0 colw)
    end
  in
  (* With monomial entries the m blocks of a syndrome have one common weight parity (evaluate at x = 1), so for
     m >= 2 no syndrome has weight 1. Otherwise only the trivial bound 1 is claimed. *)
  let monomial = Array.for_all (Array.for_all (fun p -> List.length p = 1)) s.a in
  let lambda_lower = if monomial && m >= 2 then 2 else 1 in
  let all = List.init (cols_ s) Fun.id in
  let ba = binarize s all in
  let lambda_witness =
    let best = ref max_int in
    for col = 0 to (cols_ s * l) - 1 do
      let wcol = List.length (List.filter (fun r -> get r col) ba) in
      if wcol > 0 && wcol < !best then best := wcol
    done;
    !best
  in
  { gamma; lambda_lower; lambda_witness }

(* The relation of two logical bases of one code *)
(* The declared rows of [b] written in the declared rows of [a] modulo the checks: tz.(i) the labels j with
   <Zbar_b(i), Xbar_a(j)> = 1, tx.(i) those with <Xbar_b(i), Zbar_a(j)> = 1. The two codes must have the same
   checks; the caller checks that. *)
let relation (a : Code.block) (b : Code.block) : int list array * int list array =
  if a.Code.n <> b.Code.n || a.Code.k <> b.Code.k then
    refuse "relation: %s and %s differ in n or k" a.Code.name b.Code.name;
  let n = a.Code.n in
  let d ops = Array.of_list (List.map (fun o -> dense n (Code.support o)) ops) in
  let ax = d a.Code.log_x and az = d a.Code.log_z and bx = d b.Code.log_x and bz = d b.Code.log_z in
  let pair us vs =
    Array.map (fun u -> List.filter (fun j -> dot u vs.(j) = 1) (List.init (Array.length vs) Fun.id)) us
  in
  (pair bz ax, pair bx az)
