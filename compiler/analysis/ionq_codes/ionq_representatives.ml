(* Light representatives of logical products of a CSS code, by a randomized search.

   A logical product splits into an X part (a product of logical X rows) and a Z part; each is a
   coset of the space its type's checks span, and a representative is an element of the coset. The
   search looks for light elements by information-set decoding (Prange, with one row added, the first
   step of Lee and Brickell): reduce the checks to echelon form on a random order of the columns,
   reduce the coset's element on the pivots, and try that element and its sum with each row. The same
   echelon form serves every coset of an iteration.

   The search is not trusted and proves no minimum: a representative it returns is checked by the
   certificate of the measurement that uses it (`Cat_measure_certificate.check_gives`). Words are
   pairs of machine integers, so a code has at most 124 qubits.

   Entry points: [subsets], [search], [word_of_sites], [sites_of_word], [union_weight]. *)
open Formalrv_compile

type word = { lo : int; hi : int } (* qubit q < 62 is bit q of lo, the others bit q - 62 of hi *)

let zero = { lo = 0; hi = 0 }
let xor a b = { lo = a.lo lxor b.lo; hi = a.hi lxor b.hi }
let union a b = { lo = a.lo lor b.lo; hi = a.hi lor b.hi }
let bit w q = if q < 62 then (w.lo lsr q) land 1 = 1 else (w.hi lsr (q - 62)) land 1 = 1

let pop (x : int) : int =
  let x = x - ((x lsr 1) land 0x5555555555555555) in
  let x = (x land 0x3333333333333333) + ((x lsr 2) land 0x3333333333333333) in
  let x = (x + (x lsr 4)) land 0x0f0f0f0f0f0f0f0f in
  ((x * 0x0101010101010101) lsr 56) land 0xff

let weight w = pop w.lo + pop w.hi
let union_weight a b = weight (union a b)

let word_of_sites (qs : int list) : word =
  List.fold_left
    (fun w q ->
      if q < 62 then { w with lo = w.lo lxor (1 lsl q) } else { w with hi = w.hi lxor (1 lsl (q - 62)) })
    zero qs

(* The subsets of [0, k) of at most [size] elements, the empty one first, in increasing size. *)
let subsets ~k ~size : int list list =
  let rec choose from m =
    if m = 0 then [ [] ]
    else
      List.concat
        (List.init
           (max 0 (k - from))
           (fun d ->
             let i = from + d in
             List.map (fun rest -> i :: rest) (choose (i + 1) (m - 1))))
  in
  List.concat (List.init (size + 1) (fun m -> choose 0 m))

(* The rows of one letter of a code, as words. *)
let rows_of (code : Code.block) (letter : Code.pauli) (ops : Code.oper list) : word list =
  ignore code;
  List.filter_map
    (fun (o : Code.oper) ->
      if Code.uniform_kind o = Some letter then Some (word_of_sites (List.map fst o.sites)) else None)
    ops

(** For every subset of logical qubits of at most [size] elements, light elements of the coset of the product
    of the logical rows of [letter] on it, after [iterations] random echelon forms: at most [keep] distinct
    elements, the lightest first, none more than [slack] heavier than the lightest. Returns the subsets with
    their words, in the order of [subsets]. *)
let search ?(seed = 20261116) ?(keep = 1) ?(slack = 0) ~(iterations : int) ~(size : int) (code : Code.block)
    (letter : Code.pauli) : (int list * word list) list =
  let n = code.Code.n in
  if n > 124 then invalid_arg "Ionq_representatives.search: more than 124 qubits";
  let checks = Array.of_list (rows_of code letter code.Code.stabs) in
  let logical =
    Array.of_list
      (List.map
         (fun (o : Code.oper) -> word_of_sites (List.map fst o.sites))
         (match letter with Code.PX -> code.Code.log_x | _ -> code.Code.log_z))
  in
  let sets = Array.of_list (subsets ~k:code.Code.k ~size) in
  let start = Array.map (fun s -> List.fold_left (fun w j -> xor w logical.(j)) zero s) sets in
  (* the kept elements of a coset, lightest first, with their weights *)
  let kept = Array.map (fun a -> [ (weight a, a) ]) start in
  let offer s (w : int) (u : word) =
    let l = kept.(s) in
    let lightest = fst (List.hd l) in
    if w <= max lightest (min w lightest) + slack && not (List.exists (fun (_, x) -> x = u) l) then begin
      let lightest = min w lightest in
      let l = List.filter (fun (wx, _) -> wx <= lightest + slack) ((w, u) :: l) in
      let l = List.sort (fun (a, _) (b, _) -> compare a b) l in
      kept.(s) <- List.filteri (fun i _ -> i < keep) l
    end
  in
  let rng = Random.State.make [| seed; (match letter with Code.PX -> 1 | Code.PZ -> 2 | Code.PY -> 3) |] in
  let order = Array.init n Fun.id in
  for _ = 1 to iterations do
    (* a random order of the columns *)
    for i = n - 1 downto 1 do
      let j = Random.State.int rng (i + 1) in
      let t = order.(i) in
      order.(i) <- order.(j);
      order.(j) <- t
    done;
    (* echelon form on that order *)
    let rows = Array.copy checks in
    let m = Array.length rows in
    let pivots = Array.make m (-1) in
    let rank = ref 0 in
    Array.iter
      (fun col ->
        if !rank < m then begin
          let r = ref !rank in
          while !r < m && not (bit rows.(!r) col) do
            incr r
          done;
          if !r < m then begin
            let t = rows.(!rank) in
            rows.(!rank) <- rows.(!r);
            rows.(!r) <- t;
            let p = rows.(!rank) in
            for i = 0 to m - 1 do
              if i <> !rank && bit rows.(i) col then rows.(i) <- xor rows.(i) p
            done;
            pivots.(!rank) <- col;
            incr rank
          end
        end)
      order;
    (* every coset on it *)
    Array.iteri
      (fun s a ->
        let v = ref a in
        for p = 0 to !rank - 1 do
          if bit !v pivots.(p) then v := xor !v rows.(p)
        done;
        let bound = fst (List.hd kept.(s)) + slack in
        let w = weight !v in
        if w <= bound then offer s w !v;
        for p = 0 to !rank - 1 do
          let u = xor !v rows.(p) in
          let w = weight u in
          if w <= bound then offer s w u
        done)
      start
  done;
  Array.to_list (Array.mapi (fun s set -> (set, List.map snd kept.(s))) sets)

(** The lightest pairing of an X part's and a Z part's kept elements: the union of their supports. *)
let lightest_pair (xs : word list) (zs : word list) : word * word =
  let best = ref (List.hd xs, List.hd zs) and bw = ref max_int in
  List.iter
    (fun x ->
      List.iter
        (fun z ->
          let w = union_weight x z in
          if w < !bw then (
            bw := w;
            best := (x, z)))
        zs)
    xs;
  !best
