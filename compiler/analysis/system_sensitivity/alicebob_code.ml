(* The phase-flip LDPC-cat codes that arXiv:2610.37839v1 stores its registers in (Table
   `tab:adder_ldpc_codes`): the cellular-automaton codes of Ruiz et al., "LDPC-cat codes for
   low-overhead quantum computing in 2D" (arXiv:2401.09541, Table II), on a lattice of H rows and L
   columns with one weight-4 check shape per row.

   A check has its apex at row r + 2 of a column and three more qubits in rows r and r + 1 of that
   column and its two neighbours, so a codeword is fixed by its two bottom rows. The shapes are
   read from the figures of Table II of arXiv:2401.09541 (`Image/Shapes/Shapes{6,7,8}.pdf` of its
   source), bottom row first. Entry points: [rank] and [dimension] of the periodic code,
   [free_distance] (the least weight of a nonzero codeword of finite support on the strip of
   unbounded width, by a shortest path over pairs of adjacent columns), [window_distance]
   (the same over the codewords whose two bottom rows lie in a window, by enumeration),
   [repetition], the repetition code as a `.qec` code block, and [open_block], the block of L
   columns with open lateral boundary as a `.qec` code block, with its [staircases] and the
   [row_groups] its heavy logical rows fall into. *)

open Formalrv_compile

(* The repetition code of distance [d] on cat qubits as a code block, in the frame conjugate to
    the paper's. The paper's code has the checks X_i X_{i+1}, a logical X of weight one and a
    logical Z of weight d, and holds its data in the X basis (Secs. `sssec:error_correcting_codes`,
    `ssec:colour_changed`). Renaming X and Z on every cat qubit gives the checks Z_i Z_{i+1}, a
    logical Z of weight one and a logical X of weight d, with the data in the Z basis: the paper's
    phase flips are the bit flips of this block, its |CxCxX> state is |CCZ> and its X-parity
    measurements are Z-parity measurements. *)
let repetition d : Code.block =
  {
    name = Printf.sprintf "RepCat%d" d;
    n = d;
    k = 1;
    d;
    stabs = List.init (d - 1) (fun i -> Code.uniform Code.PZ [ i; i + 1 ]);
    log_x = [ Code.uniform Code.PX (List.init d Fun.id) ];
    log_z = [ Code.uniform Code.PZ [ 0 ] ];
    phases = [];
    tgates = [];
  }

type family = {
  height : int;
  stated_distance : int;
  l_star : int;
  shapes : (int * int) list list (* per row: (dy, dx) of the three other qubits *);
}

let h6 =
  {
    height = 6;
    stated_distance = 12;
    l_star = 13;
    shapes =
      [
        [ (1, -1); (0, -1); (0, 1) ];
        [ (1, -1); (0, -1); (0, 1) ];
        [ (1, -1); (1, 1); (0, 1) ];
        [ (1, -1); (1, 0); (1, 1) ];
      ];
  }

let h7 =
  {
    height = 7;
    stated_distance = 16;
    l_star = 17;
    shapes =
      [
        [ (1, 0); (0, -1); (0, 1) ];
        [ (1, -1); (0, -1); (0, 1) ];
        [ (1, -1); (1, 1); (0, -1) ];
        [ (1, -1); (1, 1); (0, 0) ];
        [ (1, -1); (1, 0); (1, 1) ];
      ];
  }

let h8 =
  {
    height = 8;
    stated_distance = 22;
    l_star = 17;
    shapes =
      [
        [ (0, -1); (0, 0); (0, 1) ];
        [ (0, -1); (0, 0); (0, 1) ];
        [ (1, 1); (0, -1); (0, 1) ];
        [ (1, 1); (0, -1); (0, 1) ];
        [ (1, -1); (1, 1); (0, -1) ];
        [ (1, -1); (1, 1); (0, 1) ];
      ];
  }

(** The checks of the code of width [l] with periodic lateral boundary, each as the list of its qubits; qubit
    (y, x) has index y * l + x. *)
let periodic_checks f l =
  List.concat
    (List.mapi
       (fun r shape ->
         List.init l (fun x ->
             (((r + 2) * l) + x) :: List.map (fun (dy, dx) -> ((r + dy) * l) + ((x + dx + l) mod l)) shape))
       f.shapes)

(** Rank over GF(2) of a list of supports on [n] qubits. *)
let rank n rows =
  let rows =
    Array.of_list
      (List.map
         (fun support ->
           let v = Bytes.make n '\000' in
           List.iter (fun q -> Bytes.set v q '\001') support;
           v)
         rows)
  in
  let m = Array.length rows and r = ref 0 in
  for col = 0 to n - 1 do
    if !r < m then begin
      let pivot = ref (-1) in
      for i = !r to m - 1 do
        if !pivot < 0 && Bytes.get rows.(i) col = '\001' then pivot := i
      done;
      if !pivot >= 0 then begin
        let t = rows.(!r) in
        rows.(!r) <- rows.(!pivot);
        rows.(!pivot) <- t;
        for i = 0 to m - 1 do
          if i <> !r && Bytes.get rows.(i) col = '\001' then
            for c = col to n - 1 do
              if Bytes.get rows.(!r) c = '\001' then
                Bytes.set rows.(i) c (if Bytes.get rows.(i) c = '\001' then '\000' else '\001')
            done
        done;
        incr r
      end
    end
  done;
  !r

(** Number of logical qubits of the periodic code of width [l]: n minus the rank of its checks. *)
let dimension f l =
  let n = f.height * l in
  n - rank n (periodic_checks f l)

let popcount x =
  let rec go x acc = if x = 0 then acc else go (x land (x - 1)) (acc + 1) in
  go x 0

let bit c y = (c lsr y) land 1

(** Whether the checks whose apex lies in the middle column hold, for three adjacent columns given as bit
    masks over the rows. *)
let middle_checks_hold f left mid right =
  let column dx = if dx < 0 then left else if dx = 0 then mid else right in
  let rec go r = function
    | [] -> true
    | shape :: rest ->
        let parity =
          List.fold_left (fun p (dy, dx) -> p lxor bit (column dx) (r + dy)) (bit mid (r + 2)) shape
        in
        parity = 0 && go (r + 1) rest
  in
  go 0 f.shapes

(** Least weight of a nonzero codeword of finite support on the strip of unbounded width: the shortest path,
    in weight of the columns appended, from the pair of zero columns back to it through a nonzero column, over
    the graph whose vertices are pairs of adjacent columns and whose edges are the triples of columns on which
    the checks of the middle column hold. *)
let free_distance f =
  let h = f.height in
  let cols = 1 lsl h in
  let dist = Array.make (cols * cols) max_int in
  let buckets = Array.make (h * 64) [] in
  let push d s =
    if d < dist.(s) then (
      dist.(s) <- d;
      buckets.(d) <- s :: buckets.(d))
  in
  for c = 1 to cols - 1 do
    if middle_checks_hold f 0 0 c then push (popcount c) c
  done;
  let best = ref max_int and d = ref 0 in
  while !d < Array.length buckets && !d < !best do
    let here = buckets.(!d) in
    buckets.(!d) <- [];
    List.iter
      (fun s ->
        if dist.(s) = !d then begin
          let left = s / cols and mid = s mod cols in
          if s = 0 then best := min !best !d
          else
            for right = 0 to cols - 1 do
              if middle_checks_hold f left mid right then push (!d + popcount right) ((mid * cols) + right)
            done
        end)
      here;
    if buckets.(!d) = [] then incr d
  done;
  !best

(** Least weight of a nonzero codeword on the strip of unbounded width whose two bottom rows lie in [window]
    adjacent columns: every such pair of rows extends to one codeword, of finite support, and all 4^window - 1
    of them are evolved. An upper bound on [free_distance], equal to it once the window holds the bottom rows
    of a codeword of least weight. *)
let window_distance f window =
  let h = f.height in
  let margin = h in
  let width = window + (2 * margin) in
  let best = ref max_int in
  let rows = Array.make_matrix h width 0 in
  for pattern = 1 to (1 lsl (2 * window)) - 1 do
    for y = 0 to h - 1 do
      Array.fill rows.(y) 0 width 0
    done;
    for x = 0 to window - 1 do
      rows.(0).(margin + x) <- (pattern lsr x) land 1;
      rows.(1).(margin + x) <- (pattern lsr (window + x)) land 1
    done;
    List.iteri
      (fun r shape ->
        for x = 1 to width - 2 do
          rows.(r + 2).(x) <- List.fold_left (fun p (dy, dx) -> p lxor rows.(r + dy).(x + dx)) 0 shape
        done)
      f.shapes;
    let weight = Array.fold_left (fun acc row -> Array.fold_left ( + ) acc row) 0 rows in
    if weight < !best then best := weight
  done;
  !best

(** The codeword of the unbounded strip whose two bottom rows hold the one cell (y, x), as its cells (row,
    column): the paper's logical Z of the logical qubit whose weight-one logical X sits on that cell, its tip
    (Sec. `sssec:error_correcting_codes`). *)
let tip_codeword f (y, x) =
  let h = f.height in
  let width = (2 * h) + 1 in
  let rows = Array.make_matrix h width 0 in
  rows.(y).(h) <- 1;
  List.iteri
    (fun r shape ->
      for c = 1 to width - 2 do
        rows.(r + 2).(c) <- List.fold_left (fun p (dy, dx) -> p lxor rows.(r + dy).(c + dx)) 0 shape
      done)
    f.shapes;
  List.concat
    (List.init h (fun r ->
         List.filter_map
           (fun c -> if rows.(r).(c) = 1 then Some (r, x + c - h) else None)
           (List.init width Fun.id)))

(** The cells of the block of [l] columns with open lateral boundary: the H rows of the strip, row by row,
    then the staircases, the cells outside the strip that the codeword of a tip inside reaches
    (arXiv:2401.09541, Fig. `fig:bord`: "adding data qubits on both edges, in order to preserve the support of
    the logical operators"), by row and column. *)
let open_cells f l =
  let strip = List.concat (List.init f.height (fun y -> List.init l (fun x -> (y, x)))) in
  let outside =
    List.sort_uniq compare
      (List.concat
         (List.init (2 * l) (fun j ->
              List.filter (fun (_, x) -> x < 0 || x >= l) (tip_codeword f (j mod 2, j / 2)))))
  in
  strip @ outside

(** The staircases of a block wide enough that no codeword reaches both sides: the cells added on the left and
    on the right, and the columns each extends by at its widest row (the paddings `p_l` and `p_r` and, summed,
    `Delta_LDPC` of Table `tab:adder_ldpc_codes`). *)
type staircases = { left_cells : int; left_width : int; right_cells : int; right_width : int }

let staircases f =
  let l = 4 * f.height in
  let outside = List.filter (fun (_, x) -> x < 0 || x >= l) (open_cells f l) in
  let left = List.filter (fun (_, x) -> x < 0) outside
  and right = List.filter (fun (_, x) -> x >= l) outside in
  {
    left_cells = List.length left;
    left_width = List.fold_left (fun a (_, x) -> max a (-x)) 0 left;
    right_cells = List.length right;
    right_width = List.fold_left (fun a (_, x) -> max a (x - l + 1)) 0 right;
  }

(** The block of [l] columns with open lateral boundary as a code block, in the frame conjugate to the
    paper's, as [repetition]: one Z-type check per cell above the two bottom rows, its shape cut where it
    leaves the block ("the stabilizers at the edge are then simply truncated"); logical qubit 2 x + y has its
    logical Z of weight one on the tip (y, x) and its logical X on that tip's codeword. [n] is H l plus the
    staircases, [k] is 2 l, and the stated distance is that of the strip, which the block keeps because every
    codeword of the block is one of the strip. *)
let open_block f l : Code.block =
  let cells = open_cells f l in
  let index = Hashtbl.create (List.length cells) in
  List.iteri (fun q cell -> Hashtbl.replace index cell q) cells;
  let checks =
    List.filter_map
      (fun (y, x) ->
        if y < 2 then None
        else
          let inputs =
            List.filter_map
              (fun (dy, dx) -> Hashtbl.find_opt index (y - 2 + dy, x + dx))
              (List.nth f.shapes (y - 2))
          in
          Some (Code.uniform Code.PZ (List.sort compare (Hashtbl.find index (y, x) :: inputs))))
      cells
  in
  let tips = List.init (2 * l) (fun j -> (j mod 2, j / 2)) in
  {
    name = Printf.sprintf "LdpcCat%dw%d" f.stated_distance l;
    n = List.length cells;
    k = 2 * l;
    d = f.stated_distance;
    stabs = checks;
    log_x =
      List.map
        (fun tip ->
          Code.uniform Code.PX (List.sort compare (List.map (Hashtbl.find index) (tip_codeword f tip))))
        tips;
    log_z = List.map (fun tip -> Code.uniform Code.PZ [ Hashtbl.find index tip ]) tips;
    phases = [];
    tgates = [];
  }

(** Into how many groups of pairwise disjoint heavy logical rows a register falls that holds the two tips of
    one column in [k], far from the block's ends: the groups a greedy assignment in column order uses, and the
    longest run of consecutive tips whose rows pairwise share a qubit, which no assignment can beat. Two rows
    that share a qubit cannot be reached at once (Sec. `sec:ldpc-cat-zaccess`), so the first number of steps
    reads the register and the second bounds it from below. *)
let row_groups f k =
  let tips = Array.of_list (List.concat (List.init (6 * f.height) (fun i -> [ (0, k * i); (1, k * i) ]))) in
  let words = Array.map (tip_codeword f) tips in
  let meet a b = List.exists (fun cell -> List.mem cell words.(b)) words.(a) in
  let colour = Array.make (Array.length tips) (-1) in
  Array.iteri
    (fun i _ ->
      let used =
        List.filter_map
          (fun j -> if colour.(j) >= 0 && meet i j then Some colour.(j) else None)
          (List.init i Fun.id)
      in
      let rec first c = if List.mem c used then first (c + 1) else c in
      colour.(i) <- first 0)
    tips;
  let run = ref 1 in
  Array.iteri
    (fun i _ ->
      let rec grow e =
        if e < Array.length tips && List.for_all (fun a -> meet a e) (List.init (e - i) (fun d -> i + d)) then
          grow (e + 1)
        else e
      in
      run := max !run (grow (i + 1) - i))
    tips;
  (1 + Array.fold_left max 0 colour, !run)
