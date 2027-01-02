(* The exact GB stabilizers of arXiv:2602.11457v2, Eqs. (gb-sx, gb-sz)
   and Table I. The four sparse seeds for d=6,10,16,24 are transcribed
   from Webster--Smith--Cohen, arXiv:2511.15989v1, Appendix A. Their
   cyclic orbits select a complete paired basis with the paper's two
   logical sectors. Code.check_wf independently checks the resulting
   declaration. Neither this basis nor its orbit check proves distance. *)
open Formalrv_compile
module A = Surgery_algebra

let support_rows (c : Pinnacle.code) =
  let shift j e = (j + e) mod c.lift in
  let inverse j e = (j + c.lift - e) mod c.lift in
  let sorted = List.sort_uniq compare in
  let hx =
    List.init c.lift (fun j -> sorted (List.map (shift j) c.a @ List.map (fun e -> c.lift + shift j e) c.b))
  in
  let hz =
    List.init c.lift (fun j ->
        sorted (List.map (inverse j) c.b @ List.map (fun e -> c.lift + inverse j e) c.a))
  in
  (hx, hz)

let make_algebraic (c : Pinnacle.code) : Code.block =
  let hx, hz = support_rows c in
  let xrows = List.map (A.bits_of c.n) hx and zrows = List.map (A.bits_of c.n) hz in
  let pivots, _ = A.rref c.n xrows in
  let span = ref (List.map (fun (row, _, _) -> row) pivots) in
  let dimension = ref (List.length pivots) and chosen = ref [] in
  List.iter
    (fun row ->
      if List.length !chosen < c.k then begin
        let extended = row :: !span in
        let rank = A.rank extended c.n in
        if rank > !dimension then begin
          span := extended;
          dimension := rank;
          chosen := row :: !chosen
        end
      end)
    (A.null_space c.n zrows);
  let xs = List.rev !chosen in
  if List.length xs <> c.k then failwith "Pinnacle code: quotient basis has wrong dimension";
  let dual = A.solver c.n (xrows @ xs) in
  let zs =
    List.init c.k (fun i ->
        match dual.solve [ List.length xrows + i ] with
        | Some row -> row
        | None -> failwith "Pinnacle code: logical pairing system is inconsistent")
  in
  let block : Code.block =
    {
      name = Printf.sprintf "PinnacleGB%d" c.n;
      n = c.n;
      k = c.k;
      d = c.distance;
      stabs = List.map (Code.uniform Code.PX) hx @ List.map (Code.uniform Code.PZ) hz;
      log_x = List.map (fun row -> Code.uniform Code.PX (A.ones c.n row)) xs;
      log_z = List.map (fun row -> Code.uniform Code.PZ (A.ones c.n row)) zs;
      phases = [];
      tgates = [];
    }
  in
  let report = Code.check_wf block in
  if not report.wf_ok then failwith (String.concat "; " report.wf_notes);
  block

type seed_set = { xl : Code.oper; zl : Code.oper; xr : Code.oper; zr : Code.oper }

let sparse_seeds (c : Pinnacle.code) =
  let row pauli left right = Code.uniform pauli (left @ List.map (( + ) c.lift) right) in
  let seeds xl zl xr zr =
    Some
      {
        xl = row Code.PX (fst xl) (snd xl);
        zl = row Code.PZ (fst zl) (snd zl);
        xr = row Code.PX (fst xr) (snd xr);
        zr = row Code.PZ (fst zr) (snd zr);
      }
  in
  match c.distance with
  | 6 ->
      seeds
        ([ 1; 6; 8; 10 ], [ 11; 26 ])
        ([ 3; 12; 18; 19 ], [ 11; 18 ])
        ([ 16; 23 ], [ 0; 15; 16; 22 ])
        ([ 0; 16 ], [ 1; 3; 5; 10 ])
  | 10 ->
      seeds
        ([ 7; 12; 36; 41; 56 ], [ 1; 27; 31; 38; 61 ])
        ([ 5; 15; 28; 35; 45; 61 ], [ 1; 11; 54; 57 ])
        ([ 9; 19; 26; 29 ], [ 5; 15; 22; 38; 48; 55 ])
        ([ 2; 25; 32; 36; 62 ], [ 7; 22; 27; 51; 56 ])
  | 16 ->
      seeds
        ([ 28; 47; 55; 75; 103; 114; 124 ], [ 4; 14; 15; 23; 50; 77; 83; 109; 123 ])
        ([ 1; 24; 33; 51; 60; 65; 107; 119; 124 ], [ 7; 8; 36; 85; 106; 114; 124 ])
        ([ 3; 31; 32; 42; 52; 60; 81 ], [ 6; 15; 38; 42; 47; 59; 101; 106; 115 ])
        ([ 0; 8; 9; 19; 27; 41; 67; 73; 100 ], [ 26; 36; 47; 75; 95; 103; 122 ])
  | 24 ->
      seeds
        ( [ 18; 31; 35; 36; 91; 126; 146; 163; 164; 180; 196; 216; 233; 253 ],
          [ 48; 52; 87; 101; 103; 106; 107; 125; 140; 156; 179; 211 ] )
        ( [ 38; 54; 57; 93; 112; 148; 164; 185; 197; 203; 213; 238; 240; 252 ],
          [ 18; 55; 59; 73; 129; 130; 142; 182; 187; 199; 244; 252 ] )
        ( [ 6; 27; 35; 80; 92; 97; 137; 149; 150; 206; 220; 224 ],
          [ 27; 39; 41; 66; 76; 82; 94; 115; 131; 167; 186; 222; 225; 241 ] )
        ( [ 10; 11; 14; 16; 30; 65; 69; 161; 193; 216; 232; 247 ],
          [ 26; 81; 82; 86; 99; 119; 139; 156; 176; 192; 208; 209; 226; 246 ] )
  | _ -> None

let cyclic_shift (c : Pinnacle.code) shift (op : Code.oper) =
  {
    op with
    sites =
      List.sort compare
        (List.map
           (fun (q, p) -> ((c.lift * (q / c.lift)) + (((q mod c.lift) + shift) mod c.lift), p))
           op.sites);
  }

let orbit (c : Pinnacle.code) seed = List.init c.lift (fun shift -> (shift, cyclic_shift c shift seed))

(* Coordinates of a normalizer operator in a complete paired basis. The
   low k bits are X coordinates and the high k bits are Z coordinates.
   Stabilizer-equivalent physical representatives share coordinates. *)
let logical_coordinates (block : Code.block) op =
  let p = A.of_oper block.n op in
  let paired = block.log_z @ block.log_x in
  List.fold_left
    (fun (bits, i) q -> ((if A.commute p (A.of_oper block.n q) then bits else bits lor (1 lsl i)), i + 1))
    (0, 0) paired
  |> fst

let make (c : Pinnacle.code) : Code.block =
  let algebraic = make_algebraic c in
  match sparse_seeds c with
  | None -> algebraic
  | Some seeds ->
      let half = c.k / 2 in
      let chosen = ref [] and span = ref [] in
      let select seed =
        let start = List.length !chosen in
        List.iter
          (fun (_, op) ->
            if List.length !chosen < start + half then begin
              let bits = logical_coordinates algebraic op in
              let row =
                A.bits_of (2 * c.k)
                  (List.init (2 * c.k) Fun.id |> List.filter (fun i -> bits land (1 lsl i) <> 0))
              in
              if A.rank (row :: !span) (2 * c.k) > List.length !span then begin
                chosen := !chosen @ [ op ];
                span := row :: !span
              end
            end)
          (orbit c seed);
        if List.length !chosen <> start + half then
          failwith "Pinnacle sparse X seed does not span its logical sector"
      in
      select seeds.xl;
      select seeds.xr;
      let xs = !chosen in
      let zs =
        List.init c.k (fun i ->
            let seed = if i < half then seeds.zl else seeds.zr in
            match
              List.find_opt
                (fun (_, z) ->
                  List.for_all
                    (fun (j, x) -> A.commute (A.of_oper c.n x) (A.of_oper c.n z) = (i <> j))
                    (List.mapi (fun j x -> (j, x)) xs))
                (orbit c seed)
            with
            | Some (_, z) -> z
            | None -> failwith "Pinnacle sparse Z orbit has no paired representative")
      in
      let block = { algebraic with log_x = xs; log_z = zs } in
      let report = Code.check_wf block in
      if not report.wf_ok then failwith (String.concat "; " report.wf_notes);
      block

(* A requested X-only or Z-only sector product needs at most one shifted
   seed. Zero uses no gadget. This lookup does not discard a physical
   stabilizer correction: callers receive the representative and must use
   its full checks when constructing a measurement. *)
let sector_representative (c : Pinnacle.code) (block : Code.block) ~x_axis ~right ~mask =
  let half = c.k / 2 in
  if mask < 0 || mask >= 1 lsl half then invalid_arg "Pinnacle sector mask";
  if mask = 0 then None
  else
    let seeds =
      match sparse_seeds c with
      | Some x -> x
      | None -> invalid_arg "Pinnacle sparse seeds are not supplied for this code"
    in
    let seed =
      match (x_axis, right) with
      | true, false -> seeds.xl
      | false, false -> seeds.zl
      | true, true -> seeds.xr
      | false, true -> seeds.zr
    in
    let target = mask lsl ((if x_axis then 0 else c.k) + if right then half else 0) in
    match List.find_opt (fun (_, op) -> logical_coordinates block op = target) (orbit c seed) with
    | Some representative -> Some representative
    | None -> failwith "Pinnacle seed orbit misses requested logical sector product"

let all () = List.map make Pinnacle.codes

(* A graph cut and its deficit from boundary expansion one. Enumerating
   subsets modulo complements makes the d24 check 2^25 finite cases.
   Gray-code updates change one vertex, so each step touches its degree
   rather than scanning every edge. This is an exact integer check. *)
let deficient_cuts vertices edges =
  if vertices < 2 || vertices > 26 then invalid_arg "Pinnacle gadget cut width";
  let adjacency = Array.make vertices 0 and degree = Array.make vertices 0 in
  List.iter
    (fun (u, v) ->
      if u < 0 || u >= vertices || v <= u || v >= vertices || adjacency.(u) land (1 lsl v) <> 0 then
        invalid_arg "Pinnacle gadget graph must be simple and in range";
      adjacency.(u) <- adjacency.(u) lor (1 lsl v);
      adjacency.(v) <- adjacency.(v) lor (1 lsl u);
      degree.(u) <- degree.(u) + 1;
      degree.(v) <- degree.(v) + 1)
    edges;
  let rec pop v n = if v = 0 then n else pop (v land (v - 1)) (n + 1) in
  let rec bit_index b i = if b land 1 = 1 then i else bit_index (b lsr 1) (i + 1) in
  let mask = ref 0 and size = ref 0 and boundary = ref 0 and bad = ref [] in
  for i = 1 to (1 lsl (vertices - 1)) - 1 do
    let bit = i land -i in
    let v = bit_index bit 0 in
    let delta = degree.(v) - (2 * pop (adjacency.(v) land !mask) 0) in
    if !mask land bit = 0 then (
      incr size;
      boundary := !boundary + delta)
    else (
      decr size;
      boundary := !boundary - delta);
    mask := !mask lxor bit;
    let target = min !size (vertices - !size) in
    if !boundary < target then bad := (!mask, target - !boundary) :: !bad
  done;
  !bad

let crosses mask (u, v) = mask land (1 lsl u) = 0 <> (mask land (1 lsl v) = 0)

(* Untrusted augmentation producer. Every retained output is checked again
   against all cuts. The paper supplies an edge budget but not the added
   edge list; the chosen edges are therefore recorded as our witness. *)
let expansion_edges vertices base budget =
  let bad = deficient_cuts vertices base in
  if bad = [] then []
  else begin
    let candidates =
      List.concat
        (List.init vertices (fun u ->
             List.filter_map
               (fun v -> if v > u && not (List.mem (u, v) base) then Some (u, v) else None)
               (List.init vertices Fun.id)))
    in
    let repair rng selected =
      let chosen = Array.of_list selected in
      let cuts = Array.of_list bad in
      let remaining =
        Array.map
          (fun (mask, d) ->
            d - Array.fold_left (fun n edge -> n + if crosses mask edge then 1 else 0) 0 chosen)
          cuts
      in
      let penalty d = if d > 0 then d * d else 0 in
      let score = ref (Array.fold_left (fun sum d -> sum + penalty d) 0 remaining) in
      let rec walk step =
        if !score = 0 then Some (Array.to_list chosen)
        else if step = 4000 then None
        else begin
          let unsatisfied =
            Array.to_list (Array.mapi (fun i d -> (i, d)) remaining) |> List.filter (fun (_, d) -> d > 0)
          in
          let cut, _ = List.nth unsatisfied (Random.State.int rng (List.length unsatisfied)) in
          let mask, _ = cuts.(cut) in
          let additions =
            List.filter (fun edge -> crosses mask edge && not (Array.mem edge chosen)) candidates
          in
          let choices =
            List.concat_map
              (fun add ->
                Array.to_list
                  (Array.mapi
                     (fun j remove ->
                       let delta = ref 0 in
                       Array.iteri
                         (fun i (cut, _) ->
                           let d =
                             remaining.(i)
                             + (if crosses cut remove then 1 else 0)
                             - if crosses cut add then 1 else 0
                           in
                           delta := !delta + penalty d - penalty remaining.(i))
                         cuts;
                       (j, add, !delta))
                     chosen))
              additions
          in
          let minimum = List.fold_left (fun n (_, _, d) -> min n d) max_int choices in
          let ties = List.filter (fun (_, _, d) -> d = minimum) choices in
          let j, add, delta =
            if step mod 23 = 22 then List.nth choices (Random.State.int rng (List.length choices))
            else List.nth ties (Random.State.int rng (List.length ties))
          in
          let remove = chosen.(j) in
          Array.iteri
            (fun i (cut, _) ->
              remaining.(i) <-
                (remaining.(i) + (if crosses cut remove then 1 else 0) - if crosses cut add then 1 else 0))
            cuts;
          chosen.(j) <- add;
          score := !score + delta;
          walk (step + 1)
        end
      in
      walk 0
    in
    let rec attempt trial =
      if trial = 256 then failwith "Pinnacle gadget expansion search exceeded paper edge budget";
      let rng = Random.State.make [| 2602; vertices; trial |] in
      let deficits = ref bad and selected = ref [] and degrees = Array.make vertices 0 in
      for _step = 1 to budget do
        if !deficits <> [] then begin
          let scored =
            List.filter_map
              (fun ((u, v) as edge) ->
                if List.mem edge !selected then None
                else
                  let score =
                    List.fold_left
                      (fun score (mask, deficit) ->
                        if crosses mask edge then score + (deficit * deficit) else score)
                      0 !deficits
                  in
                  if score = 0 then None else Some (edge, score, degrees.(u) + degrees.(v)))
              candidates
          in
          let best = List.fold_left (fun best (_, score, _) -> max best score) 0 scored in
          let tied = List.filter (fun (_, score, _) -> score = best) scored in
          let minimum = List.fold_left (fun best (_, _, degree) -> min best degree) max_int tied in
          let tied = List.filter (fun (_, _, degree) -> degree = minimum) tied in
          if tied = [] then failwith "Pinnacle gadget expansion has an unrepairable cut";
          let edge, _, _ = List.nth tied (Random.State.int rng (List.length tied)) in
          let u, v = edge in
          degrees.(u) <- degrees.(u) + 1;
          degrees.(v) <- degrees.(v) + 1;
          selected := edge :: !selected;
          deficits :=
            List.filter_map
              (fun (mask, d) ->
                let d = if crosses mask edge then d - 1 else d in
                if d = 0 then None else Some (mask, d))
              !deficits
        end
      done;
      let repaired = if !deficits = [] then Some !selected else repair rng !selected in
      match repaired with
      | Some edges -> begin
          selected := edges;
          List.iter
            (fun edge ->
              if List.length !selected < budget && not (List.mem edge !selected) then
                selected := edge :: !selected)
            candidates;
          List.sort compare !selected
        end
      | None -> attempt (trial + 1)
    in
    attempt 0
  end

type seed_gadget = {
  code : Code.block;
  seed : Code.oper;
  vertices : int array;
  vertex_data : Code.oper array;
  base_edges : (int * (int * int)) list;
  extra_edges : (int * int) list;
  edges : (int * int) list;
  parent_checks : Code.oper list;
  vertex_checks : Code.oper list;
  gauge_checks : Code.oper list;
  data_qubits : int;
  physical_qubits : int;
}

let seed_graph (block : Code.block) (seed : Code.oper) =
  if not (List.for_all (Code.commutes seed) block.stabs) then
    invalid_arg "Pinnacle seed does not normalize the code";
  let vertices = Array.of_list (Code.support seed) in
  let edges =
    List.filter_map
      (fun (j, check) ->
        let support =
          Array.to_list (Array.mapi (fun v q -> (v, q)) vertices)
          |> List.filter_map (fun (v, q) ->
                 match (Code.letter_at seed q, Code.letter_at check q) with
                 | Some a, Some b when a <> b -> Some v
                 | _ -> None)
        in
        match support with
        | [] -> None
        | [ u; v ] -> Some (j, (u, v))
        | _ -> invalid_arg "Pinnacle seed incidence is not a graph")
      (List.mapi (fun j check -> (j, check)) block.stabs)
  in
  (vertices, edges)

let gadget_from_edges (block : Code.block) seed vertices base_edges extra_edges =
  let width = Array.length vertices in
  let edges = List.map snd base_edges @ extra_edges in
  let count = List.length edges in
  let incidence =
    List.init width (fun v ->
        A.bits_of count
          (List.filter_map
             (fun (e, (a, b)) -> if a = v || b = v then Some e else None)
             (List.mapi (fun e edge -> (e, edge)) edges)))
  in
  let parent_checks =
    List.mapi
      (fun i (op : Code.oper) ->
        match List.find_opt (fun (_, (j, _)) -> i = j) (List.mapi (fun e edge -> (e, edge)) base_edges) with
        | None -> op
        | Some (e, _) -> { op with sites = op.sites @ [ (block.n + e, Code.PZ) ] })
      block.stabs
  in
  let vertex_checks =
    List.mapi
      (fun v row ->
        {
          Code.negative = false;
          sites =
            (vertices.(v), Option.get (Code.letter_at seed vertices.(v)))
            :: List.map (fun e -> (block.n + e, Code.PX)) (A.ones count row);
        })
      incidence
  in
  let gauge_checks =
    List.map
      (fun row -> Code.uniform Code.PZ (List.map (( + ) block.n) (A.ones count row)))
      (A.null_space count incidence)
  in
  let vertex_data = Array.map (fun q -> Code.uniform (Option.get (Code.letter_at seed q)) [ q ]) vertices in
  {
    code = block;
    seed;
    vertices;
    vertex_data;
    base_edges;
    extra_edges;
    edges;
    parent_checks;
    vertex_checks;
    gauge_checks;
    data_qubits = block.n + count;
    physical_qubits = block.n + count + List.length parent_checks + width + List.length gauge_checks;
  }

let make_seed_gadget (c : Pinnacle.code) (block : Code.block) seed =
  let vertices, base_edges = seed_graph block seed in
  let width = Array.length vertices in
  let budget = ((c.gadget - 1) / 2) - List.length base_edges in
  if budget < 0 then failwith "Pinnacle base gadget exceeds published footprint";
  let extra_edges = expansion_edges width (List.map snd base_edges) budget in
  gadget_from_edges block seed vertices base_edges extra_edges

let check_measurement_algebra g =
  let refuse s = invalid_arg ("Pinnacle measurement algebra: " ^ s) in
  let n = g.data_qubits and checks = g.parent_checks @ g.vertex_checks @ g.gauge_checks in
  if Array.length g.vertex_data <> Array.length g.vertices then refuse "wrong vertex data dimension";
  if g.physical_qubits <> n + List.length checks then refuse "incorrect physical footprint";
  let rank, consistent = Code.symplectic_analysis n checks in
  if not consistent then refuse "inconsistent signed stabilizer group";
  List.iter (fun p -> if not (List.for_all (Code.commutes p) checks) then refuse "noncommuting checks") checks;
  if rank <> n - g.code.k + 1 then refuse "merged code has the wrong rank";
  let product = A.mk n in
  List.iter (fun op -> A.mul_into product (A.of_oper n op)) g.vertex_checks;
  if not (A.equal product (A.of_oper n g.seed)) then refuse "vertex parity is not the target operator";
  let rows = List.map (fun op -> A.row_bits n (A.of_oper n op)) checks in
  let ancilla_cols =
    List.init (n - g.code.n) (fun i -> g.code.n + i) |> List.concat_map (fun i -> [ i; n + i ])
  in
  let data_only = A.eliminate_on rows ancilla_cols in
  let base = List.map (fun op -> A.row_bits n (A.of_oper n op)) g.code.stabs in
  let target = A.row_bits n (A.of_oper n g.seed) in
  let expected = A.rank (target :: base) (2 * n) in
  if
    A.rank (data_only @ base) (2 * n) <> expected || A.rank ((target :: data_only) @ base) (2 * n) <> expected
  then refuse "merged checks measure additional logical information";
  if List.length g.gauge_checks <> List.length g.edges - Array.length g.vertices + 1 then
    refuse "gadget cycle space has the wrong dimension"

let check_gadget_algebra g =
  let refuse s = invalid_arg ("Pinnacle seed gadget: " ^ s) in
  let n = g.data_qubits and checks = g.parent_checks @ g.vertex_checks @ g.gauge_checks in
  let vertices, base_edges = seed_graph g.code g.seed in
  if
    g.vertices <> vertices || g.base_edges <> base_edges || g.edges <> List.map snd base_edges @ g.extra_edges
  then refuse "graph descriptor differs from physical seed incidence";
  if g.vertex_data <> Array.map (fun q -> Code.uniform (Option.get (Code.letter_at g.seed q)) [ q ]) vertices
  then refuse "vertex data differs from seed";
  let edge_count = List.length g.edges and width = Array.length vertices in
  if
    n <> g.code.n + edge_count
    || List.length g.parent_checks <> List.length g.code.stabs
    || List.length g.vertex_checks <> width
  then refuse "wrong physical check dimensions";
  List.iteri
    (fun j (parent : Code.oper) ->
      let added =
        List.mapi (fun e (check, _) -> (e, check)) base_edges
        |> List.filter_map (fun (e, check) -> if check = j then Some (g.code.n + e, Code.PZ) else None)
      in
      if List.nth g.parent_checks j <> { parent with sites = parent.sites @ added } then
        refuse "parent deformation does not match graph edge")
    g.code.stabs;
  List.iteri
    (fun v (check : Code.oper) ->
      let incident =
        List.mapi (fun e (a, b) -> (e, a = v || b = v)) g.edges
        |> List.filter_map (fun (e, yes) -> if yes then Some (g.code.n + e, Code.PX) else None)
      in
      let expected = (vertices.(v), Option.get (Code.letter_at g.seed vertices.(v))) :: incident in
      if check.negative || check.sites <> expected then refuse "vertex check does not match graph incidence")
    g.vertex_checks;
  List.iter
    (fun (check : Code.oper) ->
      if
        check.negative || not (List.for_all (fun (q, p) -> q >= g.code.n && q < n && p = Code.PZ) check.sites)
      then refuse "cycle check is not positive Z on gadget edges")
    g.gauge_checks;
  if Code.symplectic_rank n g.gauge_checks <> edge_count - width + 1 then
    refuse "cycle checks are not independent";
  if g.physical_qubits <> n + List.length checks then refuse "incorrect physical footprint";

  check_measurement_algebra g

let check_seed_gadget g =
  check_gadget_algebra g;
  if deficient_cuts (Array.length g.vertices) g.edges <> [] then
    invalid_arg "Pinnacle seed gadget: expansion below one"

(* Two disjoint same-width gadgets joined by a perfect matching. This is
   the paper's direct bridge: w new data qubits and w-1 new cycle checks.
   The graph expansion obligation composes: for cut sizes a,b in the two
   w-vertex components, its boundary is at least
   min(a,w-a)+min(b,w-b)+abs(a-b) >= min(a+b,2*w-a-b).
   We check the matching structure rather than enumerate 2^(2w-1) cuts. *)
type bridge_gadget = { left : seed_gadget; right : seed_gadget; joined : seed_gadget }

let shifted_operator offset (op : Code.oper) =
  { op with sites = List.map (fun (i, p) -> (i + offset, p)) op.sites }

let make_bridge left right =
  let width = Array.length left.vertices in
  if Array.length right.vertices <> width then invalid_arg "Pinnacle bridge widths differ";
  let lc = left.code and rc = right.code in
  let shift = shifted_operator lc.n in
  let both xs ys = xs @ List.map shift ys in
  let code =
    {
      Code.name = lc.name ^ "Bridge" ^ rc.name;
      n = lc.n + rc.n;
      k = lc.k + rc.k;
      d = min lc.d rc.d;
      stabs = both lc.stabs rc.stabs;
      log_x = both lc.log_x rc.log_x;
      log_z = both lc.log_z rc.log_z;
      phases = [];
      tgates = [];
    }
  in
  let seed =
    {
      Code.negative = left.seed.negative <> right.seed.negative;
      sites = left.seed.sites @ (shift right.seed).sites;
    }
  in
  let vertices, base_edges = seed_graph code seed in
  let extra_edges =
    left.extra_edges
    @ List.map (fun (u, v) -> (u + width, v + width)) right.extra_edges
    @ List.init width (fun i -> (i, i + width))
  in
  let joined = gadget_from_edges code seed vertices base_edges extra_edges in
  { left; right; joined }

let check_bridge b =
  check_seed_gadget b.left;
  check_seed_gadget b.right;
  let expected = make_bridge b.left b.right in
  if expected.joined <> b.joined then invalid_arg "Pinnacle bridge descriptor mismatch";
  check_gadget_algebra b.joined;
  let w = Array.length b.left.vertices in
  if b.joined.physical_qubits - b.left.physical_qubits - b.right.physical_qubits <> (2 * w) - 1 then
    invalid_arg "Pinnacle bridge footprint mismatch";
  for a = 0 to w do
    for c = 0 to w do
      if min a (w - a) + min c (w - c) + abs (a - c) < min (a + c) ((2 * w) - a - c) then
        invalid_arg "Pinnacle bridge expansion composition failed"
    done
  done

(* Physical extraction, with the existing compiler's check circuit. The
   input data register contains the parent and gadget edge data, already
   prepared for the merged code. The caller supplies the fault-tolerant
   round ordering, decoder and split-frame recovery before using this as
   a logical operation. This unit alone is not an accepted logical gate. *)
let extraction_round ~name g : Sysc_ir.unit_ =
  let open Sysc_ir in
  let checks = g.parent_checks @ g.vertex_checks @ g.gauge_checks in
  let instructions =
    List.mapi
      (fun j op ->
        let group = "pinnacle_check_" ^ string_of_int j in
        [
          Def (group, Gexpr.Lit 1, GPhys);
          Check_circuit.(
            whole
              (of_check
                 ~anc:(QG (group, Gexpr.Lit 0))
                 ~dq:(fun i -> QD (Gexpr.Lit i))
                 ~out:(BA (Syn, Gexpr.Lit j, Gexpr.Lit 1))
                 op));
        ])
      checks
    |> List.concat
  in
  { uname = name; uformals = []; uprogram = true; ubody = seq_all instructions }

(* Splitting measures all edge data in Z. The incidence solver lifts the
   entire logical centralizer of the target, not just canonical labels. *)
type split_frame = A.graph_frame

let split_frame g = A.graph_frame ~code:g.code ~target:g.seed ~vertex_data:g.vertex_data ~edges:g.edges

let check_split_frame g (frame : split_frame) =
  let refuse s = invalid_arg ("Pinnacle split: " ^ s) in
  let n = g.code.n and count = List.length g.edges in
  if
    List.length frame.preserved <> (2 * g.code.k) - 1
    || List.length frame.readout_masks <> List.length frame.preserved
    || List.length frame.corrections <> count
  then refuse "wrong frame dimensions";
  let base = List.map (fun op -> A.row_bits n (A.of_oper n op)) g.code.stabs in
  if A.rank (base @ List.map (A.row_bits n) frame.preserved) (2 * n) <> n + g.code.k - 1 then
    refuse "incomplete preserved logical centralizer";
  let target = A.of_oper n g.seed in
  List.iter2
    (fun row mask ->
      if not (A.commute row target) then refuse "row does not commute with target";
      List.iter
        (fun stab -> if not (A.commute row (A.of_oper n stab)) then refuse "row is not logical")
        g.code.stabs;
      let lifted = A.mk g.data_qubits in
      Bytes.blit row.A.x 0 lifted.A.x 0 (Bytes.length row.A.x);
      Bytes.blit row.A.z 0 lifted.A.z 0 (Bytes.length row.A.z);
      lifted.A.e <- row.A.e;
      List.iter
        (fun e ->
          if e < 0 || e >= count then refuse "edge mask out of range";
          A.add_letter lifted (n + e) Code.PZ)
        mask;
      List.iter
        (fun check ->
          if not (A.commute lifted (A.of_oper g.data_qubits check)) then
            refuse "lifted row does not commute with merged checks")
        (g.parent_checks @ g.vertex_checks @ g.gauge_checks);
      ())
    frame.preserved frame.readout_masks;
  List.iter
    (fun correction -> if not (A.commute target correction) then refuse "correction flips measured target")
    frame.corrections;
  (* All possible noiseless readout words are the incidence row space:
     the Z-cycle checks start and remain +1. Checking its generators
     checks every compatible word, with no probabilistic sampling. *)
  Array.iteri
    (fun vertex op ->
      let word =
        List.mapi (fun e (a, b) -> (e, a = vertex <> (b = vertex))) g.edges
        |> List.filter_map (fun (e, present) -> if present then Some e else None)
      in
      let correction = A.mk n in
      List.iter (fun e -> A.mul_into correction (List.nth frame.corrections e)) word;
      let letter = A.of_oper n op in
      List.iter
        (fun stab ->
          let p = A.of_oper n stab in
          if A.commute correction p <> A.commute letter p then
            refuse "split does not restore parent codespace")
        g.code.stabs;
      List.iter2
        (fun row mask ->
          let sign = List.fold_left (fun p e -> p <> List.mem e mask) false word in
          if (not (A.commute row correction)) <> sign then refuse "readout correction has wrong logical sign")
        frame.preserved frame.readout_masks)
    g.vertex_data

(* Prepare graph edges, measure all merged checks, split by Z readout,
   and restore every surviving logical sign. Decode is an explicit service
   obligation, not an implemented decoder. The check ordering has no
   circuit-level fault-tolerance certificate. Parent data starts in the
   declared codespace; the edge group is freshly initialized to |0>. *)
let seed_measurement ~name ~rounds g : Sysc_ir.unit_ =
  if rounds < 1 then invalid_arg "Pinnacle measurement needs positive rounds";
  let frame = split_frame g in
  check_split_frame g frame;
  let open Sysc_ir in
  let open Gexpr in
  let checks = g.parent_checks @ g.vertex_checks @ g.gauge_checks in
  let count = List.length checks and edges = List.length g.edges in
  let dq i = if i < g.code.n then QD (Lit i) else QG ("pinnacle_edges", Lit (i - g.code.n)) in
  let syndrome j = BI ("pinnacle_merge", fold (Add (Mul (Var "round", Lit count), Lit j)), Lit 1) in
  let check_body =
    List.mapi
      (fun j op ->
        let group = "pinnacle_check_" ^ string_of_int j in
        seq_all
          [
            Def (group, Lit 1, GPhys);
            Check_circuit.(whole (of_check ~anc:(QG (group, Lit 0)) ~dq ~out:(syndrome j) op));
          ])
      checks
    |> seq_all
  in
  let split =
    List.init edges (fun e ->
        Op (Meas (Sys_ast.BZ, QG ("pinnacle_edges", Lit e), BI ("pinnacle_split", Lit e, Lit 1))))
  in
  let corrections =
    List.mapi
      (fun e p ->
        let sites =
          List.filter_map
            (fun q ->
              match Surgery_algebra.letter_at p q with
              | None -> None
              | Some axis ->
                  Some
                    ( QD (Lit q),
                      match axis with
                      | Qppm_ast.X -> Sys_ast.PaX
                      | Qppm_ast.Y -> Sys_ast.PaY
                      | Qppm_ast.Z -> Sys_ast.PaZ ))
            (List.init g.code.n Fun.id)
        in
        if sites = [] then Skip else Op (Frame ([ BI ("pinnacle_split", Lit e, Lit 1) ], sites)))
      frame.corrections
  in
  let last_vertex = ((rounds - 1) * count) + List.length g.parent_checks in
  let width = Array.length g.vertices in
  let body =
    seq_all
      ([
         Def ("pinnacle_edges", Lit edges, GPhys);
         IDef ("pinnacle_merge", Lit (rounds * count), Syn);
         IDef ("pinnacle_split", Lit edges, Syn);
         IDef ("pinnacle_result", Lit 1, Rec);
         For ("round", Lit 0, Lit rounds, check_body);
       ]
      @ split
      @ [
          Op
            (Decode
               ( Lit rounds,
                 [
                   BI ("pinnacle_merge", Lit 0, Lit (rounds * count)); BI ("pinnacle_split", Lit 0, Lit edges);
                 ],
                 None ));
          Op
            (Parity
               ( "vertex",
                 Lit width,
                 Lit 1,
                 [ BI ("pinnacle_merge", Add (Lit last_vertex, Var "vertex"), Lit 1) ],
                 BI ("pinnacle_result", Lit 0, Lit 1),
                 Lit width ));
        ]
      @ corrections)
  in
  { uname = name; uformals = []; uprogram = true; ubody = body }

(* Independent readback of the complete physical unit. Reuse C2's symbolic
   stabilizer simulation for each emitted check, and read the parity,
   split measurements and correction operators from the actual VPC. *)
let check_seed_measurement ~rounds g (u : Sysc_ir.unit_) =
  let open Sysc_ir in
  let open Gexpr in
  let refuse s = invalid_arg ("Pinnacle physical measurement: " ^ s) in
  let checks = g.parent_checks @ g.vertex_checks @ g.gauge_checks in
  let count = List.length checks and edges = List.length g.edges in
  let phase = ref 0 and loop = ref None and measured = Array.make edges false in
  let actual_corrections = Array.init edges (fun _ -> A.mk g.code.n) in
  let edges_prepared = ref false and definitions = ref [] in
  let concrete e = match fold e with Lit n -> n | _ -> refuse "nonliteral physical address" in
  List.iter
    (function
      | Def ("pinnacle_edges", Lit n, GPhys) when !phase = 0 && n = edges && not !edges_prepared ->
          edges_prepared := true
      | IDef (name, Lit width, kind) when !phase = 0 -> definitions := (name, width, kind) :: !definitions
      | For (v, Lit 0, Lit r, body) when !phase = 0 && r = rounds && rounds > 0 ->
          phase := 1;
          loop := Some (v, body)
      | Op (Meas (Sys_ast.BZ, QG ("pinnacle_edges", Lit e), BI ("pinnacle_split", Lit j, Lit 1)))
        when (!phase = 1 || !phase = 2) && e = j && e >= 0 && e < edges && not measured.(e) ->
          phase := 2;
          measured.(e) <- true
      | Op (Decode (Lit r, bands, None)) when !phase = 2 && r = rounds && Array.for_all Fun.id measured ->
          if
            bands
            <> [ BI ("pinnacle_merge", Lit 0, Lit (rounds * count)); BI ("pinnacle_split", Lit 0, Lit edges) ]
          then refuse "decoder does not consume the merged and split outcomes";
          phase := 3
      | Op
          (Parity
             ( v,
               Lit width,
               Lit 1,
               [ BI ("pinnacle_merge", index, Lit 1) ],
               BI ("pinnacle_result", Lit 0, Lit 1),
               Lit bits ))
        when !phase = 3 ->
          if width <> Array.length g.vertices || bits <> width then refuse "wrong logical parity width";
          for j = 0 to width - 1 do
            if
              concrete (subst_idx [ (v, Lit j) ] index)
              <> ((rounds - 1) * count) + List.length g.parent_checks + j
            then refuse "logical parity does not read the last vertex checks"
          done;
          phase := 4
      | Op (Frame ([ BI ("pinnacle_split", Lit e, Lit 1) ], sites)) when !phase = 4 && e >= 0 && e < edges ->
          List.iter
            (function
              | QD (Lit q), p when q >= 0 && q < g.code.n ->
                  A.add_letter actual_corrections.(e) q
                    (match p with Sys_ast.PaX -> Code.PX | Sys_ast.PaY -> Code.PY | Sys_ast.PaZ -> Code.PZ)
              | _ -> refuse "frame is not on parent data")
            sites
      | _ -> refuse "unexpected operation or operation order")
    (items u.ubody);
  if !phase <> 4 || not !edges_prepared then refuse "incomplete prepare/measure/split protocol";
  if
    List.sort compare !definitions
    <> List.sort compare
         [
           ("pinnacle_merge", rounds * count, Syn); ("pinnacle_split", edges, Syn); ("pinnacle_result", 1, Rec);
         ]
  then refuse "incorrect record allocation";
  let binder, body = Option.get !loop in
  let chunks =
    List.fold_left
      (fun acc it ->
        match (it, acc) with
        | Def _, _ -> [ it ] :: acc
        | _, chunk :: rest -> (it :: chunk) :: rest
        | _, [] -> refuse "check before its fresh ancilla")
      [] (items body)
    |> List.rev_map List.rev
  in
  if List.length chunks <> count then refuse "wrong number of measured checks";
  let dq i = if i < g.code.n then QD (Lit i) else QG ("pinnacle_edges", Lit (i - g.code.n)) in
  let rows =
    List.mapi
      (fun j chunk ->
        let anc =
          match chunk with
          | Def (name, Lit 1, GPhys) :: _ -> QG (name, Lit 0)
          | _ -> refuse "check ancilla is not one fresh physical qubit"
        in
        let original = seq_all chunk in
        let at r = map_idx_prog (fun e -> fold (subst_idx [ (binder, Lit r) ] e)) original in
        let chunk = at 0 in
        for r = 0 to rounds - 1 do
          let current = at r in
          let expected = BI ("pinnacle_merge", Lit ((r * count) + j), Lit 1) in
          let outputs =
            fold_prog (fun out -> function Op (Meas (_, _, b)) -> b :: out | _ -> out) [] current
          in
          if outputs <> [ expected ] then refuse "check writes the wrong round's syndrome bit";
          let unstamped =
            items current
            |> List.map (function
                 | Op (Meas (basis, q, b)) when b = expected ->
                     Op (Meas (basis, q, BI ("pinnacle_merge", Lit j, Lit 1)))
                 | p -> p)
            |> seq_all
          in
          if unstamped <> chunk then refuse "physical check changes between rounds"
        done;
        let op = List.nth checks j in
        (chunk, anc, List.map (fun (q, p) -> (dq q, p)) op.Code.sites, op.negative))
      chunks
  in
  let measured_rows =
    Window_templates.check_window
      { Window_slots.wc_unit = u.uname; wc_name = "PinnacleSeed"; wc_rows = rows; wc_layered = false }
  in
  let frame = split_frame g in
  check_split_frame g { frame with corrections = Array.to_list actual_corrections };
  measured_rows

(* All physical machine values must be supplied by the caller. *)
let schedule_physical_unit ~machine ~data_qubits u =
  Sysc.reset_pass_state ();

  let routed = Sysc_syscall.unit_ ~limit:(Sysc_syscall.route_limit machine) u in
  Sysc_check.syscalls routed;
  if Group_bounds.unproved routed <> [] then invalid_arg "Pinnacle extraction group bounds";
  let placed = Sysc_alloc.file ~qec_syn:(Gexpr.Lit 0) ~qec_rec:(Gexpr.Lit 0) [ routed ] in
  let batch_limit =
    match
      Ancilla_prepare.capacity ~qubits_per_us:machine.Sysc_machine.ancilla_bw
        ~latency_ns:machine.Sysc_machine.reset_ns
    with
    | Ok n when n > 0 -> n
    | _ -> invalid_arg "Pinnacle extraction preparation capacity"
  in
  let ctx =
    {
      Service_demand.m = machine;
      spans = Hashtbl.create 1;
      formals = Hashtbl.create 1;
      batch_limit;
      helper = false;
      counter = 0;
    }
  in
  Sysc_schedule.unit_ ctx
    ~budget:(Some (machine.Sysc_machine.qubits - data_qubits))
    (List.hd placed.Sysc_alloc.aunits)

let schedule_extraction_round ~machine ~name g =
  schedule_physical_unit ~machine ~data_qubits:g.data_qubits (extraction_round ~name g)

let schedule_seed_measurement ~machine ~name ~rounds g =
  schedule_physical_unit ~machine ~data_qubits:g.code.n (seed_measurement ~name ~rounds g)

let render ?(surgery = []) blocks =
  String.concat "\n"
    (("codes:" :: List.concat_map Qec_print.code_lines blocks)
    @ List.concat_map (fun d -> Qec_print.surgery_decl_lines d) surgery)
  ^ "\n"

(* Reuse the shared declarations-only reader, including catalogs with sparse
   providers; callers needing those declarations use parse_catalog directly. *)
let parse text = fst (Qec_text_input.parse_catalog text)

let checked_catalog ?(surgery = []) blocks =
  let text = render ~surgery blocks in
  let reread, declared = Qec_text_input.parse_catalog text in
  if reread <> blocks || declared <> surgery then failwith "Pinnacle code catalog changed in parser roundtrip";
  List.iter
    (fun block ->
      let report = Code.check_wf block in
      if not report.wf_ok then failwith (String.concat "; " report.wf_notes))
    reread;
  text
