(* A sparse encoder of the CSS |Y+> state that Css_prep.y_plus prepares,

     1 / sqrt(2 |S|) sum_{s in S} (|s> + i |log_x[0] + s>),  S = rowspan(Hx),

   built by peeling instead of elimination (docs/design/QEC_TO_SYS_PASSES.md §4.2a).

   The encoder applies, row by row, H on the row's pivot (and S on the logical row's
   pivot, for the i phase) and CNOTs from the pivot to the rest of the row.  It is
   correct when every pivot is still |0> when its H runs: no row applied earlier
   touches it.  Peeling finds such an order on the sparse rows themselves: a row
   with a qubit no other remaining row contains takes that qubit as its pivot and is
   applied after all the rows still remaining.  Rows left when peeling stalls (the
   core) are reduced to echelon form among themselves and applied first; stabilizer
   rows never absorb the logical row, so the i phase stays on logical X0.  The rows
   applied are the declared checks, so the circuit has their weight, not the weight
   of an eliminated basis.

   The result is validated by Css_prep.verify_y_plus; without a valid result the
   caller uses Css_prep.y_plus. *)

type row = { mutable sup : int list; logical : bool }

let y_plus_sparse (block : Code.block) : Css_prep.gate list option =
  try
    if not (Code.is_css block) || block.Code.k <= 0 then raise Exit;
    let logical = match block.Code.log_x with
      | op :: _ when Code.uniform_kind op = Some Code.PX && not op.Code.negative -> op
      | _ -> raise Exit in
    let rows = List.filter_map (fun (h : Code.oper) ->
        match Code.uniform_kind h with
        | Some Code.PX -> Some { sup = List.sort_uniq compare (Code.support h); logical = false }
        | Some Code.PZ -> None
        | _ -> raise Exit) block.Code.stabs
      @ [ { sup = List.sort_uniq compare (Code.support logical); logical = true } ] in
    let n = block.Code.n in
    let rows = Array.of_list rows in
    let m = Array.length rows in
    (* count.(q): remaining rows containing q; holders.(q): the rows containing q *)
    let count = Array.make n 0 and holders = Array.make n [] in
    Array.iteri (fun i r -> List.iter (fun q ->
      count.(q) <- count.(q) + 1; holders.(q) <- i :: holders.(q)) r.sup) rows;
    let alive = Array.make m true in
    let peeled = ref [] in                       (* (row, pivot), first peeled first *)
    let queue = Queue.create () in
    Array.iteri (fun q c -> if c = 1 then Queue.add q queue) count;
    while not (Queue.is_empty queue) do
      let q = Queue.pop queue in
      if count.(q) = 1 then
        match List.find_opt (fun i -> alive.(i)) holders.(q) with
        | None -> ()
        | Some i ->
            alive.(i) <- false;
            peeled := (i, q) :: !peeled;
            List.iter (fun t ->
              count.(t) <- count.(t) - 1;
              if count.(t) = 1 then Queue.add t queue) rows.(i).sup
    done;
    (* The core: echelon form among the remaining rows (stabilizers first; the logical
       row is reduced by stabilizers and never used to reduce one). *)
    let core = List.filter (fun i -> alive.(i)) (List.init m Fun.id) in
    let stab_core = List.filter (fun i -> not rows.(i).logical) core
    and log_core = List.filter (fun i -> rows.(i).logical) core in
    let xor a b =                                 (* symmetric difference of sorted lists *)
      let rec go a b = match a, b with
        | [], x | x, [] -> x
        | x :: a', y :: b' -> if x = y then go a' b' else if x < y then x :: go a' b else y :: go a b' in
      go a b in
    let basis : (int, int list) Hashtbl.t = Hashtbl.create 64 in   (* pivot -> reduced row *)
    let reduce sup =
      let rec go sup = match List.find_opt (fun q -> Hashtbl.mem basis q) sup with
        | None -> sup
        | Some p -> go (xor sup (Hashtbl.find basis p)) in
      go sup in
    let core_rows = ref [] in                     (* (pivot, row, logical) *)
    List.iter (fun i ->
      match reduce rows.(i).sup with
      | [] -> ()                                   (* dependent: already in the span *)
      | (p :: _) as r -> Hashtbl.replace basis p r; core_rows := (p, r, false) :: !core_rows) stab_core;
    List.iter (fun i ->
      match reduce rows.(i).sup with
      | [] -> raise Exit                           (* logical X0 in the stabilizer span *)
      | (p :: _) as r -> Hashtbl.replace basis p r; core_rows := (p, r, true) :: !core_rows) log_core;
    (* Each core pivot is the least qubit of its row, so in decreasing pivot order no
       row applied earlier (all of larger pivot) touches a later pivot. *)
    let core_rows = List.sort (fun (p, _, _) (p', _, _) -> compare p' p) !core_rows in
    let emit (p, sup, logical) =
      Css_prep.H p :: (if logical then [ Css_prep.S p ] else [])
      @ List.filter_map (fun t -> if t = p then None else Some (Css_prep.Cnot (p, t))) sup in
    (* The core first; then the peeled rows, last peeled first.  A peeled row's pivot
       was in no row remaining when it was peeled - exactly the rows applied before it
       (the core's reduced rows are sums of those). *)
    let peeled_rows = List.map (fun (i, q) -> (q, rows.(i).sup, rows.(i).logical)) !peeled in
    let gates = List.concat_map emit core_rows @ List.concat_map emit peeled_rows in
    match Css_prep.verify_y_plus block gates with
    | Ok () -> Some gates
    | Error _ -> None
  with Exit | Invalid_argument _ | Not_found -> None

(* A shallow encoder: full reduction of the X-check basis, so every stabilizer pivot is
   cleared from every other row (and from the logical row).  All H (and the logical S)
   come first, while every pivot is |0>; each CNOT goes from a pivot into a non-pivot
   qubit or into the logical pivot, so the CNOTs commute except that the logical pivot's
   own fan-out precedes the CNOTs into it.  The CNOTs are layered greedily; the depth is
   about the largest number of CNOTs on one qubit, not the number of rows.  Rows get
   denser than the checks, so it trades gates for depth.  Validated as the others. *)
let y_plus_shallow (block : Code.block) : Css_prep.gate list option =
  try
    if not (Code.is_css block) || block.Code.k <= 0 then raise Exit;
    let logical = match block.Code.log_x with
      | op :: _ when Code.uniform_kind op = Some Code.PX && not op.Code.negative -> op
      | _ -> raise Exit in
    let n = block.Code.n in
    let wb = 62 in
    let words = (n + wb - 1) / wb in
    let has r q = r.(q / wb) land (1 lsl (q mod wb)) <> 0 in
    let of_support sup = let r = Array.make words 0 in
      List.iter (fun q -> r.(q / wb) <- r.(q / wb) lor (1 lsl (q mod wb))) sup; r in
    let xor_into r o = for w = 0 to words - 1 do r.(w) <- r.(w) lxor o.(w) done in
    let first r = let rec go q = if q = n then None else if has r q then Some q else go (q + 1) in go 0 in
    let basis = Array.make n None in
    let reduce r = for q = 0 to n - 1 do
        if has r q then match basis.(q) with Some o -> xor_into r o | None -> () done in
    List.iter (fun (h : Code.oper) -> match Code.uniform_kind h with
      | Some Code.PX -> let r = of_support (Code.support h) in reduce r;
          (match first r with Some q -> basis.(q) <- Some r | None -> ())
      | Some Code.PZ -> ()
      | _ -> raise Exit) block.Code.stabs;
    let lrow = of_support (Code.support logical) in
    reduce lrow;
    let lp = match first lrow with Some q -> q | None -> raise Exit in
    basis.(lp) <- Some lrow;
    let stab_pivots = List.filter (fun q -> q <> lp && basis.(q) <> None) (List.init n Fun.id) in
    (* full reduction: clear each stabilizer pivot from every other row *)
    List.iter (fun p ->
      let prow = Option.get basis.(p) in
      Array.iteri (fun q r -> match r with
        | Some row when q <> p && has row p -> xor_into row prow
        | _ -> ()) basis) stab_pivots;
    let is_pivot = Array.map (fun r -> r <> None) basis in
    let edges = ref [] in
    Array.iteri (fun q r -> match r with
      | None -> ()
      | Some row -> for t = n - 1 downto 0 do
          if t <> q && has row t then begin
            if is_pivot.(t) && t <> lp then raise Exit;
            edges := (q, t) :: !edges end done) basis;
    (* greedy layering: the logical pivot's fan-out first, then the CNOTs into it *)
    let out_lp = List.filter (fun (c, _) -> c = lp) !edges
    and rest = List.filter (fun (c, _) -> c <> lp) !edges in
    let into_lp, others = List.partition (fun (_, t) -> t = lp) rest in
    let layer edges =
      let busy = Array.make n (-1) and acc = ref [] and pending = ref edges and l = ref 0 in
      while !pending <> [] do
        let keep = ref [] in
        List.iter (fun (c, t) ->
          if busy.(c) = !l || busy.(t) = !l then keep := (c, t) :: !keep
          else (busy.(c) <- !l; busy.(t) <- !l; acc := Css_prep.Cnot (c, t) :: !acc)) !pending;
        pending := List.rev !keep; incr l
      done;
      List.rev !acc in
    let hs = List.filter_map (fun q -> if is_pivot.(q) then Some (Css_prep.H q) else None) (List.init n Fun.id) in
    let gates = List.rev_append (List.rev (hs @ [ Css_prep.S lp ]))
        (List.rev_append (List.rev (layer (List.rev_append (List.rev out_lp) others))) (layer into_lp)) in
    match Css_prep.verify_y_plus block gates with Ok () -> Some gates | Error _ -> None
  with Exit | Invalid_argument _ | Not_found -> None
