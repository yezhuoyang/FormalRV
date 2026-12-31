(* `seam-rounds` (off by default; Gidney2025 F23, Jacinto2026 F17): a merge reads its seam within the rounds of
   its blocks.  R1 and the staged lowering run a merge's product checks first (`for s < r: check`) and its
   extraction after them (`for v < r: round`), so a merge costs r checks plus r rounds.  Every check of a merged
   block commutes with the product (the product is a logical of each parent, the canonical product's
   `commuting_factors`), so the two sequences of r measurements may interleave: one loop, whose trip s measures
   the product once and then every block's round s.  Each sequence keeps its own order, and everything the
   scheduler overlaps inside a trip it proves disjoint.  The merge's certificate stays that of its checks (C2);
   this only moves the rounds into the loop.  The VM decides every overlap.

   A check through a cat state (`cat-checks`) also staggers the cat: the preparation of trip s + 1 runs inside
   trip s, beside the rounds and the readout of trip s, since it touches only its own qubits.  So a trip costs
   the cat's contact with the data, then the longest of one round, one preparation and one readout, however large
   the cat is, with no overlap between trips to prove.

   [fuse] returns None, and the merge stays serial, for any shape it does not know.  A loop in [extraction] is a
   round loop only if it runs exactly r trips from 0; presence loops around one stay around its trip. *)
open Gexpr
open Sysc_ir

let subst v e = map_idx_prog (fun x -> fold (subst_idx [ (v, e) ] x))

let rec round_trip ~(s : string) ~(r : int) : prog -> prog option = function
  | Skip -> Some Skip
  | For (v, lo, hi, body) when fold lo = Lit 0 && fold hi = Lit r -> Some (subst v (Var s) body)
  | For (v, lo, hi, body) -> Option.map (fun b -> For (v, lo, hi, b)) (round_trip ~s ~r body)
  | Cases (sel, [ (j, body) ]) -> Option.map (fun b -> Cases (sel, [ (j, b) ])) (round_trip ~s ~r body)
  | _ -> None

let is_def = function Def _ | IDef _ -> true | _ -> false

(* a trip's statements without the cat's preparation, which is one statement of the trip *)
let without (prep : prog) (trip : prog) : prog option =
  let its = items trip and ps = items prep in
  let rec drop = function
    | x :: rest, y :: more when x = y -> drop (rest, more)
    | rest, [] -> Some rest
    | _ -> None
  in
  Option.map seq_all (drop (its, ps))

(* [contacts] (`contact-rounds`, Round_helpers.contact_trip): the trip's check without the preparation and its
   rounds, as (statements before the rounds, the rounds, statements after them) *)
let fuse ?cat
    ?(contacts : rest:prog -> rounds:prog -> (prog * prog * prog) option = fun ~rest:_ ~rounds:_ -> None)
    ~(seam : prog) ~(extraction : prog) () : prog option =
  match List.rev (items seam) with
  | For (s, lo, hi, check) :: before when fold lo = Lit 0 && List.for_all is_def before -> (
      match fold hi with
      | Lit r -> (
          let defs, units = List.partition is_def (items extraction) in
          let trips = List.map (round_trip ~s ~r) units in
          if units = [] || List.mem None trips then None
          else
            let rounds = seq_all (List.map Option.get trips) in
            let head = List.rev before @ defs in
            let staggered =
              match cat with
              | Some (s', prep) when s' = s && r >= 2 ->
                  (* the last trip prepares one cat that nothing reads: it meets no data, and a presence
                    loop around it would be a barrier in the trip *)
                  Option.map
                    (fun rest ->
                      let next = subst s (Add (Var s, Lit 1)) prep in
                      match contacts ~rest ~rounds with
                      | Some (pre, rounds', post) ->
                          (* `contact-rounds`: the contacts sit in the rounds, the cat's read-out after them *)
                          seq_all
                            (head
                            @ [
                                subst s (Lit 0) prep;
                                For (s, Lit 0, Lit r, seq_all [ pre; rounds'; post; next ]);
                              ])
                      | None ->
                          seq_all
                            (head
                            @ [ subst s (Lit 0) prep; For (s, Lit 0, Lit r, seq_all [ rest; rounds; next ]) ]
                            ))
                    (without prep check)
              | _ -> None
            in
            match staggered with
            | Some _ -> staggered
            | None -> Some (seq_all (head @ [ For (s, Lit 0, Lit r, seq check rounds) ])))
      | _ -> None)
  | _ -> None

(* `merge-batches`: a `mergebatch`, one loop: trip s measures every product once and then every parent's round s.
   Each product's checks keep their order, and the rounds commute with every product, as above; the products commute
   with each other (`Merge_batches.commute`).  The scheduler orders what they share. *)
let fuse_batch ~(seams : prog list) ~(extraction : prog) : prog option =
  let loops =
    List.map
      (fun seam ->
        match List.rev (items seam) with
        | For (s, lo, hi, check) :: before when fold lo = Lit 0 && List.for_all is_def before -> (
            match fold hi with Lit r -> Some (s, r, check, List.rev before) | _ -> None)
        | _ -> None)
      seams
  in
  if loops = [] || List.mem None loops then None
  else
    let loops = List.map Option.get loops in
    let s, r, _, _ = List.hd loops in
    if List.exists (fun (_, r', _, _) -> r' <> r) loops then None
    else
      let defs, units = List.partition is_def (items extraction) in
      let trips = List.map (round_trip ~s ~r) units in
      if units = [] || List.mem None trips then None
      else
        let checks =
          List.map (fun (s', _, check, _) -> if s' = s then check else subst s' (Var s) check) loops
        in
        let rounds = List.map Option.get trips in
        Some
          (seq_all
             (List.concat_map (fun (_, _, _, before) -> before) loops
             @ defs
             @ [ For (s, Lit 0, Lit r, seq_all (checks @ rounds)) ]))
