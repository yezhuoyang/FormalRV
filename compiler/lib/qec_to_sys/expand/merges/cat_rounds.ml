(* P2 expand, merges: the rounds of a cat check (`cat-checks`).  The first check of a round is a cat state whose
   qubits each control a part of the product; its outcome is the parity of their measurements. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_checks
open Merge_round

(* A cat of [size] qubits, prepared in [layers] doubling layers; the gates its root controls, and those of the
   others, where `others k` is given the cat qubit 1 + i by `k i`. *)
type cat = { size : idx; layers : idx; root : qubit -> prog list; others : (idx -> qubit) -> prog }

(* The CNOTs that spread the root over the cat [qubit]: layer l does k_i -> k_(i + 2^l) for i < 2^l while
   i + 2^l is less than the size *)
let spread c (cat : cat) qubit =
  let l = fresh c.e "rv_layer" and i = fresh c.e "rv_cat" in
  let step =
    ensure_cat_table ();
    Arr (cat_pow_table, Var l)
  in
  let copy control target = Op (G2 ("CNOT", qubit control, qubit target)) in
  Hashtbl.replace independent_binders i ();
  match (fold cat.size, fold cat.layers) with
  (* a wide literal cat stays one loop per layer: the scheduler packs each as one item *)
  | Lit size, Lit layers when size > 64 && !seam_layer ->
      let layer l =
        let i = fresh c.e "rv_cat" and step = 1 lsl l in
        Hashtbl.replace independent_binders i ();
        For (i, Lit 0, Lit (min step (max 0 (size - step))), copy (Var i) (Add (Var i, Lit step)))
      in
      seq_all (List.init layers layer)
  (* a literal cat is written out: one run, so P4 gives the whole round one route *)
  | Lit size, Lit layers ->
      let layer l =
        let step = 1 lsl l in
        List.filter_map
          (fun i -> if i + step < size then Some (copy (Lit i) (Lit (i + step))) else None)
          (List.init step Fun.id)
      in
      seq_all (List.concat_map layer (List.init layers Fun.id))
  | _ ->
      (* i < min(2^l, m - 2^l), as a loop bound (min(a, b) = a - (a - b)): no trip reaches past the cat, so no
         footprint does (a 0/1 guard keeps the trips, and the VM's all-taken envelope of the guarded CNOTs runs
         2^L - m past the band) *)
      let trips = fold (Sub (step, Sub (step, Sub (cat.size, step)))) in
      For (l, Lit 0, cat.layers, For (i, Lit 0, trips, copy (Var i) (Add (Var i, step))))

(* One round.  Its cat is a group of its own, or its part of [hoisted], the group of the cats of every round;
   its measurements go to the band [record]. *)
let round ?hoisted c ~record (cat : cat) =
  let in_round i = fold (Add (Mul (Var c.round, cat.size), i)) in
  let group, qubit =
    match hoisted with
    | Some g -> (g, fun i -> QG (g, in_round i))
    | None ->
        let g = fresh c.e "cat" in
        (g, fun i -> QG (g, fold i))
  in
  let root = qubit (Lit 0) in
  let spread = spread c cat qubit in
  let r = fresh c.e "rv_catm" in
  let read x = Op (Meas (Sys_ast.BX, qubit x, BI (record, in_round x, Lit 1))) in
  let reads =
    match (fold cat.size, fold cat.layers) with
    | Lit size, Lit _ when size <= 64 || not !seam_layer -> seq_all (List.init size (fun x -> read (Lit x)))
    | _ ->
        if !seam_layer then Hashtbl.replace independent_binders r ();
        For (r, Lit 0, cat.size, read (Var r))
  in
  let preparation = seq_all [ Op (G1 ("H", root)); spread ] in
  let others = cat.others (fun i -> qubit (Add (Lit 1, i))) in
  let checks =
    seq_all
      (cat.root root
      @ [
          others;
          Op (G2 ("CNOT", root, c.helper));
          reads;
          Op (G1 ("H", c.c1));
          Op (G2 ("CNOT", c.c1, c.helper));
          Op (Meas (Sys_ast.BX, c.c1, c.outcome 1));
        ])
  in
  seam_cat := Some (c.round, preparation);
  seq_all ((if hoisted = None then [ Def (group, cat.size, GPhys) ] else []) @ [ preparation; checks ])

(* The rounds of a cat check, and the statements that follow the merge's extraction.  The cat bits of every round
   go to one invented band for the whole merge; after the rounds one decode reads it (a record parity consumes
   decoded records only), and one parity per round writes the declared outcome.  The merge's own decode of its
   outcome band comes after its extraction, so this decode runs beside it. *)
let rounds c (cat : cat) : prog * prog =
  let record = fresh c.e "catrec" and bit = fresh c.e "rv_catp" in
  let total = fold (Mul (Lit c.rounds, cat.size)) in
  (* a cat of symbolic size is allocated once for all rounds: its layers stay loops, and a loop that also allocates
     them is beyond the VM's summary (DOUBLE_ALLOCATION) *)
  let hoisted =
    match fold cat.size with Lit _ when not !seam_rounds -> None | _ -> Some (fresh c.e "cat")
  in
  let group =
    match hoisted with
    (* `seam-rounds` names the next trip's cat inside a trip: C4 reads (s + 1) * m + i with s < r *)
    | Some g when !seam_rounds -> [ Def (g, fold (Mul (Lit (c.rounds + 1), cat.size)), GPhys) ]
    | Some g -> [ Def (g, total, GPhys) ]
    | None -> []
  in
  let loop = For (c.round, Lit 0, Lit c.rounds, round ?hoisted c ~record cat) in
  let cat_bit = BI (record, fold (Add (Mul (Var c.round, cat.size), Var bit)), Lit 1) in
  let parity = Op (Parity (bit, cat.size, Lit 1, [ cat_bit ], c.outcome 0, cat.size)) in
  ( seq_all (group @ [ IDef (record, total, Rec); loop ]),
    seq_all
      [
        Op (Decode (Lit c.rounds, [ BI (record, Lit 0, total) ], None));
        For (c.round, Lit 0, Lit c.rounds, parity);
      ] )
