(* Measurements by surgery that a premise stands for (`premise=bridged_measure`, `premise=in_block_measure`):
   the premise replaces the merge, its extraction, the syndrome decode and the split. The outcome's decode
   stays the compiler's. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_premise

(* The blocks that the factors of a merge name, decided as the merge's own lowering decides them
   (Qec_ast.distinct_block_slots: a factor's block counts on its first occurrence, `first` 1 or 0 or an index
   expression of the call's values): the factors surely first, and at most one whose block may or may not be an
   earlier factor's, with the 0/1 expression that says which. None: two or more such factors, left to the
   compiler's own lowering. *)
let premise_slots (target : Qec_ast.ltarget) : (Qec_ast.lfactor list * (Qec_ast.lfactor * idx) option) option
    =
  let slots, _ = Qec_ast.distinct_block_slots target in
  let sure = List.filter_map (fun (f, first, _) -> if fold first = Lit 1 then Some f else None) slots in
  match List.filter (fun (_, first, _) -> match fold first with Lit (0 | 1) -> false | _ -> true) slots with
  | [] -> Some (sure, None)
  | [ (f, first, _) ] -> Some (sure, Some (f, fold first))
  | _ -> None

(* Across two or more blocks the bridged premise, on one block (a product of two of its logicals) the in-block
   one. *)
let premise_of (factors : Qec_ast.lfactor list) =
  if List.length factors >= 2 then "bridged_measure" else "in_block_measure"

(* Whether a premise covers some outcome of the comparison of the blocks. *)
let premise_covers (target : Qec_ast.ltarget) : bool =
  let bridged = premise_on "bridged_measure" and in_block = premise_on "in_block_measure" in
  (bridged || in_block)
  &&
  match premise_slots target with
  | Some (sure, perhaps) ->
      let sure = List.length sure in
      (bridged && sure + Option.fold ~none:0 ~some:(fun _ -> 1) perhaps >= 2) || (in_block && sure = 1)
  | None -> false

let without_measurement_premises (lower : unit -> prog) : prog =
  let saved = !premises in
  premises := List.filter (fun k -> k <> "bridged_measure" && k <> "in_block_measure") saved;
  Fun.protect ~finally:(fun () -> premises := saved) lower

(* `merge; extract; decode syndrome; decode outcome; split` on one merged block. *)
let joint_measurement : Statement_run.t =
 fun expand e -> function
  | (Stmt (MergeOp (target, Some m)) as merge)
    :: (Stmt (Extract (_, Some site)) as extract)
    :: (Stmt (Decode (_, Some (CSyn, syndrome))) as decode_syndrome)
    :: (Stmt (Decode (_, Some (CRec, outcome))) as decode_outcome)
    :: (Stmt (Split (Some halves)) as split)
    :: rest
    when premise_covers target && m.mfan = None && site.eblk.fam = m.mname && halves.sblk = m.mname
         && lit_eq syndrome.lo site.edst.lo && lit_eq outcome.lo m.mout.lo && lit_eq outcome.hi m.mout.hi
         &&
         let codes = List.map (factor_code e) target in
         premise_code_ok "bridged_measure" codes && premise_code_ok "in_block_measure" codes ->
      let pre = flush_pending e in
      let premise factors =
        premise_noted (premise_of factors);
        Op (Premise (premise_of factors, premise_blocks e factors, [ qband m.mout ]))
      in
      (* on these distinct blocks: the premise, else the compiler's own measurement *)
      let measure factors =
        if premise_on (premise_of factors) then seq (premise factors) (expand e decode_outcome)
        else
          without_measurement_premises (fun () ->
              expand e (Seq (merge, Seq (extract, Seq (decode_syndrome, Seq (decode_outcome, split))))))
      in
      let sure, perhaps = Option.get (premise_slots target) in
      let body =
        match perhaps with
        | None -> measure sure
        | Some (f, distinct) when premise_on (premise_of (sure @ [ f ])) && premise_on (premise_of sure) ->
            (* both outcomes premises writing one record: the case picks the blocks, one decode follows it *)
            seq
              (Cases (distinct, [ (1, premise (sure @ [ f ])); (0, premise sure) ]))
              (expand e decode_outcome)
        | Some (f, distinct) ->
            (* the call's values decide whether f's block is another factor's: one arm each *)
            let arm factors =
              let saved = Expand_stmt.snapshot e in
              Fun.protect
                ~finally:(fun () -> Expand_stmt.restore e saved)
                (fun () -> seq (measure factors) (flush_pending e))
            in
            Cases (distinct, [ (1, arm (sure @ [ f ])); (0, arm sure) ])
      in
      Hashtbl.replace premised (e.unit_name, "merge:" ^ m.mname) ();
      Hashtbl.replace premised (e.unit_name, "syndrome:" ^ pp (fold syndrome.lo)) ();
      Some ([ pre; body ], rest)
  | _ -> None

(* A surgery window on one block, from its declaration to its split. *)
let surgery_measurement : Statement_run.t =
 fun expand e -> function
  | Stmt (Surgery s)
    :: Stmt (Alloc (APhys, checks))
    :: Stmt (ExtractSurgery (name, rounds, using, syn))
    :: Stmt (Decode (_, Some (CSyn, syndrome)))
    :: (Stmt (Decode (_, Some (CRec, outcome))) as decode_outcome)
    :: Stmt (SplitSurgery (_, _, split, readout))
    :: rest
    when premise_on "in_block_measure" && s.pfam = None && s.bfam = None && name = s.wname && split = s.wname
         && List.length s.blocks = 1
         && premise_code_ok "in_block_measure" (List.map (fun (fam, _) -> code_of_family e fam) s.blocks)
         && lit_eq using.lo checks.lo && lit_eq syndrome.lo syn.lo && lit_eq outcome.lo s.sout.lo
         && lit_eq outcome.hi s.sout.hi ->
      let pre = flush_pending e in
      (* the surgery's one block, through a factor of its family at the block's own patch *)
      let family, patch = List.hd s.blocks in
      let factor =
        match List.find_opt (fun (f : Qec_ast.lfactor) -> f.lfam = family) (List.concat s.products) with
        | Some f -> { f with patch }
        | None -> refuse "%s: in_block_measure: surgery `%s` has no factor on its block" e.unit_name s.wname
      in
      let qubits = premise_blocks e [ factor ] in
      premise_noted "in_block_measure";
      Hashtbl.replace premised (e.unit_name, "syndrome:" ^ pp (fold syn.lo)) ();
      let premise = Op (Premise ("in_block_measure", qubits, [ qband s.sout; qband readout ])) in
      (* the split's readout is decoded as the split decodes it (split_window): the compiler's, not the
         premise's *)
      let decode_readout = Expand_stmt.expand_stmt e (Decode (rounds, Some (CRec, readout))) in
      let decode_outcome = expand e decode_outcome in
      Some ([ pre; premise; decode_outcome; decode_readout ], rest)
  | _ -> None
