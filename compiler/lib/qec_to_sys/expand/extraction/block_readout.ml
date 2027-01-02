(* A destructive logical readout measures the whole block (docs/design/STIM_LER_EXPORT.md, "What to simulate"): the
   support of the logical into the declared band, and every other qubit of the block, in the same basis, into a band of its
   own. With the support alone, a readout error on one of its d qubits would be invisible: the d outcomes decide the
   logical and nothing else of the block is measured to check them. With every qubit read, the parities of the checks of
   the readout's type are rebuilt from the data and compared with the last round. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks

(* The qubits outside [support]. Each run of consecutive qubits is one loop: a block of hundreds of qubits read one by one
   inside a loop body would push the body past the item cap of `Pipelining`, and its trips would stop overlapping. *)
let rest_of_block (e : env) (f : Qec_ast.lfactor) (code : Code.block) (basis : Sys_ast.basis)
    (support : int list) : prog list =
  let others = List.filter (fun q -> not (List.mem q support)) (List.init code.n Fun.id) in
  if others = [] then []
  else
    let r = fresh e "o" in
    let read qubit i = Op (Meas (basis, qubit, BI (r, i, Lit 1))) in
    let step (_, q) (_, next) = if next = q + 1 then Some () else None in
    let run = function
      | [ (i, q) ], _ -> read (block_qubit e f q) (Lit i)
      | run, _ ->
          let i, q = List.hd run and v = fresh e "rv_rest" in
          let at first = fold (Add (Lit first, Var v)) in
          For (v, Lit 0, Lit (List.length run), read (block_qubit_at e f (Add (Lit q, Var v))) (at i))
    in
    IDef (r, Lit (List.length others), Rec)
    :: List.map run (Slot_runs.of_list ~step (List.mapi (fun i q -> (i, q)) others))

let expand_measure (e : env) (f : Qec_ast.lfactor) (band : Qec_ast.band) : prog =
  let code = factor_code e f in
  if code.k <> 1 || fold f.logical <> Lit 0 then
    refuse "a destructive logical readout is supported only at logical 0 of a k=1 code";
  let row = factor_row code f.lkind 0 in
  let basis =
    match (f.lkind, Code.uniform_kind row, row.negative) with
    | Y, _, _ -> refuse "a Y logical has no transversal single-basis readout"
    | _, Some Code.PZ, false -> Sys_ast.BZ
    | _, Some Code.PX, false -> Sys_ast.BX
    | _ -> refuse "a destructive readout needs a positive uniform X or Z representative (code `%s`)" code.name
  in
  let support = Code.support row in
  require_width "logical readout band" band (Lit (List.length support));
  let read i q = Op (Meas (basis, block_qubit e f q, BQ (Rec, fold (Add (band.lo, Lit i)), Lit 1))) in
  let reads = List.mapi read support in
  (* `reset-once`: the `prepare` right after this readout encodes the block again itself *)
  let again =
    if is_port f || !read_before_reset then []
    else [ Expand_maintenance.reencode ~code e ~port:false (block_base e f) ]
  in
  seq_all (reads @ rest_of_block e f code basis support @ again)
