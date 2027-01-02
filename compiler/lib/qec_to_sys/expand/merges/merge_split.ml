(* The end of a merge: its helper qubits are measured. *)

open Gexpr
open Sysc_ir
open Expand_env

(** Ends the open merge, which has to be the one that the split names. *)
let close (e : env) (site : Qec_ast.split_site option) : seam =
  let merge =
    match e.seam with
    | Some merge -> merge
    | None -> refuse "split requires an open merge in this scope of `%s`" e.unit_name
  in
  (match Qec_split_binding.validate ~last_name:merge.mname ~last_parents:(Some merge.target) site with
  | Ok () -> ()
  | Error why -> refuse "%s" why);
  e.seam <- None;
  merge

let read_helper (e : env) (helper : qubit) : prog list =
  let r = fresh e "o" in
  [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, helper, BI (r, Lit 0, Lit 1))) ]

let expand_split (e : env) (site : Qec_ast.split_site option) : prog =
  let merge = close e site in
  let corrections = Extractor_readout.expand e merge.mname in
  seq (seq_all (List.concat_map (read_helper e) (merge.helper :: merge.more_helpers))) corrections
