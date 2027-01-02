(* The end of a merge: its helper qubits are measured. *)

open Gexpr
open Sysc_ir
open Expand_env

let expand_split (e : env) (site : Qec_ast.split_site option) : prog =
  let merge =
    match e.seam with
    | Some merge -> merge
    | None -> refuse "split requires an open merge in this scope of `%s`" e.unit_name
  in
  (match Qec_split_binding.validate ~last_name:merge.mname ~last_parents:(Some merge.target) site with
  | Ok () -> ()
  | Error why -> refuse "%s" why);
  e.seam <- None;
  let read helper =
    let r = fresh e "o" in
    [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, helper, BI (r, Lit 0, Lit 1))) ]
  in
  let corrections = !Expand_merge.extractor_split e merge.mname in
  seq (seq_all (List.concat_map read (merge.helper :: merge.more_helpers))) corrections
