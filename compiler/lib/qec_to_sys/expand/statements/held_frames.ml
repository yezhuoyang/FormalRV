(* P2 expand, `defer-frames`: what a merge and a readout do with the frame updates that are held (`release_held`). *)

open Sysc_ir
open Expand_env

(** Before a lattice merge of [tgt]: the held frames written first, where a block may coincide or a member of
    the merge's family may be one of theirs, and the conditions of those that flip the product, to fold into
    it. *)
let before_lattice_merge (e : env) (tgt : Qec_ast.ltarget) (fan : Qec_ast.fan option) : prog * band list =
  let fam = Option.map (fun (fn : Qec_ast.fan) -> fn.Qec_ast.ffactor.Qec_ast.lfam) fan in
  let outside h =
    match fam with
    | Some f -> not (List.exists (fun (a : Qec_ast.lfactor) -> String.equal a.Qec_ast.lfam f) h.htgt)
    | None -> true
  in
  let written = release_held e ~keep:(fun h -> meets h tgt <> `Unknown && outside h) in
  (written, List.filter_map (fun h -> if meets h tgt = `Flip then Some h.hcond else None) e.held)

(** Before a readout of [f], which ends its block: a held frame on the block that commutes with the readout
    ends with it; one that does not, or that may be on the block or on another of its logicals, is written
    first. *)
let before_readout (e : env) (f : Qec_ast.lfactor) : prog =
  let on_block a = logical_rel ~block_only:true a f in
  let passes (a : Qec_ast.lfactor) =
    match on_block a with
    | LApart -> true
    | LSame -> logical_rel a f = LSame && a.Qec_ast.lkind = f.Qec_ast.lkind
    | LUnknown -> false
  in
  let written = release_held e ~keep:(fun h -> List.for_all passes h.htgt) in
  e.held <-
    List.filter_map
      (fun h ->
        match List.filter (fun a -> on_block a <> LSame) h.htgt with
        | [] -> None
        | rest -> Some { h with htgt = rest })
      e.held;
  written
