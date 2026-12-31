(* Resolve the actual source request once. A named register cannot inherit an unrelated seam. *)
open Qec_ast

type plan = Direct of saddr * int | Parents of ltarget

let resolve ~data_family ~last_name ~last_parents = function
  | Some { eparents = Some parents; _ } -> Ok (Parents parents)
  | Some site -> (
      if site.eblk.fam = data_family || site.eblk.fam = "LogicalAncilla" then
        if site.eblocks > 0 then Ok (Direct (site.eblk, site.eblocks))
        else Error "direct extraction requires a positive block count"
      else
        match (last_name, last_parents) with
        | Some name, Some parents when name = site.eblk.fam -> Ok (Parents parents)
        | _ -> Error ("extraction address `" ^ site.eblk.fam ^ "` has no matching open merge"))
  | None -> (
      match last_parents with
      | Some parents -> Ok (Parents parents)
      | None -> Ok (Direct ({ fam = data_family; blk = Gexpr.Lit 0; log = Gexpr.Lit 0 }, 1)))

let direct_factor address i =
  {
    lfam = address.fam;
    patch = Gexpr.Add (address.blk, Gexpr.Lit i);
    logical = address.log;
    lkind = Qppm_ast.Z;
    bound_depth = 0;
    lsel = None;
  }

let targets = function
  | Parents parents -> parents
  | Direct (address, count) -> List.init count (direct_factor address)

let slots = function
  | Parents parents -> Qec_ast.distinct_block_slots parents
  | Direct (address, count) ->
      (List.init count (fun i -> (direct_factor address i, Gexpr.Lit 1, Gexpr.Lit i)), Gexpr.Lit count)
