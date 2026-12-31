(* C2, every merge of a program, its shape checked once. *)

open Merge_templates

(* The pass *)

type report = {
  helper_checks : int;
  merges : int;
  merge_cases : int;
  family_cases : int;
  unverified : string list;
  side_conditions : string list;
  dispatch_alternatives : int;
  dispatched_merges : int;
  parametric_merges : int;
}

(* A unit's merges are judged under the facts of its carried `requires`, as its later passes are
   (Sysc.compile, `decide_presences`): a placed gadget's blocks `Hot2[rv_database + 2 - 1376]` and
   `Hot2[rv_database + 3 - 1376]` are two blocks, not one clamped to zero, once the carried
   `1376 <= rv_database + 2` is known. *)
let under_unit_facts (unit_name : string) (k : unit -> 'a) : 'a =
  match Hashtbl.find_opt Expand_env.unit_requires unit_name with
  | None -> k ()
  | Some r ->
      let ge, ne = Linear_bounds.facts_of_requires r in
      Linear_bounds.with_facts ~ge ~ne k

(* Every merge, its shape checked once (`shape_memo`): the identifications of each new shape are prepared in
   order, under the unit's facts; their simulations and comparisons run in parallel (Work_pool); the results are
   read in order.  The first merge whose preparation fails ends the preparation, and the check fails at the first
   failure in that order, as a sequential check would. *)
let check_merges (code : Code.block) (certs : Expand_env.merge_cert list) : int =
  let pending = Hashtbl.create 16 and items = ref [] and stopped = ref false in
  List.iter
    (fun (c : Expand_env.merge_cert) ->
      if not !stopped then
        match
          under_unit_facts c.mc_unit (fun () ->
              let key = merge_shape c in
              if Hashtbl.mem shape_memo key || Hashtbl.mem pending key then `Seen (c, key)
              else begin
                let t0 = Unix.gettimeofday () in
                let parts = prepare_merge code c in
                Hashtbl.replace pending key ();
                `New (c, key, parts, Unix.gettimeofday () -. t0)
              end)
        with
        | item ->
            (match item with
            | `New (_, _, parts, _) when List.exists (fun (_, j) -> Result.is_error j) parts ->
                stopped := true
            | _ -> ());
            items := item :: !items
        | exception e ->
            stopped := true;
            items := `Fail e :: !items)
    certs;
  let items = List.rev !items in
  let jobs = List.concat_map (function `New (_, _, parts, _) -> List.map snd parts | _ -> []) items in
  let results = ref (Work_pool.map_results (function Ok j -> run_merge j | Error e -> raise e) jobs) in
  let next () =
    match !results with
    | r :: rest ->
        results := rest;
        r
    | [] -> assert false
  in
  List.fold_left
    (fun cases item ->
      match item with
      | `Fail e -> raise e
      | `Seen (c, key) ->
          let n, parts = Hashtbl.find shape_memo key in
          record_undefined c parts;
          cases + n
      | `New (c, key, parts, prepared) ->
          let ran = ref 0.0 in
          let undefined =
            List.fold_left
              (fun acc (at, _) ->
                match next () with
                | Ok (s, k) ->
                    ran := !ran +. s +. k;
                    acc
                | Error (Undefined _) -> at :: acc
                | Error e -> raise e)
              [] parts
          in
          let r = (List.length parts, List.rev undefined) in
          if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
            Printf.eprintf "[c2] %s: shape %s: prepared in %.1f s, simulated and compared in %.1f s\n%!"
              c.Expand_env.mc_unit
              (if String.length key > 80 then String.sub key 0 80 else key)
              prepared !ran;
          Hashtbl.replace shape_memo key r;
          record_undefined c (snd r);
          cases + fst r)
    0 items
