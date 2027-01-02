(* C2, families: the operations of the emitted statements at an instance, every loop unrolled and every index
   closed. *)

open Sysc_ir
open Fragment_simulation
open Instance_names

(* The guards met, by number: whether it is negated, and its bands.  An operation under guard k has the binding
   (`Fragment_simulation.guard_name`, k). *)
type guards = (int, bool * band list) Hashtbl.t

let rec operations n (guards : guards) scope (p : prog) : (op * (string * int) list) list =
  let closed p = Unit_rewrites.map_idx_prog (close n scope) p in
  match p with
  | Guard (bands, body) | GuardNot (bands, body) ->
      let id = Hashtbl.length guards in
      let bands = match closed (Guard (bands, Skip)) with Guard (bands, _) -> bands | _ -> bands in
      let negated = match p with GuardNot _ -> true | _ -> false in
      Hashtbl.replace guards id (negated, bands);
      List.map (fun (op, env) -> (op, (guard_name, id) :: env)) (operations n guards scope body)
  | Skip | Def _ | IDef _ -> []
  | Op _ -> ( match closed p with Op op -> [ (op, []) ] | _ -> [])
  | Seq _ -> List.concat_map (operations n guards scope) (Sysc_ir.items p)
  | For (v, first, last, body) ->
      let first = literal n scope first and last = literal n scope last in
      (* a group defined in the body is another group in every trip *)
      let defined =
        fold_prog (fun acc -> function Def (g, _, _) | IDef (g, _, _) -> g :: acc | _ -> acc) [] body
      in
      let trip i =
        let of_trip g = if List.mem g defined then Printf.sprintf "%s#%s%d" g v i else g in
        let body = if defined = [] then body else Unit_rewrites.rename_groups of_trip body in
        operations n guards (bind v i scope) body
      in
      List.concat_map (fun k -> trip (first + k)) (List.init (max 0 (last - first)) Fun.id)
  | Call (name, args) when Expand_env.is_dispatch_helper name ->
      List.map (fun op -> (op, [])) (Helper_calls.inline n scope name args)
  | Call _ | Cases _ -> mismatch "%s: the rounds of a family merge contain a call or a case" n.unit_name
