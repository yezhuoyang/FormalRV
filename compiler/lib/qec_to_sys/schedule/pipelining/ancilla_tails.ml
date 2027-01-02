(* `memory-tails`: what a placed segment and a scheduled unit still hold at each age. *)

open Gexpr
module S = Sys_ast
open Service_demand
open Footprints
open Packed_items
open Conflicts

(* `memory-tails`: the tail of one trip of a placed segment: its items' changes of live ancillas,
   a call that opens ancillas by its callee's tail (`call_events`) instead of its box. *)
let trip_tail (seg : placed list) : (int * int) list =
  tail_of_events
    (List.concat_map
       (fun x ->
         match x.p_item with
         | SCall pk when x.p_dl > 0 && x.p_dur > 0 -> call_events pk.pname x.p_t pk.pspan x.p_dl
         | SCall _ when x.p_dl < 0 && x.p_dur = 0 -> []
         | _ -> if x.p_dl <> 0 then [ (x.p_t, x.p_dl) ] else [])
       seg)

(* `memory-tails`: the tail of a scheduled unit, read from its listing: a request, a release and a
   factory's workspace at its time, a call as `call_events`, a loop of a literal count and period
   as its trips, a guard's body as taken.  None when a statement that holds ancillas has a time,
   a count or a span that is not a number, when a `case` arm holds ancillas, or when a loop's
   trips are too many to write out. *)
let unit_tail ctx (body : S.prog) : (int * int) list option =
  let exception Unknown in
  let sites (ss : S.site list) : int =
    List.fold_left
      (fun acc (s : S.site) ->
        match s.S.shi with
        | None -> acc + 1
        | Some h -> (
            match literal (fold (Sub (h, s.S.sidx))) with Some d -> acc + d + 1 | None -> raise Unknown))
      0 ss
  in
  let rec go acc : S.prog list -> (int * int) list = function
    | [] -> acc
    | S.Skip :: rest -> go acc rest
    | S.Seq (a, b) :: rest -> go acc (a :: b :: rest)
    | S.Op o :: rest ->
        let at () = match literal o.S.at with Some t -> t | None -> raise Unknown in
        let ev =
          match o.S.kind with
          | S.RequestAncilla n -> ( match literal n with Some k -> [ (at (), k) ] | None -> raise Unknown)
          | S.ReleaseAncilla n -> ( match literal n with Some k -> [ (at (), -k) ] | None -> raise Unknown)
          | S.RequestMagic _ ->
              let w = sites o.S.work in
              if w = 0 then [] else [ (at (), w) ]
          | _ -> []
        in
        go (ev @ acc) rest
    | S.Call (name, _, at) :: rest -> (
        let n = match Hashtbl.find_opt live_peaks name with Some (Some pk) -> pk | _ -> raise Unknown in
        if n = 0 then go acc rest
        else
          match (literal at, Option.bind (Hashtbl.find_opt ctx.spans name) literal) with
          | Some t, Some span -> go (call_events name t span n @ acc) rest
          | _ -> raise Unknown)
    | S.ForRange (_, lo, hi, per, b) :: rest -> (
        let one = go [] [ b ] in
        if one = [] then go acc rest
        else
          match (literal (fold (Sub (hi, lo))), literal per) with
          | Some n, Some p when n >= 0 && n * List.length one <= 4096 ->
              go
                (List.concat (List.init n (fun j -> List.map (fun (t, d) -> (t + (j * p), d)) one)) @ acc)
                rest
          | _ -> raise Unknown)
    | (S.Guard (_, b) | S.GuardNot (_, b)) :: rest -> go (go [] [ b ] @ acc) rest
    | S.Case (_, arms) :: rest ->
        if List.for_all (fun (_, b) -> go [] [ b ] = []) arms then go acc rest else raise Unknown
  in
  match go [] [ body ] with ev -> Some (tail_of_events ev) | exception Unknown -> None
