(* C2, families: the instances at which an emitted family is simulated.

   One for each size from 1 to 3, mask pattern and partition of the members into blocks (members may share a block:
   a code with several logicals per block) that the sampled values produce; the fixed factors' blocks are distinct
   from each other and from the members'.  A family of literal size above 3 is simulated at its own size, at the
   all-zero mask, the all-ones mask and two sampled ones. *)

open Gexpr
open Sysc_ir
open Emitted_family

type t = {
  size : int;
  masks : int list;
  partition : int list; (* for each member, the first member on its block *)
  names : Instance_names.t; (* the values of the shape's variables *)
}

(* The literal divisors of an index, and the variables under one *)
let rec divisors (e : idx) =
  let inside =
    match e with
    | Div (a, Lit _) | Mod (a, Lit _) -> divisors a
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> divisors a @ divisors b
    | _ -> []
  in
  match e with (Div (a, Lit k) | Mod (a, Lit k)) when k >= 2 -> (k, expr_vars a) :: inside | _ -> inside

(* The values that each variable of the shape takes.  A variable under a divisor K of the member's block or index
   also takes values around it (K - 3 .. K, 2K - 1), so that members straddle a block boundary of a code with
   several logicals per block; another variable (an exponent, a table size) at 1479 would not evaluate. *)
let sampled_values f =
  let member = f.fn.ffactor in
  let found = divisors (fold member.patch) @ divisors (fold member.logical) in
  let around k = List.filter (fun x -> x >= 0) [ k - 3; k - 2; k - 1; k; (2 * k) - 1 ] in
  let straddling = List.concat_map around (List.sort_uniq compare (List.map fst found)) in
  let divided = List.concat_map snd found in
  let small = if List.length f.shape <= 4 then [ 0; 1; 2; 3; 5; 6; 7; 11 ] else [ 1; 2; 3 ] in
  fun v -> if List.mem v divided then List.sort_uniq compare (small @ straddling) else small

(* Every assignment of those values, or 20,000 random ones (of a fixed seed) for a wide shape *)
let assignments f : (string * int) list list =
  let values = sampled_values f in
  let rec every = function
    | [] -> [ [] ]
    | v :: rest -> List.concat_map (fun a -> List.map (fun x -> (v, x) :: a) (values v)) (every rest)
  in
  if List.length f.shape <= 6 then every f.shape
  else
    let state = Random.State.make [| 20261005 |] in
    let pick v =
      let values = values v in
      List.nth values (Random.State.int state (List.length values))
    in
    List.init 20000 (fun _ -> List.map (fun v -> (v, pick v)) f.shape)

let all_distinct l = List.length (List.sort_uniq compare l) = List.length l

(* The instance at [names], if it has a size that is simulated and its fixed factors are on blocks of their own *)
let instance f (names : Instance_names.t) : t option =
  let fn = f.fn in
  let eval = Instance_names.eval names in
  let lo = eval fn.flo and hi = eval fn.fhi in
  let size = hi - lo in
  if size < 1 || (size > 3 && not f.literal_size) then None
  else
    let of_members e =
      List.init size (fun i ->
          Instance_names.eval { names with assigned = (fn.fbinder, lo + i) :: names.assigned } e)
    in
    let masks =
      (* A family whose members are selected by source cells or records does not read its mask's value
         (`Family_product.present`): where the mask does not evaluate (a bit of a word wider than a machine
         integer, in a copy with the width pinned) the instance is still taken, one per choice of words. *)
      try of_members fn.fmask
      with _ when f.c.mc_sim <> None && (fn.finput || fn.frec <> None) ->
        List.init size (fun i -> if i < names.words then 1 else 0)
    in
    let blocks = of_members fn.ffactor.patch in
    (* blocks of two families never meet *)
    let fixed_blocks =
      List.filter_map
        (fun { factor; patch; _ } ->
          if Expand_operands.is_port factor then None else Some (factor.Qec_ast.lfam, eval patch))
        f.fixed
    in
    let apart = List.for_all (fun b -> not (List.mem (fn.ffactor.lfam, b) fixed_blocks)) blocks in
    if List.for_all (fun m -> m = 0 || m = 1) masks && all_distinct fixed_blocks && apart then
      let first_on block = Option.get (List.find_index (( = ) block) blocks) in
      Some { size; masks; partition = List.map first_on blocks; names }
    else None

(* The instances, the first found of each size, mask pattern and partition *)
let choose f : t list =
  let chosen = Hashtbl.create 16 in
  let assignments = assignments f in
  let take words =
    let taken = ref false in
    let consider assigned =
      if not (f.literal_size && !taken) then
        match instance f { unit_name = f.c.mc_unit; words; assigned } with
        | Some i when not (Hashtbl.mem chosen (i.size, i.masks, i.partition)) ->
            Hashtbl.replace chosen (i.size, i.masks, i.partition) i;
            taken := true
        | _ | (exception _) -> ()
    in
    List.iter consider assignments
  in
  List.iter take (if f.literal_size then [ 1; 2; 3; 4 ] else [ 0 ]);
  List.rev (Hashtbl.fold (fun _ i found -> i :: found) chosen [])
