(* P2 expand, merges: what C2 validates of one merge (`Expand_env.merge_cert`).

   A dispatched factor is checked at its representative: the round is the same for every representative but the
   ladder, which C2 checks per representative on the helper.  A family is certified at its first member (mask
   ignored) with the fixed factors: the members' ladders compose to the ladder of their product
   (Ladder.ctrl_list_prod) when their blocks are distinct, the side condition of a parametric merge. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks
open Merge_round

(* Two factors on blocks proved distinct *)
let distinct c (a : Qec_ast.lfactor) (b : Qec_ast.lfactor) =
  is_port a <> is_port b
  || (c.e.families <> None && a.lfam <> b.lfam)
  ||
  let ta, ca = Exact_forms.exact (fold a.patch) and tb, cb = Exact_forms.exact (fold b.patch) in
  ta = tb && ca <> cb

(* A factor dispatched on a symbolic index stands for every index only if its block is not that of another
   factor; otherwise the merge is reported. *)
let separable c =
  let apart m other = other.factor == m.factor || distinct c m.factor other.factor in
  List.for_all (fun m -> m.symbolic = None || List.for_all (apart m) c.members) c.members

(* The rounds simulated, the family's first member at [first] *)
let rounds c fixed (check : First_check.t) first ~emitted =
  let on_cat cat =
    let loop, tail = Cat_rounds.rounds c cat in
    seq loop tail
  in
  match (check, first) with
  | (Family _ | Labelled _), Some (f, index) when !seam_layer ->
      let sites = List.length (fst (row_gates c f index)) in
      let size = Spread_cats.fixed_qubits fixed + sites in
      let others qubit =
        seq (Spread_cats.others fixed qubit) (Spread_cats.member c fixed qubit ~at:(Lit 0) f index)
      in
      on_cat { size = Lit size; layers = Lit (ceil_log2 size); root = Spread_cats.root fixed; others }
  | (Family _ | Labelled _), Some (f, index) ->
      (* a root and one member qubit, one doubling layer *)
      let root qubit = List.map (fun m -> ladder c ~ctl:qubit m.factor m.index) c.members in
      let others qubit = ladder c ~ctl:(qubit (Lit 0)) f index in
      on_cat { size = Lit 2; layers = Lit 1; root; others }
  | _, None when not (dispatched c) -> emitted
  | _ ->
      let fixed = List.map (literal_ladder c) c.members in
      let member = match first with Some (f, index) -> [ ladder c ~ctl:(control c) f index ] | None -> [] in
      with_workspace c.literal_fans (Merge_round.rounds c (fixed @ member))

(* `cat-labels`: the family that C2 simulates, and its statements: all of it, or as many of its first members as
   the simulation has room for *)
let simulated c fixed (check : First_check.t) ~emitted =
  match check with
  | Labelled l when Spread_cats.member_count l <= max 4 (labelled_sim_cells () / Spread_cats.member_qubits c l)
    ->
      Some (l.family, emitted)
  | Labelled l -> (
      let most = max 4 (labelled_sim_cells () / Spread_cats.member_qubits c l) in
      match fold l.family.flo with
      | Lit lo ->
          let family = { l.family with fhi = Lit (lo + most) } in
          let simulate members =
            let loop, tail = Spread_cats.labelled_rounds c fixed { family; runs = label_runs members } in
            (family, seq loop tail)
          in
          Option.map simulate (labelled_members family)
      | _ -> None)
  | _ -> None

(* How each fixed factor is measured, and what the first check is *)
let build c (check : First_check.t) =
  let letter m = if m.symbolic <> None then "s" else if fanned c m then "t" else "l" in
  String.concat "" (List.map letter c.members)
  ^ match check with One_qubit -> "" | Chunks _ | Family _ -> "+cat" | Labelled _ -> "+cat+labels"

let make c fixed check ~loop ~tail : merge_cert =
  let emitted = seq loop tail in
  let first =
    let of_family (fn : Qec_ast.fan) =
      let f, index, _ = family_member fn fn.flo in
      (f, Option.value ~default:0 index)
    in
    Option.map of_family c.merge.mfan
  in
  let mc_loop = rounds c fixed check first ~emitted in
  let mc_sim = simulated c fixed check ~emitted in
  let all = List.map (fun m -> (m.factor, m.index)) c.members @ Option.to_list first in
  let codes () =
    {
      mcodes = List.map (fun (f, _) -> factor_code c.e f) all;
      mbases = List.map (fun (f, _) -> if is_port f then Lit 0 else family_address c.e f) all;
    }
  in
  {
    mc_unit = c.e.unit_name;
    mc_rounds = c.bands.rounds;
    mc_loop;
    mc_helper = c.bands.helper;
    mc_factors = List.map (fun (f, index) -> (f.Qec_ast.patch, f, index)) all;
    mc_sites = List.map (fun (f, index) -> factor_sites c.e f index) all;
    mc_parity = (c.bands.round, c.merge.mout.lo);
    mc_commuting = c.merge.mcommuting;
    mc_emitted = emitted;
    mc_fan = c.merge.mfan;
    mc_sim;
    mc_fixed = List.length c.members;
    mc_dispatched = dispatched c || first <> None;
    mc_parametric = (dispatched c && not (separable c)) || first <> None;
    mc_multi = (if c.e.families = None then None else Some (codes ()));
    mc_build = build c check;
  }
