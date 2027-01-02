(* What the extraction of a lattice merge covers: the blocks of the merge, each with its slot in the declared
   syndrome band. *)

open Gexpr
open Expand_env

type t = {
  band : Qec_ast.band; (* the declared syndrome band *)
  rounds : idx;
  rows : int; (* the checks of a block *)
  fixed : int; (* the fixed factors of the merge *)
  members : idx; (* of its family; 0 without one *)
  parents : idx; (* the slots before the members' *)
  slots : (Qec_ast.lfactor * idx * idx) list; (* a block, its presence, and the slots before its own *)
}

(* The presence of a block and the slots before its own. *)
let slot (e : env) t (f : Qec_ast.lfactor) =
  let same ((g : Qec_ast.lfactor), _, _) = g.lfam = f.lfam && fold g.patch = fold f.patch in
  match List.find_opt same t.slots with
  | Some (_, presence, before) -> (presence, before)
  | None -> refuse "%s: a lattice merge's extraction does not cover block %s" e.unit_name (pp (fold f.patch))

(* The declared band counts a block whose presence is that of a distinct block as 1 under the canonical product's
   `blocks=distinct` (as the canonical extraction accepts it, with the assumption reported). *)
let check_band (e : env) t =
  let required = fold (Mul (Add (Lit t.fixed, t.members), Mul (t.rounds, Lit t.rows))) in
  if not (lit_eq (width_of t.band) required) then
    if lit_eq (fold (Sysc_ir.bound_all_presence (fold (width_of t.band)))) required then
      Expand_checks.family_conditions :=
        Printf.sprintf
          "%s: a lattice extraction band counts its blocks assuming they are distinct (the canonical \
           product's `blocks=distinct`)"
          e.unit_name
        :: !Expand_checks.family_conditions
    else require_width "lattice extraction syndrome band" t.band required

let read (e : env) (l : lattice) (rounds : idx) (site : Qec_ast.extract_site option) : t =
  let declared =
    match site with Some st -> st | None -> refuse "an extraction must name its syndrome band"
  in
  if declared.erange <> None then
    refuse "%s: `over` on the extraction of a lattice merge is not lowered" e.unit_name;
  let last_name, last_parents =
    match e.seam with Some s -> (s.mname, Some s.target) | None -> (None, None)
  in
  let slots, parents =
    match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name ~last_parents site with
    | Ok plan -> Qec_extraction_targets.slots plan
    | Error m -> refuse "%s" m
  in
  let fixed = Array.length l.lfixed in
  if List.length slots <> fixed then
    refuse "%s: a lattice merge's extraction must cover its %d blocks" e.unit_name fixed;
  let t =
    {
      band = declared.edst;
      rounds;
      rows = List.length l.lt.codes.(0).stabs;
      fixed;
      members = (match l.lfan with Some fan -> fold (Sub (fan.fhi, fan.flo)) | None -> Lit 0);
      parents;
      slots;
    }
  in
  check_band e t;
  t

(* The first entry of a round in the slot after [before] slots: in the unit's frame for a call, in the program's
   for a band. *)
let entry (e : env) t ~round before =
  fold
    (Add
       ( fold (Add (qframe e Syn, t.band.lo)),
         Add (Mul (t.rounds, Mul (before, Lit t.rows)), Mul (round, Lit t.rows)) ))

let row t ~round before k =
  fold (Add (t.band.lo, Add (Mul (t.rounds, Mul (before, Lit t.rows)), Add (Mul (round, Lit t.rows), k))))
