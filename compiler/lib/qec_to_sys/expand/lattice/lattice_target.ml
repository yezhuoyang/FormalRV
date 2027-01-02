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

let check_band (e : env) t =
  let required = fold (Mul (Add (Lit t.fixed, t.members), Mul (t.rounds, Lit t.rows))) in
  Expand_checks.require_distinct_width e ~what:"a lattice extraction band" "lattice extraction syndrome band"
    t.band required

let read (e : env) (l : Lattice_records.merge) (rounds : idx) (site : Qec_ast.extract_site option) : t =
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
  let fixed = Array.length l.fixed in
  if List.length slots <> fixed then
    refuse "%s: a lattice merge's extraction must cover its %d blocks" e.unit_name fixed;
  let t =
    {
      band = declared.edst;
      rounds;
      rows = List.length l.construction.codes.(0).stabs;
      fixed;
      members = (match l.fan with Some fan -> fold (Sub (fan.fhi, fan.flo)) | None -> Lit 0);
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
