(* What a syndrome extraction covers, and the place of each block in its bands.

   Every parent block is extracted with the round helper of its own code. With W_i the checks of the present slots before
   slot i (slot j counting present_j * checks_j), the rounds of slot i write syndrome
   [base + rounds * W_i + v * checks_i): the band holds rounds * W bits. The members of a family merge follow the
   parents, each with the same number of checks.

   The places are counted in units: in blocks where the file has one code, else in checks. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks

type slot = {
  block : Qec_ast.lfactor;
  present : idx;  (** 1; or a presence, 0 where the block is that of an earlier slot *)
  before : idx;  (** the units of the present slots before it *)
  checks : int;
  cell : int option;  (** the checks of one of its decode cells *)
  helper : string;  (** its round helper *)
}

type members = {
  fan : Qec_ast.fan;
  range : (idx * idx) option;  (** `over`: the first block, and how many, each extracted once *)
  count : idx;
  units : int;  (** of one *)
  each : int;  (** the checks of one *)
  round : string;  (** the round helper *)
}

type layout = {
  rounds : idx;
  unit_checks : int;  (** the checks of a unit *)
  slots : slot list;
  parents : idx;  (** the units of the present slots *)
  members : members option;
  phase : string option;
}

(* The family that a direct extraction names: a declared one, or the unit's. *)
let direct_family (e : env) (site : Qec_ast.extract_site) : string =
  let named (x : Qec_families.family) = x.name = site.eblk.fam in
  match e.families with
  | Some fs when site.eblk.fam <> "LogicalAncilla" && List.exists named fs -> site.eblk.fam
  | _ -> e.data_family

let blocks_of (e : env) (site : Qec_ast.extract_site) : (Qec_ast.lfactor * idx) list =
  let last_name, last_parents =
    match e.seam with Some s -> (s.mname, Some s.target) | None -> (None, None)
  in
  match
    Qec_extraction_targets.resolve ~data_family:(direct_family e site) ~last_name ~last_parents (Some site)
  with
  | Error why -> refuse "%s" why
  | Ok plan -> List.map (fun (f, present, _) -> (f, present)) (fst (Qec_extraction_targets.slots plan))

(* `over FAM[lo, hi)`, checked *)
let range_of (e : env) (site : Qec_ast.extract_site) (fan : Qec_ast.fan option) : (idx * idx) option =
  match (site.erange, fan) with
  | None, _ -> None
  | Some _, _ when e.families <> None ->
      refuse "%s: `over` in a multi-family file is not lowered yet" e.unit_name
  | Some _, None -> refuse "`over` on an extraction that is not a family merge's (%s)" e.unit_name
  | Some (family, range), Some fn ->
      if family <> fn.ffactor.lfam then
        refuse "%s: `over %s[..)` names a family other than the members' (%s)" e.unit_name family
          fn.ffactor.lfam;
      if not (Member_range.covers ~unit_name:e.unit_name fn ~first:range.lo ~past:range.hi) then
        refuse "%s: the members' blocks are not proved inside `over %s[%s, %s)`" e.unit_name family
          (pp (fold range.lo))
          (pp (fold range.hi));
      Some (fold range.lo, Member_range.width range.lo range.hi)

(* `phase=NAME` extracts that phase's checks of every block; on a merge in a multi-code file, of every parent whose code
   declares phases, a parent of another code being extracted in full (`Code.parent_phase`). *)
let phase_of (e : env) (site : Qec_ast.extract_site) ~(of_merge : bool) (f : Qec_ast.lfactor) : string option
    =
  if e.families = None || not of_merge then site.ephase
  else try Code.parent_phase (factor_code e f) site.ephase with Failure why -> refuse "%s" why

let read (e : env) (rounds : idx) (site : Qec_ast.extract_site) : layout =
  let blocks = blocks_of e site in
  let merge = Option.bind e.seam (fun s -> if s.mname = Some site.eblk.fam then Some s else None) in
  let fan = Option.bind merge (fun s -> s.fan) in
  let range = range_of e site fan in
  let phase_of = phase_of e site ~of_merge:(merge <> None) in
  (match site.ephase with
  | Some p when e.families <> None && merge <> None && List.for_all (fun (f, _) -> phase_of f = None) blocks
    ->
      refuse "%s: `phase=%s` on a merge none of whose parents' codes declares check phases" e.unit_name p
  | _ -> ());
  let extracted (f : Qec_ast.lfactor) =
    let code = factor_code e f and phase = phase_of f in
    let checks = try List.length (Code.phase_checks code phase) with Failure why -> refuse "%s" why in
    (checks, phase, round_helper_name ?code:(code_tag code) ~port:(is_port f) phase)
  in
  let units_of checks = if e.families = None then 1 else checks in
  let parents, slots =
    List.fold_left_map
      (fun before (block, present) ->
        let checks, phase, helper = extracted block in
        let cell = if !cell_decode && checks > 0 then decode_cell (factor_code e block) phase else None in
        let after = fold (Add (before, Mul (present, Lit (units_of checks)))) in
        (after, { block; present; before; checks; cell; helper }))
      (Lit 0) blocks
  in
  let members =
    Option.map
      (fun (fan : Qec_ast.fan) ->
        let each, _, round = extracted fan.ffactor in
        let count = match range with Some (_, blocks) -> blocks | None -> fold (Sub (fan.fhi, fan.flo)) in
        { fan; range; count; units = units_of each; each; round })
      fan
  in
  let unit_checks =
    if e.families <> None then 1
    else try List.length (Code.phase_checks e.code site.ephase) with Failure why -> refuse "%s" why
  in
  { rounds; unit_checks; slots; parents; members; phase = site.ephase }

(** The checks of so many units. *)
let checks_of (x : layout) (units : idx) : idx = Mul (units, Lit x.unit_checks)

(** The bits of the syndrome band, and the check qubits of the workspace. *)
let size (x : layout) : idx =
  let members = match x.members with Some m -> Mul (m.count, Lit m.units) | None -> Lit 0 in
  (* the number last: a symbolic count times it is then in the form of a declared width *)
  fold (Mul (Add (x.parents, members), Mul (x.rounds, Lit x.unit_checks)))

(* Notes the layout for the decode of the band: `parallel-decode` cuts it into one job a block where every block has the
   same number of checks, `cell-decode` slot by slot. *)
let note_for_decode (e : env) (site : Qec_ast.extract_site) (x : layout) : unit =
  let band = (e.unit_name, pp (fold site.edst.lo)) in
  if e.families <> None then begin
    let checks =
      List.map (fun s -> s.checks) x.slots @ List.map (fun m -> m.each) (Option.to_list x.members)
    in
    match List.sort_uniq compare checks with
    | [ per ] when per > 0 -> Hashtbl.replace uniform_syndrome band per
    | _ -> Hashtbl.remove uniform_syndrome band
  end;
  let decode_slot s =
    {
      ds_first = s.present;
      ds_slice = fold (Mul (x.rounds, checks_of x s.before));
      ds_per = s.checks;
      ds_cell = s.cell;
      ds_round = s.helper;
    }
  in
  if !cell_decode && x.members = None then
    Hashtbl.replace decode_plans band (size x, List.map decode_slot x.slots)
  else Hashtbl.remove decode_plans band
