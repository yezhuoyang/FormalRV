(* A syndrome extraction: its bands, and the rounds of every block that it covers. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks
open Expand_maintenance
open Extraction_layout

(* Where an extraction writes: the group of its check qubits, and the first bit of its syndrome *)
type bands = { work : string; syndrome : idx }

let open_bands (e : env) (site : Qec_ast.extract_site) (x : layout) : prog * bands =
  let size = Extraction_layout.size x in
  let check label band = require_distinct_width e ~what:"an extraction band" label band size in
  check "extraction syndrome band" site.edst;
  let work = fresh e "w" in
  Option.iter (check "extraction workspace band") site.eanc;
  let width = match site.eanc with Some band -> width_of band | None -> size in
  (Def (work, width, GFrame), { work; syndrome = fold (Add (qframe e Syn, site.edst.lo)) })

(* One round of a block. [qubits] and [bits]: the place of its check qubits, and of its syndrome, in a band with the given
   first address. *)
let round (e : env) (b : bands) (block : Qec_ast.lfactor) ~(helper : string) ~(qubits : idx -> idx)
    ~(bits : idx -> idx) : prog =
  Call (helper, [ block_base e block; fold (qubits (Var (base_var b.work))); fold (bits b.syndrome) ])

(* Block by block, and the rounds of a block one after another: round [r] of the block after [before] units *)
let place (x : layout) (r : string) ~(before : idx) ~(checks : int) (base : idx) : idx =
  Add (Add (base, fold (Mul (x.rounds, checks_of x before))), Mul (Var r, Lit checks))

(* Every slot's rounds, one slot after another; an absent slot has none. The binders are for the cadence. *)
let by_slot (e : env) (b : bands) (x : layout) : (string * prog) list =
  let slot (s : slot) =
    Round_helpers.use_helper e s.helper;
    let r = fresh e "rv_r" in
    let at = place x r ~before:s.before ~checks:s.checks in
    let rounds = For (r, Lit 0, x.rounds, round e b s.block ~helper:s.helper ~qubits:at ~bits:at) in
    (r, when_present e s.present rounds)
  in
  List.map slot x.slots

(* `round-major`: in each round, every slot. The slots that are always present come first, as a presence loop is a
   barrier of its trip. The check qubits lie round by round, all slots in one stride (the VM's rule of private loops);
   the syndrome lies slot by slot, as the decodes read it. *)
let by_round (e : env) (b : bands) (x : layout) : string * prog =
  let r = fresh e "rv_r" in
  let slot (s : slot) =
    Round_helpers.use_helper e s.helper;
    let bits = place x r ~before:s.before ~checks:s.checks in
    when_present e s.present
      (round e b s.block ~helper:s.helper ~bits ~qubits:(fun base ->
           Add (base, checks_of x (Add (Mul (Var r, x.parents), s.before)))))
  in
  let always, maybe = List.partition (fun (s : slot) -> fold s.present = Lit 1) x.slots in
  (r, For (r, Lit 0, x.rounds, seq_all (List.map slot (always @ maybe))))

(* In each round, every member of a family merge, or every block of `over`'s range. The trips of a round may run
   together where the blocks are proved distinct, as those of a range are; otherwise a block that members share is
   extracted once for each, in the member's own place. *)
let of_members (e : env) (b : bands) (x : layout) (m : members) : string * prog =
  let fn = m.fan in
  let v, lo, hi, at, block, distinct, present =
    match m.range with
    | Some (first, blocks) ->
        let v = fresh e "rv_blk" in
        let block = { fn.ffactor with patch = fold (Add (first, Var v)); logical = Lit 0 } in
        (v, Lit 0, blocks, Var v, block, true, Fun.id)
    | None ->
        let v = fresh e "rv_fan" in
        let of_member i = fold (subst_idx [ (fn.fbinder, Var v) ] i) in
        let block =
          { fn.ffactor with patch = of_member fn.ffactor.patch; logical = of_member fn.ffactor.logical }
        in
        let distinct = members_injective ~unit_name:e.unit_name fn in
        (v, fn.flo, fn.fhi, fold (Sub (Var v, fn.flo)), block, distinct, member_rounds e fn (Var v))
  in
  if distinct then Hashtbl.replace family_binders v ();
  Round_helpers.use_helper e m.round;
  let r = fresh e "rv_r" in
  let bits = place x r ~before:(fold (Add (x.parents, Mul (at, Lit m.units)))) ~checks:m.each in
  let qubits base =
    Add (Add (base, Mul (x.rounds, checks_of x x.parents)), Mul (Add (Mul (Var r, m.count), at), Lit m.each))
  in
  let trip = present (round e b block ~helper:m.round ~qubits ~bits) in
  (r, For (r, Lit 0, x.rounds, For (v, lo, hi, trip)))

(* One round as the scheduler runs it: every slot's helper one after another, then every member's. A slot of symbolic
   presence and a member under a mask count as present: an over-count, never an omission, so the idle count does not fall
   below what the wall time requires (C6 checks the scheduled loops against it), and the idle trip counts stay literal. *)
let wall_of_round (x : layout) : idx =
  let members = match x.members with Some m -> Mul (m.count, Lit (helper_span m.round)) | None -> Lit 0 in
  let add sum (s : slot) = if fold s.present = Lit 0 then sum else Add (sum, Lit (helper_span s.helper)) in
  fold (List.fold_left add members x.slots)

(* The maintenance of the data blocks that the extraction leaves alone. The members of a family count as idle too, an
   over-count. [rounds]: the binders of the emitted rounds, which C6 reads back. *)
let idle (e : env) (x : layout) : prog * (string list -> unit) =
  let covered = List.filter (fun (s : slot) -> not (is_port s.block)) x.slots in
  let phase = x.phase in
  if e.families = None then
    let blocks = List.map (fun (s : slot) -> (s.present, s.block.patch)) covered in
    (idle_maintenance ?phase e x.rounds blocks, ignore)
  else
    let blocks = List.map (fun (s : slot) -> (s.block.lfam, s.present, s.block.patch)) covered in
    let wall = if !explicit_maintenance then wall_of_round x else Lit 0 in
    let idle = idle_maintenance_families ?phase e ~wall x.rounds blocks in
    let certify loops =
      if idle <> Skip && loops <> [] then
        cadence_certs :=
          { cc_unit = e.unit_name; cc_loops = loops; cc_wall = fold (Mul (x.rounds, wall)) } :: !cadence_certs
    in
    (idle, certify)

let extract (e : env) (site : Qec_ast.extract_site) (x : layout) : prog =
  note_for_decode e site x;
  let define, bands = open_bands e site x in
  let members = Option.map (of_members e bands x) x.members |> Option.to_list in
  let idle, certify = idle e x in
  let slots = if !round_major && List.length x.slots > 1 then [ by_round e bands x ] else by_slot e bands x in
  let emitted = List.filter (fun (_, rounds) -> rounds <> Skip) in
  certify (List.map fst (members @ emitted slots));
  seq_all ((define :: List.map snd slots) @ List.map snd members @ [ idle ])

let expand_extract (e : env) (rounds : idx) (site : Qec_ast.extract_site option) : prog =
  let site =
    match site with Some site -> site | None -> refuse "an extraction must name its syndrome band"
  in
  let by_extractor = if e.families = None then !Expand_merge.extractor_extract e rounds site else None in
  match by_extractor with
  | Some rounds -> rounds
  | None -> extract e site (Extraction_layout.read e rounds site)
