(* A merge as emitted (`Extractor_records.merge`), run on a stabilizer state at four patterns of its source cells: its first
   slots when it has more than four. The statements are run as written: the guards' parities on the source cells,
   one round (each call measuring its unit's rows at the operands the call passes, connected by the cells the call
   names), the round's outcome parity, the readout of the edges, the corrections under their records and cells.
   Then:
   - the outcome bit is the value of the product (times X on the bridge to the first slot left out);
   - every logical's conjugate row is as it was: +1 when it commutes with the product, and the product of two that
     do not;
   - a check of the product's letter has its first value, a check of the other letter the parity of the readouts
     of its connected edges. *)

open Fragment_simulation
module T = Sysc_stab
module Run = Extractor_run
module Slots = Extractor_slots

let check_outcome (r : Run.t) pattern =
  let slots = r.slots in
  let outcome =
    match Hashtbl.find_opt r.measured (Extractor_names.outcome slots.merge.outcome) with
    | Some a -> a
    | None -> mismatch "%s: the first round writes no outcome" slots.what
  in
  let left_out = (Slots.count slots - slots.run) * Lp_extractor.vertices slots.extractor in
  if r.missing <> left_out then
    mismatch "%s: the outcome's parity reads %d records of the slots left out, their vertex checks are %d"
      slots.what r.missing left_out;
  match Run.product_value r with
  | Some a when a = outcome -> ()
  | Some _ -> mismatch "%s: the outcome is not the product's value (pattern %d)" slots.what pattern
  | None -> mismatch "%s: the product is not measured (pattern %d)" slots.what pattern

let on_block (r : Run.t) s (o : Code.oper) = Extractor_start.block_sites r.slots r.qubits s o.sites

(* [connected]: of each slot, the guards that connect. *)
let check_conjugates (r : Run.t) connected pattern =
  let { code; letter; _ } : Lp_extractor.t = r.slots.extractor in
  let conjugates = Array.of_list (if letter = Qppm_ast.X then code.log_z else code.log_x) in
  let crossed = Lp_extractor.conjugate_sites r.slots.extractor in
  let kept sites = Run.sign r sites = Some (T.aconst false) in
  let flipped = ref [] in
  Array.iteri
    (fun s guards ->
      Array.iteri
        (fun i row ->
          let sites = on_block r s row in
          let crossings = List.length (List.filter (fun (_, guard) -> guards.(guard)) crossed.(i)) in
          if crossings mod 2 = 1 then flipped := (s, i, sites) :: !flipped
          else if not (kept sites) then
            mismatch "%s: the conjugate of logical %d of slot %d is not kept (pattern %d)" r.slots.what i s
              pattern)
        conjugates)
    connected;
  match List.rev !flipped with
  | [] -> ()
  | (_, _, first) :: rest ->
      List.iter
        (fun (s, i, sites) ->
          if not (kept (Run.times [ first; sites ])) then
            mismatch
              "%s: the product of two conjugates (logical %d of slot %d with the first) is not kept (pattern \
               %d)"
              r.slots.what i s pattern)
        rest

(* The parity of the readouts of the edges of slot [s] that connect to check [c]. *)
let readout_parity (r : Run.t) edges s c =
  List.fold_left
    (fun a edge ->
      match Hashtbl.find_opt r.readouts (Slots.edge r.slots s edge) with
      | Some readout -> T.axor a readout
      | None -> mismatch "%s: an edge of slot %d is not read" r.slots.what s)
    (T.aconst false) (Hashtbl.find_all edges c)

let check_stabilizers (r : Run.t) first connected pattern =
  let { code; checks; _ } : Lp_extractor.t = r.slots.extractor in
  Array.iteri
    (fun s guards ->
      let edges = Hashtbl.create 256 in
      Array.iter
        (fun (c : Lp_extractor.check) ->
          Array.iteri
            (fun j guard -> if guard >= 0 && guards.(guard) then Hashtbl.add edges c.cindex c.cedges.(j))
            c.cguards)
        checks;
      List.iteri
        (fun c (check : Code.oper) ->
          let expected =
            match Hashtbl.find_opt first (s, c) with Some a -> a | None -> readout_parity r edges s c
          in
          if T.sign_of r.state ~negative:check.negative (on_block r s check) <> Some expected then
            mismatch "%s: check %d of slot %d is not as the readouts leave it (pattern %d)" r.slots.what c s
              pattern)
        code.stabs)
    connected

let check_pattern (slots : Slots.t) pattern =
  let { run = r; selected; first } : Extractor_start.t = Extractor_start.prepare slots pattern in
  Run.run r [] slots.merge.opening;
  Run.run r [] slots.merge.extraction;
  check_outcome r pattern;
  Run.run r [] slots.merge.readout;
  let connected = Array.map (Lp_extractor.guard_values slots.extractor) selected in
  check_conjugates r connected pattern;
  check_stabilizers r first connected pattern

(* Gives whether the merge was run at its first slots alone. *)
let check (merge : Extractor_records.merge) : bool =
  let slots = Slots.of_merge merge in
  List.iter (check_pattern slots) Extractor_start.patterns;
  not (Slots.all_run slots)
