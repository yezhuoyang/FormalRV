(* The statements of a merge, run on a stabilizer state: the slots' blocks, their edges and the bridges, at given
   values of the source cells. *)

open Gexpr
open Sysc_ir
open Fragment_simulation
module T = Sysc_stab
module Names = Extractor_names
module Slots = Extractor_slots

type operator = (int * Code.pauli) list (* on the qubits of the state *)

(* The product of rows of one letter: a qubit in two of them cancels. *)
let times (rows : operator list) : operator =
  let sites = Hashtbl.create 64 in
  let toggle (q, pauli) =
    if Hashtbl.mem sites q then Hashtbl.remove sites q else Hashtbl.replace sites q pauli
  in
  List.iter (List.iter toggle) rows;
  List.sort compare (List.of_seq (Hashtbl.to_seq sites))

type t = {
  slots : Slots.t;
  state : T.t;
  qubits : (string, int) Hashtbl.t;
  product : operator; (* times X on the bridge to the first slot left out *)
  known : (string, bool) Hashtbl.t; (* source cells, and parities of them *)
  measured : (string, T.aff) Hashtbl.t; (* measured records, and parities with them *)
  readouts : (string, T.aff) Hashtbl.t; (* of edges, by qubit *)
  left_out : (string, unit) Hashtbl.t; (* the guard cells of the slots left out *)
  frames : (string * bool) list; (* the calls that correct a logical: on a port's block or on data *)
  mutable value : T.aff option option;
      (* the product in the round's state: read before the first edge is read out (the readout follows the last
         round; with slots left out the product holds the bridge to the first of them) *)
  mutable missing : int; (* the records of slots left out that the outcome's parity names *)
  mutable flip : bool; (* planted: the next guard cell is flipped *)
}

type record = Known of bool | Measured of T.aff | Unwritten

let what r = r.slots.what
let qubit r key = Hashtbl.find r.qubits key
let sign r = T.sign_of r.state

let record ?absolute r sub band i =
  let key = Names.cell ?absolute sub band i in
  match (Hashtbl.find_opt r.known key, Hashtbl.find_opt r.measured key) with
  | Some v, _ -> Known v
  | None, Some a -> Measured a
  | None, None -> Unwritten

let product_value r = match r.value with Some value -> value | None -> sign r r.product

(* A measurement of one qubit: an edge's readout. *)
let read_out r sub basis target into =
  let key = Names.qubit sub target in
  match Hashtbl.find_opt r.qubits key with
  | None -> ()
  | Some q ->
      if r.value = None then r.value <- Some (sign r r.product);
      let a = T.measure r.state [ (q, match basis with Sys_ast.BX -> Code.PX | Sys_ast.BZ -> Code.PZ) ] in
      Hashtbl.replace r.measured (Names.cell sub into 0) a;
      Hashtbl.replace r.readouts key a

(* A parity of the cells of [band] over [v] < [count] where [mask] is odd. *)
let parity r sub (v, count, mask) band into =
  let number = Names.number ~what:(what r) in
  let known = ref false and measured = ref None and unwritten = ref 0 in
  for at = 0 to number sub count - 1 do
    let sub = (v, Lit at) :: sub in
    if number sub mask mod 2 = 1 then
      for i = 0 to Names.width ~what:(what r) sub band - 1 do
        match record r sub band i with
        | Known b -> known := !known <> b
        | Measured a -> measured := Some (T.axor (Option.value ~default:(T.aconst false) !measured) a)
        | Unwritten -> incr unwritten
      done
  done;
  let into = Names.cell sub into 0 in
  (* cells of the slots left out: a parity of theirs alone is left out, the outcome's is read without them *)
  if !unwritten > 0 then begin
    if Slots.all_run r.slots then
      mismatch "%s: a parity reads %d records that nothing wrote" (what r) !unwritten;
    if into = Names.outcome r.slots.merge.outcome then r.missing <- !unwritten
  end;
  match !measured with
  | Some a -> Hashtbl.replace r.measured into (if !known then T.aflip a else a)
  | None when !unwritten > 0 -> ()
  | None ->
      Hashtbl.replace r.known into (!known <> r.flip);
      r.flip <- false

(* Whether the body of a guard runs, and the one measured record that decides it. *)
let guard r ?cond sub bands =
  List.fold_left
    (fun (runs, cond) band ->
      if Names.width ~what:(what r) sub band <> 1 then
        mismatch "%s: a guard on a band of several records" (what r);
      match (record r sub band 0, cond) with
      | Known v, _ -> (runs && v, cond)
      | Measured a, None -> (runs, Some a)
      | Measured _, Some _ -> mismatch "%s: a guard on two measured records" (what r)
      | Unwritten, _ ->
          if Slots.all_run r.slots then mismatch "%s: a guard reads a record that nothing wrote" (what r);
          (false, cond))
    (true, cond) bands

(* A call of a round unit: it measures the unit's rows at the call's operands, connected by the cells it names. *)
let round_call r sub name args =
  let operands = Slots.operands_of_call ~what:(what r) sub name args in
  let unit_ = Option.get (Slots.unit_certificate name) in
  let slot =
    match Slots.slot_of r.slots.merge operands with
    | Some s -> s
    | None -> mismatch "%s: a call of `%s` on edges that are no slot's" (what r) name
  in
  let connected guard =
    match record ~absolute:true r operands (unit_.cell guard) 0 with
    | Known v -> v
    | _ -> mismatch "%s: slot %d reads a guard cell that no parity of source cells wrote" (what r) slot
  in
  let site guarded (target, letter) =
    if not (Option.fold ~none:true ~some:connected (List.assoc_opt target guarded)) then None
    else
      let key = Names.qubit operands target in
      match Hashtbl.find_opt r.qubits key with
      | Some q -> Some (q, letter)
      | None ->
          mismatch "%s: slot %d names a qubit outside its block, its edges and its bridges (%s)" (what r) slot
            key
  in
  if slot < r.slots.run then
    Array.iter
      (fun (row : Extractor_records.row) ->
        let sites = List.filter_map (site row.guarded) row.sites in
        Hashtbl.replace r.measured
          (Names.cell ~absolute:true operands row.outcome 0)
          (T.measure r.state sites))
      unit_.rows

(* A correction by a declared logical row of the block at [base]. *)
let correct r ?cond sub ~port label base =
  let label = Names.number ~what:(what r) sub label in
  let key base = (if port then "A:" else "D:") ^ Names.index sub base in
  if not (Hashtbl.mem r.qubits (key base)) then begin
    if Slots.all_run r.slots then mismatch "%s: a correction on a block that is no slot's" (what r)
  end
  else if not (Extractor_plant.planted No_corrections) then
    let { code; letter; _ } : Lp_extractor.t = r.slots.extractor in
    let cond = Option.value ~default:(T.aconst true) cond in
    List.iter
      (fun (i, pauli) -> T.apply_pauli_if r.state (qubit r (key (Add (base, Lit i)))) pauli cond)
      (Surgery_algebra.logical_row code letter label).sites

let rec run ?cond r sub (p : prog) : unit =
  match p with
  | Skip | Def _ | IDef _ | Op (G1 _ | G2 _ | Decode _) -> ()
  | Seq _ -> List.iter (run ?cond r sub) (Sysc_ir.items p)
  | For (v, lo, hi, body) ->
      let lo = Names.number ~what:(what r) sub lo and hi = Names.number ~what:(what r) sub hi in
      let one_round = List.mem v r.slots.merge.round_binders in
      for i = lo to (if one_round then min hi (lo + 1) else hi) - 1 do
        run ?cond r ((v, Lit i) :: sub) body
      done
  | Op (Meas (basis, target, into)) -> read_out r sub basis target into
  | Op (Parity (_, _, _, [ BS _ ], into, _)) when Hashtbl.mem r.left_out (Names.cell sub into 0) -> ()
  | Op (Parity (v, count, mask, [ band ], into, _)) -> parity r sub (v, count, mask) band into
  | Op _ -> mismatch "%s: an operation its statements are not read to hold" (what r)
  | Guard (bands, body) ->
      let runs, cond = guard r ?cond sub bands in
      if runs then run ?cond r sub body
  | Call (name, args) when Hashtbl.mem Window_slots.extractor_unit_records name -> round_call r sub name args
  | Call (name, [ label; base ]) when List.mem_assoc name r.frames ->
      correct r ?cond sub ~port:(List.assoc name r.frames) label base
  | Call (name, _) when Expand_env.is_round_helper name -> ()
  | Call (name, _) -> mismatch "%s: a call of `%s`" (what r) name
  | GuardNot _ | Cases _ -> mismatch "%s: a negated guard or a case" (what r)
