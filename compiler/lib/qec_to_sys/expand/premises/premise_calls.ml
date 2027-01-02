(* `premise=NAME:GADGET`, the `call` kind: each call of GADGET, or of a copy of it, becomes one operation priced by
   `spec premise.NAME`, which the paper prices as a whole (Gidney2025's addition, lookup and phaseup times). It
   holds every data qubit that the gadget and its callees touch, so nothing uses them while it runs, and writes
   at its end every record band that they write. It replaces the gadget's own ancillas, factory states and
   syndrome decodes: its workspace is the declared one. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_premise

let report (name : string) ~(callee : string) ~(caller : string) sites bands (held : Address_range.range list)
    =
  let pretty (base, low, high) = Printf.sprintf "data[%s + %d .. %d]" (pp base) low high in
  Printf.eprintf
    "[sysc] premise %s: call of `%s` in `%s`: %d data qubits held (%s), %d record bands written\n%!" name
    callee caller (List.length sites)
    (String.concat ", " (List.map pretty held))
    (List.length bands)

(* The operation of the premise [name] for a call in [caller], whose record frame starts at [frame]. *)
let operation (program : Call_footprint.program) (name : string) ~(caller : string) ~(frame : idx)
    (callee : unit_) (args : idx list) : prog =
  let what = Printf.sprintf "%s in %s" callee.uname caller in
  let found = Call_footprint.of_call program ~what callee args in
  let held = Address_range.joined found.data in
  if held = [] then
    refuse "premise call `%s`: the callee touches no data qubit, so the operation has no site" what;
  let sites_of (base, low, high) =
    List.init (high - low + 1) (fun i -> QD (fold (Add (base, Lit (low + i)))))
  in
  let band_of (base, low, high) =
    BQ (Rec, Polynomial_forms.simplify (Sub (Add (base, Lit low), frame)), Lit (high - low + 1))
  in
  let sites = List.concat_map sites_of held in
  let bands = List.map band_of (Address_range.joined found.records) in
  premise_noted name;
  report name ~callee:callee.uname ~caller sites bands held;
  Hashtbl.replace premised (caller, "call:" ^ callee.uname) ();
  Op (Premise (name, sites, bands))

let in_unit (program : Call_footprint.program) ~(lowered : string -> unit) (caller : unit_) : unit_ =
  let frame = if List.mem qec_rec_frame caller.uformals then Var qec_rec_frame else Lit 0 in
  let rec go = function
    | Call (n, args) as call -> (
        match (premise_call_for n, Hashtbl.find_opt program.units n) with
        | Some name, Some callee ->
            lowered name;
            operation program name ~caller:caller.uname ~frame callee args
        | Some _, None -> refuse "premise call: `%s` (called in `%s`) is no unit" n caller.uname
        | None, _ -> call)
    | p -> map_bodies go p
  in
  { caller with ubody = go caller.ubody }

(* The units that the run reaches from the program, not through a premise. *)
let reached (program : Call_footprint.program) (units : unit_ list) : (string, unit) Hashtbl.t =
  let reached = Hashtbl.create 64 in
  let rec reach (u : unit_) =
    if not (Hashtbl.mem reached u.uname) then begin
      Hashtbl.replace reached u.uname ();
      let follow () = function
        | Call (n, _) when premise_call_for n = None -> Option.iter reach (Hashtbl.find_opt program.units n)
        | _ -> ()
      in
      fold_prog follow () u.ubody
    end
  in
  List.iter (fun (u : unit_) -> if u.uprogram then reach u) units;
  reached

(** [units] with the calls of the premises lowered. A gadget that only a premise's body calls keeps its body,
    since nothing runs it. *)
let lower ~(code : Code.block) (units : unit_ list) : unit_ list =
  if !premise_calls = [] then units
  else begin
    let program = Call_footprint.program ~code units in
    let reached = reached program units and lowered = Hashtbl.create 4 in
    let in_unit = in_unit program ~lowered:(fun name -> Hashtbl.replace lowered name ()) in
    let units = List.map (fun (u : unit_) -> if Hashtbl.mem reached u.uname then in_unit u else u) units in
    List.iter
      (fun (name, gadget) ->
        if not (Hashtbl.mem lowered name) then
          Printf.eprintf "[sysc] premise %s: no call of `%s` (or a copy) was found\n%!" name gadget)
      !premise_calls;
    units
  end
