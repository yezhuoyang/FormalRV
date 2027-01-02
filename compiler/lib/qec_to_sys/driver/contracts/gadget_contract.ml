(* The values of a gadget's derived contract: each a bound over the instances that are called at the point, read from
   the tables that the scheduler filled.

   - `runtime`: the span over the unit's instance box;
   - `service_window`: from the first to the last busy item;
   - the services: the printed peaks, callees at their own printed peaks;
   - `qubits`: the borrowed and the live qubits.

   A maintained patch is charged by the VM to the frame that holds it (the load and the measure qubits of the patch
   code's maintenance contract, per block), so both are added for the most patch blocks held at once. *)

open Gexpr
open Sysc_ir

type t = {
  job : Compile_job.t;
  boxes : Instance_boxes.t;
  point : Sysc_box.env; (* the sizes the program is compiled at *)
  capacity : int array; (* the machine's services *)
  patch : Maintenance_contracts.load option; (* of one block of a maintained patch *)
  qubits : Gadget_qubits.qubits_contracts;
  mutable fallback : (string * string * string) list; (* unit, service, why: printed at capacity *)
  mutable at_machine : (string * string) list; (* `qubits` printed at the machine's value, and why *)
  mutable over_capacity : string list; (* services above the machine's, the latest first *)
}

let value_at (point : Sysc_box.env) (e : idx) : int option = Sysc_box.upper point (fold e)

let make ({ machine; maintain; code; data_width; _ } as job : Compile_job.t) (boxes : Instance_boxes.t)
    ({ loads; units = rounds; _ } : Maintenance_contracts.t) (gadgets : Sys_ast.gadget list)
    (body : Sys_ast.prog) : t =
  let point = (Option.get boxes.boxes).Sysc_box.params in
  let patch =
    if not maintain then None
    else List.find_opt (fun (l : Maintenance_contracts.load) -> l.code_name = code.Code.name) loads
  in
  let qubits =
    Stage_trace.timed "C1 qubits" (fun () ->
        Gadget_qubits.qubits_contracts
          ~region:(Compile_job.has job "region-qubits")
          ~machine
          ~patch:
            (Option.map (fun (l : Maintenance_contracts.load) -> (l.block_qubits, l.measure_qubits)) patch)
          ~params:point
          ~roots:(List.map (fun ((u : unit_), _) -> u.uname) rounds)
          ~footprint:(fun name -> Option.join (Hashtbl.find_opt Footprints.contract_footprints name))
          ~data_register:(value_at point data_width) ~helper:(Compile_job.helper_qubits job) gadgets body)
  in
  {
    job;
    boxes;
    point;
    capacity = Sysc_machine.capacity machine;
    patch;
    qubits;
    fallback = [];
    at_machine = [];
    over_capacity = [];
  }

let note_fallback t name i why = t.fallback <- (name, Contract_text.service_name i, why) :: t.fallback

(** `qubits` at the machine's value, for the reason [why]. *)
let machine_qubits t name why : int =
  t.at_machine <- (name, why) :: t.at_machine;
  t.job.machine.Sysc_machine.qubits

(* the most blocks of maintained patches held at once; None where they have no literal size *)
let patch_blocks t name : int option =
  match t.patch with
  | None -> Some 0
  | Some l ->
      Option.map
        (fun q -> (q + l.block_qubits - 1) / l.block_qubits)
        (Option.join (Hashtbl.find_opt Footprints.printed_patch_peaks name))

(* the program's own arguments: those that the compiler adds, `rv_…`, say nothing to its author *)
let arguments_text t name : string =
  Instance_boxes.env t.boxes name
  |> List.filter (fun (k, _) -> not (List.mem_assoc k t.point || String.starts_with ~prefix:"rv_" k))
  |> List.map (fun (k, i) -> k ^ " in " ^ Sysc_box.pretty i)
  |> String.concat ", "

let running_time t name envs (span : idx) : int =
  match Sysc_box.upper_over envs (fold span) with
  | Some v -> v
  | None ->
      refuse
        "the running time of `%s` has no bound at the given sizes: it is `%s` ns%s; give a value to every \
         size in it"
        name
        (pp (fold span))
        (match arguments_text t name with "" -> "" | arguments -> ", called with (" ^ arguments ^ ")")

(** The six printed peaks: the scheduler's, and the maintenance load of the patches held. *)
let services t name : int array =
  let printed =
    Option.value ~default:(Sysc_machine.zero_services ())
      (Hashtbl.find_opt Derived_contract.printed_services name)
  in
  let fallbacks =
    List.filter (fun (i, _) -> i < 6) (Table_lists.find Derived_contract.printed_fallbacks name)
  in
  List.iter (fun (i, why) -> note_fallback t name i why) fallbacks;
  let blocks = patch_blocks t name in
  Array.init 6 (fun i ->
      if List.mem_assoc i fallbacks then t.capacity.(i)
      else
        match (t.patch, blocks) with
        | None, _ -> printed.(i)
        (* `patch-loads`: the sweep reads one trip of a loop, so it is printed only where the sum of the peak and
           the patches' load does not fit the machine; a sweep too low for overlapping trips is a refused listing *)
        | Some _, _ when Hashtbl.mem Service_load.patches_in_printed name -> (
            (* the scheduler decided it (`Service_load.patch_extra`), so that callers charged what is printed here *)
            printed.(i)
            + match Hashtbl.find_opt Service_load.patch_extra name with Some e -> e.(i) | None -> 0)
        | Some l, Some b -> printed.(i) + (b * l.services.(i))
        | Some l, None ->
            if l.services.(i) = 0 then printed.(i)
            else (
              note_fallback t name i "maintained patches of no literal size";
              t.capacity.(i)))

(* a gadget contract above the machine is refused, as an authored one is; the program has no service contract: its
   peaks go to the root pre-check, and the VM decides *)
let check_capacity t name (peaks : int array) : unit =
  Array.iteri
    (fun i x ->
      if x > t.capacity.(i) then
        t.over_capacity <-
          Printf.sprintf "`%s` holds %s %d at once, above the machine's %d" name
            (Contract_text.service_name i) x t.capacity.(i)
          :: t.over_capacity)
    peaks

(* at one instance: the latest end of a busy item, within that instance's span *)
let busy_end (env : Sysc_box.env) (ends : idx list) ~(span : idx) ~(runtime : int) : int =
  let latest =
    List.fold_left
      (fun acc e -> match (acc, value_at env e) with Some a, Some b -> Some (max a b) | _ -> None)
      (Some 0) ends
  in
  match (latest, value_at env span) with
  | Some h, Some r -> min h r
  | Some h, None -> h
  | None, Some r -> r
  | None, None -> runtime

let busy_window t name envs ~span ~runtime : int * int =
  match Hashtbl.find_opt Derived_contract.printed_windows name with
  | Some (first, (_ :: _ as ends)) when patch_blocks t name <> None ->
      let last =
        List.fold_left (fun acc env -> max acc (min (busy_end env ends ~span ~runtime) runtime)) 0 envs
      in
      (min first last, last)
  | _ -> (0, runtime)

let qubits_of t name : int =
  match (List.assoc_opt name t.qubits.q_gadgets, Compile_job.helper_qubits t.job name) with
  | Some (q, None, _), _ -> q
  | Some (q, Some why, _), _ ->
      ignore (machine_qubits t name why);
      q
  | None, Some h -> h
  | None, None -> machine_qubits t name "the listing holds no call of it"

(** The fields of a gadget's contract and their values. *)
let values t (name : string) (span : idx) : (string * int) list =
  let envs = Instance_boxes.envs t.boxes name in
  let runtime = running_time t name envs span in
  let peaks = services t name in
  check_capacity t name peaks;
  let first, last = busy_window t name envs ~span ~runtime in
  let qubits = qubits_of t name in
  [ ("qubits", qubits); ("runtime", runtime); ("window_lo", first); ("window_hi", last) ]
  @ Array.to_list (Array.mapi (fun i x -> (Contract_text.service_name i, x)) peaks)
