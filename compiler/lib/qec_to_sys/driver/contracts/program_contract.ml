(* The program's own figures: its qubits and its running time, and its services with the background maintenance of its
   data blocks. *)

open Gexpr
open Sysc_ir

(* Each code's maintenance load and its data blocks at the point; None where their number does not evaluate. *)
type maintained = (Maintenance_contracts.load * int option) list

let maintained_blocks (t : Gadget_contract.t) (loads : Maintenance_contracts.load list) : maintained =
  let data = Gadget_contract.value_at t.point t.job.data_width in
  List.map
    (fun (l : Maintenance_contracts.load) ->
      ( l,
        match l.data_blocks with
        | Some b -> Gadget_contract.value_at t.point b
        | None -> Option.map (fun d -> (d + l.block_qubits - 1) / l.block_qubits) data ))
    loads

let over_blocks (blocks : maintained) (per_block : Maintenance_contracts.load -> int) : int option =
  List.fold_left
    (fun acc (l, n) -> match (acc, n) with Some a, Some n -> Some (a + (n * per_block l)) | _ -> None)
    (Some 0) blocks

let runtime (t : Gadget_contract.t) (scheduled : (unit_ * (Sys_ast.prog * idx)) list) : int =
  let span =
    match List.find_opt (fun ((u : unit_), _) -> u.uprogram) scheduled with
    | Some (_, (_, span)) -> span
    | None -> Lit 0
  in
  Gadget_contract.running_time t "program" [ t.point ] span

(** The data register, its blocks' measure qubits, and the live ancillas on top. *)
let qubits (t : Gadget_contract.t) (blocks : maintained) : int =
  let data = Gadget_contract.value_at t.point t.job.data_width in
  match (data, over_blocks blocks (fun l -> l.measure_qubits), t.qubits.q_program_live) with
  | Some d, Some m, Ok live -> d + m + live
  | _, _, Error why -> Gadget_contract.machine_qubits t "program" why
  | _ -> Gadget_contract.machine_qubits t "program" "the data register does not evaluate at the point"

(* of the program's part: the listing's figure where it is not above the scheduler's, and what it is made of *)
let own_part listed i (scheduler : int) : int * string =
  match listed with
  | Ok ((peaks : int array), (units : string list array)) when peaks.(i) <= scheduler -> (
      let holder u = if u = "program" then "its own operations" else "`" ^ u ^ "`" in
      ( peaks.(i),
        match units.(i) with
        | [] -> "the listing's calls"
        | l ->
            String.concat ", " (List.map holder l) ^ " at the printed contracts, each over its whole window"
      ))
  | _ -> (scheduler, "the scheduler's peak of the program, its callees at their printed peaks")

(** The root: the program's services plus the background maintenance of its data blocks, against the machine.
    A row is the service, the figure, the capacity, whether the figure is exact, and what it is made of.

    Two figures bound the program's part from above: the listing's (each call at its callee's printed contract
    over its whole printed window, read by [Sysc_qubits.root_peaks]) and the scheduler's (its own sweep, plus
    the load of the most patch blocks held). Neither is what the VM measures: a contract is the largest peak
    over a gadget's instances and is held over the whole window, and the VM adds the bodies' real profiles. So
    the root figure is an upper bound, reported with what it is made of, and the VM decides.

    It is exact in one case: the program's part is 0. The root is then the background maintenance alone,
    blocks x the declared load per block, which is what the VM charges for the whole run; only then is a root
    above the machine refused here. *)
let root (t : Gadget_contract.t) (blocks : maintained) ~(program : string)
    ~(contracts : (string * (string * int) list) list) (gadgets : Sys_ast.gadget list) (body : Sys_ast.prog) :
    (string * int * int * bool * string) list =
  let scheduler = Gadget_contract.services t program in
  let callee name =
    Option.map
      (fun values ->
        ( Array.map (fun (k, _) -> List.assoc k values) Contract_text.services,
          List.assoc "window_lo" values,
          List.assoc "window_hi" values ))
      (List.assoc_opt name contracts)
  in
  let listed = Gadget_qubits.root_services ~machine:t.job.machine ~params:t.point ~callee gadgets body in
  let row i x =
    let service = Contract_text.service_name i and capacity = t.capacity.(i) in
    let own, basis = own_part listed i x in
    match over_blocks blocks (fun l -> l.services.(i)) with
    | None -> (service, -1, capacity, false, "the background maintenance does not evaluate")
    | Some b when own = 0 ->
        if b > capacity then
          refuse
            "`derive-contracts`: the program holds %s %d at once, above the machine's %d: %d of the \
             background maintenance"
            service b capacity b;
        (service, b, capacity, true, "the background maintenance alone")
    | Some b ->
        let background = if b > 0 then Printf.sprintf ", %d of the background maintenance" b else "" in
        (service, own + b, capacity, false, Printf.sprintf "%d of %s%s" own basis background)
  in
  Array.to_list (Array.mapi row scheduler)
