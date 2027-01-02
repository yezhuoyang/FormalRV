(* P6 schedule, the load of each service over time. *)

open Sysc_ir
module S = Sys_ast
module M = Sysc_machine
open Service_demand

(* The load of each service as a step function: breakpoint -> load from there to
   the next breakpoint (0 before the first). *)
module IM = Map.Make (Int)

let profile : int IM.t array = Array.make M.n_services IM.empty

let level (m : int IM.t) (t : int) : int =
  match IM.find_last_opt (fun k -> k <= t) m with Some (_, v) -> v | None -> 0

(* Points in [t, t + dur) where the load may change, with the load there. *)
let window (m : int IM.t) (t : int) (dur : int) : (int * int) list =
  let inside = IM.to_seq_from (t + 1) m |> Seq.take_while (fun (k, _) -> k < t + dur) |> List.of_seq in
  (t, level m t) :: inside

let fits (cap : int array) (d : int array) (t : int) (dur : int) : int option =
  (* None when it fits at t; otherwise a later candidate start. *)
  let next = ref None in
  Array.iteri
    (fun i need ->
      if need > 0 && !next = None then begin
        if need > cap.(i) then
          refuse
            "one operation needs %d of the machine's %s, which is %d: a program with this operation needs a \
             machine with more"
            need M.service_names.(i) cap.(i);
        match List.find_opt (fun (_, l) -> l + need > cap.(i)) (window profile.(i) t (max dur 1)) with
        | None -> ()
        | Some (p, _) ->
            (* the next breakpoint after p is the earliest time the load can drop *)
            next :=
              Some
                (match IM.find_first_opt (fun k -> k > p) profile.(i) with
                | Some (k, _) -> k
                | None -> max_int)
      end)
    d;
  !next

(* The share of every service a unit schedules against.  With `recursion-share`, a self-recursive
   unit with k self calls per step gets 1/k: the VM times the k sequential child calls of a step
   with a symbolic rank by intervals, so their windows overlap and it charges their peaks together
   (`GADGET_PROFILE_NOT_ADMITTED`, exactly twice one leaf's routing).  The calls are
   sequential, so the share only serves that check. *)
let recursion_share = ref false
let cap_share = ref 1

(* Option `unit-share=N`: every unit but the program schedules against 1/N of every service, so
   that N calls of disjoint footprints, each reserving its derived profile, can run at once (the
   lanes of a program whose trips are proved independent). *)
let unit_share = ref 1

(* With `share-roots=G1+G2..`: the share applies only to these units and the units they call,
   transitively (filled by Sysc before P6); without it, to every unit but the program. *)
let share_units : (string, unit) Hashtbl.t option ref = ref None

(* The private-ancilla budget of authored unit [name]: with `unit-share=N`, a shared unit holds at
   most 1/N of [budget], as it schedules against 1/N of every service, so that N calls of it fit
   the machine at once (qubits are no scheduled service). *)
let share_budget (name : string) (budget : int option) : int option =
  let shared = !unit_share > 1 && match !share_units with Some t -> Hashtbl.mem t name | None -> true in
  if shared then Option.map (fun b -> b / !unit_share) budget else budget

(* Optimization `reserve-maintenance` (background maintenance; design 4.6a, F42): the VM charges
   every maintained block its `spec maintenance` load, for the data register over the whole
   program and for a `patch` request while it is live.  Without the option P6 chooses pitches
   against the whole machine and against trip peaks without those loads, so a loop packed to
   the limit is over it by the VM's count.  With the option:
   - `background_reserve`: the data register's load at the parameter point, taken off every
     capacity a unit is scheduled and checked against;
   - `patch_maintenance` (the block size and the load of one block): added, in `superposed`, to
     a trip's load from each `patch` request to its release (to the trip's end when it is not
     released in the segment). *)
let patch_maintenance : (int * int array) option ref = ref None

(* Option `patch-loads` (with `reserve-maintenance`): the list scheduler charges a `patch` request's
   maintenance from its request to its release as well.  Without it only C6 and `superposed` count
   it, so a unit placed in its own segment can hold more patches than the machine maintains, and
   holding back more of a service changes nothing (Pinnacle's `jonesFourT`: five |Y+> patches at once with a
   factory's four decoders, against 8 decoders left by the 158 maintained blocks).  A request starts
   only where its load fits from then on; its release gives the load back. *)
let patch_loads = ref false

(* With `patch-loads`, a unit's printed peaks can be its services and held patches swept together,
   as the VM counts them, not the sum of the two peaks: `patches_in_printed` names the units whose
   printed services already hold their patches' maintenance.  `patch_combined`: the unit's sweep so
   far; `patch_tight_ok`: every patch below it is counted in that sweep. *)
let patches_in_printed : (string, unit) Hashtbl.t = Hashtbl.create 16

(* ... and what such a unit's printed contract adds over that sweep: its blocks' load, where the sum fits the
   machine less the background reserve (Sysc's `services` prints exactly this).  A caller's sweep with its patches
   charges a callee its contract, as the VM does: charged its sweep alone, GidneyEkera2021's `unaryQROMSegCoh__r7`
   prints 2,727 decoders over a call of r6, whose contract is 2,767 (VM: 2,782). *)
let patch_extra : (string, int array) Hashtbl.t = Hashtbl.create 16
let patch_combined : int array = Array.make M.n_services 0
let patch_tight_ok = ref true
let segment_sweep : (int * int * int array * int) list ref = ref []
let background_reserve : int array option ref = ref None

(* Admission control's planning margin: units of each service P6 holds back from what it plans
   with, besides the background reserve; C6 checks the machine less the reserve only.  Set by Sysc
   from the `<service>-headroom` options and from C6 itself: a segment whose load C6 finds above
   the machine (a live patch's maintenance, which P6 places only in a pipelined loop's trips) is
   planned again with the excess held back. *)
let headroom : int array ref = ref (M.zero_services ())

(* The last load C6 found above the machine: the service, the excess and C6's message *)
let last_over : (int * int * string) option ref = ref None

(* `local-rounds` (Expand_checks.local_rounds): a round helper with an authored contract whose
   rounds go unrouted (its code one planar patch) is scheduled, and C6 re-checks it, within
   that contract as well as the machine.  Routes spread a
   routed round over time; an unrouted one packs its measurements and gates densely, and the VM
   admits a call only when the callee's profile is within its contract.  Set by `unit_`. *)
let round_contract : int array option ref = ref None

(* Options `maintenance-routing=K` and `maintenance-classical=K` (with background maintenance; set
   by Sysc): each round helper of a maintained code is scheduled, and C6 re-checks it, within K
   qubits/us of routing (K bits/us of classical data) as well as the machine.  The VM charges every
   maintained block its contracts' services for the whole run, so B blocks hold at most B * K.
   Without them a background round is scheduled against the whole machine, and B blocks need B
   times its peak: Gidney2025's seven yoked blocks under `derive-contracts` need 1,260,140 of the
   machine's 121,680 qubits/us of routing, and with their inner rounds unrouted their checks'
   measurements at once 7 x 59,080 bits/us of classical data.  The helper's printed contract and
   the body the VM measures are the capped schedule. *)
let background_caps : (string, int array) Hashtbl.t = Hashtbl.create 8

(* What P6 plans with ([margin]: less the planning margin `headroom` as well) *)
let capacity_with ~(margin : bool) (m : M.t) : int array =
  let c =
    Array.mapi
      (fun i c ->
        if c = max_int then c
        else begin
          let c = match !background_reserve with Some r -> max 0 (c - r.(i)) | None -> c in
          let c = if margin && i < Array.length !headroom then max 0 (c - !headroom.(i)) else c in
          if !cap_share <= 1 then c else c / !cap_share
        end)
      (M.capacity m)
  in
  match !round_contract with
  | Some k -> Array.mapi (fun i x -> if i >= Array.length k || (i = 6 && k.(i) = 0) then x else min x k.(i)) c
  | None -> c

let capacity_of = capacity_with ~margin:true

(* What C6 checks against: the machine less the background reserve, without the margin *)
let check_capacity_of = capacity_with ~margin:false

(* the refusal of an operation no later start fits: what it asks of each service against what is planned with *)
let unplaceable (cap : int array) (d : int array) (t : int) (dur : int) =
  refuse "the service model cannot place an operation (%s from %d ns for %d ns)"
    (String.concat ", "
       (List.filter_map
          (fun i ->
            if d.(i) > 0 then Some (Printf.sprintf "%s %d of %d" M.service_names.(i) d.(i) cap.(i)) else None)
          (List.init (Array.length d) Fun.id)))
    t dur

let place_probe ctx (d : int array) (earliest : int) (dur : int) : int =
  let cap = capacity_of ctx.m in
  let rec go t =
    match fits cap d t dur with
    | None -> t
    | Some nt -> if nt = max_int || nt <= t then unplaceable cap d t dur else go nt
  in
  go earliest

let add_range (m : int IM.t) (t : int) (u : int) (x : int) : int IM.t =
  (* add x on [t, u), touching only the breakpoints inside the range: the range is split out, mapped
     and joined back, rather than added key by key (an open range [t, infinity) of a request held
     from early on reaches every later breakpoint, and a key-by-key rebuild of each made the record
     fan-out of Jacinto2026's unlookup take minutes) *)
  let m = IM.add t (level m t) m in
  let m = if u = max_int then m else IM.add u (level m u) m in
  if u <> max_int && u <= t then m
  else
    let below, at_t, above = IM.split t m in
    let mid, at_u, rest = if u = max_int then (above, None, IM.empty) else IM.split u above in
    let disjoint _ a _ = Some a in
    let low = match at_t with Some v -> IM.add t (v + x) below | None -> below in
    let high = match at_u with Some v -> IM.add u v rest | None -> rest in
    IM.union disjoint (IM.union disjoint low (IM.map (fun v -> v + x) mid)) high

let commit (d : int array) (t : int) (dur : int) =
  Array.iteri (fun i x -> if x > 0 && dur > 0 then profile.(i) <- add_range profile.(i) t (t + dur) x) d

let place ctx (d : int array) (earliest : int) (dur : int) : int =
  let t = place_probe ctx d earliest dur in
  commit d t dur;
  t

(* `patch-loads`: a load held from [t] on, until a later `open_load` of its negative *)
let open_load (d : int array) (t : int) (sign : int) =
  Array.iteri (fun i x -> if x > 0 then profile.(i) <- add_range profile.(i) t max_int (sign * x)) d

(* the first start from [t] where [d] fits for [dur] and [held] fits from then on *)
let rec place_holding ctx (d : int array) (held : int array) (t : int) (dur : int) : int =
  let cap = capacity_of ctx.m in
  let t = place_probe ctx d t dur in
  match fits cap held t (1 lsl 60) with
  | None -> t
  | Some nt when nt = max_int || nt <= t ->
      refuse "the machine cannot maintain this patch beside those already held"
  | Some nt -> place_holding ctx d held nt dur

(* Admission control: an operation waits for what the VM charges it.  The VM charges a streamed decode's decoders over [start - window, end], the decoder reading
   the rounds of its window while they run (docs/design/STREAMED_DECODE.md), and it counts a loop's
   trips as wide as from the earliest such window: a trip whose decode reads rounds run before the
   trip began is wider than its span.  P6 charged a decode's decoders over its own span and a
   loop's trips over their span, so where it packed decodes to the limit the VM counted more
   decoders than the machine has (Gidney2025 at 1,240 decoders: 289 decodes 51 ns apart, each
   reading a window of 106,700 ns, 1,300 by the VM's count).  An item's [lead] is how long before
   its start it holds its decoders: a streamed decode's window, a packed loop's earliest, 0 for
   every other item. *)
let decoder_part (d : int array) : int array * int array =
  let dec = Array.make (Array.length d) 0 and rest = Array.copy d in
  dec.(2) <- d.(2);
  rest.(2) <- 0;
  (dec, rest)

(* As [fits], the decoders from [t - lead]: a later start moves the window with it *)
let fits_lead (cap : int array) (d : int array) (t : int) (dur : int) (lead : int) : int option =
  if lead = 0 || d.(2) = 0 then fits cap d t dur
  else
    let dec, rest = decoder_part d in
    match fits cap rest t dur with
    | Some n -> Some n
    | None ->
        let s = max 0 (t - lead) in
        Option.map (fun n -> if n = max_int then n else n + lead) (fits cap dec s (t + dur - s))

(* As [commit] ([sign] -1 takes the load off again), the decoders from [t - lead] *)
let commit_lead (d : int array) (t : int) (dur : int) (lead : int) (sign : int) =
  let add (x : int array) a b =
    Array.iteri (fun i v -> if v > 0 && b > a then profile.(i) <- add_range profile.(i) a b (sign * v)) x
  in
  if lead = 0 || d.(2) = 0 then add d t (t + dur)
  else
    let dec, rest = decoder_part d in
    add rest t (t + dur);
    add dec (max 0 (t - lead)) (t + dur)

let probe_lead ctx (d : int array) (earliest : int) (dur : int) (lead : int) : int =
  if lead = 0 || d.(2) = 0 then place_probe ctx d earliest dur
  else begin
    let cap = capacity_of ctx.m in
    let rec go t =
      match fits_lead cap d t dur lead with
      | None -> t
      | Some nt -> if nt = max_int || nt <= t then unplaceable cap d t dur else go nt
    in
    go earliest
  end

let place_lead ctx (d : int array) (earliest : int) (dur : int) (lead : int) : int =
  let t = probe_lead ctx d earliest dur lead in
  commit_lead d t dur lead 1;
  t

(* The live ancilla count while a segment runs: a placed request is live from its
   start until its release is placed (a step function over [t, infinity)). *)
let live_profile : int IM.t ref = ref IM.empty
let live_events : (int * int) list ref = ref []

let live_fits (budget : int) (l0 : int) (t : int) (n : int) : bool =
  let pts = (t, level !live_profile t) :: List.of_seq (IM.to_seq_from (t + 1) !live_profile) in
  List.for_all (fun (_, l) -> l0 + l + n <= budget) pts

(* The highest live level over [a, b). *)
let max_level_in (m : int IM.t) (a : int) (b : int) : int =
  (* the breakpoints in (a, b) only: keys are ascending, so the walk stops at b *)
  Seq.fold_left
    (fun acc (_, v) -> max acc v)
    (level m a)
    (Seq.take_while (fun (k, _) -> k < b) (IM.to_seq_from (a + 1) m))

(* `late-items`: every item of a segment that holds no ancillas of its own (packed loops and
   calls, one-qubit gates, measurements, frames, and ancilla requests and releases) moves as
   late as the items after it allow, not only parities and decodes.  Work whose result waits
   anyway (merges before a magic state's arrival) then uses its blocks late, which shortens the
   port windows a pipelined caller sees. *)
let late_items = ref false

(* `late-holders` (with `late-items`): packed calls and loops that hold ancillas move as well, so a
   gate and its rounds wait for a state the same cell is waiting for.  On surgery cells this made
   GE2021's MAJ pitch worse (4.6d); on transversal cells it lets the cells overlap: measure per paper. *)
let late_holders = ref false

(* `late-requests` (with `late-items`): a magic request moves too, toward the item that uses its state, so a state
   requested ahead (`prefetch-requests`) arrives a factory latency before its use instead of waiting in its blocks.
   Its workspace release moves too, also under `prompt-releases`, to the unit's end: a cost in the peak the VM
   checks, which a pass moving the release with its request would remove. *)
let late_requests = ref false

(* `frame-layers`: a loop whose body only updates Pauli frames has trips that commute whatever their
   addresses, since Pauli frames commute and each trip only reads its records, so they overlap as far as
   the classical service allows (GE21 F26, a word's targets updated one by one).  The VM decides. *)
let frame_layers = ref false
let frames_only_loop = ref false

let rec only_frames : prog -> bool = function
  | Skip -> true
  (* `software-frames`: a guard's read of the table (its selection, the guard itself) waits for every earlier update,
     so trips that read it do not commute with trips that update it *)
  | (Op (Frame (_, [])) | Guard _ | GuardNot _) when !software_frames -> false
  (* without `software-frames` an update holds its targets (QUBIT_BUSY), so trips sharing one may not overlap *)
  | Op (Frame (_, _ :: _)) when not !software_frames -> false
  | Op (Frame _) -> true
  | Seq _ as p -> List.for_all only_frames (items p)
  | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> only_frames b
  | Cases (_, arms) -> List.for_all (fun (_, b) -> only_frames b) arms
  | _ -> false

(* `early-readouts` (with `late-items`): a measurement of the program or a gadget keeps its list-scheduled
   start. Moved late, a qubit whose work is done waits unmeasured (a lattice split's strip, a merge's
   helper, a block's rest of readout), which costs idle noise and saves nothing: the qubit stays allocated
   until its release either way. A loop of measurements only (a block's rest of readout, one loop per run
   of qubits, Expand_extract.rest_of_block) stays too. A round helper's or a merge round unit's own check
   measurements still move: their place is the round's layout, which the calls' overlap depends on
   (Zhou2025's merged rounds lose their overlap, 1.2 to 1.5 ms a round, when they stay). *)
let early_readouts = ref false

let rec measures_only : S.prog -> bool = function
  | S.Op o -> ( match o.S.kind with S.Measure _ -> true | _ -> false)
  | S.Seq (a, b) -> measures_only a && measures_only b
  | S.ForRange (_, _, _, _, b) -> measures_only b
  | _ -> false

(* `prompt-releases` (with `late-items`): a release stays where the list scheduler placed it,
   after the last use of its ancillas.  A release that moves later frees nothing sooner and
   lets nothing else start sooner: it only keeps its ancillas live, and counted in the unit's
   peak, for longer.  Otherwise Gidney2025's adder cell holds its factory's workspace (24,336 qubits) to
   the cell's end, 490 us, where the state is delivered after 150 us. *)
let prompt_releases = ref false

(* Optimization `late-prep` (off unless named; with `late-items`).  The list scheduler starts an
   item as early as its inputs allow, and without this option the late pass moves only items
   that hold no ancillas of their own.  The preparation of a fresh logical ancilla (its patch's
   request, its encoder and its first rounds, which hold the rounds' measure qubits) then runs
   when its unit starts, and the patch waits, maintained, for its first use: in Gidney2025's adder
   cell both |Y+> patches of the carry's CNOTs are held from the cell's start, 150 us before
   the cell's magic state arrives, for 297 and 399 us.  With this option the late pass also
   moves the rounds that follow a preparation (the loop `Expand_maintenance.reencode` writes, known by
   its binder) when the block is no data block, to the latest start before the first later
   item that conflicts with them (the block's first use), inside the services and the live
   budget at the new place; rounds with no later use stay.  The patch's request and its
   encoder follow by the existing rules.  The rounds of a merge's extraction are not moved:
   they are the rounds of one merged block and stay together.  Order is kept as for every
   late move: the rounds still end before each later item that depends on them starts. *)
let late_prep = ref false

let note_live (t : int) (dl : int) =
  live_events := (t, dl) :: !live_events;
  live_profile := add_range !live_profile t max_int dl

(* The peak load of every service over the current segment. *)
let segment_peaks () : int array = Array.map (fun m -> IM.fold (fun _ v acc -> max acc v) m 0) profile
let last_peaks : (string, int array) Hashtbl.t = Hashtbl.create 8

(* The peak of every service over all segments of the unit being scheduled, and the
   services an operation of symbolic demand (placed alone, unmeasured) may use. *)
let unit_peaks : int array = Array.make M.n_services 0
let unit_symbolic : bool array = Array.make M.n_services false

(* The unit's peaks raised to those of [times] uses of [services] at once *)
let raise_unit_peaks ?(times = 1) (services : int array) : unit =
  Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (times * x)) services

let last_symbolic : (string, bool array) Hashtbl.t = Hashtbl.create 8

(* A decode job of symbolic width still holds exactly one decoder, and its classical rate,
   bits over (input phase + latency), never exceeds one job's decoder bandwidth: those are
   its derived demands when the machine declares that bandwidth. *)
let decoder_bw_bound : int option ref = ref None

let note_symbolic (o : op) =
  let mark = List.iter (fun i -> unit_symbolic.(i) <- true) in
  match o with
  | Meas _ | Frame _ | Parity _ -> mark [ 3 ]
  | Decode _ when !decoder_bw_bound <> None ->
      unit_peaks.(2) <- max unit_peaks.(2) 1;
      unit_peaks.(3) <- max unit_peaks.(3) (Option.get !decoder_bw_bound)
  | Decode _ -> mark [ 2; 3 ]
  | ReqA _ -> mark [ 5 ]
  | Rotate _ -> mark [ 1; 2; 3 ]
  | _ -> mark [ 0; 1; 2; 3; 4; 5; 6 ]

let reset () =
  frames_only_loop := false;
  Array.fill profile 0 (Array.length profile) IM.empty;
  recursion_share := false;
  cap_share := 1;
  patch_maintenance := None;
  background_reserve := None;
  headroom := M.zero_services ();
  last_over := None;
  round_contract := None;
  Hashtbl.reset background_caps;
  live_profile := IM.empty;
  live_events := [];
  late_items := false;
  late_holders := false;
  late_requests := false;
  patch_loads := false;
  Hashtbl.reset patches_in_printed;
  Array.fill patch_combined 0 (Array.length patch_combined) 0;
  patch_tight_ok := true;
  segment_sweep := [];
  frame_layers := false;
  early_readouts := false;
  prompt_releases := false;
  late_prep := false;
  Hashtbl.reset last_peaks;
  Array.fill unit_peaks 0 (Array.length unit_peaks) 0;
  Array.fill unit_symbolic 0 (Array.length unit_symbolic) false;
  Hashtbl.reset last_symbolic;
  decoder_bw_bound := None;
  Hashtbl.reset patch_extra;
  unit_share := 1;
  share_units := None
