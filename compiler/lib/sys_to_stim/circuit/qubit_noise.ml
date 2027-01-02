(* The noise of each qubit over its time: idle between operations, busy during them, and the channels that a
   rule puts before or after one.  Idle and spectator noise is integrated over the gap since the qubit's last
   activity and written just before its next operation, so a longer gap is exactly a larger channel. *)

module E = Sys_expand
module P = Noise_profile
module PL = Pauli_lindblad

type qubit = {
  mutable live : bool;
  mutable live_since : int;
  mutable post_measure : bool;  (** measured, and not used since *)
  mutable last_end : int;  (** the end of its last activity *)
  mutable spectator : PL.weights;  (** accrued in the current gap *)
  mutable replaced : int;  (** ns of the current gap spent in windows that replace idle *)
  mutable route_group : int list;  (** the qubits of its last route *)
  state : (string, float) Hashtbl.t;  (** the profile's state variables *)
}

type t = {
  bound : P.bound;
  circuit : Stim_text.t;
  tracker : Record_tracker.t;
  qubits : qubit array;
  mutable idle_ns : float;
  mutable live_ns : float;
}

let create (bound : P.bound) (circuit : Stim_text.t) (tracker : Record_tracker.t) ~(slots : int) : t =
  let qubit _ =
    {
      live = false;
      live_since = 0;
      post_measure = false;
      last_end = 0;
      spectator = PL.zero_weights;
      replaced = 0;
      route_group = [];
      state = Hashtbl.create 4;
    }
  in
  { bound; circuit; tracker; qubits = Array.init slots qubit; idle_ns = 0.; live_ns = 0. }

(* The value of a state variable: of one qubit, and for an operation the largest of its qubits. *)
let state_of (t : t) (q : int) (name : string) : float =
  match Hashtbl.find_opt t.qubits.(q).state name with Some v -> v | None -> P.initial_state t.bound name

let state (t : t) (qs : int list) (name : string) : float =
  match qs with
  | [] -> P.initial_state t.bound name
  | _ -> List.fold_left (fun acc q -> Float.max acc (state_of t q name)) neg_infinity qs

let start (t : t) (q : int) (now : int) : unit =
  let qubit = t.qubits.(q) in
  if not qubit.live then begin
    qubit.live <- true;
    qubit.live_since <- now
  end

let reset (t : t) (q : int) (now : int) : unit =
  let qubit = t.qubits.(q) in
  qubit.live <- true;
  qubit.live_since <- now;
  qubit.post_measure <- false;
  qubit.spectator <- PL.zero_weights

let release (t : t) (q : int) (now : int) : unit =
  let qubit = t.qubits.(q) in
  if qubit.live then t.live_ns <- t.live_ns +. float (now - qubit.live_since);
  qubit.live <- false;
  qubit.post_measure <- false;
  qubit.spectator <- PL.zero_weights;
  qubit.route_group <- []

(* the live time of the qubits that are never released *)
let finish (t : t) (now : int) : unit =
  Array.iter (fun q -> if q.live then t.live_ns <- t.live_ns +. float (now - q.live_since)) t.qubits

(* Writing channels *)

let pauli (t : t) origin (q : int) (px, py, pz) : unit =
  if px > 0. || py > 0. || pz > 0. then
    Stim_text.noise t.circuit ~origin "PAULI_CHANNEL_1" [ px; py; pz ] [ q ]

(* a heralded loss: its flag is a record of its own *)
let heralded_loss (t : t) ~(tag : string) (p : float) (qs : int list) : unit =
  if p > 0. && not (Stim_text.drops t.circuit "erase") then begin
    Stim_text.noise t.circuit ~tag ~origin:"erase" "HERALDED_ERASE" [ p ] qs;
    List.iter (fun _ -> Record_tracker.herald t.tracker) qs
  end

(* accrued weights: their Pauli channel, and a heralded loss as its own erasure *)
let accrued (t : t) origin (q : int) (w : PL.weights) : unit =
  if not (PL.is_zero_weights w) then begin
    pauli t origin q (PL.channel w);
    heralded_loss t ~tag:origin (PL.erasure w) [ q ]
  end

let discrete (t : t) origin (qs : int list) (channels : P.discrete list) : unit =
  let write name ps = if List.exists (fun p -> p > 0.) ps then Stim_text.noise t.circuit ~origin name ps qs in
  List.iter
    (function
      | P.D_depolarize1 p -> write "DEPOLARIZE1" [ p ]
      | P.D_depolarize2 p -> write "DEPOLARIZE2" [ p ]
      | P.D_pauli1 (x, y, z) -> List.iter (fun q -> pauli t origin q (x, y, z)) qs
      | P.D_pauli2 ps -> write "PAULI_CHANNEL_2" (Array.to_list ps)
      | P.D_flip p -> write "X_ERROR" [ p ]
      | P.D_erase (p, true) -> heralded_loss t ~tag:origin p qs
      | P.D_erase (p, false) -> List.iter (fun q -> pauli t "erase" q (p /. 4., p /. 4., p /. 4.)) qs)
    channels

let update (t : t) (qs : int list) (updates : P.update list) : unit =
  List.iter
    (fun q ->
      List.iter
        (function
          | P.U_set (v, x) -> Hashtbl.replace t.qubits.(q).state v x
          | P.U_incr (v, x) -> Hashtbl.replace t.qubits.(q).state v (state_of t q v +. x))
        updates)
    qs

(* Operations *)

(* An operation as the profile's rules see it. *)
type activity = { op : E.op; on : int list; kind : P.kind; gate : string option }

let activity (op : E.op) : activity option =
  let of_kind ?gate kind = Some { op; on = E.operands op.ev; kind; gate } in
  match op.ev with
  | E.Gate1 (gate, _) -> of_kind ~gate P.Gate1q
  | E.Gate2 (gate, _, _) -> of_kind ~gate P.Gate2q
  | E.Measure _ -> of_kind P.Measure
  | E.Reset _ -> of_kind P.Reset
  | E.Route _ -> of_kind P.Route
  | E.Guarded (pauli, _, _, _) -> of_kind ~gate:(E.pauli_name pauli) P.Gate1q
  | _ -> None

let origin (a : activity) : string =
  match a.kind with P.Route -> "route" | P.Measure -> "measure" | P.Reset -> "reset" | _ -> "gate"

(* Idle and spectator noise since the qubit's last activity, before an operation at [now].  A qubit that was
   measured and is next reset or released ([unused]) carries none. *)
let gap (t : t) (q : int) (now : int) ~(unused : bool) : unit =
  let qubit = t.qubits.(q) in
  if qubit.live then begin
    let length = now - qubit.last_end in
    if length > 0 then t.idle_ns <- t.idle_ns +. float length;
    let idle = max 0 (length - qubit.replaced) in
    if not (unused && qubit.post_measure) then begin
      if idle > 0 then
        accrued t "idle" q (PL.weights (P.idle_rates t.bound ~state:(state t [ q ])) (float idle));
      accrued t "spectator" q qubit.spectator
    end;
    qubit.spectator <- PL.zero_weights;
    qubit.replaced <- 0
  end

let rule (t : t) (a : activity) channels =
  channels t.bound ~state:(state t a.on) ~tau:(float a.op.dur) a.kind a.gate

let before (t : t) (a : activity) : unit =
  let channels, updates = rule t a P.before in
  discrete t (origin a) a.on channels;
  update t a.on updates

let busy (t : t) (a : activity) : unit =
  if a.op.dur > 0 then
    let weights = PL.weights (rule t a P.busy_rates) (float a.op.dur) in
    List.iter (fun q -> accrued t (if a.kind = P.Route then "route" else "busy") q weights) a.on

let after (t : t) (a : activity) : unit =
  let channels, updates = rule t a P.after_op in
  discrete t (origin a) a.on channels;
  update t a.on updates

(* What precedes a measurement: its flips are the error of its outcome, returned as one probability; the other
   channels and its busy noise are written before it. *)
let before_measurement (t : t) (a : activity) : float =
  let channels, updates = rule t a P.before in
  let flips, others = List.partition (function P.D_flip _ -> true | _ -> false) channels in
  discrete t "measure" a.on others;
  update t a.on updates;
  busy t a;
  List.fold_left
    (fun acc flip ->
      match flip with
      | P.D_flip p when not (Stim_text.drops t.circuit "measure") ->
          Stim_text.count t.circuit "measure";
          (acc *. (1. -. p)) +. (p *. (1. -. acc))
      | _ -> acc)
    0. flips
