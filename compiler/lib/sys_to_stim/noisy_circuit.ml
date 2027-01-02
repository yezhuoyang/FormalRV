(* A noisy Stim circuit from expanded operations, a bound noise profile and the stabilizer record
   tracker (docs/design/STIM_LER_EXPORT.md, sections 3, 4 and 6).

   Operations are taken in order of start time (program order among equal starts); a `TICK` separates
   distinct start times. Each qubit's idle noise is integrated lazily over the gap since its last
   activity ended and emitted just before its next operation, so a longer gap is exactly a larger
   channel. Busy noise is integrated over the operation's duration and emitted with it, discrete
   channels before or after it, and spectator rates are added to the qubits in the rule's relation.
   A route is a busy activity of every qubit it names. A qubit that was measured and is next reset or
   released carries no idle noise in between. Every noise instruction is tagged with its origin; tags
   listed in [drop] are left out (the ablation that attributes the logical error rate).

   Detectors are declared from roles ([role_of] an event's site and its qubit's name, or a record
   parity's cell): a measurement or record parity is compared with the previous one of the same role,
   or, when that gives no detector, with whichever reaches back least far of: nothing (its
   preparations), another role's last outcome it equals without noise, and a combination of the outcomes
   and readouts around it (a merge's first round, the round after a split; docs/design/STIM_LER_EXPORT.md
   section 6). After the final readout each role's last measurement, latest first, is compared with the
   final records of the data its ladder touched. A role whose last outcome reads hidden logical bits (a
   product measurement's) is compared with observables whose bits add up to the same, its checks that
   closed on their own data replaced by that data. Any deterministic record still uncovered
   gets the detector the tracker found for it: the earlier records its expression cancels with. The record tracker checks each declared
   detector (a parity that is not constant is not declared) and counts the deterministic measurements,
   the dimension of the detector space; a declared parity in the span of the earlier ones is left out,
   so the declared detectors span the space exactly when their number equals its dimension.

   An observable is the parity of record cells, corrected by the listing's Pauli frame updates: a frame
   update that flips an odd number of the observable's records (its Pauli carried forward through the
   gates, so a merge's check outcomes count when the frame reaches their ancillas) adds the records it
   reads, and those records are corrected the same way by the frames before them. It must read exactly the hidden logical bits it names, or any nonempty set of them
   when it names none (a product measurement's outcome); the summary reports which.

   Entry points: [build] gives the Stim text and a summary; [tag_names] lists the tags. *)

module E = Sys_expand
module R = Record_tracker

let tag_names = [ "idle"; "busy"; "gate"; "measure"; "reset"; "route"; "spectator"; "erase" ]

type observable = Logical_observables.observable = { cells : int list; reads : int list option }

type summary = {
  qubits : int;
  operations : int;
  detectors : int;
  detector_space : int; (* deterministic measurements: what a complete set has *)
  records : int;
  duration_ns : int;
  moments_ns : int list; (* the start of each moment; a `TICK` separates two of them *)
  observable_values : bool list;
  observable_reads : int list list; (* per observable, the hidden logicals it reads *)
  uncovered : string list; (* deterministic records no declared detector ends on (first few) *)
  channels : (string * int) list; (* tag -> noise instructions *)
  idle_fraction : float; (* the share of live qubit-time that is idle *)
}

(* The circuit under construction. *)
type t = {
  circuit : Stim_text.t;
  tracker : R.t;
  noise : Qubit_noise.t;
  spectators : Spectator_noise.t;
  cells : Record_cells.t;
  detectors : Detector_set.t;
  outcomes : Check_outcomes.t;
  partners : (string * int) list array;  (** the qubits each shared a two-qubit gate with since its reset *)
  logicals : (int, int) Hashtbl.t;  (** hidden logical -> its variable in the tracker *)
  places : (int, string) Hashtbl.t;  (** record -> where it was measured, for a message *)
  role_of : site:string -> string * int -> int option;
  gate_names : (int, (string * int) * (string * int)) Hashtbl.t;
  mutable now : int;
  mutable moments : int list;  (** latest first *)
  mutable last : int;  (** the end of the latest operation *)
}

let create ~drop bound (x : E.result) ~role_of : t =
  let slots = max 1 x.slots in
  let circuit = Stim_text.create ~drop and tracker = R.create slots in
  let noise = Qubit_noise.create bound circuit tracker ~slots in
  let detectors = Detector_set.create tracker circuit in
  {
    circuit;
    tracker;
    noise;
    spectators = Spectator_noise.create noise;
    cells = Record_cells.create tracker;
    detectors;
    outcomes = Check_outcomes.create tracker detectors;
    partners = Array.make slots [];
    logicals = Hashtbl.create 4;
    places = Hashtbl.create 4096;
    role_of;
    gate_names = x.gate_names;
    now = -1;
    moments = [];
    last = 0;
  }

let write (t : t) fmt = Printf.ksprintf (Stim_text.line t.circuit) fmt

let stim_gate = function
  | ("H" | "S" | "X" | "Y" | "Z" | "CZ" | "CY") as gate -> gate
  | "Sdg" -> "S_DAG"
  | "CNOT" -> "CX"
  | gate -> E.unsupported "no Stim gate for %s" gate

let pauli = function Sys_ast.PaX -> Code.PX | Sys_ast.PaY -> Code.PY | Sys_ast.PaZ -> Code.PZ

(* The operations.  Each has its noise around its instruction: what precedes it, its busy time, what follows. *)

let used (t : t) (qs : int list) : unit = List.iter (fun q -> t.noise.qubits.(q).post_measure <- false) qs

let measure (t : t) (op : E.op) (activity : Qubit_noise.activity) basis q cell name : unit =
  let flip = Qubit_noise.before_measurement t.noise activity in
  let instruction, letter = match basis with Sys_ast.BX -> ("MX", Code.PX) | Sys_ast.BZ -> ("M", Code.PZ) in
  if flip > 0. then write t "%s(%s) %d" instruction (Stim_text.number flip) q
  else write t "%s %d" instruction q;
  let record = R.measure t.tracker letter q in
  Record_cells.write t.cells cell [ record ];
  Hashtbl.replace t.places record
    (Printf.sprintf "%s[%d] at %d ns, %s" (fst name) (snd name) op.start op.site);
  let outcomes = t.outcomes in
  Hashtbl.replace outcomes.name_of record name;
  Option.iter
    (fun role ->
      if not (Check_neighbours.known outcomes.checks role) then
        Check_neighbours.add outcomes.checks role ~own:name (List.sort_uniq compare t.partners.(q));
      Check_outcomes.outcome outcomes ~site:op.site role [ record ])
    (t.role_of ~site:op.site name);
  Hashtbl.replace outcomes.readout name record;
  t.noise.qubits.(q).post_measure <- true;
  Qubit_noise.after t.noise activity

(* a Pauli under the parity of records, as gates controlled by them *)
let guarded_pauli (t : t) axis q ~negated (records : int list) : unit =
  let letter = E.pauli_name axis in
  if negated then write t "%s %d" letter q;
  List.iter (fun m -> write t "C%s %s %d" letter (Detector_set.references t.tracker [ m ]) q) records;
  R.apply_if t.tracker q (pauli axis) ~negated records

let instruction (t : t) (op : E.op) (activity : Qubit_noise.activity option) : unit =
  let with_noise instruct =
    Option.iter (Qubit_noise.before t.noise) activity;
    instruct ();
    Option.iter (Qubit_noise.busy t.noise) activity;
    Option.iter (Qubit_noise.after t.noise) activity
  in
  let starting = List.iter (fun q -> Qubit_noise.start t.noise q op.start) in
  match (op.ev, activity) with
  | E.Reset q, _ ->
      with_noise (fun () ->
          write t "R %d" q;
          R.reset t.tracker q;
          Qubit_noise.reset t.noise q op.start;
          t.partners.(q) <- [])
  | E.Gate1 (gate, q), _ ->
      with_noise (fun () ->
          starting [ q ];
          write t "%s %d" (stim_gate gate) q;
          R.gate1 t.tracker gate q;
          used t [ q ])
  | E.Gate2 (gate, a, b), _ ->
      with_noise (fun () ->
          starting [ a; b ];
          write t "%s %d %d" (stim_gate gate) a b;
          let name_a, name_b = Hashtbl.find t.gate_names op.seq in
          t.partners.(a) <- name_b :: t.partners.(a);
          t.partners.(b) <- name_a :: t.partners.(b);
          R.gate2 t.tracker gate a b;
          used t [ a; b ])
  | E.Route qs, _ ->
      starting qs;
      with_noise (fun () -> ());
      List.iter (fun q -> t.noise.qubits.(q).route_group <- qs) qs
  | E.Measure (basis, q, cell, name), Some activity -> measure t op activity basis q cell name
  | E.Guarded (axis, q, cells, negated), _ ->
      guarded_pauli t axis q ~negated (Record_cells.read t.cells cells);
      Option.iter (Qubit_noise.after t.noise) activity
  | E.Release q, _ ->
      R.release t.tracker q;
      Qubit_noise.release t.noise q op.start
  | E.Parity (target, sources), _ ->
      let records = Record_cells.read t.cells sources in
      Record_cells.write t.cells target records;
      Option.iter
        (fun role -> Check_outcomes.outcome t.outcomes ~site:op.site role records)
        (t.role_of ~site:op.site ("parity", target))
  | E.Frame (paulis, cells), _ ->
      Record_cells.frame_update t.cells (List.map (fun (axis, q) -> (q, pauli axis)) paulis) ~cells
  | E.Inject (logical, sites), _ -> Hashtbl.replace t.logicals logical (R.inject t.tracker sites)
  | (E.Classical _ | E.Measure _), _ -> ()

let operation (t : t) (op : E.op) : unit =
  if op.start <> t.now then begin
    Spectator_noise.close_moment t.spectators;
    if t.now >= 0 then write t "TICK";
    t.now <- op.start;
    t.moments <- op.start :: t.moments
  end;
  t.last <- max t.last (op.start + op.dur);
  let qs = E.operands op.ev in
  let unused = match op.ev with E.Reset _ | E.Release _ -> true | _ -> false in
  List.iter (fun q -> Qubit_noise.gap t.noise q op.start ~unused) qs;
  let activity = Qubit_noise.activity op in
  instruction t op activity;
  List.iter
    (fun q ->
      let qubit = t.noise.qubits.(q) in
      qubit.last_end <- max qubit.last_end (op.start + op.dur))
    qs;
  Option.iter (Spectator_noise.operation t.spectators) activity

let summary (t : t) ~qubits ~operations (observables : Logical_observables.reading list) : summary =
  let uncovered =
    Hashtbl.fold
      (fun m () acc -> if Detector_set.covers t.detectors m then acc else m :: acc)
      t.tracker.in_span_records []
    |> List.sort compare
    |> List.filteri (fun i _ -> i < 8)
  in
  {
    qubits;
    operations;
    detectors = t.detectors.declared;
    detector_space = t.tracker.deterministic;
    records = t.tracker.records;
    duration_ns = t.last;
    moments_ns = List.rev t.moments;
    observable_values = List.map (fun (o : Logical_observables.reading) -> o.value) observables;
    observable_reads = List.map (fun (o : Logical_observables.reading) -> o.logicals) observables;
    uncovered = List.map (fun m -> Option.value ~default:"?" (Hashtbl.find_opt t.places m)) uncovered;
    channels = List.map (fun tag -> (tag, Stim_text.channels t.circuit tag)) tag_names;
    idle_fraction = (if t.noise.live_ns > 0. then t.noise.idle_ns /. t.noise.live_ns else 0.);
  }

let build ?(drop = []) (bound : Noise_profile.bound) (x : E.result) ~(observables : observable list)
    ~(role_of : site:string -> string * int -> int option) : string * summary =
  let t = create ~drop bound x ~role_of in
  List.stable_sort (fun (a : E.op) (b : E.op) -> compare (a.start, a.seq) (b.start, b.seq)) x.ops
  |> List.iter (operation t);
  Spectator_noise.close_moment t.spectators;
  Qubit_noise.finish t.noise t.last;
  let hidden = Hashtbl.fold (fun logical variable acc -> (variable, logical) :: acc) t.logicals [] in
  let observables =
    List.map (Logical_observables.read t.cells hidden ~place:(Hashtbl.find_opt t.places)) observables
  in
  Closing_detectors.declare t.outcomes hidden observables;
  List.iteri
    (fun i (o : Logical_observables.reading) ->
      write t "OBSERVABLE_INCLUDE(%d) %s" i (Detector_set.references t.tracker o.records))
    observables;
  let summary = summary t ~qubits:x.slots ~operations:(List.length x.ops) observables in
  (Buffer.contents t.circuit.text, summary)
