(* The duration of each class of event, and the numbers that name records and wires. *)

open Event_index

(* Services: the duration of each class of event, in integer ticks of tick_ns.
   Service 0 is the ideal zero-duration service. *)

type service = { name : string; ticks : int }
type contract = { tick_ns : Q.t; services : service array }

let ideal = { name = "ideal"; ticks = 0 }

let validate contract =
  if Q.sign contract.tick_ns <= 0 then refuse "nonpositive tick";
  if Array.length contract.services = 0 || contract.services.(0) <> ideal then
    refuse "service 0 must be the ideal zero-duration service";
  Array.iter (fun s -> if s.ticks < 0 then refuse "negative service duration: %s" s.name) contract.services

(* Installed PPM bodies. A measurement writes a raw outcome; its usable value
   is settled by a zero-duration classical event that also reads the Pauli
   frame of every measured qubit. Pauli frame updates are classical: they
   write a per-qubit frame record and never delay quantum work. Every prepare
   starts a fresh ancilla instance (SSA), and each call has its own `m`
   register, so reusing an index creates no false dependency. Guards are
   all-taken and undecided predicates take both alternatives. *)

(* Identifiers are arithmetic, so no table grows with the number of events.
   Wires: data qubit q is 2q; ancilla instance i of call frame f is
   2((f lsl 24) lor i)+1. Records: (payload lsl 3) lor tag, with tags
   0/1 raw/settled source record (payload base*2+origin), 2/3 raw/settled
   outcome record (payload (f lsl 33) lor k; an index k beyond 33 bits names
   one merged outcome of its frame, which adds dependencies only) and 4 the
   Pauli frame of a wire
   (payload the wire). Ancillas and outcome records are local to their frame. *)
let anc_wire frame i =
  if frame >= 1 lsl 34 || i >= 1 lsl 24 then refuse "ancilla identifier overflow";
  (2 * ((frame lsl 24) lor i)) + 1

let source_record ~settled origin base =
  if base >= 1 lsl 55 then refuse "record identifier overflow";
  (((base lsl 1) lor if origin then 1 else 0) lsl 3) lor if settled then 1 else 0

let outcome_record ~settled frame k =
  if frame >= 1 lsl 26 || k < 0 then refuse "outcome identifier overflow";
  let k = if k >= 1 lsl 33 then (1 lsl 33) - 1 else k in
  (((frame lsl 33) lor k) lsl 3) lor if settled then 3 else 2

let frame_record wire = (wire lsl 3) lor 4

(* Tag 5: every program record at once, the record a wide parity reads under
   `walk wide-parities` (Unit_forms.Program_all). *)
let all_program_records = 5

(* The call frame owning a frame-local identifier, if any. *)
let wire_frame w = if w land 1 = 1 then Some ((w lsr 1) lsr 24) else None
let ppm_ancilla w = w land 1 = 1

let record_frame r =
  match r land 7 with 2 | 3 -> Some ((r lsr 3) lsr 33) | 4 -> wire_frame (r lsr 3) | _ -> None
