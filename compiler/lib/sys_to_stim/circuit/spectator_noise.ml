(* The noise that an operation puts on other qubits.  A spectator rate applies over the union of the windows of
   the operations that expose a qubit, not over their sum: 728 simultaneous readouts are one readout window for
   an idle data qubit. *)

module E = Sys_expand
module P = Noise_profile
module PL = Pauli_lindblad
open Qubit_noise

type t = {
  noise : Qubit_noise.t;
  covered : (int * P.kind * P.relation, int) Hashtbl.t;  (** the end of a qubit's exposure to a rule *)
  parallel : bool;  (** the profile has a rule for operations that overlap *)
  mutable moment : activity list;  (** the operations that start now, latest first *)
  busy : (int, unit) Hashtbl.t;  (** their qubits *)
  mutable running : activity list;  (** with [parallel]: the operations that are not over *)
}

let create (noise : Qubit_noise.t) : t =
  {
    noise;
    covered = Hashtbl.create 4096;
    parallel = P.uses_relation noise.bound P.Parallel_ops;
    moment = [];
    busy = Hashtbl.create 1024;
    running = [];
  }

(* The rate of [a] on the live [targets] from [lo] to [hi]; the same for every target, and only where a rule
   charges the relation. *)
let expose (t : t) (a : activity) (relation : P.relation) (lo, hi) (targets : int list Lazy.t) : unit =
  let noise = t.noise in
  if P.has_spectator_rule noise.bound a.kind a.gate relation then begin
    let rates =
      P.spectator_rates noise.bound ~state:(state noise a.on) ~tau:(float (hi - lo)) a.kind a.gate relation
    in
    let replaces = P.spectator_replaces_idle noise.bound a.kind a.gate relation in
    List.iter
      (fun q ->
        let qubit = noise.qubits.(q) in
        if qubit.live && not (List.mem q a.on) then begin
          let until = Option.value ~default:min_int (Hashtbl.find_opt t.covered (q, a.kind, relation)) in
          let uncovered = hi - max lo until in
          if uncovered > 0 then begin
            let w = PL.weights rates (float uncovered) in
            if not (PL.is_zero_weights w) then qubit.spectator <- PL.add_weights qubit.spectator w;
            if replaces then qubit.replaced <- qubit.replaced + uncovered;
            Hashtbl.replace t.covered (q, a.kind, relation) (max until hi)
          end
        end)
      (Lazy.force targets)
  end

(* The operations that started together expose the qubits that none of them uses. *)
let close_moment (t : t) : unit =
  let idle = List.filter (fun q -> not (Hashtbl.mem t.busy q)) in
  let all_idle = lazy (idle (List.init (Array.length t.noise.qubits) Fun.id)) in
  List.iter
    (fun a ->
      let window = (a.op.start, a.op.start + a.op.dur) in
      let routed_with =
        lazy (idle (List.sort_uniq compare (List.concat_map (fun q -> t.noise.qubits.(q).route_group) a.on)))
      in
      expose t a P.All_live window all_idle;
      expose t a P.Routed_with window routed_with)
    (List.rev t.moment);
  t.moment <- [];
  Hashtbl.reset t.busy

(* An operation has started: pairs that overlap are charged at once, the rest when the moment closes. *)
let operation (t : t) (a : activity) : unit =
  if a.op.dur > 0 then begin
    t.moment <- a :: t.moment;
    List.iter (fun q -> Hashtbl.replace t.busy q ()) a.on;
    if t.parallel then begin
      let ends a = a.op.E.start + a.op.E.dur in
      t.running <- List.filter (fun b -> ends b > a.op.start) t.running;
      List.iter
        (fun b ->
          let overlap = (a.op.start, min (ends b) (ends a)) in
          expose t b P.Parallel_ops overlap (lazy a.on);
          expose t a P.Parallel_ops overlap (lazy b.on))
        t.running;
      t.running <- a :: t.running
    end
  end
