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
module P = Noise_profile
module PL = Pauli_lindblad
module R = Record_tracker

let tag_names = [ "idle"; "busy"; "gate"; "measure"; "reset"; "route"; "spectator"; "erase" ]

(* the cells whose parity is the observable, and the hidden logicals (by [E.Inject] index) it must
   read exactly; None: any nonempty set of them *)
type observable = { cells : int list; reads : int list option }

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

type slot = {
  mutable live : bool;
  mutable post_measure : bool;
  mutable last_end : int;
  mutable spectator : PL.weights;
  mutable route_group : int list;
  state : (string, float) Hashtbl.t;
  mutable live_since : int;
  mutable partners : (string * int) list; (* qubits it shared a two-qubit gate with since its reset *)
  mutable replaced : int; (* ns of the current gap spent in windows that replace idle *)
}

let fmt x = Printf.sprintf "%.12g" x

let build ?(drop = []) (bound : P.bound) (x : E.result) ~(observables : observable list)
    ~(role_of : site:string -> string * int -> int option) : string * summary =
  let b = Buffer.create (1 lsl 20) in
  let line s =
    Buffer.add_string b s;
    Buffer.add_char b '\n'
  in
  let counts = Hashtbl.create 8 in
  let noise tag text =
    if not (List.mem tag drop) then begin
      Hashtbl.replace counts tag (1 + Option.value ~default:0 (Hashtbl.find_opt counts tag));
      line text
    end
  in
  let n = max 1 x.slots in
  let tr = R.create n in
  let slots =
    Array.init n (fun _ ->
        {
          live = false;
          post_measure = false;
          last_end = 0;
          spectator = PL.zero_weights;
          route_group = [];
          state = Hashtbl.create 4;
          live_since = 0;
          partners = [];
          replaced = 0;
        })
  in
  let state_of q name =
    match Hashtbl.find_opt slots.(q).state name with Some v -> v | None -> P.initial_state bound name
  in
  let state_max qs name = List.fold_left (fun acc q -> Float.max acc (state_of q name)) neg_infinity qs in
  let state_fn qs = fun name -> if qs = [] then P.initial_state bound name else state_max qs name in
  let idle_ns = ref 0. and live_ns = ref 0. in
  let pauli1 tag q (px, py, pz) =
    if px > 0. || py > 0. || pz > 0. then
      noise tag (Printf.sprintf "PAULI_CHANNEL_1[%s](%s, %s, %s) %d" tag (fmt px) (fmt py) (fmt pz) q)
  in
  (* accrued weights: their Pauli channel, and a heralded loss as its own erasure *)
  let weights_out tag q (w : PL.weights) =
    if not (PL.is_zero_weights w) then begin
      pauli1 tag q (PL.channel w);
      let e = PL.erasure w in
      if e > 0. && not (List.mem "erase" drop) then begin
        noise "erase" (Printf.sprintf "HERALDED_ERASE[%s](%s) %d" tag (fmt e) q);
        R.herald tr
      end
    end
  in
  (* idle and spectator noise accrued since the qubit's last activity, before an operation at [t] *)
  let flush q t ~discard =
    let s = slots.(q) in
    if s.live then begin
      let gap = t - s.last_end in
      if gap > 0 then idle_ns := !idle_ns +. float gap;
      let idle = max 0 (gap - s.replaced) in
      if not (discard && s.post_measure) then begin
        if idle > 0 then
          weights_out "idle" q (PL.weights (P.idle_rates bound ~state:(state_fn [ q ])) (float idle));
        weights_out "spectator" q s.spectator
      end;
      s.spectator <- PL.zero_weights;
      s.replaced <- 0
    end
  in
  let discrete tag qs (ds : P.discrete list) =
    List.iter
      (fun d ->
        let targets = String.concat " " (List.map string_of_int qs) in
        match d with
        | P.D_depolarize1 p ->
            if p > 0. then noise tag (Printf.sprintf "DEPOLARIZE1[%s](%s) %s" tag (fmt p) targets)
        | P.D_depolarize2 p ->
            if p > 0. then noise tag (Printf.sprintf "DEPOLARIZE2[%s](%s) %s" tag (fmt p) targets)
        | P.D_pauli1 (px, py, pz) -> List.iter (fun q -> pauli1 tag q (px, py, pz)) qs
        | P.D_pauli2 a ->
            if Array.exists (fun p -> p > 0.) a then
              noise tag
                (Printf.sprintf "PAULI_CHANNEL_2[%s](%s) %s" tag
                   (String.concat ", " (Array.to_list (Array.map fmt a)))
                   targets)
        | P.D_flip p -> if p > 0. then noise tag (Printf.sprintf "X_ERROR[%s](%s) %s" tag (fmt p) targets)
        | P.D_erase (p, true) ->
            if p > 0. && not (List.mem "erase" drop) then begin
              noise "erase" (Printf.sprintf "HERALDED_ERASE[%s](%s) %s" tag (fmt p) targets);
              List.iter (fun _ -> R.herald tr) qs
            end
        | P.D_erase (p, false) -> List.iter (fun q -> pauli1 "erase" q (p /. 4., p /. 4., p /. 4.)) qs)
      ds
  in
  let updates qs (us : P.update list) =
    List.iter
      (fun q ->
        List.iter
          (function
            | P.U_set (v, x) -> Hashtbl.replace slots.(q).state v x
            | P.U_incr (v, x) -> Hashtbl.replace slots.(q).state v (state_of q v +. x))
          us)
      qs
  in
  let kind_of = function
    | E.Gate1 (g, _) -> Some (P.Gate1q, Some g)
    | E.Gate2 (g, _, _) -> Some (P.Gate2q, Some g)
    | E.Measure _ -> Some (P.Measure, None)
    | E.Reset _ -> Some (P.Reset, None)
    | E.Route _ -> Some (P.Route, None)
    | E.Guarded (p, _, _, _) ->
        Some (P.Gate1q, Some (match p with Sys_ast.PaX -> "X" | Sys_ast.PaY -> "Y" | Sys_ast.PaZ -> "Z"))
    | _ -> None
  in
  let operands = function
    | E.Gate1 (_, q) | E.Measure (_, q, _, _) | E.Reset q | E.Release q | E.Guarded (_, q, _, _) -> [ q ]
    | E.Gate2 (_, a, c) -> [ a; c ]
    | E.Route qs -> qs
    | E.Parity _ | E.Classical _ | E.Inject _ | E.Frame _ -> []
  in
  let logicals : (int, int) Hashtbl.t = Hashtbl.create 4 in
  let stim_gate1 = function
    | "H" -> "H"
    | "S" -> "S"
    | "Sdg" -> "S_DAG"
    | "X" -> "X"
    | "Y" -> "Y"
    | "Z" -> "Z"
    | g -> raise (E.Unsupported ("no Stim gate for " ^ g))
  in
  let stim_gate2 = function
    | "CNOT" -> "CX"
    | "CZ" -> "CZ"
    | "CY" -> "CY"
    | g -> raise (E.Unsupported ("no Stim gate for " ^ g))
  in
  let cell_records : (int, int list) Hashtbl.t = Hashtbl.create 1024 in
  let records_of c =
    match Hashtbl.find_opt cell_records c with
    | Some rs -> rs
    | None -> raise (E.Unsupported (Printf.sprintf "record cell %d is read before it is written" c))
  in
  let xor_records rs =
    let t = Hashtbl.create 16 in
    List.iter (fun r -> Hashtbl.replace t r (not (Option.value ~default:false (Hashtbl.find_opt t r)))) rs;
    List.sort compare (Hashtbl.fold (fun r odd acc -> if odd then r :: acc else acc) t [])
  in
  let rec_ref m = Printf.sprintf "rec[-%d]" (tr.records - m) in
  (* declared detectors, kept independent: a parity in the span of the declared ones is not declared
     again, so their number is their rank and equals the detector space exactly when they span it *)
  let detectors = ref 0 in
  let det_basis : (int, int list) Hashtbl.t = Hashtbl.create 4096 in
  let rec independent rs =
    match List.rev rs with
    | [] -> false
    | pivot :: _ -> (
        match Hashtbl.find_opt det_basis pivot with
        | Some row -> independent (xor_records (rs @ row))
        | None ->
            Hashtbl.replace det_basis pivot rs;
            true)
  in
  let detector rs =
    if independent rs then begin
      incr detectors;
      line ("DETECTOR " ^ String.concat " " (List.map rec_ref rs))
    end
  in
  let last_role : (int, int list) Hashtbl.t = Hashtbl.create 256 in
  let rec_where : (int, string) Hashtbl.t = Hashtbl.create 4096 in
  let frames : (R.frame * int list) list ref = ref [] in
  (* newest first *)
  (* a role's outcome against its previous one, or alone; failing both, against another role's last
     outcome that it equals without noise (the same operator measured again from another instruction,
     as an unrolled loop's trips are) *)
  let by_outcome : (int list, int list) Hashtbl.t = Hashtbl.create 4096 in
  let final_rec : (string * int, int) Hashtbl.t = Hashtbl.create 256 in
  let support : (int, (string * int) list) Hashtbl.t = Hashtbl.create 256 in
  let touching : (string * int, int list) Hashtbl.t = Hashtbl.create 1024 in
  (* qubit -> roles whose ladder touched it *)
  (* a role's qubits for its neighbourhood: its ladder's and the one it measures (a strip qubit's readout
     meets the checks that touched the strip) *)
  let near : (int, (string * int) list) Hashtbl.t = Hashtbl.create 256 in
  let in_ladders : (string * int, unit) Hashtbl.t = Hashtbl.create 1024 in
  (* qubits some check's ladder touched *)
  let rec_name : (int, string * int) Hashtbl.t = Hashtbl.create 4096 in
  (* each role's neighbours, kept until a new role touches one of its qubits (a code whose checks meet
     dozens of others, LP24's, asks for them thousands of times a round) *)
  let neighbour_cache : (int, int list) Hashtbl.t = Hashtbl.create 1024 in
  let set_support i ~own names =
    Hashtbl.replace support i names;
    List.iter (fun n -> Hashtbl.replace in_ladders n ()) names;
    let names = List.sort_uniq compare (own :: names) in
    Hashtbl.replace near i names;
    List.iter
      (fun n ->
        let ts = Option.value ~default:[] (Hashtbl.find_opt touching n) in
        List.iter (Hashtbl.remove neighbour_cache) ts;
        Hashtbl.replace touching n (i :: ts))
      names
  in
  (* the roles whose qubits meet role i's *)
  let neighbours i =
    match Hashtbl.find_opt neighbour_cache i with
    | Some l -> l
    | None ->
        let l =
          match Hashtbl.find_opt near i with
          | None -> []
          | Some names ->
              List.filter (( <> ) i)
                (List.sort_uniq compare
                   (List.concat_map (fun n -> Option.value ~default:[] (Hashtbl.find_opt touching n)) names))
        in
        Hashtbl.replace neighbour_cache i l;
        l
  in
  (* [rs] with a part of [pool] (record sets) whose parity is constant without noise, by elimination over
     GF(2) (pivot: the largest variable); None when there is none. The pool is local by construction.
     The elimination runs on flows (Record_tracker.flow) and must cancel the preparations they rest on, so
     a combination cannot skip a pool outcome that is constant only because its preparation is known (the
     last merged round's check before a split's readout); a check qubit's own preparation (a qubit in no
     ladder) is its record's own reference, a data or strip qubit's is not. With [from], only pool records from that record on are used and only
     preparations before it must cancel: a merge's fresh strip, prepared after the boundary checks its new
     checks are compared with, is their reference. *)
  let solve ?(from = -1) rs pool =
    let own = Hashtbl.create 64 in
    List.iter
      (fun c ->
        List.iter
          (fun m ->
            match R.own_prep tr m with
            | Some p
              when not (Hashtbl.mem in_ladders (Option.value ~default:("", -1) (Hashtbl.find_opt rec_name m)))
              ->
                Hashtbl.replace own p ()
            | _ -> ())
          c)
      (rs :: pool);
    let pool = List.filter (fun c -> List.fold_left min max_int c >= from) pool in
    (* latest first: of records that rest on the same, the elimination keeps the first as its row *)
    let pool =
      List.stable_sort (fun a b -> compare (List.fold_left max (-1) b) (List.fold_left max (-1) a)) pool
    in
    let keep vs =
      List.filter
        (fun v ->
          match R.prep_time tr v with
          | None -> true
          | Some k -> (not (Hashtbl.mem own v)) && (from < 0 || k < from))
        vs
    in
    let target = keep (R.flow tr rs).vs and flows = List.map (fun c -> (keep (R.flow tr c).vs, c)) pool in
    let rows = Hashtbl.create 16 in
    let rec reduce vs recs =
      match List.rev vs with
      | p :: _ when Hashtbl.mem rows p ->
          let bv, br = Hashtbl.find rows p in
          reduce (Sysc_stab.axor { c = false; vs } { c = false; vs = bv }).vs (xor_records (recs @ br))
      | _ -> (vs, recs)
    in
    List.iter
      (fun (vs, c) ->
        match reduce vs c with
        | [], _ -> ()
        | vs, recs -> Hashtbl.replace rows (List.hd (List.rev vs)) (vs, recs))
      flows;
    match reduce target rs with [], recs when recs <> [] && R.constant tr recs -> Some recs | _ -> None
  in
  (* the latest start that gives one: starts at the pool records' first records *)
  let solve_recent rs pool =
    List.find_map
      (fun from -> solve ~from rs pool)
      (List.sort_uniq (fun a b -> compare b a) (List.map (List.fold_left min max_int) pool))
  in
  (* the gadget of a site, and per qubit the latest record of each gadget's checks on it: a role whose
     qubits another gadget's checks measured since its previous outcome (a block's maintenance rounds
     around a merge's round units) is stale, and its own previous outcome is then one option among the
     others below *)
  let gadget_of site = match String.index_opt site ':' with Some k -> String.sub site 0 k | None -> site in
  let measured_by : (string * int, (string * int) list) Hashtbl.t = Hashtbl.create 1024 in
  let latest rs = List.fold_left max (-1) rs in
  let stale i g since =
    List.exists
      (fun q ->
        List.exists
          (fun (g', m) -> g' <> g && m > since)
          (Option.value ~default:[] (Hashtbl.find_opt measured_by q)))
      (Option.value ~default:[] (Hashtbl.find_opt support i))
  in
  let note i g m =
    List.iter
      (fun q ->
        let l = Option.value ~default:[] (Hashtbl.find_opt measured_by q) in
        Hashtbl.replace measured_by q ((g, m) :: List.remove_assoc g l))
      (Option.value ~default:[] (Hashtbl.find_opt support i))
  in
  let compare_role ~site i rs =
    let e = (R.expression tr rs).vs in
    let g = gadget_of site in
    let prev = Hashtbl.find_opt last_role i in
    let same =
      match prev with
      | Some prev ->
          let c = xor_records (rs @ prev) in
          if c <> [] && R.constant tr c then Some c else None
      | None -> None
    in
    let is_stale = match prev with Some p -> stale i g (latest p) | None -> false in
    (match same with
    | Some c when not is_stale -> detector c
    | _ -> (
        (* failing its own previous outcome (or with it, when stale), the option that reaches back least
            far (Record_tracker.reach), in this order on a tie: its own previous outcome; the outcome alone, against its preparations; against another role's last
            outcome it equals without noise (the same operator measured again from another instruction, as
            an unrolled loop's trips are); with the last outcome of each role it shares qubits with and the
            records of that role's qubits since (a merge's first round, whose new checks read the blocks'
            boundary checks measured before it, and the round after a split, whose boundary checks read the
            last merged round and the strip's readout) *)
        let alone = if R.constant tr rs then Some rs else None in
        let equal =
          match Hashtbl.find_opt by_outcome e with
          | Some prev when e <> [] -> Some (xor_records (rs @ prev))
          | _ -> None
        in
        let local () =
          (* a check qubit's outcome (its qubit in no ladder) is compared with checks prepared before it:
              one of the same round shares its references (a merge's fresh strip) and sees no fault on them *)
          let prepared m = match R.own_prep tr m with Some p -> R.prep_time tr p | None -> None in
          let earlier =
            match rs with
            | [ m ]
              when not (Hashtbl.mem in_ladders (Option.value ~default:("", -1) (Hashtbl.find_opt rec_name m)))
              -> (
                match prepared m with
                | Some t0 ->
                    fun c -> List.for_all (fun r -> match prepared r with Some k -> k < t0 | None -> true) c
                | None -> fun _ -> true)
            | _ -> fun _ -> true
          in
          (* each neighbour's last outcome, the records of its qubits since and the later outcomes of the
              roles that share its qubits (the other block's boundary check, measured again after the
              split before the strip was read) *)
          let pool =
            List.concat_map
              (fun j ->
                match Hashtbl.find_opt last_role j with
                | None -> []
                | Some l ->
                    let after = List.fold_left max (-1) l in
                    l
                    :: List.filter_map
                         (fun n ->
                           match Hashtbl.find_opt final_rec n with
                           | Some m when m > after -> Some [ m ]
                           | _ -> None)
                         (Option.value ~default:[] (Hashtbl.find_opt support j))
                    @ List.filter_map
                        (fun k ->
                          match Hashtbl.find_opt last_role k with
                          | Some lk when k <> i && latest lk > after -> Some lk
                          | _ -> None)
                        (neighbours j))
              (neighbours i)
          in
          solve_recent rs (List.filter earlier (List.sort_uniq compare pool))
        in
        let options = List.filter_map Fun.id [ same; alone; equal; local () ] in
        match options with
        | [] -> ()
        | first :: rest ->
            detector
              (List.fold_left (fun best c -> if R.reach tr c > R.reach tr best then c else best) first rest)));
    if e <> [] then Hashtbl.replace by_outcome e rs;
    note i g (latest rs);
    Hashtbl.replace last_role i rs
  in
  let ops = List.stable_sort (fun (a : E.op) (c : E.op) -> compare (a.start, a.seq) (c.start, c.seq)) x.ops in
  let active : (E.op * int list) list ref = ref [] in
  (* A spectator rate applies over the union of the windows of the operations that expose a qubit,
     not their sum: 728 simultaneous readouts are one readout window for an idle data qubit. *)
  let exposed : (int * P.kind * P.relation, int) Hashtbl.t = Hashtbl.create 4096 in
  (* only where a rule charges the relation; the rate is the operation's, the same for every target *)
  let expose (k, g, st) rel ~from_qs lo hi targets =
    if P.has_spectator_rule bound k g rel then begin
      let rates = P.spectator_rates bound ~state:st ~tau:(float (hi - lo)) k g rel in
      let replaces = P.spectator_replaces_idle bound k g rel in
      List.iter
        (fun r ->
          if slots.(r).live && not (List.mem r from_qs) then begin
            let until = Option.value ~default:min_int (Hashtbl.find_opt exposed (r, k, rel)) in
            let cover = hi - max lo until in
            if cover > 0 then begin
              let w = PL.weights rates (float cover) in
              if not (PL.is_zero_weights w) then slots.(r).spectator <- PL.add_weights slots.(r).spectator w;
              if replaces then slots.(r).replaced <- slots.(r).replaced + cover;
              Hashtbl.replace exposed (r, k, rel) (max until hi)
            end
          end)
        targets
    end
  in
  let parallel = P.uses_relation bound P.Parallel_ops in
  let moment_ops : (E.op * int list * P.kind * string option * (string -> float)) list ref = ref [] in
  let busy_now : (int, unit) Hashtbl.t = Hashtbl.create 1024 in
  let close_moment () =
    let idle_targets = lazy (List.filter (fun r -> not (Hashtbl.mem busy_now r)) (List.init n Fun.id)) in
    List.iter
      (fun ((o : E.op), qs, k, g, st) ->
        let lo = o.start and hi = o.start + o.dur in
        if P.has_spectator_rule bound k g P.All_live then
          expose (k, g, st) P.All_live ~from_qs:qs lo hi (Lazy.force idle_targets);
        if P.has_spectator_rule bound k g P.Routed_with then begin
          let routed = List.sort_uniq compare (List.concat_map (fun q -> slots.(q).route_group) qs) in
          expose (k, g, st) P.Routed_with ~from_qs:qs lo hi
            (List.filter (fun r -> not (Hashtbl.mem busy_now r)) routed)
        end)
      (List.rev !moment_ops);
    moment_ops := [];
    Hashtbl.reset busy_now
  in
  let now = ref (-1) and last = ref 0 and moments = ref [] in
  List.iter
    (fun (o : E.op) ->
      if o.start <> !now then begin
        close_moment ();
        if !now >= 0 then line "TICK";
        now := o.start;
        moments := o.start :: !moments
      end;
      last := max !last (o.start + o.dur);
      let qs = operands o.ev in
      let discard = match o.ev with E.Reset _ | E.Release _ -> true | _ -> false in
      List.iter (fun q -> flush q o.start ~discard) qs;
      let kind = kind_of o.ev in
      let tau = float o.dur in
      let st = state_fn qs in
      let rule_tag k =
        match k with P.Route -> "route" | P.Measure -> "measure" | P.Reset -> "reset" | _ -> "gate"
      in
      let busy () =
        match kind with
        | Some (k, g) when o.dur > 0 ->
            let w = PL.weights (P.busy_rates bound ~state:st ~tau k g) tau in
            let tag = if k = P.Route then "route" else "busy" in
            List.iter (fun q -> weights_out tag q w) qs
        | _ -> ()
      in
      let before_after which =
        match kind with
        | Some (k, g) ->
            let ds, us = (if which = `Before then P.before else P.after_op) bound ~state:st ~tau k g in
            (ds, us, rule_tag k)
        | None -> ([], [], "gate")
      in
      (match o.ev with
      | E.Reset q ->
          let ds, us, tag = before_after `Before in
          discrete tag qs ds;
          updates qs us;
          line (Printf.sprintf "R %d" q);
          R.reset tr q;
          let s = slots.(q) in
          s.live <- true;
          s.post_measure <- false;
          s.live_since <- o.start;
          s.spectator <- PL.zero_weights;
          s.partners <- [];
          busy ();
          let ds, us, tag = before_after `After in
          discrete tag qs ds;
          updates qs us
      | E.Gate1 (g, q) ->
          let ds, us, tag = before_after `Before in
          discrete tag qs ds;
          updates qs us;
          if not slots.(q).live then (
            slots.(q).live <- true;
            slots.(q).live_since <- o.start);
          line (Printf.sprintf "%s %d" (stim_gate1 g) q);
          R.gate1 tr g q;
          slots.(q).post_measure <- false;
          busy ();
          let ds, us, tag = before_after `After in
          discrete tag qs ds;
          updates qs us
      | E.Gate2 (g, a, c) ->
          let ds, us, tag = before_after `Before in
          discrete tag qs ds;
          updates qs us;
          List.iter
            (fun q ->
              if not slots.(q).live then (
                slots.(q).live <- true;
                slots.(q).live_since <- o.start))
            qs;
          line (Printf.sprintf "%s %d %d" (stim_gate2 g) a c);
          let na, nc = Hashtbl.find x.gate_names o.seq in
          slots.(a).partners <- nc :: slots.(a).partners;
          slots.(c).partners <- na :: slots.(c).partners;
          R.gate2 tr g a c;
          List.iter (fun q -> slots.(q).post_measure <- false) qs;
          busy ();
          let ds, us, tag = before_after `After in
          discrete tag qs ds;
          updates qs us
      | E.Measure (basis, q, cell, name) ->
          let ds, us, tag = before_after `Before in
          let flips, others = List.partition (function P.D_flip _ -> true | _ -> false) ds in
          discrete tag qs others;
          updates qs us;
          busy ();
          let p =
            List.fold_left
              (fun acc d ->
                match d with
                | P.D_flip f when not (List.mem "measure" drop) ->
                    Hashtbl.replace counts "measure"
                      (1 + Option.value ~default:0 (Hashtbl.find_opt counts "measure"));
                    (acc *. (1. -. f)) +. (f *. (1. -. acc))
                | _ -> acc)
              0. flips
          in
          let instr = match basis with Sys_ast.BX -> "MX" | Sys_ast.BZ -> "M" in
          line (if p > 0. then Printf.sprintf "%s(%s) %d" instr (fmt p) q else Printf.sprintf "%s %d" instr q);
          let m = R.measure tr (match basis with Sys_ast.BX -> Code.PX | Sys_ast.BZ -> Code.PZ) q in
          Hashtbl.replace cell_records cell [ m ];
          Hashtbl.replace rec_where m
            (Printf.sprintf "%s[%d] at %d ns, %s" (fst name) (snd name) o.start o.site);
          Hashtbl.replace rec_name m name;
          (match role_of ~site:o.site name with
          | Some i ->
              if not (Hashtbl.mem support i) then
                set_support i ~own:name (List.sort_uniq compare slots.(q).partners);
              compare_role ~site:o.site i [ m ]
          | None -> ());
          Hashtbl.replace final_rec name m;
          slots.(q).post_measure <- true;
          let ds, us, tag = before_after `After in
          discrete tag qs ds;
          updates qs us
      | E.Route rs ->
          List.iter
            (fun q ->
              if not slots.(q).live then (
                slots.(q).live <- true;
                slots.(q).live_since <- o.start))
            rs;
          let ds, us, tag = before_after `Before in
          discrete tag qs ds;
          updates qs us;
          busy ();
          let ds, us, tag = before_after `After in
          discrete tag qs ds;
          updates qs us;
          List.iter (fun q -> slots.(q).route_group <- rs) rs
      | E.Release q ->
          R.release tr q;
          let s = slots.(q) in
          if s.live then live_ns := !live_ns +. float (o.start - s.live_since);
          s.live <- false;
          s.post_measure <- false;
          s.spectator <- PL.zero_weights;
          s.route_group <- []
      | E.Parity (target, sources) -> (
          let rs = xor_records (List.concat_map records_of sources) in
          Hashtbl.replace cell_records target rs;
          match role_of ~site:o.site ("parity", target) with
          | Some i -> compare_role ~site:o.site i rs
          | None -> ())
      | E.Frame (paulis, cells) ->
          let letter = function Sys_ast.PaX -> Code.PX | Sys_ast.PaY -> Code.PY | Sys_ast.PaZ -> Code.PZ in
          frames := (R.frame tr (List.map (fun (p, q) -> (q, letter p)) paulis), cells) :: !frames
      | E.Guarded (p, q, cells, negated) ->
          let rs = xor_records (List.concat_map records_of cells) in
          let letter, name =
            match p with
            | Sys_ast.PaX -> (Code.PX, "CX")
            | Sys_ast.PaY -> (Code.PY, "CY")
            | Sys_ast.PaZ -> (Code.PZ, "CZ")
          in
          if negated then
            line
              (Printf.sprintf "%s %d"
                 (match p with Sys_ast.PaX -> "X" | Sys_ast.PaY -> "Y" | Sys_ast.PaZ -> "Z")
                 q);
          List.iter (fun m -> line (Printf.sprintf "%s %s %d" name (rec_ref m) q)) rs;
          R.apply_if tr q letter ~negated rs;
          let ds, us, tag = before_after `After in
          discrete tag qs ds;
          updates qs us
      | E.Inject (k, sites) -> Hashtbl.replace logicals k (R.inject tr sites)
      | E.Classical _ -> ());
      List.iter (fun q -> slots.(q).last_end <- max slots.(q).last_end (o.start + o.dur)) qs;
      (* spectators of all_live and routed_with are charged when the time slot closes; parallel_ops
       pairs are charged as they overlap *)
      match kind with
      | Some (k, g) when o.dur > 0 ->
          moment_ops := (o, qs, k, g, st) :: !moment_ops;
          List.iter (fun q -> Hashtbl.replace busy_now q ()) qs;
          if parallel then begin
            active := List.filter (fun ((a : E.op), _) -> a.start + a.dur > o.start) !active;
            List.iter
              (fun ((a : E.op), aqs) ->
                match kind_of a.ev with
                | Some (ak, ag) ->
                    let lo = o.start and hi = min (a.start + a.dur) (o.start + o.dur) in
                    expose (ak, ag, state_fn aqs) P.Parallel_ops ~from_qs:aqs lo hi qs;
                    expose (k, g, st) P.Parallel_ops ~from_qs:qs lo hi aqs
                | None -> ())
              !active;
            active := (o, qs) :: !active
          end
      | _ -> ())
    ops;
  close_moment ();
  Array.iteri (fun _ s -> if s.live then live_ns := !live_ns +. float (!last - s.live_since)) slots;
  (* observables: their records corrected by the frame updates before their measurements *)
  (* newest frame first: a frame's cells were written before it, so only older frames flip them *)
  let framed rs =
    List.fold_left
      (fun rs (f, cells) ->
        let odd = List.fold_left (fun odd r -> if R.flips f r then not odd else odd) false rs in
        if odd then xor_records (rs @ List.concat_map records_of cells) else rs)
      rs !frames
  in
  let bit k =
    match Hashtbl.find_opt logicals k with
    | Some u -> u
    | None -> raise (E.Unsupported (Printf.sprintf "observable reads logical %d, which was not injected" k))
  in
  let hidden = Hashtbl.fold (fun k u acc -> (u, k) :: acc) logicals [] in
  let obs =
    List.map
      (fun (o : observable) ->
        let rs = framed (xor_records (List.concat_map records_of o.cells)) in
        let e = R.expression tr rs in
        let reads =
          match o.reads with
          | Some ks ->
              let expect = List.sort compare (List.map bit ks) in
              if e.vs <> expect then
                raise
                  (R.Not_deterministic
                     (Printf.sprintf
                        "an observable of %d records depends on %d outcomes, not exactly the logicals %s"
                        (List.length rs) (List.length e.vs)
                        (String.concat "," (List.map string_of_int ks))));
              ks
          | None ->
              if e.vs = [] || not (List.for_all (fun v -> List.mem_assoc v hidden) e.vs) then begin
                (* name the records whose own outcome is random, for the refusal *)
                let random =
                  List.filter
                    (fun r -> List.exists (fun v -> not (List.mem_assoc v hidden)) (R.expression tr [ r ]).vs)
                    rs
                in
                raise
                  (R.Not_deterministic
                     (Printf.sprintf
                        "an observable of %d records depends on outcomes other than hidden logicals; random \
                         records among them: %s"
                        (List.length rs)
                        (String.concat "; "
                           (List.map
                              (fun r ->
                                Option.value ~default:(Printf.sprintf "record %d" r)
                                  (Hashtbl.find_opt rec_where r))
                              (List.filteri (fun i _ -> i < 6) random)))))
              end;
              List.sort compare (List.map (fun v -> List.assoc v hidden) e.vs)
        in
        (rs, reads, e.c))
      observables
  in
  (* boundary detectors: each role's last outcome with the final records of its data, or, when it
     reads hidden logicals, with observables whose logicals add up to the same (elimination over GF(2)
     on bitmasks of the hidden logicals) *)
  let mask_of vs =
    List.fold_left
      (fun m v -> match List.assoc_opt v hidden with Some k when k < 62 -> m lor (1 lsl k) | _ -> -1)
      0 vs
  in
  let rows =
    List.filter_map
      (fun (rs, reads, _) ->
        let m = List.fold_left (fun m k -> if k < 62 then m lxor (1 lsl k) else m) 0 reads in
        if m = 0 then None else Some (m, rs))
      obs
  in
  (* a reduced basis: (pivot bit, mask, records) *)
  let basis =
    List.fold_left
      (fun basis (m, rs) ->
        let m, rs =
          List.fold_left
            (fun (m, rs) (p, bm, brs) ->
              if m land p <> 0 then (m lxor bm, xor_records (rs @ brs)) else (m, rs))
            (m, rs) basis
        in
        if m = 0 then basis else (m land -m, m, rs) :: basis)
      [] rows
  in
  let combine target =
    if target <= 0 then None
    else
      let m, rs =
        List.fold_left
          (fun (m, rs) (p, bm, brs) -> if m land p <> 0 then (m lxor bm, xor_records (rs @ brs)) else (m, rs))
          (target, []) basis
      in
      if m = 0 then Some rs else None
  in
  (* latest last outcome first: a stabilizer measured under two roles (a block's checks in one merge's
     round unit, then in another's) closes on its latest measurement, and the earlier role's boundary
     parity, which would span the later rounds, is then dependent and left out *)
  let roles =
    let latest rs = List.fold_left max (-1) rs in
    List.sort
      (fun (i, a) (j, b) -> compare (latest b, j) (latest a, i))
      (Hashtbl.fold (fun i m acc -> (i, m) :: acc) last_role [])
  in
  let closing : (int, int list) Hashtbl.t = Hashtbl.create 256 in
  (* a check's last record -> its boundary parity *)
  let unclosed =
    List.filter
      (fun (i, last) ->
        (* the data it touched, else every qubit it touched (a patch held in the ancilla register) *)
        match Hashtbl.find_opt support i with
        | Some all ->
            let data = List.filter (fun (r, _) -> r = "data") all in
            not
              (List.exists
                 (fun ds ->
                   ds <> []
                   && List.for_all (Hashtbl.mem final_rec) ds
                   &&
                   let rs = xor_records (last @ List.map (Hashtbl.find final_rec) ds) in
                   R.constant tr rs
                   &&
                   (detector rs;
                    (match last with [ r ] -> Hashtbl.replace closing r rs | _ -> ());
                    true))
                 (if data = all then [ all ] else [ data; all ]))
        | None -> true)
      roles
  in
  (* then the outcomes that read hidden logicals (a product's), with observables of the same logicals,
     each check in them that closed on its own data replaced by that data: a fault on such a check then
     meets its own two detectors, not a third *)
  List.iter
    (fun (_, last) ->
      let e = R.expression tr last in
      if e.vs <> [] then
        match combine (mask_of e.vs) with
        | Some ors ->
            let rs = xor_records (last @ ors) in
            let rs =
              List.fold_left
                (fun rs r ->
                  match Hashtbl.find_opt closing r with
                  | Some b when List.mem r rs -> xor_records (rs @ b)
                  | _ -> rs)
                rs rs
            in
            if R.constant tr rs then detector rs
        | None -> ())
    unclosed;
  (* last, for any deterministic record no declared detector covers: the records its expression cancels with,
     a constant parity by construction (less local than a role's, so only where the roles leave a gap) *)
  List.iter
    (fun m ->
      match Hashtbl.find_opt tr.R.span_detectors m with
      | Some rs when R.constant tr rs -> detector rs
      | _ -> ())
    (List.sort compare (Hashtbl.fold (fun m () acc -> m :: acc) tr.R.in_span_records []));
  let values =
    List.mapi
      (fun i (rs, _, v) ->
        line (Printf.sprintf "OBSERVABLE_INCLUDE(%d) %s" i (String.concat " " (List.map rec_ref rs)));
        v)
      obs
  in
  let summary =
    {
      qubits = x.slots;
      operations = List.length ops;
      detectors = !detectors;
      detector_space = tr.deterministic;
      records = tr.records;
      duration_ns = !last;
      moments_ns = List.rev !moments;
      observable_values = values;
      observable_reads = List.map (fun (_, r, _) -> r) obs;
      uncovered =
        (let l =
           List.sort compare
             (Hashtbl.fold
                (fun m () acc -> if Hashtbl.mem det_basis m then acc else m :: acc)
                tr.in_span_records [])
         in
         List.filteri
           (fun i _ -> i < 8)
           (List.map (fun m -> Option.value ~default:"?" (Hashtbl.find_opt rec_where m)) l));
      channels = List.map (fun t -> (t, Option.value ~default:0 (Hashtbl.find_opt counts t))) tag_names;
      idle_fraction = (if !live_ns > 0. then !idle_ns /. !live_ns else 0.);
    }
  in
  (Buffer.contents b, summary)
