(* P6 schedule, the unit being scheduled, and what each operation takes: its time, its services and its holds. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine

type ctx = {
  m : M.t;
  spans : (string, idx) Hashtbl.t (* scheduled unit spans, in their formals *);
  formals : (string, string list) Hashtbl.t;
  batch_limit : int; (* ancilla qubits one request may prepare *)
  helper : bool;
  mutable counter : int;
}

let fresh ctx stem =
  ctx.counter <- ctx.counter + 1;
  Printf.sprintf "%s%d" stem ctx.counter

(* Binders of the sums in spans: unique across units.  A callee's span is substituted into
   its caller's, so a per-unit name (every unit's context counts from the same start) would
   capture the caller's binder of the same name. *)
let sum_counter = ref 0

let fresh_sum stem =
  incr sum_counter;
  Printf.sprintf "%s%d" stem !sum_counter

(* The listing's sites and bands *)

let site : qubit -> S.site = function
  | QD e -> S.site_at S.RData e
  | QA e -> S.site_at S.RAnc e
  | QP e -> S.site_at S.RAncPatch e
  | QG (g, _) -> refuse "an unallocated group `%s` reached scheduling" g

let site_ax (q, a) = { (site q) with S.spauli = Some a }

let rband : band -> S.rec_band = function
  | BA (Syn, b, n) -> { S.rreg = S.CSyn; rbase = b; rlen = n }
  | BA (Rec, b, n) -> { S.rreg = S.CRec; rbase = b; rlen = n }
  | BS (r, i) -> { S.rreg = S.CSrc r; rbase = i; rlen = Lit 1 }
  | b -> refuse "an unallocated band %s reached scheduling" (band_pretty b)

(* a guard of either polarity: [neg] for the outcome-0 branch *)
let sguard neg bs b = if neg then S.GuardNot (bs, b) else S.Guard (bs, b)

(* A run of consecutive qubits as one block site when it is one. *)
let block_sites (qs : qubit list) : S.site list =
  match qs with
  | [] -> []
  | q0 :: _ ->
      let base = match q0 with QA e | QP e | QD e -> e | QG _ -> Lit 0 in
      let contiguous =
        List.for_all2
          (fun i q ->
            match (q0, q) with
            | QA _, QA e | QP _, QP e | QD _, QD e ->
                fold (Sub (e, base)) = Lit i && fold (Add (base, Lit i)) = fold e
            | _ -> false)
          (List.init (List.length qs) Fun.id)
          qs
      in
      if contiguous then
        let reg = match q0 with QA _ -> S.RAnc | QP _ -> S.RAncPatch | _ -> S.RData in
        [ S.site_block reg base (Lit (List.length qs)) ]
      else List.map site qs

(* A premise's blocks: the maximal runs of consecutive qubits of one register, each one site. *)
let run_sites (qs : qubit list) : S.site list =
  let next a b =
    match (a, b) with
    | QA x, QA y | QP x, QP y | QD x, QD y -> fold (Sub (y, x)) = Lit 1 && fold (Add (x, Lit 1)) = fold y
    | _ -> false
  in
  let rec go acc run = function
    | [] -> List.rev (match run with [] -> acc | r -> List.rev r :: acc)
    | q :: rest -> (
        match run with
        | p :: _ when next p q -> go acc (q :: run) rest
        | [] -> go acc [ q ] rest
        | r -> go (List.rev r :: acc) [ q ] rest)
  in
  List.concat_map block_sites (go [] [] qs)

(* Durations and service demands (the VM's model) *)

let lit (e : idx) = match fold e with Lit n -> Some n | _ -> None
let closed_spans = closed_spans
let closed_lit = closed_value

let bits_of (bs : band list) : idx =
  List.fold_left
    (fun a b -> fold (Add (a, match b with BA (_, _, n) -> n | BS _ -> Lit 1 | _ -> Lit 0)))
    (Lit 0) bs

(* The decoder's input rate: the classical capacity, or one job's rate when declared. *)
let decode_cap (m : M.t) =
  match m.M.decoder_bw with Some d -> min d m.M.classical_bw | None -> m.M.classical_bw

(* The widest band, in bits, whose input fits the latency of the narrowest decode: every band up to it
   is decoded in the plain form.  A decode whose width is not a number and may pass it is listed in both
   forms, each under its presence (the item loop of the scheduler, `Decode` under `present`);
   Sysc_cover_overlap reads the pair as the one decode it is. *)
let decode_fit (m : M.t) : int = decode_cap m * M.decode_latency m 0 / 1000

(* A decode whose input does not fit the decoder latency receives an explicit input phase long
   enough for the capacity.  The latency is the machine's for the band's width (`decoder_latency_model`,
   Sysc_machine.decode_latency; the constant `decoder_latency_ns` without it). *)
let decode_kind (m : M.t) (rounds : idx) (bits : idx) : S.opkind * idx =
  let cap = decode_cap m in
  match lit bits with
  | Some b when b > 0 && M.rate b (M.decode_latency m b) <= cap ->
      (S.DecodeSyndrome rounds, Lit (M.decode_latency m b))
  | _ ->
      let input = fold (Div (Add (Mul (Lit 1000, bits), Lit (cap - 1)), Lit cap)) in
      (S.DecodeSyndromeInput (rounds, input), fold (Add (M.decode_latency_idx m bits, input)))

(* Optimization `derive-decoders` (background maintenance; design 4.6a, F44): the decoders one
   maintained block holds, derived instead of the constant 1.  The block's syndrome is a
   stream of `checks` bits per round of `round` ns.  It is decoded in batches of r rounds, one
   job per batch, a job lasting what `decode_kind` gives a decode of r * checks bits (the
   decoder's latency, plus an input phase when the bits do not fit it).  k decoders keep up when
   a job ends within the k batches that arrive meanwhile:  job(r) <= k * r * round.  The result
   is the least k that some r reaches and the least such r, with r at most the machine's
   `decoder_window_rounds` when it declares one (the history a decoder may hold), else the
   least r that reaches the least k any batch can.  Both are printed in `spec maintenance`
   (`decoders`, `decode_batch_rounds`) for the VM to check from the printed numbers. *)
let derive_decoders = ref false

let maintenance_job (m : M.t) ~(checks : int) (r : int) : int =
  match decode_kind m (Lit r) (Lit (r * checks)) with
  | _, d -> (
      match lit d with
      | Some v -> v
      | None -> refuse "a maintenance decode of %d rounds has no literal duration" r)

let maintenance_decoding (m : M.t) ~(checks : int) ~(round : int) : int * int =
  if checks <= 0 || round <= 0 then (1, 1)
  else begin
    let need r =
      let j = maintenance_job m ~checks r and w = r * round in
      (j + w - 1) / w
    in
    let limit = match m.M.decoder_window_rounds with Some w -> max 1 w | None -> 1_000_000 in
    (* need r never increases by more than rounding as r grows; scan by doubling, then refine *)
    let best = ref (need 1, 1) in
    let r = ref 1 in
    while !r <= limit do
      let k = need !r in
      if k < fst !best then best := (k, !r);
      r := if !r < 4096 then !r + 1 else !r * 2
    done;
    (if limit > 4096 || limit = match m.M.decoder_window_rounds with Some w -> max 1 w | None -> -1 then
       let k = need limit in
       if k < fst !best then best := (k, limit));
    (* the least r with that k, between the previous probe and the found one *)
    let k, hi = !best in
    let lo = ref 1 and hi = ref hi in
    while !lo < !hi do
      let mid = (!lo + !hi) / 2 in
      if need mid <= k then hi := mid else lo := mid + 1
    done;
    (k, !lo)
  end

(* The services one maintained block is charged, the one source of `spec maintenance`'s numbers
   (P3) and of what `reserve-maintenance` reserves: gates, classical and ancilla rates from the
   round helper's measured peaks (`checks` syndrome bits per `round` at least), the decoders
   (1, or the derived count).  The routing of a round whose gates are routed is charged only
   when the contract declares it (`maintenance_routing`), as `derive-contracts` does. Without
   the declaration a listing with routed rounds is not admissible in background. *)
let maintenance_routing = ref false

let maintenance_services (m : M.t) ~(checks : int) ~(round : int) (peaks : int array) : int array =
  let d = M.zero_services () in
  d.(0) <- max 1 peaks.(0);
  d.(2) <- (if !derive_decoders then fst (maintenance_decoding m ~checks ~round) else 1);
  d.(3) <- max (M.rate checks round) peaks.(3);
  d.(5) <- max 1 peaks.(5);
  if !maintenance_routing then d.(4) <- peaks.(4);
  d

type facts = {
  kind : S.opkind;
  dur : idx; (* the operation's hold *)
  demand : int array option (* None when symbolic *);
  live : idx; (* change of live ancilla qubits at its start *)
}

(* Optimization `stream-decodes` (off by default; with
   `decoder_latency_model`): a decode of a literal syndrome band over literal rounds is the VM's
   streamed decode (docs/design/STREAMED_DECODE.md): the decoder takes the syndrome while the rounds
   run, so after the last round it takes the latency of its last job (Sysc_machine.streamed_decode),
   not of the whole band.  Its window is the rounds times the shortest span of a round helper this
   compile has scheduled, a lower bound of the time its rounds took (a shorter window charges more
   decoders, and the VM requires only that the window lie inside the decode's frame).  Where the
   expansion names the round helper whose calls wrote the decode's records (`cell-decode`), the
   window is the rounds times that helper's span: its calls on one block act on the same qubits,
   so they run one after another.  It charges
   no classical transfer (the measurements sent the bits) and holds its decoders over
   [start - window, end] in the VM: the scheduler reserves them from the window's start
   (`fits_lead`), and with `derive-contracts` a window that opens before its statement is charged
   what the statements before it still hold (`holds`, F82).  Record and readout decodes stay batch. *)
let stream_decodes = ref false

(* `stream-records` (with `stream-decodes`): a record band written over several rounds (the parity of
   a merge's cat checks, `decode rounds=27 c[..]`) is streamed like the syndrome of those rounds, so it
   does not wait the whole window after them (GidneyEkera2021 F29).  A one-round readout stays batch. *)
let stream_records = ref false

(* the streamed decodes placed, and the longest window among them (F82, `loop_at`) *)
let streamed_placed = ref 0
let longest_window = ref 0

let shortest_round (ctx : ctx) : int option =
  Hashtbl.fold
    (fun name span acc ->
      if not (Expand_env.is_round_helper name) then acc
      else
        match (lit span, acc) with
        | Some x, Some y when x > 0 -> Some (min x y)
        | Some x, None when x > 0 -> Some x
        | _ -> acc)
    ctx.spans None

(* Admission control (the compiler as an operating system: a request that does not fit waits).  A
   `patch` request under background maintenance holds, beside its data qubits, the measure
   qubits its maintenance uses, which the VM charges with it: (block size, measure qubits per
   block) of the file's code, set by Sysc; None (no maintenance) counts the data qubits alone. *)
let patch_measure : (int * int) option ref = ref None

(* The live qubits a request (or, negated, its release) opens: its own, and a maintained patch's
   measure qubits. *)
let request_live (n : idx) (patch : bool) : int option =
  match (lit n, !patch_measure) with
  | Some k, Some (block, measure) when patch && block > 0 -> Some (k + ((k + block - 1) / block * measure))
  | v, _ -> v

(* `software-frames` (Jacinto2026 F10): a Pauli frame update is a table the controller keeps, not an operation on its
   qubit, so a gate or a surgery on that qubit need not wait for the decode the update reads.  What reads an outcome
   does wait: the read that decides a guard (`Frame (bs, [])`, P2) comes after every earlier update, since the update
   may flip what it reads.  So one classical cell, the frame ledger, that an update reads and a guard's read writes:
   updates overlap each other, and guards stay in order with them.  The listing's update is
   `pauli_frame_update table <targets>`, which holds no qubit, and the VM checks that a guard waits for it
   (docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md).  Not proved in Lean. *)
let software_frames = ref false

let facts (ctx : ctx) (o : op) : facts =
  let m = ctx.m in
  let d = M.zero_services () in
  let traffic_rate bits dur =
    match (lit bits, lit dur) with Some b, Some t -> if b = 0 then Some 0 else Some (M.rate b t) | _ -> None
  in
  let with_classical bits dur k =
    match traffic_rate bits dur with
    | Some r ->
        d.(3) <- r;
        { kind = k; dur; demand = Some d; live = Lit 0 }
    | None -> { kind = k; dur; demand = None; live = Lit 0 }
  in
  match o with
  | G1 (g, _) ->
      d.(0) <- 1;
      { kind = S.Gate1q g; dur = Lit m.M.gate1q_ns; demand = Some d; live = Lit 0 }
  | G2 (g, _, _) ->
      d.(0) <- 1;
      { kind = S.Gate2q g; dur = Lit m.M.gate2q_ns; demand = Some d; live = Lit 0 }
  | Meas (b, _, _) -> with_classical (Lit 1) (Lit m.M.measure_ns) (S.Measure b)
  | Route qs ->
      d.(4) <- M.rate (List.length qs) m.M.route_ns;
      d.(6) <- 1;
      { kind = S.Route; dur = Lit m.M.route_ns; demand = Some d; live = Lit 0 }
  | ReqA (_, n, patch) -> (
      match lit n with
      | Some k ->
          d.(5) <- M.rate k m.M.reset_ns;
          if patch && d.(5) > m.M.ancilla_bw then
            refuse
              "maintenance (P3): a maintained patch of %d qubits cannot be prepared in one reset window of \
               %d ns at ancilla_bandwidth %d qubits/us (needs %d); use --maintenance none or a machine that \
               can prepare a whole block"
              k m.M.reset_ns m.M.ancilla_bw d.(5);
          {
            kind = S.RequestAncilla n;
            dur = Lit m.M.reset_ns;
            demand = Some d;
            live = (match request_live n patch with Some v -> Lit v | None -> n);
          }
      | None -> { kind = S.RequestAncilla n; dur = Lit m.M.reset_ns; demand = None; live = n })
  | RelA (_, n, patch) ->
      {
        kind = S.ReleaseAncilla n;
        dur = Lit 0;
        demand = Some d;
        live = fold (Sub (Lit 0, match request_live n patch with Some v -> Lit v | None -> n));
      }
  | Decode (r, bs, own) -> (
      let bits = bits_of bs in
      (* one round of those that wrote the records *)
      let round_span () =
        match Option.map (Hashtbl.find_opt ctx.spans) own with
        | Some (Some s) -> ( match lit s with Some x when x > 0 -> Some x | _ -> shortest_round ctx)
        | _ -> shortest_round ctx
      in
      let streamed =
        let several = match lit r with Some x -> x >= 2 | None -> false in
        if
          (not !stream_decodes) || bs = []
          || not
               (List.for_all
                  (function
                    | BA (Syn, _, _) -> true | BA (Rec, _, _) -> !stream_records && several | _ -> false)
                  bs)
        then None
        else
          match (lit r, lit bits) with
          | Some x, Some b when x >= 1 && b >= 1 ->
              Option.map
                (fun span ->
                  let window = Gexpr.checked_mul x span in
                  let dur, k = M.streamed_decode m ~rounds:x ~bits:b ~window in
                  (x, b, window, dur, k))
                (round_span ())
          | _ -> None
      in
      match streamed with
      | Some (rounds, b, window, dur, k) ->
          incr streamed_placed;
          longest_window := max !longest_window window;
          d.(2) <- k;
          {
            kind = S.DecodeSyndromeStreamed (Lit rounds, Lit b, Lit window);
            dur = Lit dur;
            demand = Some d;
            live = Lit 0;
          }
      | None -> (
          let kind, dur = decode_kind m r bits in
          d.(2) <- 1;
          let input = match kind with S.DecodeSyndromeInput (_, i) -> i | _ -> dur in
          match traffic_rate bits input with
          | Some rt ->
              d.(3) <- rt;
              { kind; dur; demand = (if lit dur = None then None else Some d); live = Lit 0 }
          | None -> { kind; dur; demand = None; live = Lit 0 }))
  | Frame (bs, sites) ->
      with_classical (bits_of bs) (Lit m.M.frame_ns)
        (if !software_frames && sites <> [] then S.PauliFrameTable else S.PauliFrameUpdate)
  | Parity (v, n, mask, bs, _, bits) ->
      with_classical
        (fold (Add (bits, Lit 1)))
        (Lit m.M.frame_ns)
        (S.ParityRecord (v, n, mask, List.map rband bs, bits))
  | Magic (k, _, work) when M.slot_ns m k <> None ->
      (* `factory-supply`: [place_op] charges the factory slot; the factories' load is the reserve *)
      {
        kind = S.RequestMagic k;
        dur = Lit (M.magic_hold m k);
        demand = Some d;
        live = Lit (List.length work);
      }
  | Magic (k, _, work) ->
      let f = M.factory_for m k in
      d.(1) <- 1;
      d.(0) <- M.factory_field f "gates";
      d.(2) <- M.factory_field f "decoders";
      d.(3) <- M.factory_field f "classical_data_bandwidth";
      d.(4) <- M.factory_field f "qubit_routing_bandwidth";
      let hold = M.magic_hold m k in
      d.(5) <- (if work = [] then 0 else M.rate (List.length work) hold);
      { kind = S.RequestMagic k; dur = Lit hold; demand = Some d; live = Lit (List.length work) }
  | Rotate _ ->
      (* An unlowered rotation has no circuit: its decoding and feed-forward cannot be derived
         from the machine, and a fixed "magic + decoder latency" would be a uniform reaction
         time.  The VM refuses the opcode too (IMPLEMENTATION_REQUIRED). *)
      refuse
        "an unlowered ppm_rotate has no derivable duration; lower rotations with `prepare_qec --opt \
         synth-rotations`"
  | Premise (name, _, bs) ->
      (* priced by the machine file's `spec premise.NAME`, exactly as the VM charges it: the declared services, and
         the classical traffic of the records it writes over its latency, as for any operation *)
      let p = M.premise m name in
      let f = Premise_decl.field p in
      let bits =
        List.fold_left
          (fun acc b ->
            let w = match b with BQ (_, _, n) | BI (_, _, n) | BA (_, _, n) -> n | BS _ -> Lit 1 in
            match fold w with
            | Lit k -> acc + k
            | w -> refuse "premise `%s` writes a record band of width %s, not a number" name (pp w))
          0 bs
      in
      d.(0) <- f "gates";
      d.(2) <- f "decoders";
      d.(3) <- (f "classical_data_bandwidth" + if bits = 0 then 0 else M.rate bits (f "latency"));
      d.(4) <- f "qubit_routing_bandwidth";
      d.(5) <- f "ancilla_bandwidth";
      { kind = S.Premise name; dur = Lit (f "latency"); demand = Some d; live = Lit (f "workspace_qubits") }
  | Req _ | Rel _ -> refuse "an unallocated request reached scheduling"

(* The listing's operation at time `at`. *)
let ledger_space = "frame ledger"

(* A table update's targets must be live at the update (the VM's USE_BEFORE_ALLOCATION, USE_AFTER_RELEASE): an update
   reads the target's liveness, a request or release of the block writes it, so a release does not move ahead
   of an update of its qubits.  Gates do not touch this space, so surgeries still do not wait for updates. *)
let target_space (s : string) = "frame target " ^ s

let emit (o : op) (f : facts) (at : idx) : S.prog =
  let mk = S.mk ~at in
  let op =
    match o with
    | G1 (_, q) -> mk ~sites:[ site q ] f.kind
    | G2 (_, a, b) -> mk ~sites:[ site a; site b ] f.kind
    | Meas (_, q, r) -> mk ~sites:[ site q ] ~writes:[ rband r ] f.kind
    | Route qs -> mk ~sites:(List.map site qs) f.kind
    | ReqA (b, n, p) | RelA (b, n, p) ->
        (* A maintained patch: the printer writes `patch` for a request or release
           whose one site carries an axis tag (Sys_lines.op_line). *)
        let s = S.site_block S.RAnc b n in
        mk ~sites:[ (if p then { s with S.spauli = Some S.PaZ } else s) ] f.kind
    | Decode (_, bs, _) -> mk ~reads:(List.map rband bs) f.kind
    | Frame (bs, sites) -> mk ~reads:(List.map rband bs) ~sites:(List.map site_ax sites) f.kind
    | Parity (v, n, _, bs, dst, _) ->
        (* The read hull of the family, for bounds; `bits` counts what is read. *)
        let hull (b : S.rec_band) =
          if not (List.mem v (expr_vars b.S.rbase @ expr_vars b.S.rlen)) then b
          else
            let lo =
              match Gexpr.extremes ~v ~lo:(Lit 0) ~hi:n b.S.rbase with
              | Some (l, _) -> l
              | None -> refuse "parity family band %s has no bound" (pp b.S.rbase)
            in
            let hi =
              match Gexpr.extremes ~v ~lo:(Lit 0) ~hi:n (Add (b.S.rbase, b.S.rlen)) with
              | Some (_, h) -> h
              | None -> refuse "parity family band end has no bound"
            in
            { b with S.rbase = lo; rlen = fold (Sub (hi, lo)) }
        in
        mk ~reads:(List.map (fun b -> hull (rband b)) bs) ~writes:[ rband dst ] f.kind
    | Magic (_, out, work) -> mk ~sites:(block_sites out) ~work:(block_sites work) f.kind
    | Rotate (_, _, _, _, _, sites) -> mk ~sites:(List.map site_ax sites) f.kind
    | Premise (_, qs, bs) -> mk ~sites:(run_sites qs) ~writes:(List.map rband bs) f.kind
    | Req _ | Rel _ -> assert false
  in
  S.Op op

let reset () =
  software_frames := false;
  stream_records := false;
  sum_counter := 0;
  stream_decodes := false;
  derive_decoders := false;
  maintenance_routing := false;
  patch_measure := None;
  streamed_placed := 0;
  longest_window := 0;
  closed_spans := false
