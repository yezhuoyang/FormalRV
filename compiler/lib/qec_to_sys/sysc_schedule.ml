(* P6 schedule: start times, loop periods and the service model (design 4.6).

   A unit's body is a sequence of segments (maximal runs of operations whose
   duration and service demand are machine literals) and barriers (loops,
   guards, calls, and operations whose duration or demand is symbolic).  A
   barrier starts when everything before it has finished and the next segment
   starts when the barrier has finished, so every time is `base + literal` and
   no symbolic maximum is ever needed.

   Inside a segment a list scheduler places each operation, in program order,
   at the earliest time at which (1) every earlier operation it depends on has
   finished and (2) every service stays within the machine's capacity over its
   whole interval.  Two operations depend on each other when they may touch a
   common qubit, or a common record with at least one write (a decode counts as
   a write of the records it reads, so a later read waits for it).  Symbolic
   addresses are compared through Sysc_lin: only provably disjoint addresses
   are independent.

   A loop's period is a binder-free upper bound of its body's span, so trips
   never overlap.  A call occupies its callee's span. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
module M = Sysc_machine

type ctx =
  { m : M.t
  ; spans : (string, idx) Hashtbl.t           (* scheduled unit spans, in their formals *)
  ; formals : (string, string list) Hashtbl.t
  ; batch_limit : int                          (* ancilla qubits one request may prepare *)
  ; helper : bool
  ; mutable counter : int }

let fresh ctx stem = ctx.counter <- ctx.counter + 1; Printf.sprintf "%s%d" stem ctx.counter

(* Binders of the sums in spans: unique across units.  A callee's span is substituted into
   its caller's, so a per-unit name (every unit's context counts from the same start) would
   capture the caller's binder of the same name. *)
let sum_counter = ref 0
let fresh_sum stem = incr sum_counter; Printf.sprintf "%s%d" stem !sum_counter

(* ---- the listing's sites and bands ---- *)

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
      let contiguous = List.for_all2 (fun i q -> match q0, q with
        | QA _, QA e | QP _, QP e | QD _, QD e -> fold (Sub (e, base)) = Lit i && fold (Add (base, Lit i)) = fold e
        | _ -> false) (List.init (List.length qs) Fun.id) qs in
      if contiguous then
        let reg = match q0 with QA _ -> S.RAnc | QP _ -> S.RAncPatch | _ -> S.RData in
        [ S.site_block reg base (Lit (List.length qs)) ]
      else List.map site qs

(* A premise's blocks: the maximal runs of consecutive qubits of one register, each one site. *)
let run_sites (qs : qubit list) : S.site list =
  let next a b = match a, b with
    | QA x, QA y | QP x, QP y | QD x, QD y -> fold (Sub (y, x)) = Lit 1 && fold (Add (x, Lit 1)) = fold y
    | _ -> false in
  let rec go acc run = function
    | [] -> List.rev (match run with [] -> acc | r -> List.rev r :: acc)
    | q :: rest -> (match run with
        | p :: _ when next p q -> go acc (q :: run) rest
        | [] -> go acc [ q ] rest
        | r -> go (List.rev r :: acc) [ q ] rest) in
  List.concat_map block_sites (go [] [] qs)

(* ---- durations and service demands (the VM's model) ---- *)

let lit (e : idx) = match fold e with Lit n -> Some n | _ -> None

let closed_spans = closed_spans
let closed_lit = closed_value

let bits_of (bs : band list) : idx =
  List.fold_left (fun a b -> fold (Add (a, match b with BA (_, _, n) -> n | BS _ -> Lit 1 | _ -> Lit 0))) (Lit 0) bs

(* The decoder's input rate: the classical capacity, or one job's rate when declared. *)
let decode_cap (m : M.t) = match m.M.decoder_bw with Some d -> min d m.M.classical_bw | None -> m.M.classical_bw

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
  | Some b when b > 0 && M.rate b (M.decode_latency m b) <= cap -> S.DecodeSyndrome rounds, Lit (M.decode_latency m b)
  | _ ->
      let input = fold (Div (Add (Mul (Lit 1000, bits), Lit (cap - 1)), Lit cap)) in
      S.DecodeSyndromeInput (rounds, input), fold (Add (M.decode_latency_idx m bits, input))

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
  | _, d -> (match lit d with Some v -> v | None -> refuse "a maintenance decode of %d rounds has no literal duration" r)
let maintenance_decoding (m : M.t) ~(checks : int) ~(round : int) : int * int =
  if checks <= 0 || round <= 0 then (1, 1) else begin
    let need r = let j = maintenance_job m ~checks r and w = r * round in (j + w - 1) / w in
    let limit = match m.M.decoder_window_rounds with Some w -> max 1 w | None -> 1_000_000 in
    (* need r never increases by more than rounding as r grows; scan by doubling, then refine *)
    let best = ref (need 1, 1) in
    let r = ref 1 in
    while !r <= limit do
      let k = need !r in
      if k < fst !best then best := (k, !r);
      r := if !r < 4096 then !r + 1 else !r * 2
    done;
    (if limit > 4096 || limit = (match m.M.decoder_window_rounds with Some w -> max 1 w | None -> -1) then
       let k = need limit in if k < fst !best then best := (k, limit));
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
   when the contract declares it (`maintenance_routing`; INTERFACE_maintenance.md): today's
   contract does not, and a listing with routed rounds is then not admissible in background. *)
let maintenance_routing = ref false
let maintenance_services (m : M.t) ~(checks : int) ~(round : int) (peaks : int array) : int array =
  let d = M.zero_services () in
  d.(0) <- max 1 peaks.(0);
  d.(2) <- (if !derive_decoders then fst (maintenance_decoding m ~checks ~round) else 1);
  d.(3) <- max (M.rate checks round) peaks.(3);
  d.(5) <- max 1 peaks.(5);
  if !maintenance_routing then d.(4) <- peaks.(4);
  d

type facts =
  { kind : S.opkind
  ; dur : idx                         (* the operation's hold *)
  ; demand : int array option         (* None when symbolic *)
  ; live : idx }                      (* change of live ancilla qubits at its start *)

(* Optimization `stream-decodes` (off by default; owner decision 2026-10-10, with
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
  Hashtbl.fold (fun name span acc ->
    if not (Sysc_expand.is_round_helper name) then acc
    else match lit span, acc with
      | Some x, Some y when x > 0 -> Some (min x y)
      | Some x, None when x > 0 -> Some x
      | _ -> acc) ctx.spans None

(* Admission control (the compiler as an operating system: a request that does not fit waits).  A
   `patch` request under background maintenance holds, beside its data qubits, the measure
   qubits its maintenance uses, which the VM charges with it: (block size, measure qubits per
   block) of the file's code, set by Sysc; None (no maintenance) counts the data qubits alone. *)
let patch_measure : (int * int) option ref = ref None

(* The live qubits a request (or, negated, its release) opens: its own, and a maintained patch's
   measure qubits. *)
let request_live (n : idx) (patch : bool) : int option =
  match lit n, !patch_measure with
  | Some k, Some (block, measure) when patch && block > 0 -> Some (k + (k + block - 1) / block * measure)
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
  let traffic_rate bits dur = match lit bits, lit dur with
    | Some b, Some t -> if b = 0 then Some 0 else Some (M.rate b t)
    | _ -> None in
  let with_classical bits dur k =
    match traffic_rate bits dur with
    | Some r -> d.(3) <- r; { kind = k; dur; demand = Some d; live = Lit 0 }
    | None -> { kind = k; dur; demand = None; live = Lit 0 } in
  match o with
  | G1 (g, _) -> d.(0) <- 1; { kind = S.Gate1q g; dur = Lit m.M.gate1q_ns; demand = Some d; live = Lit 0 }
  | G2 (g, _, _) -> d.(0) <- 1; { kind = S.Gate2q g; dur = Lit m.M.gate2q_ns; demand = Some d; live = Lit 0 }
  | Meas (b, _, _) -> with_classical (Lit 1) (Lit m.M.measure_ns) (S.Measure b)
  | Route qs ->
      d.(4) <- M.rate (List.length qs) m.M.route_ns; d.(6) <- 1;
      { kind = S.Route; dur = Lit m.M.route_ns; demand = Some d; live = Lit 0 }
  | ReqA (_, n, patch) ->
      (match lit n with
       | Some k ->
           d.(5) <- M.rate k m.M.reset_ns;
           if patch && d.(5) > m.M.ancilla_bw then
             refuse "P3: a maintained patch of %d qubits cannot be prepared in one reset window of %d ns                      at ancilla_bandwidth %d qubits/us (needs %d); use --maintenance none or a machine                      that can prepare a whole block" k m.M.reset_ns m.M.ancilla_bw d.(5);
           { kind = S.RequestAncilla n; dur = Lit m.M.reset_ns; demand = Some d
           ; live = (match request_live n patch with Some v -> Lit v | None -> n) }
       | None -> { kind = S.RequestAncilla n; dur = Lit m.M.reset_ns; demand = None; live = n })
  | RelA (_, n, patch) ->
      { kind = S.ReleaseAncilla n; dur = Lit 0; demand = Some d
      ; live = fold (Sub (Lit 0, (match request_live n patch with Some v -> Lit v | None -> n))) }
  | Decode (r, bs, own) ->
      let bits = bits_of bs in
      (* one round of those that wrote the records *)
      let round_span () = match Option.map (Hashtbl.find_opt ctx.spans) own with
        | Some (Some s) -> (match lit s with Some x when x > 0 -> Some x | _ -> shortest_round ctx)
        | _ -> shortest_round ctx in
      let streamed =
        let several = match lit r with Some x -> x >= 2 | None -> false in
        if not !stream_decodes || bs = []
           || not (List.for_all (function
               | BA (Syn, _, _) -> true
               | BA (Rec, _, _) -> !stream_records && several
               | _ -> false) bs)
        then None
        else match lit r, lit bits with
          | Some x, Some b when x >= 1 && b >= 1 ->
              Option.map (fun span ->
                  let window = Gexpr.checked_mul x span in
                  let dur, k = M.streamed_decode m ~rounds:x ~bits:b ~window in
                  (x, b, window, dur, k)) (round_span ())
          | _ -> None in
      (match streamed with
      | Some (rounds, b, window, dur, k) ->
          incr streamed_placed;
          longest_window := max !longest_window window;
          d.(2) <- k;
          { kind = S.DecodeSyndromeStreamed (Lit rounds, Lit b, Lit window); dur = Lit dur; demand = Some d; live = Lit 0 }
      | None ->
      let kind, dur = decode_kind m r bits in
      d.(2) <- 1;
      let input = match kind with S.DecodeSyndromeInput (_, i) -> i | _ -> dur in
      (match traffic_rate bits input with
       | Some rt -> d.(3) <- rt; { kind; dur; demand = (if lit dur = None then None else Some d); live = Lit 0 }
       | None -> { kind; dur; demand = None; live = Lit 0 }))
  | Frame (bs, sites) ->
      with_classical (bits_of bs) (Lit m.M.frame_ns)
        (if !software_frames && sites <> [] then S.PauliFrameTable else S.PauliFrameUpdate)
  | Parity (v, n, mask, bs, dst, bits) ->
      with_classical (fold (Add (bits, Lit 1))) (Lit m.M.frame_ns)
        (S.ParityRecord (v, n, mask, List.map rband bs, bits))
  | Magic (k, _, work) when M.slot_ns m k <> None ->
      (* `factory-supply`: [place_op] charges the factory slot; the factories' load is the reserve *)
      { kind = S.RequestMagic k; dur = Lit (M.magic_hold m k); demand = Some d; live = Lit (List.length work) }
  | Magic (k, _, work) ->
      let f = M.factory_for m k in
      d.(1) <- 1;
      d.(0) <- M.factory_field f "gates"; d.(2) <- M.factory_field f "decoders";
      d.(3) <- M.factory_field f "classical_data_bandwidth";
      d.(4) <- M.factory_field f "qubit_routing_bandwidth";
      let hold = M.magic_hold m k in
      d.(5) <- (if work = [] then 0 else M.rate (List.length work) hold);
      { kind = S.RequestMagic k; dur = Lit hold; demand = Some d; live = Lit (List.length work) }
  | Rotate _ ->
      (* An unlowered rotation has no circuit: its decoding and feed-forward cannot be derived
         from the machine, and a fixed "magic + decoder latency" would be a uniform reaction
         time.  The VM refuses the opcode too (IMPLEMENTATION_REQUIRED). *)
      refuse "an unlowered ppm_rotate has no derivable duration; lower rotations with               `prepare_qec --opt synth-rotations`" 
  | Premise (name, _, bs) ->
      (* priced by the machine file's `spec premise.NAME`, exactly as the VM charges it: the declared services, and
         the classical traffic of the records it writes over its latency, as for any operation *)
      let p = M.premise m name in
      let f = Premise_decl.field p in
      let bits = List.fold_left (fun acc b ->
          let w = match b with BQ (_, _, n) | BI (_, _, n) | BA (_, _, n) -> n | BS _ -> Lit 1 in
          match fold w with
          | Lit k -> acc + k
          | w -> refuse "premise `%s` writes a record band of width %s, not a number" name (pp w)) 0 bs in
      d.(0) <- f "gates"; d.(2) <- f "decoders";
      d.(3) <- f "classical_data_bandwidth" + (if bits = 0 then 0 else M.rate bits (f "latency"));
      d.(4) <- f "qubit_routing_bandwidth"; d.(5) <- f "ancilla_bandwidth";
      { kind = S.Premise name; dur = Lit (f "latency"); demand = Some d; live = Lit (f "workspace_qubits") }
  | Req _ | Rel _ -> refuse "an unallocated request reached scheduling"

(* The listing's operation at time `at`. *)
let ledger_space = "frame ledger"
(* A table update's targets must be live at the update (the VM's USE_BEFORE_ALLOCATION, USE_AFTER_RELEASE): an update
   reads the target's liveness, a request or release of the block writes it, so a release no longer moves ahead of
   an update of its qubits.  Gates do not touch this space, so surgeries still do not wait for updates. *)
let target_space (s : string) = "frame target " ^ s

let emit (o : op) (f : facts) (at : idx) : S.prog =
  let mk = S.mk ~at in
  let op = match o with
    | G1 (_, q) -> mk ~sites:[ site q ] f.kind
    | G2 (_, a, b) -> mk ~sites:[ site a; site b ] f.kind
    | Meas (_, q, r) -> mk ~sites:[ site q ] ~writes:[ rband r ] f.kind
    | Route qs -> mk ~sites:(List.map site qs) f.kind
    | ReqA (b, n, p) | RelA (b, n, p) ->
        (* A maintained patch: the printer writes `patch` for a request or release
           whose one site carries an axis tag (Sys_ast.op_line). *)
        let s = S.site_block S.RAnc b n in
        mk ~sites:[ (if p then { s with S.spauli = Some S.PaZ } else s) ] f.kind
    | Decode (_, bs, _) -> mk ~reads:(List.map rband bs) f.kind
    | Frame (bs, sites) ->
        mk ~reads:(List.map rband bs) ~sites:(List.map site_ax sites) f.kind
    | Parity (v, n, _, bs, dst, _) ->
        (* The read hull of the family, for bounds; `bits` counts what is read. *)
        let hull (b : S.rec_band) =
          if n = Lit 1 || not (List.mem v (expr_vars b.S.rbase @ expr_vars b.S.rlen)) then b
          else
            let lo = match Gexpr.extremes ~v ~lo:(Lit 0) ~hi:n b.S.rbase with
              | Some (l, _) -> l | None -> refuse "parity family band %s has no bound" (pp b.S.rbase) in
            let hi = match Gexpr.extremes ~v ~lo:(Lit 0) ~hi:n (Add (b.S.rbase, b.S.rlen)) with
              | Some (_, h) -> h | None -> refuse "parity family band end has no bound" in
            { b with S.rbase = lo; rlen = fold (Sub (hi, lo)) } in
        mk ~reads:(List.map (fun b -> hull (rband b)) bs) ~writes:[ rband dst ] f.kind
    | Magic (_, out, work) -> mk ~sites:(block_sites out) ~work:(block_sites work) f.kind
    | Rotate (_, _, _, _, _, sites) -> mk ~sites:(List.map site_ax sites) f.kind
    | Premise (_, qs, bs) -> mk ~sites:(run_sites qs) ~writes:(List.map rband bs) f.kind
    | Req _ | Rel _ -> assert false in
  S.Op op

(* ---- dependences ---- *)

type access = { space : string; sp : Sysc_lin.span; write : bool }

let qspace ctx = function
  | QD _ -> "data"
  | QA _ -> if ctx.helper then "ancilla-local" else "ancilla"
  | QP _ -> "ancilla"
  | QG _ -> "group"

let qaccess ctx q = match q with
  | QD e | QA e | QP e -> { space = qspace ctx q; sp = Sysc_lin.point e; write = true }
  | QG _ -> refuse "unallocated qubit"

let baccess write = function
  | BA (k, b, n) -> { space = ckind_pretty k; sp = Sysc_lin.span_of b n; write }
  | BS (r, i) -> { space = "source " ^ Qppm_ast.creg_pretty r; sp = Sysc_lin.point i; write }
  | b -> refuse "unallocated band %s" (band_pretty b)

(* The members of a record-parity family `⊕ v < n`, when n is a small literal. *)
let family_members (v : string) (n : idx) : int list option =
  match fold n with Lit k when k >= 1 && k <= 16 -> Some (List.init k Fun.id) | _ -> None
(* `layered-windows`: the band a record-parity family `⊕ v < n` reads, when its base reads v only as
   one entry of a listing table, `c + t[v]` (a window's outcome over the rows of distant slots,
   Sysc_expand.parity_of_bits): every member lies in [c + min t[0, n), c + max t[0, n) + len).  A
   superset of the bits read, of literal length, so the family is not read as its whole signature. *)
let table_hull (v : string) (n : idx) (b : band) : band option =
  let free e = not (List.mem v (expr_vars e)) in
  let rec terms = function Add (x, y) -> terms x @ terms y | e -> [ e ] in
  match fold n, b with
  | Lit k, BA (kd, base, len) when k >= 1 && free len ->
      (match List.partition (function Arr (_, Var x) -> x = v | _ -> false) (terms (fold base)) with
       | [ Arr (t, _) ], rest when List.for_all free rest ->
           (match Hashtbl.find_opt S.listing_tables t with
            | Some vals when Array.length vals >= k ->
                let sub = Array.sub vals 0 k in
                let lo = Array.fold_left min max_int sub and hi = Array.fold_left max min_int sub in
                let c = List.fold_left (fun a x -> Add (a, x)) (Lit 0) rest in
                Some (BA (kd, fold (Add (c, Lit lo)), fold (Add (Lit (hi - lo), len))))
            | _ -> None)
       | _ -> None)
  | _ -> None

(* `parity-hulls` (off unless named): the band a record-parity family `⊕ v < n` reads when its base reads v only
   as one term `v` or `a v` with a literal a >= 0 (a window's outcome over the rows of one slot, a run of syndrome
   bits under a mask): every member lies in [c, c + a (n - 1) + len).  A superset of the bits read, of literal
   length, so that the family is not read as its whole signature and a later write of that signature (the next
   window's syndrome band) does not wait for it. *)
let parity_hulls = ref false
let affine_hull (v : string) (n : idx) (b : band) : band option =
  let free e = not (List.mem v (expr_vars e)) in
  let rec terms = function Add (x, y) -> terms x @ terms y | e -> [ e ] in
  match fold n, b with
  | Lit k, BA (kd, base, len) when k >= 1 && free len ->
      (match List.partition free (terms (fold base)) with
       | rest, [ t ] ->
           let a = match t with
             | Var x when x = v -> Some 1
             | Mul (Lit a, Var x) | Mul (Var x, Lit a) when x = v && a >= 0 -> Some a
             | _ -> None in
           Option.map (fun a ->
               BA (kd, fold (List.fold_left (fun acc x -> Add (acc, x)) (Lit 0) rest), fold (Add (Lit (a * (k - 1)), len)))) a
       | _ -> None)
  | _ -> None

let band_at (v : string) (k : int) (b : band) : band =
  let s e = Sysc_lin.simplify_exact (fold (subst_idx [ (v, Lit k) ] e)) in
  match b with
  | BA (kd, base, n) -> BA (kd, s base, s n)
  | BS (r, i) -> BS (r, s i)
  | b -> b


let accesses ctx (o : op) : access list =
  let qs = List.map (qaccess ctx) in
  match o with
  | ReqA (b, n, _) | RelA (b, n, _) ->
      { space = qspace ctx (QA b); sp = Sysc_lin.span_of b n; write = true }
      :: (if !software_frames then [ { space = target_space (qspace ctx (QA b)); sp = Sysc_lin.span_of b n; write = true } ] else [])
  | Magic (_, out, work) -> qs out @ qs work
  | Decode (_, bs, _) -> List.map (baccess true) bs
  | Frame (bs, sites) when !software_frames ->
      List.map (baccess false) bs @ [ { space = ledger_space; sp = Sysc_lin.point (Lit 0); write = sites = [] } ]
      @ List.filter_map (fun (x, _) -> match x with
          | QD e | QA e | QP e -> Some { space = target_space (qspace ctx x); sp = Sysc_lin.point e; write = false }
          | QG _ -> None) sites
  | Frame (bs, sites) -> List.map (baccess false) bs @ qs (List.map fst sites)
  | Parity (v, n, _, bs, d, _) ->
      (* A family band mentions its binder: over a small literal family each member band is
         read exactly (`c[s*1517 + 1706 - s*1706, ...)` for s < 2 is two bands, which a hull
         would widen to [0, 3223)); otherwise its whole signature is read. *)
      let mentions b = List.exists (fun x -> x = v) (match b with BA (_, e, n) -> expr_vars e @ expr_vars n | _ -> []) in
      List.concat_map (fun b ->
        if not (mentions b) then [ baccess false b ]
        else match family_members v n with
          | Some ks -> List.map (fun k -> baccess false (band_at v k b)) ks
          | None ->
              (match (if !Sysc_expand.layered_windows then table_hull v n b else None) with
               | Some h -> [ baccess false h ]
               | None ->
                   (match (if !parity_hulls then affine_hull v n b else None) with
                    | Some h -> [ baccess false h ]
                    | None -> let a = baccess false b in [ { a with sp = { a.sp with Sysc_lin.len = None } } ]))) bs
      @ [ baccess true d ]
  | Meas (_, q, r) -> [ qaccess ctx q; baccess true r ]
  | Premise (_, q, bs) -> qs q @ List.map (baccess true) bs
  | o -> qs (op_qubits o)

(* Per (space, signature): the latest end of writes and reads, per literal
   offset and over the whole signature.  Per space, the two signatures with the
   latest write (read) ends, so "every other signature" is answered in O(1). *)
type sigstate =
  { cells : (int, int * int) Hashtbl.t
  ; mutable all_w : int; mutable all_r : int
  ; mutable whole_w : int; mutable whole_r : int
  ; mutable min_lo : int; mutable max_hi : int      (* extent of its literal accesses *)
  ; mutable unbounded : bool                        (* an access of symbolic length *)
  ; mutable long : (int * int * int * int) list }   (* literal accesses above 4096 cells: lo, hi, write end, read end *)

type spacestate =
  { sigs : (string, sigstate) Hashtbl.t
  ; mutable top_w : (string * int) list      (* at most two, distinct signatures *)
  ; mutable top_r : (string * int) list }

let deps : (string, spacestate) Hashtbl.t = Hashtbl.create 16

let space_of name = match Hashtbl.find_opt deps name with
  | Some t -> t
  | None -> let t = { sigs = Hashtbl.create 8; top_w = []; top_r = [] } in Hashtbl.replace deps name t; t

let bump top sg v =
  match top with
  | (s, x) :: _ when s = sg && x >= v -> top    (* already first, at least v: unchanged *)
  | _ ->
  let others = List.filter (fun (s', _) -> s' <> sg) top in
  let cur = match List.assoc_opt sg top with Some x -> max x v | None -> v in
  let l = List.sort (fun (_, a) (_, b) -> compare b a) ((sg, cur) :: others) in
  match l with a :: b :: _ -> [ a; b ] | l -> l

let other_max top sg = List.fold_left (fun m (s', v) -> if s' <> sg then max m v else m) 0 top

(* Does signature `sb` dominate `sa` (every atom's coefficient in sb at least its coefficient
   in sa)?  Atoms denote naturals, so then sb + c >= sa + c at every valuation. *)
let dominates_memo : (string * string, bool) Hashtbl.t = Hashtbl.create 1024
let dominates (sa : string) (sb : string) : bool =
  match Hashtbl.find_opt dominates_memo (sa, sb) with
  | Some x -> x
  | None ->
      let x = try
          let ta = Sysc_lin.sig_terms sa and tb = Sysc_lin.sig_terms sb in
          List.for_all (fun (v, k) -> Option.value ~default:0 (List.assoc_opt v tb) >= k) ta
          && List.for_all (fun (_, k) -> k >= 0) tb
        with _ -> false in
      if Hashtbl.length dominates_memo > 1_000_000 then Hashtbl.reset dominates_memo;
      Hashtbl.replace dominates_memo (sa, sb) x; x

(* Are [sa + alo, sa + ahi) and every literal access of the other signature provably apart? *)
let apart (sa : string) (alo : int) (ahi : int) (sb : string) (st : sigstate) : bool =
  Sysc_lin.frame_apart sa sb ||
  not st.unbounded && st.min_lo < st.max_hi
  && (Sysc_lin.declared_apart sa alo ahi sb st.min_lo st.max_hi
      || if Sysc_lin.has_facts () then Sysc_lin.separated sa alo ahi sb st.min_lo st.max_hi
      else (dominates sa sb && st.min_lo >= ahi) || (dominates sb sa && alo >= st.max_hi))

let ready (a : access) : int =
  let sp = space_of a.space in
  let sg = a.sp.Sysc_lin.sig_ in
  let fast = max (other_max sp.top_w sg) (if a.write then other_max sp.top_r sg else 0) in
  (* other signatures: each one's latest conflicting end, unless provably apart *)
  let r = ref (match a.sp.Sysc_lin.len with
    | Some n when fast > 0 && n > 0 ->
        let lo = a.sp.Sysc_lin.lo in
        Hashtbl.fold (fun s' st m ->
          if s' = sg then m else
          let e = max st.all_w (if a.write then st.all_r else 0) in
          if e <= m || apart sg lo (lo + n) s' st then m else e) sp.sigs 0
    | _ -> fast) in
  (* `software-frames`: a guard reads the frame table up to its last read inclusive, and the VM takes an update
     issued at that instant as issued by the read (a producer issued by a read port's last time must be complete
     by its first), so what follows a guard's write of the ledger starts one ns after it.  A packed call's ledger
     entry is a write when its body holds a guard, though its first use of the ledger may be an update (#34). *)
  let after_guard = if a.space = ledger_space then 1 else 0 in
  let take w rd = r := max !r (max (if w > 0 then w + after_guard else w) (if a.write then rd else 0)) in
  (match Hashtbl.find_opt sp.sigs sg with
   | None -> ()
   | Some st ->
       (match a.sp.Sysc_lin.len with
        | None -> take st.all_w st.all_r
        | Some n ->
            take st.whole_w st.whole_r;
            let lo = a.sp.Sysc_lin.lo in
            (* long accesses recorded as intervals, compared by overlap *)
            List.iter (fun (l, h, w, rd) -> if l < lo + n && lo < h then take w rd) st.long;
            if n > 4096 then
              Hashtbl.iter (fun o (w, rd) -> if lo <= o && o < lo + n then take w rd) st.cells
            else for o = lo to lo + n - 1 do
              match Hashtbl.find_opt st.cells o with Some (w, rd) -> take w rd | None -> () done));
  !r

let record (a : access) (finish : int) =
  let sp = space_of a.space in
  let sg = a.sp.Sysc_lin.sig_ in
  let st = match Hashtbl.find_opt sp.sigs sg with
    | Some st -> st
    | None -> let st = { cells = Hashtbl.create 64; all_w = 0; all_r = 0; whole_w = 0; whole_r = 0
                         ; min_lo = max_int; max_hi = min_int; unbounded = false; long = [] } in
        Hashtbl.replace sp.sigs sg st; st in
  (match a.sp.Sysc_lin.len with
   | Some n -> st.min_lo <- min st.min_lo a.sp.Sysc_lin.lo; st.max_hi <- max st.max_hi (a.sp.Sysc_lin.lo + n)
   | None -> st.unbounded <- true);
  if a.write then (st.all_w <- max st.all_w finish; sp.top_w <- bump sp.top_w sg finish)
  else (st.all_r <- max st.all_r finish; sp.top_r <- bump sp.top_r sg finish);
  match a.sp.Sysc_lin.len with
  | Some n when n <= 4096 ->
      for o = a.sp.Sysc_lin.lo to a.sp.Sysc_lin.lo + n - 1 do
        let w, rd = Option.value ~default:(0, 0) (Hashtbl.find_opt st.cells o) in
        Hashtbl.replace st.cells o (if a.write then (max w finish, rd) else (w, max rd finish))
      done
  | Some n ->
      let lo = a.sp.Sysc_lin.lo in
      st.long <- (lo, lo + n, (if a.write then finish else 0), (if a.write then 0 else finish)) :: st.long
  | None -> if a.write then st.whole_w <- max st.whole_w finish else st.whole_r <- max st.whole_r finish

(* ---- services ---- *)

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
  Array.iteri (fun i need ->
    if need > 0 && !next = None then begin
      if need > cap.(i) then
        refuse "one operation demands %d of %s, above the machine's %d" need M.service_names.(i) cap.(i);
      match List.find_opt (fun (_, l) -> l + need > cap.(i)) (window profile.(i) t (max dur 1)) with
      | None -> ()
      | Some (p, _) ->
          (* the next breakpoint after p is the earliest time the load can drop *)
          next := Some (match IM.find_first_opt (fun k -> k > p) profile.(i) with
            | Some (k, _) -> k | None -> max_int)
    end) d;
  !next

(* The share of every service a unit schedules against.  With `recursion-share`, a self-recursive
   unit with k self calls per step gets 1/k: the VM times the k sequential child calls of a step
   with a symbolic rank by intervals, so their windows overlap and it charges their peaks together
   (2026-09-30: `GADGET_PROFILE_NOT_ADMITTED`, exactly twice one leaf's routing).  The calls are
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
  let shared = !unit_share > 1 && (match !share_units with
    | Some t -> Hashtbl.mem t name | None -> true) in
  if shared then Option.map (fun b -> b / !unit_share) budget else budget

(* Optimization `reserve-maintenance` (background maintenance; design 4.6a, F42): the VM charges
   every maintained block its `spec maintenance` load, for the data register over the whole
   program and for a `patch` request while it is live.  P6 chose pitches against the whole
   machine and against trip peaks without those loads, so a loop packed to the limit was over
   it by the VM's count.  With the option:
   - `background_reserve`: the data register's load at the parameter point, taken off every
     capacity a unit is scheduled and checked against;
   - `patch_maintenance` (the block size and the load of one block): added, in `superposed`, to
     a trip's load from each `patch` request to its release (to the trip's end when it is not
     released in the segment). *)
let patch_maintenance : (int * int array) option ref = ref None
(* Option `patch-loads` (with `reserve-maintenance`): the list scheduler charges a `patch` request's
   maintenance from its request to its release as well.  Only C6 and `superposed` counted it, so a
   unit placed in its own segment could hold more patches than the machine maintains, and holding
   back more of a service changed nothing (Pinnacle's `jonesFourT`: five |Y+> patches at once with a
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
   printed 2,727 decoders over a call of r6, whose contract is 2,767 (VM: 2,782). *)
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

(* `local-rounds` (Sysc_expand.local_rounds): a round helper with an authored contract whose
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
   times its peak: Gidney2025's seven yoked blocks under `derive-contracts` needed 1,260,140 of the
   machine's 121,680 qubits/us of routing, and with their inner rounds unrouted their checks'
   measurements at once 7 x 59,080 bits/us of classical data.  The helper's printed contract and
   the body the VM measures are the capped schedule. *)
let background_caps : (string, int array) Hashtbl.t = Hashtbl.create 8
(* What P6 plans with ([margin]: less the planning margin `headroom` as well) *)
let capacity_with ~(margin : bool) (m : M.t) : int array =
  let c =
    Array.mapi (fun i c ->
      if c = max_int then c else begin
        let c = match !background_reserve with Some r -> max 0 (c - r.(i)) | None -> c in
        let c = if margin && i < Array.length !headroom then max 0 (c - !headroom.(i)) else c in
        if !cap_share <= 1 then c else c / !cap_share
      end) (M.capacity m) in
  match !round_contract with
  | Some k -> Array.mapi (fun i x -> if i >= Array.length k || (i = 6 && k.(i) = 0) then x else min x k.(i)) c
  | None -> c
let capacity_of = capacity_with ~margin:true
(* What C6 checks against: the machine less the background reserve, without the margin *)
let check_capacity_of = capacity_with ~margin:false

(* the refusal of an operation no later start fits: what it asks of each service against what is planned with *)
let unplaceable (cap : int array) (d : int array) (t : int) (dur : int) =
  refuse "the service model cannot place an operation (%s from %d ns for %d ns)"
    (String.concat ", " (List.filter_map (fun i -> if d.(i) > 0 then Some (Printf.sprintf "%s %d of %d" M.service_names.(i) d.(i) cap.(i)) else None)
       (List.init (Array.length d) Fun.id))) t dur
let place_probe ctx (d : int array) (earliest : int) (dur : int) : int =
  let cap = capacity_of ctx.m in
  let rec go t = match fits cap d t dur with
    | None -> t
    | Some nt -> if nt = max_int || nt <= t then unplaceable cap d t dur else go nt in
  go earliest

let add_range (m : int IM.t) (t : int) (u : int) (x : int) : int IM.t =
  (* add x on [t, u), touching only the breakpoints inside the range: the range is split out, mapped
     and joined back, rather than added key by key (an open range [t, infinity) of a request held
     from early on reaches every later breakpoint, and a key-by-key rebuild of each made the record
     fan-out of Jacinto2026's unlookup take minutes) *)
  let m = IM.add t (level m t) m in
  let m = if u = max_int then m else IM.add u (level m u) m in
  if u <> max_int && u <= t then m else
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
  commit d t dur; t

(* `patch-loads`: a load held from [t] on, until a later `open_load` of its negative *)
let open_load (d : int array) (t : int) (sign : int) =
  Array.iteri (fun i x -> if x > 0 then profile.(i) <- add_range profile.(i) t max_int (sign * x)) d
(* the first start from [t] where [d] fits for [dur] and [held] fits from then on *)
let rec place_holding ctx (d : int array) (held : int array) (t : int) (dur : int) : int =
  let cap = capacity_of ctx.m in
  let t = place_probe ctx d t dur in
  match fits cap held t (1 lsl 60) with
  | None -> t
  | Some nt when nt = max_int || nt <= t -> refuse "the machine cannot maintain this patch beside those already held"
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
  dec.(2) <- d.(2); rest.(2) <- 0; (dec, rest)
(* As [fits], the decoders from [t - lead]: a later start moves the window with it *)
let fits_lead (cap : int array) (d : int array) (t : int) (dur : int) (lead : int) : int option =
  if lead = 0 || d.(2) = 0 then fits cap d t dur else
  let dec, rest = decoder_part d in
  match fits cap rest t dur with
  | Some n -> Some n
  | None ->
      let s = max 0 (t - lead) in
      Option.map (fun n -> if n = max_int then n else n + lead) (fits cap dec s (t + dur - s))
(* As [commit] ([sign] -1 takes the load off again), the decoders from [t - lead] *)
let commit_lead (d : int array) (t : int) (dur : int) (lead : int) (sign : int) =
  let add (x : int array) a b =
    Array.iteri (fun i v -> if v > 0 && b > a then profile.(i) <- add_range profile.(i) a b (sign * v)) x in
  if lead = 0 || d.(2) = 0 then add d t (t + dur)
  else (let dec, rest = decoder_part d in add rest t (t + dur); add dec (max 0 (t - lead)) (t + dur))
let probe_lead ctx (d : int array) (earliest : int) (dur : int) (lead : int) : int =
  if lead = 0 || d.(2) = 0 then place_probe ctx d earliest dur else begin
    let cap = capacity_of ctx.m in
    let rec go t = match fits_lead cap d t dur lead with
      | None -> t
      | Some nt -> if nt = max_int || nt <= t then unplaceable cap d t dur else go nt in
    go earliest
  end
let place_lead ctx (d : int array) (earliest : int) (dur : int) (lead : int) : int =
  let t = probe_lead ctx d earliest dur lead in
  commit_lead d t dur lead 1; t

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
  Seq.fold_left (fun acc (_, v) -> max acc v) (level m a)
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
  | Op (Frame (_, [])) | Guard _ | GuardNot _ when !software_frames -> false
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
   of qubits, Sysc_expand.rest_of_block) stays too. A round helper's or a merge round unit's own check
   measurements still move: their place is the round's layout, which the calls' overlap depends on
   (Zhou2025's merged rounds lost their overlap, 1.2 to 1.5 ms a round, when they stayed). *)
let early_readouts = ref false
let rec measures_only : S.prog -> bool = function
  | S.Op o -> (match o.S.kind with S.Measure _ -> true | _ -> false)
  | S.Seq (a, b) -> measures_only a && measures_only b
  | S.ForRange (_, _, _, _, b) -> measures_only b
  | _ -> false

(* `prompt-releases` (with `late-items`): a release stays where the list scheduler placed it,
   after the last use of its ancillas.  A release that moves later frees nothing sooner and
   lets nothing else start sooner: it only keeps its ancillas live, and counted in the unit's
   peak, for longer.  Gidney2025's adder cell held its factory's workspace (24,336 qubits) to
   the cell's end, 490 us, where the state is delivered after 150 us. *)
let prompt_releases = ref false
(* Optimization `late-prep` (off unless named; with `late-items`).  The list scheduler starts an
   item as early as its inputs allow, and the late pass moved only items that hold no ancillas
   of their own.  The preparation of a fresh logical ancilla (its patch's request, its encoder
   and its first rounds, which hold the rounds' measure qubits) therefore ran when its unit
   started, and the patch then waited, maintained, for its first use: in Gidney2025's adder
   cell both |Y+> patches of the carry's CNOTs were held from the cell's start, 150 us before
   the cell's magic state arrives, for 297 and 399 us.  With this option the late pass also
   moves the rounds that follow a preparation (the loop `Sysc_expand.reencode` writes, known by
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
let segment_peaks () : int array =
  Array.map (fun m -> IM.fold (fun _ v acc -> max acc v) m 0) profile

let last_peaks : (string, int array) Hashtbl.t = Hashtbl.create 8

(* The peak of every service over all segments of the unit being scheduled, and the
   services an operation of symbolic demand (placed alone, unmeasured) may use. *)
let unit_peaks : int array = Array.make M.n_services 0
let unit_symbolic : bool array = Array.make M.n_services false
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

(* ---- derived contracts (optimization `derive-contracts`) ----

   Off by default; with it off nothing below is written or read.  With it on, a second set of
   tables is filled while a unit is scheduled, and no scheduling decision reads them:

   * `unit_printed`: the unit's peaks as `unit_peaks` takes them, but with every callee charged
     the peaks printed in its own contract (`printed_services`, filled callees first) instead of
     the profile the scheduler reserves for it (`contract_services`), and with an operation of
     symbolic demand charged its demand at the upper end of its width over the unit's instance
     box (`box_env`, Sysc_box) instead of the machine's capacity.  The reserved profile is at
     least the printed one for every callee, so the schedule placed under the former is valid
     under the latter;
   * `unit_fallback`: the services that keep the capacity (no literal bound of a width);
   * `busy_log`: the intervals of the unit's own top-level items that hold a service, and
     `first_block`, the start of its first statement that is not a single operation: the
     declared service window. *)
let derive_contracts = ref false
(* The units whose `case` is printed at every arm (`Sysc.compile` names them: a ladder that
   `cat-rotations-outside` keeps as written).  A printed contract bounds the instances the program
   calls, so an arm no instance selects is charged nothing (`printed_unless`).  The VM bounds a
   `case` whose selector is a parameter of its walk by all its arms, and a helper reached at the
   rows of a few rotations can have no heavy row among them. *)
let every_arm : string list ref = ref []
let printed_services : (string, int array) Hashtbl.t = Hashtbl.create 16
let unit_printed : int array = Array.make M.n_services 0
let unit_fallback : (int * string) list ref = ref []
let printed_fallbacks : (string, (int * string) list) Hashtbl.t = Hashtbl.create 16
(* the unit's instance box and the parameter point (set by the driver before each unit) *)
let box_env : Sysc_box.env ref = ref []
let busy_flag = ref false
let busy_log : (idx * idx) list ref = ref []
let first_block : int option ref = ref None
(* per unit: lo (a literal) and the ends of its busy items, for the driver to bound *)
let printed_windows : (string, int * idx list) Hashtbl.t = Hashtbl.create 16
let has_service (d : int array) : bool =
  let r = ref false in
  for i = 0 to 5 do if d.(i) > 0 then r := true done; !r
(* the largest printed decoders raised since the last segment was placed (F82, `holds`) *)
let stmt_decoders = ref 0
let raise_printed (d : int array) =
  if !derive_contracts then begin
    stmt_decoders := max !stmt_decoders d.(2);
    Array.iteri (fun i x -> unit_printed.(i) <- max unit_printed.(i) x) d;
    if has_service d then busy_flag := true
  end
let printed_mark (services : int list) (what : string) =
  if !derive_contracts then begin
    List.iter (fun i -> if not (List.mem (i, what) !unit_fallback) then unit_fallback := (i, what) :: !unit_fallback) services;
    busy_flag := true
  end
(* a callee's printed peaks; the reserved profile when it has none *)
let printed_of (name : string) (reserved : int array) : int array =
  match Hashtbl.find_opt printed_services name with Some d -> d | None -> reserved

let reset_segment () =
  Hashtbl.reset deps;
  Array.iteri (fun i _ -> profile.(i) <- IM.empty) profile;
  live_profile := IM.empty

(* ---- C6: capacity of a placed segment (design 4.6, contract rule 3) ----

   Independent of the placement above: from the placed operations alone
   (start, duration, demand), the load of every service at every operation's
   start is recomputed by a sorted sweep and compared with the machine.
   `Capacity.capOK_sound` (Lean) proves that the load at the start times bounds
   the load at every instant.  The live-ancilla count is checked the same way at
   every request.  A violation is a scheduler defect: the compile is refused. *)
let c6_checked = ref 0

(* The order `compare` gives two pairs of integers, without the generic comparison (a segment's
   sweeps and `compress` sort millions of pairs in the CainXu2026 fan ladders). *)
let compare_ints ((a, b) : int * int) ((c, d) : int * int) : int =
  if a <> c then Int.compare a c else Int.compare b d

let c6_segment (cap : int array) ~(budget : (int * int) option)
    (ops : (int * int * int array * int) list) : unit =
  let sorted_prefix xs =
    let a = Array.of_list (List.sort compare_ints xs) in
    let n = Array.length a in
    let pre = Array.make (n + 1) 0 in
    Array.iteri (fun i (_, d) -> pre.(i + 1) <- pre.(i) + d) a;
    (* sum of the demands at keys <= tau *)
    fun tau ->
      let lo = ref 0 and hi = ref n in
      while !lo < !hi do
        let mid = (!lo + !hi) / 2 in
        if fst a.(mid) <= tau then lo := mid + 1 else hi := mid
      done;
      pre.(!lo) in
  for i = 0 to M.n_services - 1 do
    let act = List.filter (fun (_, dur, d, _) -> dur > 0 && d.(i) > 0) ops in
    if act <> [] then begin
      let started = sorted_prefix (List.rev_map (fun (t, _, d, _) -> (t, d.(i))) act) in
      let ended = sorted_prefix (List.rev_map (fun (t, dur, d, _) -> (t + dur, d.(i))) act) in
      List.iter (fun (t, _, _, _) ->
        let load = started t - ended t in
        if load > cap.(i) then begin
          let msg = Printf.sprintf "C6: %s load %d at t=%d exceeds the machine's %d" M.service_names.(i) load t cap.(i) in
          last_over := Some (i, load - cap.(i), msg);
          refuse "%s" msg
        end)
        act
    end
  done;
  (match budget with
   | None -> ()
   | Some (b, l0) ->
       let deltas = List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) ops in
       let live = sorted_prefix deltas in
       List.iter (fun (t, dl) ->
         if dl > 0 && l0 + live t > b then
           refuse "C6: %d live ancillas at t=%d exceed the budget %d" (l0 + live t) t b) deltas);
  incr c6_checked

(* ---- units ---- *)

let items = Sysc_ir.items

(* Time by category within P6 (SYSC_PROFILE=1), printed per unit: where a slow unit spends it.
   Categories nest (a span bound calls `clean`), so the times are inclusive. *)
let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1"
let prof_times : (string, float ref) Hashtbl.t = Hashtbl.create 16
(* SYSC_PROFILE_LIVE=N (with SYSC_PROFILE=1): every N seconds, the current unit's times so far and
   the categories open at that moment, outermost first, so a unit that runs for hours shows where it
   is (Pinnacle's entry contract ran 7 hours in P6 with nothing printed) *)
let prof_live = match Sys.getenv_opt "SYSC_PROFILE_LIVE" with
  | Some s -> (match float_of_string_opt s with Some x when x > 0. -> Some x | _ -> None) | None -> None
let prof_open : string list ref = ref []
(* `occurs`'s memos, one a variable, and `clean`'s (below; here for the live report) *)
let occurs_memo : (string, bool Sysc_ir.PhysNode.t) Hashtbl.t = Hashtbl.create 8
let occurs_entries = ref 0
let prof_last_sizes = ref 0.
let clean_memo : (int * idx, idx) Hashtbl.t = Hashtbl.create 1024
let prof_last_live = ref 0.
let current_unit_name : string ref = ref ""
let prof (cat : string) (f : unit -> 'a) : 'a =
  if not profiling then f () else begin
    let t0 = Unix.gettimeofday () in
    prof_open := cat :: !prof_open;
    let r = Fun.protect f ~finally:(fun () ->
      prof_open := (match !prof_open with _ :: rest -> rest | [] -> []);
      let now = Unix.gettimeofday () in
      let c = match Hashtbl.find_opt prof_times cat with
        | Some c -> c | None -> let c = ref 0. in Hashtbl.replace prof_times cat c; c in
      c := !c +. (now -. t0);
      match prof_live with
      | Some every when now -. !prof_last_live > every ->
          prof_last_live := now;
          let l = List.sort (fun (_, a) (_, b) -> compare b a)
              (Hashtbl.fold (fun k v acc -> if !v >= 0.5 then (k, !v) :: acc else acc) prof_times []) in
          let rec squash = function
            | a :: (b :: _ as r) when a = b -> (match squash r with (x, n) :: r' -> (x, n + 1) :: r' | [] -> [])
            | a :: r -> (a, 1) :: squash r | [] -> [] in
          (* the sizes of the scheduler's and Sysc_lin's memos, and the heap *)
          Printf.eprintf "[live memos] %s: occurs %d variables %d entries; clean %d; %s\n%!" !current_unit_name
            (Hashtbl.length occurs_memo) (Hashtbl.fold (fun _ m n -> n + Sysc_ir.PhysNode.length m) occurs_memo 0)
            (Hashtbl.length clean_memo) (Sysc_lin.memo_stats ());
          Printf.eprintf "[live memos] vars %d hashes\n%!" (Hashtbl.length Sysc_ir.vars_memo);
          (* every five minutes, what each memo reaches (a walk of the memos: seconds) *)
          if now -. !prof_last_sizes > 300. then begin
            prof_last_sizes := now;
            Printf.eprintf "[live sizes] %s; clean %d MB; occurs %d MB\n%!" (Sysc_lin.memo_sizes ())
              (Obj.reachable_words (Obj.repr clean_memo) * 8 / 1048576)
              (Obj.reachable_words (Obj.repr occurs_memo) * 8 / 1048576)
          end;
          Printf.eprintf "[live] %s: %s | open: %s
%!" !current_unit_name
            (String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s %.0f" k v) l))
            (String.concat " > " (List.map (fun (a, n) -> if n > 1 then Printf.sprintf "%s x%d" a n else a)
               (squash (List.rev !prof_open))))
      | _ -> ()) in
    r
  end
let prof_report (name : string) =
  if profiling then begin
    let l = List.sort (fun (_, a) (_, b) -> compare b a)
        (Hashtbl.fold (fun k v acc -> if !v >= 0.5 then (k, !v) :: acc else acc) prof_times []) in
    if l <> [] then
      Printf.eprintf "[sysc]     %s: %s\n%!" name
        (String.concat ", " (List.map (fun (k, v) ->
           if String.ends_with ~suffix:"calls" k || String.ends_with ~suffix:"hits" k
           then Printf.sprintf "%s %.0f" k v else Printf.sprintf "%s %.1f s" k v) l));
    Hashtbl.reset prof_times
  end

(* A clock or span, exactly simplified and kept as a polynomial when small. *)
let prof_count (cat : string) =
  if profiling then begin
    let c = match Hashtbl.find_opt prof_times cat with
      | Some c -> c | None -> let c = ref 0. in Hashtbl.replace prof_times cat c; c in
    c := !c +. 1.
  end
(* `clean` depends on the expression, the facts in force (`Sysc_lin.facts_gen` changes whenever
   they do) and the unit's quantified requires (the memo is cleared per unit), so equal
   expressions under one generation clean alike (P6 performance; SYSC_CLEAN_MEMO=0 turns it off;
   byte-identical listings on the corpus and GE2021). *)
(* `List.mem v (expr_vars e)` (v free in e: a sum's binder hides its body's occurrences), answered by a walk
   that stops at the first occurrence.  A placed packed loop is emitted by rewriting every index of its listing
   that reads its start; the listing is read again at every placement, and building each index's variable list
   was 105 of the 106 s that emission took in a CainXu unit (282 placements, 564,208 indices).  Those indices
   are small (at most 99 nodes, 6 on average) and every placement's start is a fresh variable, so they are
   walked directly; an index of more than `occurs_budget` nodes is walked with a memo per variable that reads
   each shared node once (physical identity).  A memo for every index cost 14 of the 15 s emission still took:
   similar indices hash alike, and chains of thousands of entries were scanned. *)
let occurs_budget = 256
let occurs (v : string) (e : idx) : bool =
  let budget = ref occurs_budget in
  let rec small (x : idx) = match x with
    | Lit _ -> false
    | Var u -> String.equal u v
    | _ ->
        decr budget;
        if !budget < 0 then raise_notrace Exit;
        match x with
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> small a || small b
        | Arr (_, a) | TableMax (_, a) -> small a
        | IfLt (a, b, c, d) -> small a || small b || small c || small d
        | RecBand (a, b, c) -> small a || small b || small c
        | Sum (w, n, b) -> small n || (not (String.equal w v) && small b)
        | Lit _ | Var _ -> false in
  match small e with
  | r -> r
  | exception Exit ->
  (* at most 2,000,000 entries over all the variables' memos (each could hold as many before) *)
  if !occurs_entries > 2_000_000 then begin Hashtbl.reset occurs_memo; occurs_entries := 0 end;
  let memo = match Hashtbl.find_opt occurs_memo v with
    | Some m -> m
    | None ->
        if Hashtbl.length occurs_memo >= 64 then begin Hashtbl.reset occurs_memo; occurs_entries := 0 end;
        let m = Sysc_ir.PhysNode.create 1024 in Hashtbl.replace occurs_memo v m; m in
  let rec go (x : idx) = match x with
    | Lit _ -> false
    | Var u -> String.equal u v
    | _ ->
        match Sysc_ir.PhysNode.find_opt memo x with
        | Some r -> r
        | None ->
            let r = match x with
              | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> go a || go b
              | Arr (_, a) | TableMax (_, a) -> go a
              | IfLt (a, b, c, d) -> go a || go b || go c || go d
              | RecBand (a, b, c) -> go a || go b || go c
              | Sum (w, n, b) -> go n || (not (String.equal w v) && go b)
              | Lit _ | Var _ -> false in
            incr occurs_entries;
            Sysc_ir.PhysNode.replace memo x r; r in
  go e

let clean_memo_on = Sys.getenv_opt "SYSC_CLEAN_MEMO" <> Some "0"
let clean (e : idx) : idx = prof "clean" (fun () ->
  prof_count "clean calls";
  let raw () = Sysc_lin.normalize ~limit:128 (Sysc_lin.simplify_exact (fold e)) in
  if not clean_memo_on then raw () else begin
    let key = (!Sysc_lin.facts_gen, e) in
    match Hashtbl.find_opt clean_memo key with
    | Some r -> prof_count "clean memo hits"; r
    | None ->
        let r = raw () in
        (* 50,000 entries: a clock's normal form is kilobytes, and 200,000 held a gigabyte (IonQ's P6) *)
        if Hashtbl.length clean_memo > 50_000 then Hashtbl.reset clean_memo;
        Hashtbl.replace clean_memo key r; r
  end)

(* A span as the caller's clock advances by it: every 0/1 presence left after exact
   simplification (a block-aliasing indicator over address parameters) bounded by 1.
   An upper bound of the span: what follows starts no earlier than it may, and a
   loop's period still covers every trip.  A unit's own declared span stays exact. *)
(* In a self-recursive unit the presences of its rank (the step and base-case guards) stay
   exact while its body is placed: the recurrence S(r) >= step + k S(r-1) bounds the body
   only if the guard not taken takes no time.  A guard not taken but charged at its bound
   placed the base case after two phantom children (found by the VM's CALL_SPAN). *)
let exact_ranks : string list ref = ref []
(* `P·x + (1 − P)·y`, P = [X >= 1] and 1 − P = [1 − X >= 1] (how the `.qec` writes a minimum or a
   choice), is at most max(x, y) = x + (y − x); bounding each presence by 1 would charge x + y.
   Applied before the presences are bounded.
   `min-arms` (off by default; finding F41): when X is y − x, the pair is the minimum of x and y
   (P holds exactly when y is the larger), so it is at most x, P's own arm.  Charging the
   maximum gave a call `cxCascade(min(w, m − j w))` the span of m − j w qubits at every trip. *)
let min_arms = ref false
let exclusive_max (e : idx) : idx =
  let pres = function
    | Sub (Lit 1, Sub (Lit 1, x)) when not (List.exists (fun r -> List.mem r (expr_vars x)) !exact_ranks) -> Some x
    | _ -> None in
  let weighted = function
    | Mul (p, x) when pres p <> None -> Some (Option.get (pres p), x)
    | Mul (x, p) when pres p <> None -> Some (Option.get (pres p), x)
    | _ -> None in
  let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let rec go e = match e with
    | Add _ ->
        let ts = List.map go (summands e) in
        let rec pair acc = function
          | [] -> List.rev acc
          | t :: rest ->
              (match weighted t with
               | Some (x1, a) ->
                   let partner = List.find_opt (fun u -> match weighted u with
                     | Some (x2, _) -> fold x1 = fold (Sub (Lit 1, x2)) || fold x2 = fold (Sub (Lit 1, x1))
                     | None -> false) rest in
                   (match partner with
                    | Some u ->
                        let x2, b = Option.get (weighted u) in
                        (* the arm of the presence itself (px its argument, pv its value), and the
                           complement's value *)
                        let px, pv, cv = if fold x2 = fold (Sub (Lit 1, x1)) then (x1, a, b) else (x2, b, a) in
                        let minimum = !min_arms
                                      && (try Sysc_prove.equal px (Sub (cv, pv)) with _ -> false) in
                        pair ((if minimum then pv else Add (a, Sub (b, a))) :: acc) (List.filter (fun v -> v != u) rest)
                    | None -> pair (t :: acc) rest)
               | None -> pair (t :: acc) rest) in
        (match pair [] ts with
         | [] -> Lit 0
         | t :: rest -> List.fold_left (fun a b -> Add (a, b)) t rest)
    | Sub (a, b) -> Sub (go a, b)
    | Mul (a, b) -> Mul (go a, go b)
    | e -> e in
  go e

(* `bit-slots` (off unless named): in a span, a bit of a parameter table (`T[e] / c % 2`: the trip count of a
   frame update or of a gate under a table bit) is charged as set, and where a span falls with it as clear.  A
   span then reads no table: a loop over a table's bits has a period where `trip-clocks` gave it a step, and
   the units above it have spans and time stamps without the table.  The VM, given a table by its bounds
   only, charges a trip count that reads it at its maximum and fixes a step's table bits one value at a
   time, at most 64 combinations; it refuses a table read in a period or in a time stamp.  In a small
   exponentiation (words of 16 bits, their write a loop over the addresses at each literal bit) the loop
   over the steps of a multiplication had the table bits of a whole lookup in its step, and the VM refused
   it; a loop over the bits of a word, the bit's position in an exponent, was never clocked.  `bits_up` is an
   upper bound and `bits_down` a lower one: sums and products of naturals grow with their parts, a truncated
   subtraction falls with its right part, a quotient grows with its numerator. *)
let bit_slots = ref false
let rec reads_table (e : idx) : bool = match e with
  | Arr _ -> true
  | Lit _ | Var _ | RecBand _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> reads_table a || reads_table b
  | TableMax (_, a) -> reads_table a
  | IfLt (a, b, c, d) -> reads_table a || reads_table b || reads_table c || reads_table d
  | Sum (_, n, b) -> reads_table n || reads_table b
let rec bits_bound (up : bool) (e : idx) : idx =
  if not (reads_table e) then e else
  match e with
  | Mod (_, Lit 2) -> Lit (if up then 1 else 0)
  | Add (a, b) -> Add (bits_bound up a, bits_bound up b)
  | Mul (a, b) -> Mul (bits_bound up a, bits_bound up b)
  | Sub (a, b) -> Sub (bits_bound up a, bits_bound (not up) b)
  | Div (a, b) when not (reads_table b) -> Div (bits_bound up a, b)
  | Sum (w, n, b) -> Sum (w, bits_bound up n, bits_bound up b)
  | e -> e
let bits_up (e : idx) : idx = if !bit_slots then bits_bound true e else e

(* An upper bound of a loop's trip count hi - lo, for its span.  A minimum in hi is at most
   either argument and a maximum in lo at least either (choices as `Sysc_lin.choice` reads
   them), so each pairing bounds the count; the one whose linear form is shortest is used, so
   `min(A, k w + w) - k w` is bounded by w, not by A + w.  The loop keeps its exact bounds. *)
let count_bound (lo : idx) (hi : idx) : idx =
  let choice e = match Sysc_lin.choice e with Some c -> Some c | None -> Sysc_lin.choice (fold e) in
  let ups = match choice hi with Some (Sysc_lin.Min (a, b)) -> [ a; b ] | _ -> [ hi ]
  and downs = match choice lo with Some (Sysc_lin.Max (a, b)) -> [ a; b ] | _ -> [ lo ] in
  match ups, downs with
  | [ _ ], [ _ ] -> fold (bits_up (Sub (hi, lo)))
  | _ ->
      let size e =
        let t, c = Sysc_lin.exact e in
        (List.fold_left (fun n (a, _) -> n + String.length a) 0 t, c) in
      let cands = List.concat_map (fun u -> List.map (fun d -> fold (Sub (u, d))) downs) ups in
      List.fold_left (fun best e -> if compare (size e) (size best) < 0 then e else best)
        (List.hd cands) (List.tl cands)

(* A presence of a remainder (`1 - (1 - x % g)`, the leftover job of a decode batch) stays
   exact: it is a function of the count alone, and bounding it by 1 reserves the leftover's
   slot at every count the batch divides (finding F15). *)
let rec remainder_test (x : idx) : bool = match x with
  | Mod (_, Lit g) -> g > 0
  | Mul (Lit _, y) | Mul (y, Lit _) -> remainder_test y
  | _ -> false

let span_bound (e : idx) : idx = prof "span_bound" @@ fun () ->
  clean (presence_rewrite (function
    | Sub (_, Sub (_, x)) ->
        not (remainder_test x)
        && not (List.exists (fun v -> List.mem v (expr_vars x)) !exact_ranks)
    | _ -> true) (clean (exclusive_max (fold (bits_up e)))))

let callee_span ctx name args = prof "callee_span" @@ fun () ->
  match Hashtbl.find_opt ctx.spans name with
  | None -> refuse "call to `%s` before its span is known" name
  | Some sp ->
      let fs = Hashtbl.find ctx.formals name in
      if List.length fs <> List.length args then refuse "call `%s`: arity" name;
      span_bound (subst_idx (List.combine fs args) sp)

(* ---- call footprints (optimization `pack-calls`, design 4.6a) ----

   Off by default.  A call is placed inside a segment, like an operation, when the VM's
   judgement of overlapping calls can be met from facts P6 already has:

   * its footprint: every qubit and record band the callee (and its callees) may touch,
     summarized once per unit in its formals - loop-dependent addresses hulled over the
     loop range, literal offsets of one signature merged - and instantiated at the call
     by substituting the arguments.  Every qubit of it is a write, so the call waits for
     every earlier access and every later access waits for it, over its whole window;
   * its span, a literal at the call;
   * its services: the declared (or derived) contract profile, which the VM reserves over
     the call's whole window;
   * its private ancillas: the callee's measured live-ancilla peak, counted as live for
     the whole window against the unit's live-ancilla budget.  A unit without a budget
     packs only calls that hold none; a call that does not fit stays a barrier.

   A call opens and routes qubits of its footprint, so it starts after the last gate of
   every route it may touch (the route shadow), as a route or request does.  Anything
   not summarized (a recursion, a symbolic hull, a missing contract) stays a barrier. *)
let pack_calls = ref false

(* Optimization `actual-services`: a packed call reserves the callee's derived profile (its
   measured peaks, as for compiler helpers) instead of an authored placeholder contract.
   For listings the VM checks with FORMALRV_VM_ACTUAL_SERVICES=1, which charges calls their
   actual services; the authored contract must still cover them. *)
let actual_services = ref false

(* Optimization `yield-decodes`: a decode transfers its syndrome at any rate up to the
   decoder's, since a longer input phase (`input_ns`) is charged its bits over that phase.
   A plain decode whose rate, with the largest classical demand of any later item in its
   segment, exceeds the capacity takes an input phase sized to what that item leaves, so
   the item may run beside it (a decode between two extraction rounds no longer holds
   the next round back).  A later plain decode does not count, since it yields in turn;
   the last decode of a segment keeps its plain form. *)
let yield_decodes = ref false


(* `fguard`: (hi, lo) pairs, each a loop around the entry's accesses that must run (hi > lo)
   for any of them to happen; filled only under `independent-trips` (empty otherwise), and read
   only by its independence proof *)
type fp = { fspace : string; fbase : idx; flen : idx; fwrite : bool; fopen : bool; fguard : (idx * idx) list }
let fp_guards = ref false

let footprints : (string, fp list option) Hashtbl.t = Hashtbl.create 16
(* `derive-contracts`: the footprints the printed qubit bound reads, filled whether or not
   `pack-calls` is on (`footprints` feeds scheduling decisions and is filled only with it) *)
let contract_footprints : (string, fp list option) Hashtbl.t = Hashtbl.create 16

(* `software-frames`: the units whose body writes the frame ledger (a guard, a guard's decision read, or a call
   of such a unit).  The VM takes an update issued at the instant of a guard's last read of the table as issued
   by the read (a producer issued by a read port's last time must be complete by its first), and a statement
   placed after such a unit starts where the unit ends, which may be that read; so such a unit's declared span
   ends one ns after its last operation.  Callers' spans, step tables and closed forms read the declared span,
   so they all keep the gap (#34). *)
let ledger_writers : (string, unit) Hashtbl.t = Hashtbl.create 16
let rec writes_ledger (p : prog) : bool = match p with
  | Guard _ | GuardNot _ | Op (Frame (_, [])) -> true
  | Call (name, _) -> Hashtbl.mem ledger_writers name
  | Seq _ -> List.exists writes_ledger (items p)
  | For (_, _, _, b) -> writes_ledger b
  | Cases (_, arms) -> List.exists (fun (_, b) -> writes_ledger b) arms
  | Skip | Op _ | Def _ | IDef _ -> false
(* ... and whether a body may touch the ledger at its very start: its first statement a table update or a guard, or
   a dispatch whose arm starts so.  The VM bounds a stepped loop region's reads up to its horizon, the next
   trip's start, so a unit called there whose first operation is an update would be issued at that instant: such a
   unit starts its body one ns after its own start.  A call at the start needs nothing: the callee starts so itself. *)
let rec starts_with_ledger (p : prog) : bool =
  match List.filter (fun q -> q <> Skip) (items p) with
  | [] -> false
  | first :: _ -> (match first with
      | Guard _ | GuardNot _ | Op (Frame _) -> true
      (* not a loop: its trips are laid from the loop's origin, so a lead before its body would move every trip *)
      | Cases (_, arms) -> List.exists (fun (_, b) -> starts_with_ledger b) arms
      | _ -> false)
(* ... and how far after a trip's start its first operation may lie: a leading loop of the body that writes the
   ledger may run no trip (Jacinto2026's and Beverland2022's semiclassical readouts: the guards on earlier outcomes,
   none in the first trip), and the ns after it still moves what follows.  The VM lays a loop's last region from its
   first event and for the sum of its steps, so the loop may end that much after the sum; what follows a loop that
   writes the ledger waits for it too (#34). *)
let rec ledger_lead (body : prog) : int =
  let rec go n = function
    | (For (_, _, _, b) as it) :: rest when writes_ledger it -> go (n + 1 + ledger_lead b) rest
    | _ -> n in
  go 0 (List.filter (fun q -> q <> Skip) (items body))
(* ... and the span of a `case` whose arms neither provably bounds.  The ledger's ns make arms that were equal
   differ by a few ns (one arm 2^kL trips of 2^kH, the other 2^kH of 2^kL), and the sum of the arms doubled the case.
   Atoms denote naturals, so the coefficient-wise maximum of the arms' sums of atoms bounds both arms. *)
let case_max (a : idx) (b : idx) : idx =
  let rec summands k e acc = match e with
    | Add (x, y) -> summands k x (summands k y acc)
    | Mul (Lit c, x) | Mul (x, Lit c) -> summands (k * c) x acc
    | Lit n -> ("", Lit 1, k * n) :: acc
    | e -> (Sysc_lin.atom_name e, e, k) :: acc in
  let coeffs e = List.fold_left (fun m (key, at, k) ->
      let k0 = match List.assoc_opt key m with Some (_, k0) -> k0 | None -> 0 in
      (key, (at, k0 + k)) :: List.remove_assoc key m) [] (summands 1 e []) in
  if not !software_frames then Sysc_alloc.wmax a b else
  match fold a, fold b with
  | Lit x, Lit y -> Lit (max x y)
  | x, y when Sysc_lin.geq x y -> x
  | x, y when Sysc_lin.geq y x -> y
  | x, y ->
      let cx = coeffs x and cy = coeffs y in
      if List.exists (fun (_, (_, k)) -> k < 0) (cx @ cy) then Sysc_alloc.wmax x y
      else
        let keys = List.sort_uniq compare (List.map fst cx @ List.map fst cy) in
        Sysc_alloc.exact (List.fold_left (fun acc key ->
          let at, k = match List.assoc_opt key cx, List.assoc_opt key cy with
            | Some (at, i), Some (_, j) -> at, max i j
            | Some (at, i), None | None, Some (at, i) -> at, i
            | None, None -> Lit 0, 0 in
          if k = 0 then acc else Add (acc, Mul (Lit k, at))) (Lit 0) keys)


(* The most ancillas a unit holds live at once, counting its callees' reservations
   (None when a symbolic request or release leaves the count unknown): the private
   reservation of a packed call.  `live_offset` is what the enclosing scopes hold while a
   loop, guard or case body is scheduled from zero. *)
let live_peaks : (string, int option) Hashtbl.t = Hashtbl.create 16
let unit_live_peak : int option ref = ref (Some 0)
(* Is the unit's recorded live peak a count of qubits held at once?  `private_bound` falls back
   to the width of the addresses a callee opens when its peak is not a number; that width counts
   single-assignment names, far above what is live, and it enters the caller's peak.  A peak is
   exact when none of the calls behind it used that fallback (F58).  Only an exact peak may
   refuse a call against the live budget. *)
let unit_peak_exact = ref true
let peak_exact : (string, bool) Hashtbl.t = Hashtbl.create 64
(* Option `bounded-peaks`: a request of symbolic size does not make the live count unknown.  The
   unit counts its literal requests as before and records the symbolic sizes; its peak is then
   the expression `literal peak + the sum of those sizes` in its formals (every symbolic request
   taken as held at the literal peak: an upper bound), and a caller reads it at the call's
   arguments (`peak_at`).  The unit's own live-budget refusals see only the literal count; the
   VM judges the qubits. *)
let bounded_peaks = ref false
let unit_sym_sizes : idx list ref = ref []
let live_peak_exprs : (string, idx) Hashtbl.t = Hashtbl.create 16
let exact_peak (name : string) : int option =
  if Hashtbl.find_opt peak_exact name = Some true then Option.join (Hashtbl.find_opt live_peaks name) else None
let live_offset = ref 0
let note_peak (v : int option) =
  unit_live_peak := (match !unit_live_peak, v with
    | Some p, Some v -> Some (max p (!live_offset + v)) | _ -> None)
(* `derive-contracts`: the most qubits of maintained patches a unit holds at once, its callees'
   included (None: unknown).  The VM charges a live patch's background maintenance (the load and
   the measure qubits of `spec maintenance`) to the frame that holds it, so the printed contract
   adds that load for this many blocks; the scheduler reserves no maintenance load. *)
let unit_patch_peak : int option ref = ref (Some 0)
let patch_offset = ref 0
let note_patch (v : int option) =
  if !derive_contracts then
    unit_patch_peak := (match !unit_patch_peak, v with
      | Some p, Some v -> Some (max p (!patch_offset + v)) | _ -> None)
let printed_patch_peaks : (string, int option) Hashtbl.t = Hashtbl.create 16
let contract_services : (string, int array) Hashtbl.t = Hashtbl.create 16
(* Option `merge-maintenance` (opt-in; Pinnacle F20; needs the VM rule drafted in r4-fan-vm.patch,
   not yet approved): a call of a block's round helper measures every check of that block, so while it
   runs it is that block's maintenance round, and the block's maintenance, already held for it (a data
   block's for the whole run, `background_reserve`; a live patch's from its request to its release,
   `patch-loads`), is not charged again.  Its services are the contract's less one block's maintenance
   load (`patch_maintenance`) in the rates of a round: gates, classical data, routing and ancilla
   bandwidth.  Not its decoders (the block's last background batch may still be decoding when the call
   starts), its factories or routes; its qubits are not a service here, and its measure qubits are its own. *)
let merge_maintenance = ref false
let credited_services = [ 0; 3; 4; 5 ]
let call_services (name : string) : int array option =
  match Hashtbl.find_opt contract_services name, !patch_maintenance with
  | Some d, Some (_, load) when !merge_maintenance
                                && Sysc_expand.round_helper_kind name <> None ->
      Some (Array.mapi (fun i x -> if List.mem i credited_services && i < Array.length load then max 0 (x - load.(i)) else x) d)
  | r, _ -> r
(* the unit being scheduled *)
let current_unit = ref ""
(* The authored contract of the unit being scheduled: `late-items` moves an item only where
   the unit stays within it (a contract can be stricter than the machine). *)
let unit_contract : int array option ref = ref None
(* A unit whose contract is derived from its measured peaks (a compiler helper): there,
   `late-items` never raises a peak, since every caller reserves the derived contract. *)
let unit_derived = ref false
(* the most footprint entries a unit keeps (more: no footprint, the unit's calls stay barriers);
   option `footprint-limit=N` raises it *)
let fp_limit_ref = ref 4096
(* Option `coarse-footprints`: a footprint over the limit keeps one hull per group instead of none *)
let coarse_footprints = ref false
(* Option `printed-reservations`: callers reserve a unit's printed contract for its symbolic services *)
let printed_reservations = ref false
let fine_limit = 256
(* Option `split-hulls`: an entry whose length is `e - b`, `b` its own base (each hull below and
   each step's hull over an inner loop has that shape), is hulled over a loop to [low of the base,
   high of `e`): every trip's accesses lie in [b, e), none when e <= b.  Bounded as one expression,
   `b + (e - b)` takes the base's high plus `e`'s high less the base's low: gLoop2Step's last data
   entry, `b = X + 3*((n - 1) - (n - 2)) + 4` and `e = X + 3*(n - 1) + 5` over 12 trips, was
   40 + 98 - 4 = 134 blocks for a step that writes 98, wider than a lane's 105 *)
let split_hulls = ref false

let hull_over (v : string) (lo : idx) (hi : idx) (f : fp) : fp option =
  let mentions e = List.mem v (expr_vars e) in
  (* the loop must run for the entry's accesses to happen; a guard of an inner loop that reads
     v is dropped (it held for some trip, not for every one) *)
  let f = if not !fp_guards then f else
      let g = List.filter (fun (h, l) -> not (mentions h || mentions l)) f.fguard in
      { f with fguard = (if mentions lo || mentions hi then g else (hi, lo) :: g) } in
  if not (mentions f.fbase || mentions f.flen) then Some f
  else
  (* equal linear forms are equal naturals *)
  let top = match f.flen with
    | Sub (e, b) when !split_hulls && Sysc_lin.split b = Sysc_lin.split f.fbase -> e
    | _ -> Add (f.fbase, f.flen) in
  match prof "footprint extremes" (fun () -> Gexpr.extremes ~v ~lo ~hi f.fbase),
             prof "footprint extremes" (fun () -> Gexpr.extremes ~v ~lo ~hi top) with
    | Some (l, _), Some (_, h) ->
        (* the length exactly simplified: `(14s + 393) - (14s + 379)` is 14.  Left as a monus,
           an enclosing loop's hull bounds its two sides apart (interval arithmetic), and a
           band of 27 * 14 bits was hulled to 742 *)
        Some { f with fbase = fold l; flen = clean (Sub (h, l)) }
    | _ -> None

(* A round helper is built frame-local: the printer adds `abase` to its check ancillas and
   `cbase` to its syndrome bits (Sys_ast.extraction_body_for_export).  Its footprint takes
   the same shift; every other unit's addresses are explicit. *)
type frame = { qa : idx -> idx; syn : idx -> idx }
let no_frame = { qa = Fun.id; syn = Fun.id }
let round_frame = { qa = (fun e -> fold (Add (Var "abase", e))); syn = (fun e -> fold (Add (Var "cbase", e))) }

let op_footprint ?(fr = no_frame) (o : op) : fp list option =
  let q opn = function
    | QD e -> { fspace = "data"; fbase = e; flen = Lit 1; fwrite = true; fopen = opn; fguard = [] }
    | QA e -> { fspace = "ancilla"; fbase = fr.qa e; flen = Lit 1; fwrite = true; fopen = opn; fguard = [] }
    | QP e -> { fspace = "ancilla"; fbase = e; flen = Lit 1; fwrite = true; fopen = opn; fguard = [] }
    | QG (g, _) -> refuse "an unallocated group `%s` reached scheduling" g in
  let b write = function
    | BA (Syn, base, n) -> { fspace = ckind_pretty Syn; fbase = fr.syn base; flen = n; fwrite = write; fopen = false; fguard = [] }
    | BA (k, base, n) -> { fspace = ckind_pretty k; fbase = base; flen = n; fwrite = write; fopen = false; fguard = [] }
    | BS (r, i) -> { fspace = "source " ^ Qppm_ast.creg_pretty r; fbase = i; flen = Lit 1; fwrite = write; fopen = false; fguard = [] }
    | bd -> refuse "unallocated band %s" (band_pretty bd) in
  match o with
  | ReqA (base, n, _) -> Some ({ fspace = "ancilla"; fbase = fr.qa base; flen = n; fwrite = true; fopen = true; fguard = [] }
                               :: (if !software_frames then [ { fspace = target_space "ancilla"; fbase = fr.qa base; flen = n; fwrite = true; fopen = false; fguard = [] } ] else []))
  | RelA (base, n, _) -> Some ({ fspace = "ancilla"; fbase = fr.qa base; flen = n; fwrite = true; fopen = false; fguard = [] }
                               :: (if !software_frames then [ { fspace = target_space "ancilla"; fbase = fr.qa base; flen = n; fwrite = true; fopen = false; fguard = [] } ] else []))
  | Magic (_, out, work) -> Some (List.map (q false) out @ List.map (q true) work)
  | Decode (_, bs, _) -> Some (List.map (b true) bs)
  | Frame (bs, sites) when !software_frames ->
      Some (List.map (b false) bs
            @ [ { fspace = ledger_space; fbase = Lit 0; flen = Lit 1; fwrite = sites = []; fopen = false; fguard = [] } ]
            @ List.map (fun (x, _) -> let f = q false x in { f with fspace = target_space f.fspace; fwrite = false }) sites)
  | Frame (bs, sites) -> Some (List.map (b false) bs @ List.map (fun (x, _) -> q false x) sites)
  | Parity (v, n, _, bs, d, _) ->
      (* a small literal family: each member band exactly (as `accesses` reads them) *)
      let reads = List.concat_map (fun x -> match family_members v n with
        | Some ks -> List.map (fun k -> Some (b false (band_at v k x))) ks
        | None ->
            (match (if !Sysc_expand.layered_windows then table_hull v n x else None) with
             | Some h -> [ Some (b false h) ]
             | None -> [ hull_over v (Lit 0) n (b false x) ])) bs in
      if List.mem None reads then None else Some (b true d :: List.filter_map Fun.id reads)
  | Meas (_, x, r) -> Some [ q false x; b true r ]
  | Premise (_, qs, bs) -> Some (List.map (q false) qs @ List.map (b true) bs)
  | Req _ | Rel _ -> None
  | o -> Some (List.map (q false) (op_qubits o))

(* Literal-length accesses of one (space, mode, signature) merged into maximal runs,
   each run based at the group's least address, so the offsets added are nonnegative
   and the signature is kept. *)
(* One group of `compress`: its entry at the least address, that address, its intervals, and
   (under `independent-trips`) the loop guards its members agree on. *)
type cgroup = { mutable g0 : fp; mutable glo : int; mutable givs : (int * int) list; mutable gguard : (idx * idx) list }

(* `closed-spans`: an entry's closed base or length (a sum, a listing-table read) as its value,
   so the overlap prover reads it as a number; and a length that is a number only under the
   unit's own facts (a truncated subtraction its `requires` keeps from truncating), as that
   number: the footprint is summarized inside the unit's facts, a caller's comparison is not *)
let fold_closed (f : fp) : fp =
  let c e = match Sysc_ir.closed_value e with Some n -> Lit n | None -> e in
  if not !Sysc_ir.closed_spans then f else
  let f = { f with fbase = c f.fbase; flen = c f.flen } in
  match lit f.flen with
  | Some _ -> f
  | None ->
      (* the exact linear form under the facts: no atom left means every truncated subtraction
         was proved not to truncate *)
      (match Sysc_lin.exact f.flen with
       | [], n when n >= 0 -> { f with flen = Lit n }
       | _ -> f)

(* `spacelike-trips` (with `pipeline-carry`): a spacelike trip (`spacelikeTrip_`, `spacelikeFirst_`, `spacelikeLast_`)
   keeps its footprint fine up to [spacelike_fine_limit] runs, not [fine_limit].  Its records are hundreds of one-bit
   bands, so above [fine_limit] adjacent runs merged into one band written over the whole trip, the carry's exported
   bits with the rest, and the next trip, which reads them, waited for the whole trip (period = span).  Kept apart,
   the exported bits get their own port window (`call-windows`): the next trip may start once the carry is handed
   over.  Only precision changes: every access is still an entry, the pipeliner and the VM decide every overlap. *)
let spacelike_trips = ref false
let spacelike_fine_now = ref false
let spacelike_fine_limit = 4096
let is_spacelike_trip (name : string) =
  List.exists (fun p -> String.starts_with ~prefix:p name) [ "spacelikeTrip_"; "spacelikeFirst_"; "spacelikeLast_" ]

let compress (fps : fp list) : fp list option = prof "footprint compress" @@ fun () ->
  let fps = List.map fold_closed fps in
  if profiling then List.iter (fun _ -> prof_count "footprint entries calls") fps;
  let groups = Hashtbl.create 16 and keys = ref [] and rest = ref [] in
  List.iter (fun f ->
    let sp = prof "footprint span_of" (fun () -> Sysc_lin.span_of f.fbase f.flen) in
    match sp.Sysc_lin.len with
    | Some 0 -> ()
    | Some n ->
        let key = (f.fspace, f.fwrite, f.fopen, sp.Sysc_lin.sig_) in
        let lo = sp.Sysc_lin.lo in
        (match Hashtbl.find_opt groups key with
         | None ->
             keys := key :: !keys;
             Hashtbl.replace groups key { g0 = f; glo = lo; givs = [ (lo, lo + n) ]; gguard = f.fguard }
         | Some g ->
             (* under `independent-trips`: a run keeps its members' loop guards only when they all agree *)
             if !fp_guards && g.gguard <> f.fguard then g.gguard <- [];
             if lo < g.glo then (g.g0 <- f; g.glo <- lo);
             g.givs <- (lo, lo + n) :: g.givs)
    | None -> rest := f :: !rest) fps;
  (* Overlapping runs are merged.  Adjacent runs are kept apart while the footprint stays small,
     so each keeps its own port window (a trip's carry records, written last, are then not one
     run with the records it reads first); a large footprint merges them too. *)
  let groups = List.rev_map (fun key -> let g = Hashtbl.find groups key in (g, List.sort compare_ints g.givs)) !keys in
  let runs adjacent ivs = List.fold_left (fun acc (a, e) -> match acc with
    | (a', e') :: tl when a < e' || (adjacent && a = e') -> (a', max e e') :: tl
    | _ -> (a, e) :: acc) [] ivs in
  let merged adjacent = List.concat_map (fun ((g : cgroup), ivs) ->
    let f0 = if !fp_guards then { g.g0 with fguard = g.gguard } else g.g0 in
    List.map (fun (a, e) ->
      { f0 with fbase = fold (Add (f0.fbase, Lit (a - g.glo))); flen = Lit (e - a) }) (runs adjacent ivs)) groups in
  let rest = if not !fp_guards then List.sort_uniq compare !rest else begin
      (* the same entries as without guards (an entry met under two guard sets is one entry,
         kept with its guards only when they agree) *)
      let g = Hashtbl.create 16 in
      List.iter (fun f -> let k = { f with fguard = [] } in
        Hashtbl.replace g k (match Hashtbl.find_opt g k with
          | None -> f.fguard | Some x when x = f.fguard -> x | Some _ -> [])) !rest;
      List.map (fun k -> { k with fguard = Hashtbl.find g k })
        (List.sort_uniq compare (List.map (fun f -> { f with fguard = [] }) !rest))
    end in
  (* the runs are counted before any entry is built: a large footprint builds only its merged ones *)
  let n_fine = List.fold_left (fun acc (_, ivs) -> acc + List.length (runs false ivs)) 0 groups in
  let all = if n_fine + List.length rest <= (if !spacelike_fine_now then spacelike_fine_limit else fine_limit) then List.rev_append (List.rev (merged false)) rest
            else List.rev_append (List.rev (merged true)) rest in
  (* with `coarse-footprints` a footprint is hulled above 512 entries, the most `independent-trips`
     compares *)
  if List.length all <= (if !coarse_footprints then min 512 !fp_limit_ref else !fp_limit_ref) then Some all
  else if not !coarse_footprints then None
  else begin
    (* `coarse-footprints`: over the limit, each group (one space, mode and address signature) is
       one entry, the hull of its runs: a superset of every access it had *)
    let hulls = List.map (fun ((g : cgroup), ivs) ->
        let hi = List.fold_left (fun m (_, e) -> max m e) g.glo ivs in
        let f0 = if !fp_guards then { g.g0 with fguard = g.gguard } else g.g0 in
        { f0 with flen = Lit (hi - g.glo) }) groups in
    let all = List.rev_append hulls rest in
    if List.length all > !fp_limit_ref then None else Some all
  end

(* SYSC_FP_TRACE=1: the first construct that left a unit without a footprint *)
let fp_why : string option ref = ref None
let fp_fail (m : string) = (if !fp_why = None then fp_why := Some m); None
let rec summarize_node ?(fr = no_frame) ?(table = footprints) (formals : (string, string list) Hashtbl.t) (p : prog) : fp list option =
  let ( let* ) = Option.bind in
  let summarize = summarize_node ~fr ~table in
  let all ps = List.fold_left (fun acc p ->
    let* a = acc in let* b = summarize formals p in Some (List.rev_append b a)) (Some []) ps in
  match p with
  | Skip -> Some []
  | Seq _ -> let* fps = all (items p) in compress fps
  | Op o -> op_footprint ~fr o
  | For (v, lo, hi, body) ->
      let* fps = summarize formals body in
      let hs = List.map (hull_over v lo hi) fps in
      if List.mem None hs then
        fp_fail (Printf.sprintf "loop over %s < %s: an address not hulled (%s)" v (pp hi)
          (match List.find_opt (fun (_, h) -> h = None) (List.combine fps hs) with
           | Some (f, _) -> f.fspace ^ " " ^ pp f.fbase | None -> "?"))
      else compress (List.filter_map Fun.id hs)
  | Guard (bs, body) | GuardNot (bs, body) ->
      let* fps = summarize formals body in
      Some (List.map (fun b -> match b with
        | BA (Syn, base, n) -> { fspace = ckind_pretty Syn; fbase = fr.syn base; flen = n; fwrite = false; fopen = false; fguard = [] }
        | BA (k, base, n) -> { fspace = ckind_pretty k; fbase = base; flen = n; fwrite = false; fopen = false; fguard = [] }
        | BS (r, i) -> { fspace = "source " ^ Qppm_ast.creg_pretty r; fbase = i; flen = Lit 1; fwrite = false; fopen = false; fguard = [] }
        | bd -> refuse "unallocated band %s" (band_pretty bd)) bs
        (* `software-frames`: the VM reads the whole table at a guard's start, so an update of another item
           issued by then must be complete by then; the guard writes the ledger, as its selector's read does *)
        @ (if !software_frames then
             [ { fspace = ledger_space; fbase = Lit 0; flen = Lit 1; fwrite = true; fopen = false; fguard = [] } ]
           else [])
        @ fps)
  | Cases (_, arms) -> let* fps = all (List.map snd arms) in compress fps
  | Call (name, args) ->
      (match Hashtbl.find_opt table name, Hashtbl.find_opt formals name with
       | Some (Some fps), Some fs when List.length fs = List.length args ->
           let sub = List.combine fs args in
           prof "footprint call subst" (fun () ->
             Some (List.map (fun f -> { f with fbase = fold (subst_idx sub f.fbase); flen = fold (subst_idx sub f.flen)
                                             ; fguard = List.map (fun (h, l) -> (fold (subst_idx sub h), fold (subst_idx sub l))) f.fguard }) fps))
       | _ -> fp_fail (Printf.sprintf "call %s: no footprint or formals" name))
  | Def _ | IDef _ -> fp_fail "a definition (Def/IDef)"

(* A statement's footprint is read again within a unit: the window log reads every top-level
   item's, `try_pack` every loop and guard it tries, and the unit's footprint the whole body.
   It is a function of the statement, the frame, the callee table and formals, and the facts in
   force (`span_of` and `clean` read them; the unit's quantified requires are fixed while it is
   scheduled), so under the same fact lists (physically: a fact scope restores the lists it
   replaced) a statement read again is answered by the footprint already summarized.  Kept for
   the statements a caller names and the items of a sequence it names, while one unit is
   scheduled.  P6 performance: in the CainXu2026 fan ladders (one `case` of 1,480 alternatives
   of ~1,700 gates) the unit's footprint summarized the whole body a second time. *)
module PhysProg = Hashtbl.Make (struct
  type t = prog
  let equal = ( == )
  let hash = Hashtbl.hash
end)
type summary_key =
  { k_fr : frame; k_table : (string, fp list option) Hashtbl.t; k_formals : (string, string list) Hashtbl.t
  ; k_ge : Sysc_lin.form list; k_ne : Sysc_lin.form list; k_ranks : string list }
let summary_memo : (summary_key * fp list option) list PhysProg.t = PhysProg.create 1024
let summarize ?(fr = no_frame) ?(table = footprints) (formals : (string, string list) Hashtbl.t) (p : prog) : fp list option =
  let ( let* ) = Option.bind in
  let memo (q : prog) : fp list option =
    match q with
    | Skip | Op _ -> summarize_node ~fr ~table formals q
    | _ when !Sysc_lin.fact_atoms || !Sysc_lin.in_lemmas -> summarize_node ~fr ~table formals q
    | _ ->
        let key = { k_fr = fr; k_table = table; k_formals = formals; k_ge = !Sysc_lin.facts_ge
                  ; k_ne = !Sysc_lin.facts_ne; k_ranks = !exact_ranks } in
        let same ((k, _) : summary_key * fp list option) =
          k.k_fr == key.k_fr && k.k_table == key.k_table && k.k_formals == key.k_formals
          && k.k_ge == key.k_ge && k.k_ne == key.k_ne && k.k_ranks == key.k_ranks in
        let known = Option.value ~default:[] (PhysProg.find_opt summary_memo q) in
        match List.find_opt same known with
        | Some (_, r) -> r
        | None ->
            let r = summarize_node ~fr ~table formals q in
            let known = Option.value ~default:[] (PhysProg.find_opt summary_memo q) in
            PhysProg.replace summary_memo q ((key, r) :: known); r in
  match p with
  | Seq _ ->
      (* as `summarize_node` reads a sequence: its items' footprints in order, compressed *)
      let* fps = List.fold_left (fun acc q ->
        let* a = acc in let* b = memo q in Some (List.rev_append b a)) (Some []) (items p) in
      compress fps
  | _ -> memo p

(* A derived helper's services: its measured peaks; a service an operation of symbolic
   demand may use, and every service of a walk (whose callees the VM charges from their
   contracts), at the machine's capacity. *)
let derived_services (m : M.t) ~(walk : bool) (name : string) : int array =
  let cap = M.capacity m in
  let measured = Option.value ~default:(M.zero_services ()) (Hashtbl.find_opt last_peaks name) in
  let symbolic = Option.value ~default:(Array.make M.n_services true) (Hashtbl.find_opt last_symbolic name) in
  Array.mapi (fun i c ->
    if i = 6 && m.M.routes = None then 0
    else if walk || symbolic.(i) then c else min c measured.(i)) cap

type packed =
  { pname : string; pargs : idx list; pspan : int; pdemand : int array
  ; pacc : access list; pslots : int }

(* A loop placed inside a segment (optimization `pack-loops`): its listing, scheduled at the
   base `lvar` and shifted when placed; its literal span; its measured peak services; its
   footprint (in the unit's own names, for the pipeliner's shifts) and the accesses at the
   loop; the private ancillas it holds at most. *)
type lpacked =
  { lprog : S.prog; lvar : string; lspan : int; ldemand : int array
  ; lfps : fp list; lacc : access list; lslots : int
  ; lsel : band list         (* a packed guard: the bands of its selector; [] for a loop *)
  ; lwin : (int * int) array option  (* `guard-windows`: a packed guard's window on each entry of `lfps` *)
  ; lprinted : int array     (* `derive-contracts`: its peaks with callees at their printed contracts *)
  ; lpatch : int option      (* `derive-contracts`: the patch qubits it holds at most *)
  ; lpatch_tight : bool      (* `patch-loads`: its printed peaks hold them *)
  ; llead : int }            (* how long before its start it holds decoders (`fits_lead`) *)

type item = SOp of op * facts | SCall of packed | SLoop of lpacked

(* How long before its start an item holds its decoders (see `fits_lead`); a call's frame holds
   its windows (the VM refuses a window that starts before its frame) *)
let lead_of (f : facts) : int =
  match f.kind with
  | S.DecodeSyndromeStreamed (_, _, w) -> (match lit w with Some x when x > 0 -> x | _ -> 0)
  | _ -> 0
let item_lead (it : item) : int = match it with
  | SOp (_, f) -> lead_of f
  | SCall _ -> 0
  | SLoop lp -> lp.llead

(* `stream-decodes` with `derive-contracts` (QEC_TO_SYS_PASSES.md F82).  A streamed decode holds
   its decoders from its window's start, before the item that issues it (`fits_lead`), and the VM
   charges every hold at once; a unit's printed peaks are otherwise the largest of its statements',
   each scheduled apart, so a window that opens before its statement missed what the statements
   before it still hold (GE2021's `cPrepMasked`: 2,087 cell decodes whose windows open over the
   batch decode before them, printed 2,088 decoders where the VM measures 2,089).  [holds]: the
   printed decoders of what is placed, over [h_from, h_to) of the unit's time, latest first. *)
type hold = { h_from : idx; h_to : idx; h_dec : int }
let holds : hold list ref = ref []
let tracks_holds () = !stream_decodes && !derive_contracts

(* The holds in [l] placed after [before] (a suffix of [l]). *)
let holds_since (before : hold list) (l : hold list) : hold list =
  let rec go acc l = if l == before then List.rev acc else match l with
    | h :: rest -> go (h :: acc) rest
    | [] -> List.rev acc in
  go [] l

let f82_trace = lazy (Sys.getenv_opt "SYSC_F82_TRACE" = Some "1")

(* [e] <= [by] on the naturals, or at every instance of [env] (the unit's instance box) *)
let at_most ~(env : Sysc_box.env) (e : idx) (by : idx) : bool =
  Sysc_lin.provable_ge (Sysc_lin.fsub (Sysc_lin.form_of by) (Sysc_lin.form_of e))
  || Sysc_box.upper env (fold (Sub (e, by))) = Some 0

(* [e] - [at] when it is a literal *)
let offset_from (at : idx) : idx -> int option =
  let fa = Sysc_lin.form_of at in
  fun e -> match Sysc_lin.fsub (Sysc_lin.form_of e) fa with [], c -> Some c | _ -> None

(* The holds that may overlap the window [at - lead, at), as offsets from [at] within it: a hold
   that ends by the window's start (`at_most`) is passed over; one whose ends are not a literal
   offset from [at] is taken over the whole window. *)
let window_holds ~(env : Sysc_box.env) (at : idx) (lead : int) (hs : hold list) : (int * int * int) list =
  if lead <= 0 || hs = [] then [] else
  let offset = offset_from at in
  List.filter_map (fun h ->
    if h.h_dec = 0 || at_most ~env (fold (Add (h.h_to, Lit lead))) at then None
    else
      let a = match offset h.h_from with Some c -> max c (- lead) | None -> - lead
      and b = match offset h.h_to with Some c -> min c 0 | None -> 0 in
      if b <= a then None else begin
        if Lazy.force f82_trace then
          Printf.eprintf "[f82]   hold of %d decoders over [%s, %s) from the window's end (lead %d)\n%!" h.h_dec
            (match offset h.h_from with Some c -> string_of_int c | None -> "?")
            (match offset h.h_to with Some c -> string_of_int c | None -> "? " ^ pp (fold h.h_to)) lead;
        Some (a, b, h.h_dec)
      end) hs

(* The largest sum of the intervals' decoders at one instant (half-open: an end sorts first). *)
let peak_of (xs : (int * int * int) list) : int =
  let ev = List.concat_map (fun (a, b, d) -> [ (a, d); (b, - d) ]) xs in
  snd (List.fold_left (fun (c, m) (_, d) -> let c = c + d in (c, max m c)) (0, 0) (List.sort compare ev))

(* The decoders [hs] hold at once, as offsets from [at]; a hold whose ends are not literal offsets
   is taken as overlapping every other. *)
let holds_peak (at : idx) (hs : hold list) : int =
  let offset = offset_from at in
  let fixed, loose = List.partition_map (fun h -> match offset h.h_from, offset h.h_to with
    | Some a, Some b -> Left (a, b, h.h_dec)
    | _ -> Right h.h_dec) hs in
  peak_of fixed + List.fold_left ( + ) 0 loose

(* A packed guard and the read of its selector.  P2 writes, before a guard, the classical read
   that decides it (`Frame (bs, [])`: one frame update's time, no qubit).  The read writes no
   cell, so no access orders the guard after it.  First array, at a packed guard's position:
   the position of its read, the nearest earlier read of the same bands that no guard between
   them took (-1: none among these items; an unpacked guard is a barrier and starts after its
   whole segment).  Second array: the converse.  A `None` is passed over. *)
let selector_reads (items : item option array) : int array * int array =
  let n = Array.length items in
  let read = Array.make n (-1) and guard = Array.make n (-1) in
  let free : (band list * int) list ref = ref [] in
  Array.iteri (fun j it -> match it with
    | Some (SOp (Frame (bs, []), _)) -> free := (bs, j) :: !free
    | Some (SLoop { lsel = (_ :: _ as bs); _ }) ->
        (match List.find_opt (fun (bs', _) -> bs' = bs) !free with
         | Some (_, i) ->
             read.(j) <- i; guard.(i) <- j;
             free := List.filter (fun (_, i') -> i' <> i) !free
         | None -> ())
    | _ -> ()) items;
  (read, guard)

(* `derive-contracts`: what an item is charged in a printed contract ([d]: what the scheduler
   reserved for it) *)
let item_printed (it : item) (d : int array) : int array =
  match it with
  | SOp _ -> d
  | SCall pk -> printed_of pk.pname d
  | SLoop lp -> lp.lprinted

(* `derive-contracts`: the patch qubits a placed item opens at its start and gives back at its
   end (a call or packed loop: its own peak, over its whole window), then the peak and the net
   change of a list of items placed at (start, duration).  None: a size that is not a literal. *)
let item_patch (it : item) (dur : int) : (int * int) option =
  match it with
  | SOp (ReqA (_, n, true), _) -> Option.map (fun k -> (k, 0)) (lit n)
  | SOp (RelA (_, n, true), _) -> Option.map (fun k -> (- k, 0)) (lit n)
  | SOp _ -> Some (0, 0)
  | (SCall _ | SLoop _) when dur = 0 -> Some (0, 0)
  | SCall pk -> Option.map (fun k -> (k, - k)) (Option.join (Hashtbl.find_opt printed_patch_peaks pk.pname))
  | SLoop lp -> Option.map (fun k -> (k, - k)) lp.lpatch
let patch_sweep (xs : (item * int * int) list) : (int * int) option =
  let ev = List.fold_left (fun acc (it, t, dur) -> match acc, item_patch it dur with
    | Some l, Some (a, b) ->
        Some ((if a <> 0 then [ (t, a) ] else []) @ (if b <> 0 then [ (t + dur, b) ] else []) @ l)
    | _ -> None) (Some []) xs in
  Option.map (fun ev ->
    let l, m = List.fold_left (fun (l, m) (_, x) -> let l = l + x in (l, max m l)) (0, 0) (List.sort compare ev) in
    (m, l)) ev

let yield ctx (items : item list) : item list =
  let cap = (capacity_of ctx.m).(3) in
  let demand = function
    | SOp (Decode _, { kind = S.DecodeSyndrome _; demand = Some _; _ }) -> 0  (* yields in turn *)
    | SOp (_, f) -> (match f.demand with Some d -> d.(3) | None -> cap)
    | SCall pk -> pk.pdemand.(3) | SLoop lp -> lp.ldemand.(3) in
  let arr = Array.of_list items in
  let n = Array.length arr in
  (* later.(i): the largest classical demand of the items after i *)
  let later = Array.make (n + 1) 0 in
  for i = n - 1 downto 0 do later.(i) <- max later.(i + 1) (demand arr.(i)) done;
  Array.to_list (Array.mapi (fun i it -> match it with
    | SOp ((Decode (_, bs, _) as o), ({ kind = S.DecodeSyndrome r; demand = Some d; _ } as f)) ->
        let after = later.(i + 1) in
        let left = cap - after in
        (match lit (bits_of bs) with
         | Some b when b > 0 && after > 0 && d.(3) + after > cap && left > 0 ->
             let input = M.rate b left in
             let d' = Array.copy d in
             d'.(3) <- M.rate b input;
             SOp (o, { f with kind = S.DecodeSyndromeInput (r, Lit input)
                            ; dur = Lit (M.decode_latency ctx.m b + input); demand = Some d' })
         | _ -> it)
    | _ -> it) arr)


(* Optimization `memory-tails` (off unless named; the VM's mode `--memory-tails`,
   docs/design/VM_PEAK_STAIRCASE.md section 9).  The VM charges a loop whose trips overlap
   ceil(S/P) times the trip's whole peak, and a call its peak over its whole span, and the
   pipeliner mirrors both (`pipeline`, `most`).  A trip that holds most of its ancillas only at
   its start then never overlaps the next on a machine with room for one: Gidney2025's adder
   cell holds its factory's workspace (24,336 qubits) for the first 150 us of its 439 us.  Under
   the VM's mode a trip in flight is charged what its body still holds at its age, the tail of
   its level, and a call laid at an exact time its decreasing curve.  With this option:
   - a scheduled unit records its tail, read from its own listing (`unit_tail`): its requests,
     releases and factory workspaces at their times, a call as the callee's tail (a box at its
     live peak when it has none), a literal loop as its trips; no tail when a time or a count
     that holds ancillas is not a number;
   - the pipeliner bounds the trips in flight at period P by the sum of the trip's tail at 0, P,
     2P, ... (`tail_sum`) instead of ceil(S/P) peaks, and the loop adds that sum to the unit's
     live peak; a call that is an item of the trip counts by its callee's tail.
   A listing compiled with it is admitted only by a VM run with `--memory-tails`: without the
   mode the VM charges the flat peaks.  The tail here is read from the scheduler's own live
   counts, with a rise taken before a release of the same instant; the VM's is read from its
   frames and cut to eight steps.  The two may differ by a little either way, and the VM is the
   judge: a listing whose trips overlap more than its rule admits is refused there. *)
let memory_tails = ref false
(* a scheduled unit's tail: steps (time, level) from its clock 0, levels decreasing *)
let live_tails : (string, (int * int) list) Hashtbl.t = Hashtbl.create 16

(* The level at time t >= 0: that of the last step at or before t. *)
let tail_at (steps : (int * int) list) (t : int) : int =
  List.fold_left (fun u (ti, ui) -> if ti <= t then ui else u) (match steps with (_, u) :: _ -> u | [] -> 0) steps

(* At most eight steps, by the VM's own rule (`tail_cut` in ftq_vm/ocaml/resource_vm.ml): a long
   list is thinned to the first step at or below each of 63 evenly spaced levels, then the step
   whose merging into the one before it costs least, (the drop into it) x (the time to the next
   step), is merged, the last step never while another is left. *)
let tail_cut (steps : (int * int) list) : (int * int) list =
  let n = List.length steps in
  if n <= 8 then steps else begin
    let steps = if n <= 64 then steps else begin
      let a = Array.of_list steps in
      let top = snd a.(0) and bottom = snd a.(n - 1) in
      let keep = Array.make n false in
      keep.(0) <- true; keep.(n - 1) <- true;
      let i = ref 0 in
      for j = 1 to 62 do
        let level = top - (top - bottom) / 63 * j in
        while !i < n - 1 && snd a.(!i) > level do incr i done;
        keep.(!i) <- true
      done;
      List.filteri (fun k _ -> keep.(k)) steps end in
    let a = ref (Array.of_list steps) in
    while Array.length !a > 8 do
      let x = !a in
      let m = Array.length x in
      let best = ref 1 and best_cost = ref None in
      for i = 1 to m - 2 do
        let cost = (snd x.(i - 1) - snd x.(i)) * (fst x.(i + 1) - fst x.(i)) in
        (match !best_cost with Some c when c <= cost -> () | _ -> best := i; best_cost := Some cost)
      done;
      a := Array.append (Array.sub x 0 !best) (Array.sub x (!best + 1) (m - !best - 1))
    done;
    Array.to_list !a end

(* The tail of a level given by its changes (time, amount): at time t, the largest level reached
   at or after t.  The changes of one instant are taken rises first; when an instant has a rise,
   its largest value holds at the instant and the level after it from the next nanosecond. *)
let tail_of_events (events : (int * int) list) : (int * int) list =
  let by_time = Hashtbl.create 64 in
  List.iter (fun (t, d) ->
    let up, all = Option.value ~default:(0, 0) (Hashtbl.find_opt by_time t) in
    Hashtbl.replace by_time t ((if d > 0 then up + d else up), all + d)) events;
  let times = List.sort compare (Hashtbl.fold (fun t _ acc -> t :: acc) by_time []) in
  (* entries (time, level held from then on until the next entry), in time order *)
  let _, entries = List.fold_left (fun (level, acc) t ->
    let up, all = Hashtbl.find by_time t in
    let after = level + all in
    (after, if up = 0 then (t, after) :: acc else (t + 1, after) :: (t, level + up) :: acc)) (0, []) times in
  (* newest first: the largest level at or after each entry, then in time order *)
  let suffix = List.fold_left (fun acc (t, m) -> match acc with
    | (_, s) :: _ -> (t, max s m) :: acc
    | [] -> [ (t, max 0 m) ]) [] entries in
  let peak = List.fold_left (fun m (_, s) -> max m s) 0 suffix in
  tail_cut (List.rev (List.fold_left (fun acc (t, u) -> match acc with
    | (_, v) :: _ when u >= v -> acc
    | (tv, _) :: _ when t <= tv -> acc
    | _ -> (t, u) :: acc) [] ((0, peak) :: List.filter (fun (t, _) -> t > 0) suffix)))

(* A call's private ancillas over its window, as changes: its callee's tail from [n] down (the
   box's amount: the call's private bound), or the box. *)
let call_events (name : string) (t : int) (span : int) (n : int) : (int * int) list =
  if n = 0 then [] else
  match Hashtbl.find_opt live_tails name with
  | Some steps when !memory_tails ->
      let ev, last = List.fold_left (fun (acc, prev) (ti, u) ->
        let u = min n u in
        if ti > 0 && ti < span && u < prev then ((t + ti, u - prev) :: acc, u) else (acc, prev)) ([ (t, n) ], n) steps in
      (t + span, - last) :: ev
  | _ -> [ (t, n); (t + span, - n) ]

(* The sum of a trip's tail over the trips in flight at period p: the youngest at its peak, the
   one a period old at the tail's level then, and so on (the VM's charge under `--memory-tails`). *)
let tail_sum (steps : (int * int) list) (span : int) (p : int) : int =
  let o = if p <= 0 then max_int else (span + p - 1) / p in
  let rec go j acc = if j >= o || j * p >= span then acc else go (j + 1) (acc + tail_at steps (j * p)) in
  if p <= 0 then max_int else go 0 0

(* The most private ancillas a call holds at once: the callee's measured peak, or every
   address it may open (instantiated at the call), whichever is smaller; both are upper
   bounds of what the VM reserves for it. *)
(* `bounded-peaks`: a unit's peak expression at a call's arguments, when it is a number there *)
let peak_expr_at ctx (name : string) (args : idx list) : idx option =
  if not !bounded_peaks then None else
  match Hashtbl.find_opt live_peak_exprs name, Hashtbl.find_opt ctx.formals name with
  | Some e, Some fs when List.length fs = List.length args ->
      Some (fold (subst_idx (List.combine fs args) e))
  | _ -> None

(* the expression's upper end over the enclosing loops' ranges (set below, after `loop_env`) *)
let peak_box : (idx -> int option) ref = ref (fun _ -> None)

(* a closed expression is its value; one reading enclosing loop indices, its upper end over
   their ranges: what one call holds at most *)
let peak_at ctx (name : string) (args : idx list) : int option =
  Option.bind (peak_expr_at ctx name args) (fun e ->
    match Sysc_ir.closed_value e with Some k -> Some k | None -> !peak_box e)

(* the callee's exact peak, or under `bounded-peaks` its peak expression at the arguments *)
let exact_peak_at ctx (name : string) (args : idx list) : int option =
  match exact_peak name with Some k -> Some k | None -> peak_at ctx name args

let private_bound ctx (name : string) (args : idx list) : int option =
  let measured = match Option.join (Hashtbl.find_opt live_peaks name) with
    | Some a -> Some a | None -> peak_at ctx name args in
  let opened = match Hashtbl.find_opt footprints name, Hashtbl.find_opt ctx.formals name with
    | Some (Some fps), Some fs when List.length fs = List.length args ->
        let sub = List.combine fs args in
        List.fold_left (fun acc f -> match acc with
          | Some s when f.fopen -> Option.map (fun k -> s + k) (lit (subst_idx sub f.flen))
          | acc -> acc) (Some 0) fps
    | _ -> None in
  match measured, opened with
  | Some a, Some b -> Some (min a b)
  | Some a, None | None, Some a -> Some a
  | None, None -> None

(* `derive-contracts`: a statement no called instance runs (a loop of no trip, a `case` arm its
   selector never takes) is scheduled as always and charged nothing in the printed contract. *)
let printed_unless (dead : bool) (f : unit -> 'a) : 'a =
  if not (dead && !derive_contracts) then f () else begin
    let p = Array.copy unit_printed and fb = !unit_fallback
    and pt = !unit_patch_peak and flag = !busy_flag and hs = !holds and sd = !stmt_decoders in
    let r = f () in
    Array.blit p 0 unit_printed 0 (Array.length p);
    unit_fallback := fb; unit_patch_peak := pt; busy_flag := flag; holds := hs; stmt_decoders := sd;
    r
  end

(* The call as a segment item, when every fact above is known. *)
let pack ctx ~(room : int option) (name : string) (args : idx list) : packed option = prof "pack" @@ fun () ->
  if not !pack_calls || ctx.helper then None else
  (* `derive-contracts` (C1.6): a self call stays a barrier, so the recursion's own services
     never lie inside a child's span and its printed peaks are a fixed point *)
  if !derive_contracts && name = !current_unit then None else
  let tr m = (if Sys.getenv_opt "SYSC_PACK_TRACE" = Some name then
      Printf.eprintf "[pack] %s in %s: %s\n%!" name !current_unit m); None in
  match Hashtbl.find_opt footprints name, call_services name with
  | None, _ | Some None, _ -> tr "no footprint"
  | _, None -> tr "no contract services"
  | Some (Some _), Some d when not (Array.for_all2 ( <= ) d (capacity_of ctx.m)) ->
      tr (Printf.sprintf "contract %s above capacity %s"
            (String.concat "," (Array.to_list (Array.map string_of_int d)))
            (String.concat "," (Array.to_list (Array.map string_of_int (capacity_of ctx.m)))))
  | Some (Some fps), Some d when Array.for_all2 ( <= ) d (capacity_of ctx.m) ->
      (match closed_lit (callee_span ctx name args) with
       | None -> tr ("span not closed: " ^ pp (callee_span ctx name args))
       | Some span ->
           let sub = List.combine (Hashtbl.find ctx.formals name) args in
           let inst f = (fold (subst_idx sub f.fbase), fold (subst_idx sub f.flen)) in
           let slots = private_bound ctx name args in
           match slots with
           | Some s when s = 0 || (match room with Some r -> s <= r | None -> false) ->
               let pacc = List.map (fun f ->
                 let b, n = inst f in
                 { space = f.fspace; sp = Sysc_lin.span_of b n; write = f.fwrite }) fps in
               Some { pname = name; pargs = args; pspan = span; pdemand = d; pacc; pslots = s }
           | _ -> tr (Printf.sprintf "private slots %s, room %s"
                        (match slots with Some s -> string_of_int s | None -> "none")
                        (match room with Some r -> string_of_int r | None -> "none")))
  | _ -> None

(* A self-recursive unit declares its span as a formal its caller passes (`spans
   rv_span ns`), the value being the callee's per-level recurrence bound instantiated at
   the call: the VM then checks each level against a span that is an argument, instead
   of re-deriving a closed form in the rank at every level.  Every call to such a unit,
   its own self calls included, carries the extra argument. *)
let span_formal = "rv_span"
let call_args ctx (name : string) (args : idx list) : idx list =
  if Hashtbl.mem Sysc_alloc.recursions name then args @ [ callee_span ctx name args ] else args

(* A request larger than one preparation window, or of symbolic size, becomes a
   loop of batches that each fit the ancilla bandwidth. *)
let batched_request ctx (base : idx) (n : idx) (at : idx) : S.prog * idx =
  let limit = ctx.batch_limit in
  let jobs = Ancilla_prepare.jobs n limit in
  let binder = fresh ctx "rv_batch" in
  (Ancilla_prepare.make ~count:n ~base ~at ~limit ~latency_ns:ctx.m.M.reset_ns ~binder,
   fold (Mul (jobs, Lit ctx.m.M.reset_ns)))

(* `finish - base` where `finish` was built by adding to `base`: the terms of
   base's sum are removed from finish's (a shared term by physical identity, else
   syntactically) and the literal parts subtracted.  When every term of base
   occurs in finish and the literals do not underflow, the result is exactly the
   difference; otherwise the truncated subtraction is kept. *)
let relative_span (finish : idx) (base : idx) : idx = prof "relative_span" @@ fun () ->
  let rec spine e acc = match e with
    | Add (a, b) -> spine a (spine b acc)
    | e -> e :: acc in
  let split es = List.fold_left (fun (c, ts) e -> match e with
    | Lit n -> (c + n, ts) | e -> (c, e :: ts)) (0, []) es in
  let fc, fts = split (spine (fold finish) []) and bc, bts = split (spine (fold base) []) in
  let rec remove t = function
    | [] -> None
    | x :: rest when x == t || Gexpr.equal_shared x t -> Some rest
    | x :: rest -> Option.map (fun r -> x :: r) (remove t rest) in
  let rest = List.fold_left (fun acc t -> match acc with
    | None -> None | Some l -> remove t l) (Some fts) bts in
  match rest with
  | Some rest when fc >= bc ->
      clean (List.fold_left (fun a t -> Add (a, t)) (Lit (fc - bc)) rest)
  | _ -> clean (Sub (finish, base))

(* A listing sequence as a balanced tree: `Seq` is associative and the printer flattens
   it, and the shared walkers over a listing (scope, render) recurse on both sides, so a
   unit of millions of operations must not be one left-nested chain. *)
let balanced_seq (ps : S.prog list) : S.prog =
  let a = Array.of_list (List.filter (fun p -> p <> S.Skip) ps) in
  let rec go lo hi =
    if hi - lo = 0 then S.Skip
    else if hi - lo = 1 then a.(lo)
    else let mid = (lo + hi) / 2 in S.Seq (go lo mid, go mid hi) in
  go 0 (Array.length a)

(* A loop whose body is one dispatch on a listing table read at a position that moves
   with the loop, every arm of literal span: its per-trip step is a derived table of the
   arms' spans at the same position (registered as a listing table). *)
let declared_step ctx (v : string) (body : prog) : idx option =
  match List.filter (fun p -> p <> Skip) (items body) with
  | [ Cases (Arr (t, pos), arms) ] when List.mem v (expr_vars pos)
                                    && Hashtbl.mem Sys_ast.listing_tables t ->
      let arm_span (_, arm) =
        match List.filter (fun p -> p <> Skip) (items arm) with
        | [ Call (name, args) ] ->
            (match fold (callee_span ctx name args) with Lit k -> Some k | _ -> None)
        | [] -> Some 0
        | _ -> None in
      let spans = List.map (fun (c, a) -> (c, arm_span (c, a))) arms in
      if List.exists (fun (_, s) -> s = None) spans then None
      else begin
        let entries = Hashtbl.find Sys_ast.listing_tables t in
        let name = t ^ "Step" in
        if not (Hashtbl.mem Sys_ast.listing_tables name) then
          Sys_ast.register_table name (Array.map (fun c ->
            match List.assoc_opt c spans with Some (Some s) -> max s 1 | _ -> 0) entries);
        Some (Arr (name, pos))
      end
  | _ -> None


(* ---- loop pipelining (optimization `pipeline-loops`, design 4.6a) ----

   Off by default.  By default a loop's period is its body's span, so trips never overlap.
   With this pass, a loop whose body schedules as one segment (no barrier; every time a
   literal offset from the trip's start) may start trip k+1 before trip k ends.  The period
   P is the least one at which

   * every pair of operations x of trip k and y of trip k+d that may touch a common qubit
     or record (one of them writing) stays in program order: d*P + start(y) >= end(x), a
     route counting until the last gate it licenses, so no trip's operation opens, routes
     or releases a qubit while another trip's route over it is in use.  Addresses of trip
     k+d are the body's with the index advanced by d, compared as every address is;
   * the trips that overlap, superposed, keep every service within the machine and the
     live ancillas within the budget (re-checked by C6 on the superposition).

   The loop lasts (n-1)*P + S for n >= 1 trips of span S.  The VM checks overlapping trips
   itself (LOOP_RECORD_NOT_READY, LOOP_BORROW_OVERLAP, LOOP_PRIVATE_ALIAS). *)
(* ---- call port windows (with `pack-calls` and `pipeline-loops`) ----

   While a unit is scheduled, every item of its top level is logged with its accesses and
   its interval (segment items at their placed times; a barrier, from the footprint of its
   source statement, over its whole span).  When every logged time is a literal, each entry
   of the unit's footprint gets the hull of the intervals of the logged accesses of its own
   signature that overlap it: the window, relative to the call's start, in which the callee
   touches it through that address.  An access that may alias the entry under another
   signature is another entry with its own window, and the pipeliner checks every pair of
   entries that may overlap, so aliasing is still covered.
   Only the loop pipeliner reads windows: two trips' calls on a shared block may overlap
   where one's window on it ends before the other's begins (the VM times borrowed ports
   the same way). *)
let win_depth = ref 0
let win_item : prog option ref = ref None
let win_log : (access list * idx * idx) list ref = ref []
let win_ok = ref true
let windows : (string, (int * int) array) Hashtbl.t = Hashtbl.create 16

(* The window of each entry of a footprint, from a log of (accesses, start, end): the hull of the
   intervals of the logged accesses of the entry's own signature that overlap it; the whole span
   for an entry that no logged access meets.  An access that may alias the entry under another
   signature has its own entry and window, and the pipeliner checks every pair of entries that may
   overlap.
   That holds for an access whose signature is some entry's.  One that matches no entry of its
   space, or whose length is symbolic, widens every entry of its space: which cells it touches is
   not known here, and a window must fail wide (review 2026-10-13: a parity family's read carried
   its binder in its signature where its entry is the hull over the binder, matched nothing, and
   its entry's window ended at the last other access of those records).
   [opens]: accesses that open their entries with the unit and close nothing, a guard's read of its
   selector.  An entry they meet opens at 0 and ends where the log ends it; one that nothing else
   meets keeps the whole span.  The selector is not a logged interval: the listing has no statement
   for it at the guard, the VM reads it where the body's first statement starts, which the late
   pass may have moved after the guard's start, so a window closed at the guard's start would let
   a later trip rewrite the selector before that read (second review, 2026-10-13). *)
let entry_windows ?(opens : access list = []) (fps : fp list) (span : int) (log : (access list * int * int) list)
    : (int * int) array =
  let entries = Array.of_list (List.map (fun f -> (f, Sysc_lin.span_of f.fbase f.flen)) fps) in
  let win = Array.make (Array.length entries) (span, 0) in
  let widen i a b = let lo, hi = win.(i) in win.(i) <- (min lo a, max hi b) in
  (* [meet x k]: k on every entry the access x may touch: those of its signature that overlap it,
     or every entry of its space when none is, or when its length is symbolic *)
  let meet (x : access) (k : int -> unit) =
    let own = ref false in
    Array.iteri (fun i ((f : fp), sp) ->
      if x.space = f.fspace && x.sp.Sysc_lin.sig_ = sp.Sysc_lin.sig_ && Sysc_lin.may_overlap x.sp sp then
        (own := true; k i)) entries;
    if not !own || x.sp.Sysc_lin.len = None then
      Array.iteri (fun i ((f : fp), _) -> if x.space = f.fspace then k i) entries in
  List.iter (fun (acc, a, b) -> List.iter (fun x -> meet x (fun i -> widen i a b)) acc) log;
  let win = Array.map (fun (lo, hi) -> if lo > hi then (0, span) else (lo, hi)) win in
  List.iter (fun x -> meet x (fun i -> win.(i) <- (0, snd win.(i)))) opens;
  win

(* ---- guard windows (`guard-windows`, off unless named; with `pack-loops` and `pipeline-loops`) ----

   A packed guard is one item of its segment, and the pipeliner took it as touching every entry
   of its footprint from its start to its end.  Two trips whose guards meet on one block then ran
   a whole guard apart, however short the time each spends on that block (Gidney2025's power
   product release: a guarded CZ of 138 us that holds the shared address block for its last 65).
   With the option a packed guard gets what a packed call has: while its body is scheduled, the
   items of the body's top level are logged with their accesses and intervals (a barrier from the
   footprint of its source statement, over its whole span), and each entry of the guard's
   footprint gets its window, relative to the guard's start, when every logged time is a literal
   offset from it.  Only the loop pipeliner reads the windows; the order of two trips on a common
   cell is checked on the listing, operation by operation, as before (C6 trips).
   `gwin_depth`: the value of `win_depth` at which the body's items are logged (-1: no guard is
   being packed). *)
let guard_windows = ref false
(* `guard-cuts` (feature closure, C-react, 2 November 2026): a guard on one record band (the parity of its
   bits) is never packed as a segment item; it is a barrier, so nothing of its unit overlaps it: everything before it has finished
   when it starts and everything after it starts when it has finished.  A reactive run that skips it
   (the VM's `--reactive-uniform`, docs/design/VM_REACTIVE_EXPECTED_TIME.md) then starts what follows
   earlier.  The worst case can only lengthen; off by default. *)
let guard_cuts = ref false
let one_band_guard (bs : band list) = match bs with
  | [ BA _ ] | [ BS _ ] -> true
  | _ -> false
(* `case-windows`: a `case`, or a presence loop, of a span that is a number is a segment item like a
   packed guard: its footprint the union of its arms', its span the longest arm's, each footprint
   entry used only in the window its arms use it.  Without it a `case` is a barrier, so trips whose
   arms touch different blocks ran one after another.  Whether two arms of two trips may overlap
   stays the prover's and the VM's question.  (A span that is not a number: `shape-copies`.) *)
let case_windows = ref false
(* `call-windows`: a packed call's accesses are placed at their windows (`windows`, a callee's
   contract when every time in it is a number), not over the callee's whole span: a later call that
   shares a block with an earlier one starts as soon as the earlier one's last use of that block has
   ended less its own first use, so a node's work overlaps its children and one child the next.
   A caller's own windows read its packed callees' windows.  The order on a shared cell is kept;
   the VM reads every operation. *)
let call_windows = ref false
let gwin_depth = ref (-1)
let gwin_item : prog option ref = ref None
let gwin_log : (access list * idx * idx) list ref = ref []
let gwin_ok = ref true

let pipeline_loops = ref false

(* The variables that the trip counts of the loops pipelined so far in a body read.  The VM
   walks an `every` loop whose count moves with an enclosing step loop's index as `step P`, each
   trip within P, which a pipelined loop's overlapping trips are not; so a loop whose index such
   a count reads is not trip-clocked. *)
let pipelined_inside : string list ref = ref []

(* The same variables, read outside the exponents of powers only.  A count that reads an index
   only in an exponent (`2^l`) cannot be an `every` loop the VM walks as `step P`: the VM does not
   evaluate a power there, and walks the enclosing loop trip by trip instead.  So `dyadic-clocks`
   is vetoed by this list, not by `pipelined_inside`. *)
let pipelined_plain : string list ref = ref []

(* The variables of [e] outside the exponents of its powers. *)
let rec vars_outside_pow (e : idx) : string list =
  match e with
  | Pow (a, _) -> vars_outside_pow a
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> vars_outside_pow a @ vars_outside_pow b
  | _ -> expr_vars e

(* Optimization `adaptive-pitch` (leaf_artifacts.md Fix A, with its check's corrections).  Off by
   default.  A pipelined loop whose trips conflict at no distance (`all_free`) runs every trip at
   once (`every 0 ns`) when its trip count n is at most B, the most trips whose peaks fit every
   service and the live budget together (`most`, optionally capped by `adaptive-pitch=K`):

   * a literal bound k <= B of n, free of the enclosing loop indices: the period is 0, the
     unit's peaks k times a trip's, and C6 checks k times the trip's profile;
   * a symbolic bound N of n, free of the enclosing indices: the period is
     min(N - B, 1) * P (P the pitch the pipeliner found), 0 where N <= B and P elsewhere; the
     peaks are B times a trip's (the VM charges an `every 0` loop count times its peak, at most
     B of them), and C6 checks B times the trip's profile and the trips at P;
   * otherwise, the loop keeps P.

   With all trips at once the load at every instant is n times one trip's, at most B times its
   peak, which fits every service and the budget by B's definition; trips touch disjoint cells
   by the `all_free` proof (the same proof today's overlapping trips rest on).  The minimum is
   written `x - (x - 1)` (x = N - B), not as a presence `1 - (1 - x)`, so that a span bound
   keeps it exact instead of bounding it by 1.

   With the option, the copy cap of an `all_free` loop is also lifted: its pitch is the least
   with ceil(S/P) * peak within every service and the budget (the VM's charge), which bounds
   the superposed load at every instant, so no copy-by-copy superposition is needed; C6 then
   re-checks that closed form when the copies would be many. *)
let adaptive_pitch = ref false
let adaptive_cap = ref max_int
(* the loops enclosing the body being scheduled, innermost first: index, bounds *)
let enclosing_loops : (string * idx * idx) list ref = ref []
let with_enclosing (v : string) (lo : idx) (hi : idx) (k : unit -> 'a) : 'a =
  let saved = !enclosing_loops in
  enclosing_loops := (v, lo, hi) :: saved;
  Fun.protect ~finally:(fun () -> enclosing_loops := saved) k

(* `derive-contracts`: the unit's instance box with the ranges of the enclosing loops. *)
let loop_env () : Sysc_box.env =
  List.fold_left (fun env (v, lo, hi) ->
    let (l, _) = Sysc_box.eval env lo and (_, h) = Sysc_box.eval env hi in
    (v, (l, Option.map (fun x -> max l (x - 1)) h)) :: env) !box_env (List.rev !enclosing_loops)

let () = peak_box := (fun e -> Sysc_box.upper (loop_env ()) e)

(* `bounded-peaks`: a symbolic size met inside loops, as a term of the unit's peak expression:
   a size that reads an enclosing loop's index is taken at its upper end over the loops' ranges,
   and the term is multiplied by every enclosing loop's trip count (every trip held at once: a
   pipelined or independent loop overlaps them); None when a bound is not a number or an
   expression of the unit's own names *)
let sym_term (n : idx) : idx option =
  let loopvars = List.map (fun (v, _, _) -> v) !enclosing_loops in
  let env = loop_env () in
  let bound e =
    if List.exists (fun v -> List.mem v loopvars) (expr_vars e) then
      Option.map (fun k -> Lit k) (Sysc_box.upper env e)
    else Some e in
  List.fold_left (fun acc (_, lo, hi) -> match acc with
    | None -> None
    | Some a -> Option.map (fun c -> fold (Mul (c, a))) (bound (fold (Sub (hi, lo)))))
    (bound n) !enclosing_loops

(* `derive-contracts` (C1.3): an operation of symbolic demand, placed alone, charged in the printed
   contract at the upper end of its width over the unit's instance box (every demand below is
   monotone in the width).  A width with no bound keeps the machine's capacity and is reported. *)
let printed_symbolic ctx (o : op) =
  if !derive_contracts then begin
    let m = ctx.m in
    let ub e = Sysc_box.upper (loop_env ()) e in
    let d = M.zero_services () in
    let classical what bits dur =
      match ub bits with
      | Some b -> d.(3) <- (if b = 0 then 0 else M.rate b dur); raise_printed d
      | None -> printed_mark [ 3 ] what in
    match o with
    | Frame (bs, _) -> classical "pauli_frame_update" (bits_of bs) m.M.frame_ns
    | Parity (_, _, _, _, _, bits) -> classical "parity_record" (fold (Add (bits, Lit 1))) m.M.frame_ns
    | Meas _ -> classical "measure" (Lit 1) m.M.measure_ns
    | Decode (_, bs, _) ->
        (* one decoder; the plain form's rate at the widest band when that fits the decoder's
           input rate, else the input phase, which is sized to that rate *)
        let cap = decode_cap m in
        d.(2) <- 1;
        d.(3) <- (match ub (bits_of bs) with
          | Some 0 -> 0
          (* the latency only grows with the width, so the narrowest band's is the rate's bound *)
          | Some b -> min cap (M.rate b (M.decode_latency m 0))
          | None -> cap);
        raise_printed d
    | ReqA (_, n, _) ->
        (match ub n with
         | Some k -> d.(5) <- (if k = 0 then 0 else M.rate k m.M.reset_ns); raise_printed d
         | None -> printed_mark [ 5 ] "request_ancilla")
    | _ -> printed_mark [ 0; 1; 2; 3; 4; 5 ] "operation"
  end

(* Optimization `independent-trips` (parallel_pieces.md section 6, with the corrections of its
   check).  Off by default.  A loop whose body is only calls left barriers (a call of symbolic
   span cannot be packed, so `pipeline-loops` never sees it), whose trips are proved to touch
   disjoint cells at every distance, starts up to k trips at once.  Its capacity bound reads
   the callees' contracts, which F33 makes true bounds (a barrier call raises its caller's
   peaks to the callee's contract):

   * independence: every footprint entry of every call of trip lo + w against every entry of
     trip lo + w + 1 + e (e a fresh natural), under the unit's facts, the frame facts and both
     trips' existence, with `Sysc_lin.with_fact_atoms`: disjoint when one interval provably ends
     at or below the other's start (symbolic lengths included).  Every qubit is a write;
   * k = the least of cap_i / d_i over the services (d the largest contract of the body's
     calls, each reserved by the VM over its call's whole window) and (budget - live) / private,
     at least 2, optionally capped by `independent-trips=K`;
   * the period P = min(N - k, 1) * ceil(S / k) (N the trip count, S the body's span), written
     `x - (x - 1)` as `adaptive-pitch` does: 0 when N <= k, else at most ceil(S/P) <= k trips
     overlap.  With a literal bound c <= k of N, P = 0;
   * the unit's peaks k * d (c * d), its live count k * private; C6 re-checks k * d_i <= cap_i
     and the live budget (closed form: every call's contract is reserved over its whole window).

   The span is free of the index, of sums and of the enclosing indices; the body releases what
   it requests.  No listing checker compares two trips of one loop (CHECK_T15 F3), so each such
   loop is reported as a `side condition:` line naming the proof. *)
let independent_trips = ref false
let trips_cap = ref max_int
let trip_conditions : string list ref = ref []

(* ---- loops inside segments (optimization `pack-loops`, design 4.6a) ----

   Off by default.  A loop is a barrier unless it can be placed as one segment item, as a
   packed call is: its trip count is a literal, its body is scheduled once from a symbolic
   base (then its span is a literal), and every fact the list scheduler needs is known -

   * its footprint: `summarize` of the loop, every address hulled over the trips, every qubit
     a write over the loop's whole window;
   * its services: the peak of every service over its own schedule (segments and superposed
     trips), reserved over its whole window.  A body with an operation of symbolic demand, or
     with a call left a barrier (whose services the body's segments do not show), stays a
     barrier;
   * its private ancillas: the most it holds live at once, over its whole window; its body
     releases what it requests (a loop that changes the live count stays a barrier).

   Placed at t, its listing is shifted from the symbolic base to the segment's base + t.  C6
   re-checks the segment with the loop's peak demand over its window, an upper bound of its
   actual load at every instant. *)
let pack_loops = ref false
let barrier_calls = ref 0

(* Optimization `trip-clocks` (design 4.6a, DECLARED_TRIP_CLOCKS.md): a loop whose trip span
   depends on its index declares that span as its trip clock (`step S(v)`), and lasts the sum
   of its trips, instead of every trip lasting the largest.  Trips stay serial; only the clock
   is exact.  The VM checks S(v) >= width(v) (fit) and sums the steps symbolically. *)
let trip_clocks = ref false

(* A trip span the VM sums in closed form: the index occurs only in sums, products, table
   reads, bounded sums and floors or residues by a divisor free of it (split exactly at their
   breakpoints, DECLARED_TRIP_CLOCKS.md 2 and 5), never in a divisor, an exponent, a table
   maximum or a conditional (a bit of a constant, `c / 2^i % 2`, has no closed-form sum). *)
(* Optimization `set-bits` (opt-in; Pinnacle F22): a `case` on a bit of a table the point gives
   entry by entry, `T[e]/2^k % 2` or its presence form, lasts its selected arm, not the longer: its
   span is B[e*w + k]*s1 + (1 - B[e*w + k])*s0, with B the table of T's bits (`rvBits_T_w`, entry
   e*w + k = bit k of T[e], w above T's widest entry and every k, registered as a listing table).  An
   enclosing loop then reads its index in that span only through a table read, so `trip-clocks`
   declares its exact step and a word costs its set bits only.  The listing's selector still reads
   T, and the VM checks each trip's declared step against the arm T selects there, so a B that
   disagreed with T would be a refused listing, not a shorter figure.  [point_tables]: the point's
   tables, from `--point`. *)
let set_bits = ref false
let point_tables : (string, int array) Hashtbl.t = Hashtbl.create 4
let max_bit_entries = 1_000_000
(* the bits tables registered by this compile: a later compile's point may give T other entries *)
let bits_registered : (string, unit) Hashtbl.t = Hashtbl.create 4
(* the bits table of T at width w (at least T's widest entry): entry e*w + k = bit k of T[e] *)
let bits_of_table (t : string) (need : int) : (string * int) option =
  match Hashtbl.find_opt point_tables t with
  | Some a when Array.length a > 0 && Array.for_all (fun x -> x >= 0) a ->
      let widest = Array.fold_left max 0 a in
      let rec width w = if w >= 62 || widest lsr w = 0 then w else width (w + 1) in
      let w = max 1 (max need (width 0)) in
      if w > 62 || Array.length a * w > max_bit_entries then None else begin
        let name = Printf.sprintf "rvBits_%s_%d" t w in
        if not (Hashtbl.mem bits_registered name) then begin
          Hashtbl.replace bits_registered name ();
          Sys_ast.register_table name (Array.init (Array.length a * w) (fun i -> (a.(i / w) lsr (i mod w)) land 1))
        end;
        Some (name, w)
      end
  | _ -> None
(* The bit of a point table a selector tests, as that table's bits table read: B[e*w + k], w above every
   value k takes ([upper]: k's largest value over the enclosing loops) *)
let selected_bit ~(upper : idx -> int option) (sel : idx) : idx option =
  if not !set_bits then None else
  let bit = match fold sel with Sub (Lit 1, Sub (Lit 1, x)) -> fold x | x -> x in
  match bit with
  | Mod (Div (Arr (t, e), Pow (Lit 2, k)), Lit 2) ->
      let top = match fold k with Lit n -> Some n | k' -> upper k' in
      (match top with
       | Some h when h >= 0 ->
           Option.map (fun (name, w) -> fold (Arr (name, Add (Mul (e, Lit w), k)))) (bits_of_table t (h + 1))
       | _ -> None)
  | _ -> None

let rec clockable (v : string) (e : idx) : bool =
  not (List.mem v (expr_vars e)) ||
  match e with
  | Lit _ | Var _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> clockable v a && clockable v b
  | Div (a, b) | Mod (a, b) -> clockable v a && not (List.mem v (expr_vars b))
  | Arr (_, a) -> clockable v a
  | Sum (w, n, b) -> w <> v && clockable v n && clockable v b
  | Pow _ | TableMax _ | IfLt _ | RecBand _ -> false

(* Optimization `dyadic-clocks` (design 4.6a, S3): a loop whose trip span reads its index in a
   dyadic quotient A / 2^E (E moving by one per trip; `clockable` refuses an index in an
   exponent or a divisor) declares a step that telescopes, so that the loop lasts a closed form
   with no sum, instead of every trip lasting the longest:

     E never decreases in v:  A / 2^E  <=  (2A)/2^E - (2A)/2^E[v + 1]      summed: H(lo) - H(hi)
     E never increases in v:  A / 2^E  <=  (2A)/2^E - A/2^E                summed: (2A)/2^E(hi-1) - A/2^E(lo)
     (A/2^E + 1) / 2, E never decreasing:  =  A/2^E - A/2^E[v + 1]         summed: m(lo) - m(hi)
     (A/2^E + 1) / 2, E never increasing:  =  A/2^E - A/2^(E+1)            summed: A/2^E(hi-1) - A/2^(E(lo)+1)

   The first and third are differences P(v) - P(v + 1) of one expression.  The second and
   fourth are F(v) - G(v) with F(v) = G(v + 1) only where a trip follows (v <= hi - 2: there
   E(v) = E(v + 1) + 1, and an exponent is a truncated subtraction that stops at 0), so they sum
   to F(hi - 1) - G(lo), nothing being read past the last trip.

   by (2A)/2^(e+1) = A/2^e, (2A)/d >= 2 (A/d), A/2^e >= 2 (A/2^(e+1)), equal exponents give
   equal quotients, and (A/2^e + 1)/2 + A/2^(e+1) = A/2^e (`dyadic_facts`; Lean ProverFacts).  A constant subtracted from the trip span is dropped (a longer step).  Trips
   stay serial.  Used only where no other rule applies (not pipelined, not independent, not
   table-clocked), and only when step >= trip span is proved here; C6 spans proves it again
   from the listing, and the loop's end from the telescoped sum. *)
let dyadic_clocks = ref false
(* `exact-clocks` (with `dyadic-clocks`): a constant subtracted from the trip span stays in the step
   and in the total, where the step is proved at least that constant on every trip.  A power
   product's level of 2^i - 1 pipelined trips lasts (2^i - 2) P + S; its clock kept 2^i P + S, an idle
   tail of 2P after each level (Gidney2025 F16). *)
let exact_clocks = ref false
(* `level-clocks` (with `dyadic-clocks`): a trip span L 2^E with L falling by a constant per trip also telescopes
   (CainXu2026 F05, the decoded lookup's copy tree); see `dyadic_clock`. *)
let level_clocks = ref false

(* e never decreases (`up`) or never increases (`not up`) in v, at every natural valuation *)
let rec mono (up : bool) (v : string) (e : idx) : bool =
  not (List.mem v (expr_vars e)) ||
  match e with
  | Var _ -> up
  | Add (a, b) | Mul (a, b) -> mono up v a && mono up v b
  | Sub (a, b) -> mono up v a && mono (not up) v b
  | Div (a, Lit k) when k >= 1 -> mono up v a
  | Div (a, Pow (Lit k, x)) when k >= 1 -> mono up v a && mono (not up) v x
  | Pow (Lit k, x) when k >= 1 -> mono up v x
  | _ -> false

(* The dyadic quotients N / 2^E of the expressions, and the facts between them, as pairs
   (x, y) for x >= y; `equal` decides the side conditions (under the caller's range). *)
let dyadic_facts ~(equal : idx -> idx -> bool) (es : idx list) : (idx * idx) list =
  let atoms = ref [] and halves = ref [] in
  let rec go (e : idx) = match e with
    | Div (n, Pow (Lit 2, x)) -> if not (List.mem (e, n, x) !atoms) then atoms := (e, n, x) :: !atoms; go n; go x
    (* the upper half (a + 1) / 2 of a quotient a *)
    | Div (Add ((Div (_, Pow (Lit 2, _)) as a), Lit 1), Lit 2) | Div (Add (Lit 1, (Div (_, Pow (Lit 2, _)) as a)), Lit 2) ->
        if not (List.mem (e, a) !halves) then halves := (e, a) :: !halves; go a
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> go a; go b
    | _ -> () in
  List.iter (fun e -> go (fold e)) es;
  List.concat_map (fun (a1, n1, e1) -> List.concat_map (fun (a2, n2, e2) ->
    if a1 = a2 then [] else begin
      let twice = equal n1 (Mul (Lit 2, n2)) and same_n = equal n1 n2 in
      (if twice && equal e1 e2 then [ (a1, Mul (Lit 2, a2)) ] else [])
      @ (if twice && equal e1 (Add (e2, Lit 1)) then [ (a1, a2); (a2, a1) ] else [])
      @ (if same_n && equal e2 (Add (e1, Lit 1)) then
           (a1, Mul (Lit 2, a2))
           (* the upper half of a1 and a2, its lower half, make a1 *)
           :: List.concat_map (fun (h, a) -> if a = a1 then [ (Add (h, a2), a1); (a1, Add (h, a2)) ] else []) !halves
         else [])
      @ (if same_n && equal e1 e2 then [ (a1, a2) ] else [])
    end) !atoms) !atoms

(* The dyadic quotients of the expressions named by fresh variables (the same quotient, the
   same variable): what `dyadic_facts` says of them is all a fit needs, and an exponent's own
   truncated subtractions then cost the prover no case. *)
let dyadic_abstract (es : idx list) : idx -> idx =
  let names : (idx * string) list ref = ref [] in
  let name e = match List.assoc_opt e !names with
    | Some x -> x
    | None -> let x = Printf.sprintf "rv_dyadic%d" (List.length !names) in names := (e, x) :: !names; x in
  let rec go (e : idx) : idx = match e with
    | Div (_, Pow (Lit 2, _)) -> Var (name e)
    | Add (a, b) -> Add (go a, go b) | Sub (a, b) -> Sub (go a, go b) | Mul (a, b) -> Mul (go a, go b)
    | Div (a, b) -> Div (go a, go b) | Mod (a, b) -> Mod (go a, go b)
    | e -> e in
  List.iter (fun e -> ignore (go (fold e))) es;
  fun e -> go (fold e)

(* The step and the closed-form total of a dyadic trip span, or None. *)
let rec dyadic_clock ?(keep = !exact_clocks) (v : string) (lo : idx) (hi : idx) (trip : idx) : (idx * idx) option =
  let kept = ref [] in
  let free e = not (List.mem v (expr_vars e)) in
  let at x e = fold (subst_idx [ (v, x) ] e) in
  let next e = at (Add (Var v, Lit 1)) e in
  let count = Sub (hi, lo) in
  let rec go (e : idx) : (idx * idx) option =
    if free e then Some (e, Mul (count, e)) else
    match e with
    | Add (a, b) -> (match go a, go b with Some (sa, ta), Some (sb, tb) -> Some (Add (sa, sb), Add (ta, tb)) | _ -> None)
    | Mul (c, a) when free c -> Option.map (fun (sa, ta) -> (Mul (c, sa), Mul (c, ta))) (go a)
    | Mul (a, c) when free c -> Option.map (fun (sa, ta) -> (Mul (c, sa), Mul (c, ta))) (go a)
    (* `level-clocks`: a count that falls by a constant per trip, times a power of two whose exponent rises by
       one per trip (a copy tree's levels: level v copies a - v words of 2^v each):
         L 2^E  =  P(v + 1) - P(v)  with  P = (L + 2 d) 2^E,  d = L - L[v + 1]      summed: P(hi) - P(lo)
       as (L - d + 2 d) 2^(E+1) - (L + 2 d) 2^E = L 2^E.  The fit below proves it on the loop's range. *)
    | Mul (l, (Pow (Lit 2, x) as p)) | Mul ((Pow (Lit 2, x) as p), l)
      when !level_clocks && not (free l) && mono false v l && mono true v x ->
        (* d read at the first trip; the fit below proves the step covers every trip, and the total is the
           telescoped sum of the steps whatever d is *)
        let d = match fold (Sub (l, next l)), fold (Sub (at lo l, at (Add (lo, Lit 1)) l)) with
          | Lit d, _ | _, Lit d -> d
          | _ -> 1 in
        let pp = Mul (Add (l, Lit (2 * d)), p) in
        Some (Sub (next pp, pp), Sub (at hi pp, at lo pp))
    | Mul (l, Add (a, b)) | Mul (Add (a, b), l) when !level_clocks && not (free l) -> go (Add (Mul (l, a), Mul (l, b)))
    | Mul (l, Mul (c, a)) | Mul (Mul (c, a), l) when !level_clocks && free c && not (free l) ->
        Option.map (fun (sa, ta) -> (Mul (c, sa), Mul (c, ta))) (go (Mul (l, a)))
    | Sub (a, c) when free c && keep ->
        Option.map (fun (sa, ta) -> kept := (sa, c) :: !kept; (Sub (sa, c), Sub (ta, Mul (count, c)))) (go a)
    | Sub (a, c) when free c -> go a
    | Div (n, Pow (Lit 2, x)) when free n && mono true v x ->
        let h = Div (Mul (Lit 2, n), Pow (Lit 2, x)) in
        Some (Sub (h, next h), Sub (at lo h, at hi h))
    | Div (n, Pow (Lit 2, x)) when free n && mono false v x ->
        let f = Div (Mul (Lit 2, n), Pow (Lit 2, x)) in
        Some (Sub (f, e), Sub (at (Sub (hi, Lit 1)) f, at lo e))
    | Div (Add (Div (n, Pow (Lit 2, x)), Lit 1), Lit 2) | Div (Add (Lit 1, Div (n, Pow (Lit 2, x))), Lit 2)
      when free n && mono true v x ->
        let m = Div (n, Pow (Lit 2, x)) in
        Some (Sub (m, next m), Sub (at lo m, at hi m))
    | Div (Add (Div (n, Pow (Lit 2, x)), Lit 1), Lit 2) | Div (Add (Lit 1, Div (n, Pow (Lit 2, x))), Lit 2)
      when free n && mono false v x ->
        let m = Div (n, Pow (Lit 2, x)) and q = Div (n, Pow (Lit 2, Add (x, Lit 1))) in
        Some (Sub (m, q), Sub (at (Sub (hi, Lit 1)) m, at lo q))
    (* A power of two whose exponent moves with v (a loop over the levels of a power product):
         E never decreasing:  2^E  <=  2^E[v + 1] - 2^E     summed: 2^E(hi) - 2^E(lo)
         E never increasing:  2^E  <=  2^(E+1) - 2^(E[v + 1] + 1)    summed: 2^(E(lo)+1) - 2^(E(hi)+1)
       The first is F(v) - G(v) with F = G(v + 1), the second P(v) - P(v + 1); each fits when E
       moves by one per trip, which the fit below proves with the facts on powers of two. *)
    | Pow (Lit 2, x) when mono true v x ->
        let f = next e in
        Some (Sub (f, e), Sub (at (Sub (hi, Lit 1)) f, at lo e))
    | Pow (Lit 2, x) when mono false v x ->
        (* P = 2^(E+1).  An exponent a - (v + c) is written a - (v + c - 1): equal where a >= v + c,
           and free of the truncation that P(v + 1) would otherwise meet at the last trip. *)
        let succ = match x with
          | Sub (a, Add (Var w, Lit c)) | Sub (a, Add (Lit c, Var w)) when w = v && c >= 1 ->
              Sub (a, if c = 1 then Var v else Add (Var v, Lit (c - 1)))
          | _ -> Add (x, Lit 1) in
        let p = Pow (Lit 2, succ) in
        Some (Sub (p, next p), Sub (at lo p, at hi p))
    | _ -> None in
  match go (fold trip) with
  | None -> None
  | Some (step, total) ->
      (* step >= trip span on lo <= v <= hi - 1, with the dyadic facts *)
      let c0 = Sysc_prove.empty () in
      let pv = Sysc_prove.poly c0 (Var v) in
      let ctx = Sysc_prove.extend (Sysc_prove.extend c0 (Sysc_prove.psub pv (Sysc_prove.poly c0 lo)))
          (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 hi) pv) (Sysc_prove.pconst 1)) in
      let equal a b = try Sysc_prove.equal ~ctx a b with _ -> false in
      let facts = dyadic_facts ~equal [ step; trip ] in
      let abs = dyadic_abstract (step :: trip :: List.concat_map (fun (x, y) -> [ x; y ]) facts) in
      let ctx = List.fold_left (fun c (x, y) ->
        Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 (abs x)) (Sysc_prove.poly c0 (abs y)))) ctx facts in
      let fits () = try Sysc_prove.geq ~ctx (abs step) (abs trip)
                            && List.for_all (fun (sa, c) -> Sysc_prove.geq ~ctx (abs sa) (abs c)) !kept
        with _ -> false in
      (* the facts on powers of two are the prover's strong ones *)
      let ok = fits () || (Sysc_prove.strong := true; Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) fits) in
      if Sys.getenv_opt "SYSC_DYADIC_TRACE" <> None then
        List.iter (fun (x, y) -> Printf.eprintf "[dyadic]   fact %s >= %s
%!" (pp x) (pp y)) (dyadic_facts ~equal [ step; trip ]);
      if Sys.getenv_opt "SYSC_DYADIC_TRACE" <> None then
        Printf.eprintf "[dyadic] loop %s: trip %s, step %s, total %s, fits %b\n%!" v (pp (fold trip)) (pp step) (pp (fold total)) ok;
      if ok && !kept <> [] then
        (* the sum of a step with a subtraction does not telescope: the loop lasts the sum itself *)
        let w = fresh_sum "rv_trip" in
        Some (step, Sum (w, count_bound lo hi, fold (subst_idx [ (v, Add (lo, Var w)) ] step)))
      else if ok then Some (step, fold total)
      else if keep then dyadic_clock ~keep:false v lo hi trip
      else None

type placed =
  { p_item : item; p_t : int; p_dur : int
  ; p_end : int                       (* a route: the end of the last gate it licenses *)
  ; p_d : int array; p_dl : int }     (* services; live-ancilla change at its start *)

(* How long before a segment's start its items hold decoders *)
let seg_lead (seg : placed list) : int =
  List.fold_left (fun m x -> if x.p_d.(2) > 0 then max m (item_lead x.p_item - x.p_t) else m) 0 seg

(* What the last `schedule` produced: its number of barriers and its segments' operations
   (a packed call's live release is a separate entry of zero duration). *)
let last_body : (int * placed list list) ref = ref (0, [])

(* The one segment of the last loop of at most one trip (a presence) that was scheduled,
   when its body was one segment: a loop whose trip is only such a presence may be pipelined
   as if the presence were taken (absent trips only lighten the load). *)
let last_presence : placed list option ref = ref None

let call_accesses ctx (name : string) (args : idx list) : access list =
  match Hashtbl.find_opt footprints name with
  | Some (Some fps) ->
      let sub = List.combine (Hashtbl.find ctx.formals name) args in
      List.map (fun f ->
        { space = f.fspace; write = f.fwrite
        ; sp = Sysc_lin.span_of (fold (subst_idx sub f.fbase)) (fold (subst_idx sub f.flen)) }) fps
  | _ -> refuse "a packed call `%s` has no footprint" name

let item_accesses ctx ?(shift = []) (it : item) : access list =
  match it with
  | SOp (o, _) ->
      let o = match shift with
        | [] -> o
        | sub -> (match Sysc_opt.subst_prog sub (Op o) with Op o' -> o' | _ -> o) in
      accesses ctx o
  | SCall pk ->
      if shift = [] then pk.pacc
      else
        let memo = IndexNodes.create 16 in
        call_accesses ctx pk.pname (List.map (fun a -> fold (subst_idx ~memo shift a)) pk.pargs)
  | SLoop lp ->
      if shift = [] then lp.lacc
      else
        (* one memo over the entries: their shared subterms are substituted once *)
        let memo = IndexNodes.create 64 in
        List.map (fun f ->
        { space = f.fspace; write = f.fwrite
        ; sp = Sysc_lin.span_of (fold (subst_idx ~memo shift f.fbase)) (fold (subst_idx ~memo shift f.flen)) }) lp.lfps

(* An item's accesses for a window log (`entry_windows`): an operation's are read off its footprint,
   so that they carry the signatures of the footprint's entries.  `accesses` reads a parity family
   with its binder in the signature, where the footprint has the hull over the binder. *)
let window_accesses ctx (it : item) : access list =
  match it with
  | SOp (o, _) ->
      (match op_footprint o with
       | Some fps -> List.map (fun f -> { space = f.fspace; sp = Sysc_lin.span_of f.fbase f.flen; write = f.fwrite }) fps
       | None -> item_accesses ctx it)
  | SCall _ | SLoop _ -> item_accesses ctx it

let conflict ?(member_a = fun _ -> false) ?(member_b = fun _ -> false) (a : access list) (b : access list) : bool =
  (* `member_a p` / `member_b q`: the access is to its trip's member block of a family loop;
     two trips' member blocks are distinct *)
  let ai = List.mapi (fun i x -> (i, x)) a and bi = List.mapi (fun i x -> (i, x)) b in
  List.exists (fun (i, (x : access)) -> List.exists (fun (j, (y : access)) ->
    x.space = y.space && (x.write || y.write) && Sysc_lin.may_overlap x.sp y.sp
    && not (member_a i && member_b j)) bi) ai

(* ---- conflicts of many items at once ----

   `conflict_matrix` answers `conflict` for every pair of two item lists together, without
   comparing every access of one with every access of the other.  `Sysc_lin.may_overlap` is
   decided by the two spans' lengths and signatures:
   * a length 0 never overlaps;
   * a symbolic length (`None`) overlaps every span of nonzero length;
   * two positive literal lengths of one signature overlap exactly when their intervals do;
   * two positive literal lengths of different signatures overlap unless `separated` proves
     them apart (the prover, one call per distinct pair of spans);
   * a negative literal length overlaps nothing of its own signature and every nonzero span
     of another (`may_overlap`'s last case).
   Accesses are grouped by space; within a space the same-signature intervals are swept in
   coordinate order (each interval start meets the intervals open there), and the prover is
   asked only about distinct span pairs whose item pairs are not settled yet.  An access pair
   counts when one of the two writes and not both are member blocks (`conflict`'s rule), so
   the result is `conflict ~member_a:(member_a i) ~member_b:(member_b j) a.(i) b.(j)` for every
   pair, the same answer, with `may_overlap` asked only where that answer needs it. *)
type centry = { c_item : int; c_w : bool; c_m : bool; c_sp : Sysc_lin.span }

(* A matrix of booleans, a bit an entry.  `bool array array` takes a word an entry, 8 n^2 bytes for
   a loop body of n items (IonQ's bodies of thousands of items: gigabytes for one loop). *)
module Bitmat = struct
  type t = { cols : int; bits : Bytes.t }
  let create (rows : int) (cols : int) : t = { cols; bits = Bytes.make ((rows * cols + 7) / 8) '\000' }
  let get (m : t) (i : int) (j : int) : bool =
    let k = i * m.cols + j in Char.code (Bytes.get m.bits (k lsr 3)) land (1 lsl (k land 7)) <> 0
  let set (m : t) (i : int) (j : int) : unit =
    let k = i * m.cols + j in let b = k lsr 3 in
    Bytes.set m.bits b (Char.unsafe_chr (Char.code (Bytes.get m.bits b) lor (1 lsl (k land 7))))
  (* the bits past the last entry are never set *)
  let any (m : t) : bool = Bytes.exists (fun c -> c <> '\000') m.bits
  let count (m : t) : int =
    let n = ref 0 in
    Bytes.iter (fun c -> let x = ref (Char.code c) in while !x <> 0 do incr n; x := !x land (!x - 1) done) m.bits;
    !n
end

let conflict_matrix ?(member_a = fun _ _ -> false) ?(member_b = fun _ _ -> false)
    ~(skip_a : int -> bool) ~(skip_b : int -> bool)
    (a : access list array) (b : access list array) : Bitmat.t =
  let na = Array.length a and nb = Array.length b in
  let res = Bitmat.create na nb in
  (* per space: the entries of each side, zero lengths dropped (they overlap nothing) *)
  let spaces : (string, centry list ref * centry list ref) Hashtbl.t = Hashtbl.create 8 in
  let side sp = match Hashtbl.find_opt spaces sp with
    | Some s -> s | None -> let s = (ref [], ref []) in Hashtbl.replace spaces sp s; s in
  let gather skip member (arr : access list array) pick =
    Array.iteri (fun i l -> if not (skip i) then
      List.iteri (fun p (x : access) ->
        if x.sp.Sysc_lin.len <> Some 0 then begin
          let r = pick (side x.space) in
          r := { c_item = i; c_w = x.write; c_m = member i p; c_sp = x.sp } :: !r
        end) l) arr in
  gather skip_a member_a a fst;
  gather skip_b member_b b snd;
  let eligible (x : centry) (y : centry) = (x.c_w || y.c_w) && not (x.c_m && y.c_m) in
  (* the four classes of an entry: write, member *)
  let cls (e : centry) = (if e.c_w then 2 else 0) + (if e.c_m then 1 else 0) in
  let cls_ok ca cb = (ca >= 2 || cb >= 2) && not (ca land 1 = 1 && cb land 1 = 1) in
  Hashtbl.iter (fun _ (xs, ys) ->
    let xs = List.rev !xs and ys = List.rev !ys in
    if xs <> [] && ys <> [] then begin
      let kind (e : centry) = match e.c_sp.Sysc_lin.len with
        | None -> `Sym | Some n when n > 0 -> `Pos | Some _ -> `Neg in
      (* a negative length (never seen in practice): every pair it takes part in, directly *)
      let negx = List.filter (fun e -> kind e = `Neg) xs and negy = List.filter (fun e -> kind e = `Neg) ys in
      List.iter (fun x -> List.iter (fun y ->
        if not (Bitmat.get res x.c_item y.c_item) && eligible x y && Sysc_lin.may_overlap x.c_sp y.c_sp then
          Bitmat.set res x.c_item y.c_item) ys) negx;
      List.iter (fun y -> List.iter (fun x ->
        if kind x <> `Neg && not (Bitmat.get res x.c_item y.c_item) && eligible x y && Sysc_lin.may_overlap x.c_sp y.c_sp then
          Bitmat.set res x.c_item y.c_item) xs) negy;
      let xs = List.filter (fun e -> kind e <> `Neg) xs and ys = List.filter (fun e -> kind e <> `Neg) ys in
      (* symbolic lengths: every eligible pair with a nonzero span *)
      let items_of side_l n =
        let all = Array.init 4 (fun _ -> Array.make n false) and sym = Array.init 4 (fun _ -> Array.make n false) in
        List.iter (fun e -> all.(cls e).(e.c_item) <- true;
          if kind e = `Sym then sym.(cls e).(e.c_item) <- true) side_l;
        (all, sym) in
      let has_sym = List.exists (fun e -> kind e = `Sym) in
      if has_sym xs || has_sym ys then begin
        let ax, sx = items_of xs na and ay, sy = items_of ys nb in
        for ca = 0 to 3 do for cb = 0 to 3 do if cls_ok ca cb then begin
          for i = 0 to na - 1 do
            if sx.(ca).(i) then (for j = 0 to nb - 1 do if ay.(cb).(j) then Bitmat.set res i j done)
            else if ax.(ca).(i) then (for j = 0 to nb - 1 do if sy.(cb).(j) then Bitmat.set res i j done)
          done
        end done done
      end;
      (* positive literal lengths, by signature *)
      let by_sig l =
        let t = Hashtbl.create 8 in
        List.iter (fun e -> if kind e = `Pos then begin
          let s = e.c_sp.Sysc_lin.sig_ in
          Hashtbl.replace t s (e :: Option.value ~default:[] (Hashtbl.find_opt t s)) end) l;
        t in
      let sx = by_sig xs and sy = by_sig ys in
      (* one signature: a sweep over interval ends and starts (an end before a start at one
         coordinate: [lo, hi) are half open); a start meets every item open on the other side *)
      Hashtbl.iter (fun s xl -> match Hashtbl.find_opt sy s with
        | None -> ()
        | Some yl ->
            let ev = ref [] in
            let add side (e : centry) =
              let lo = e.c_sp.Sysc_lin.lo and n = Option.get e.c_sp.Sysc_lin.len in
              ev := (lo + n, 0, side, e) :: (lo, 1, side, e) :: !ev in
            List.iter (add 0) xl; List.iter (add 1) yl;
            let ev = List.sort (fun (c1, k1, _, _) (c2, k2, _, _) ->
                if c1 <> c2 then compare c1 c2 else compare k1 k2) !ev in
            let open_x = Array.init 4 (fun _ -> Array.make na 0) and open_y = Array.init 4 (fun _ -> Array.make nb 0) in
            let live_x = Array.make 4 0 and live_y = Array.make 4 0 in
            List.iter (fun (_, k, side, e) ->
              let c = cls e in
              if k = 0 then begin
                if side = 0 then (open_x.(c).(e.c_item) <- open_x.(c).(e.c_item) - 1; live_x.(c) <- live_x.(c) - 1)
                else (open_y.(c).(e.c_item) <- open_y.(c).(e.c_item) - 1; live_y.(c) <- live_y.(c) - 1)
              end else begin
                if side = 0 then begin
                  for cb = 0 to 3 do if live_y.(cb) > 0 && cls_ok c cb then
                    Array.iteri (fun j k -> if k > 0 then Bitmat.set res e.c_item j) open_y.(cb) done;
                  open_x.(c).(e.c_item) <- open_x.(c).(e.c_item) + 1; live_x.(c) <- live_x.(c) + 1
                end else begin
                  for ca = 0 to 3 do if live_x.(ca) > 0 && cls_ok ca c then
                    Array.iteri (fun i k -> if k > 0 then Bitmat.set res i e.c_item) open_x.(ca) done;
                  open_y.(c).(e.c_item) <- open_y.(c).(e.c_item) + 1; live_y.(c) <- live_y.(c) + 1
                end
              end) ev) sx;
      (* different signatures: the prover, once per distinct pair of spans whose item pairs
         are not all settled *)
      let distinct t =
        Hashtbl.fold (fun s l acc ->
          let d = Hashtbl.create 16 in
          List.iter (fun (e : centry) ->
            let key = (e.c_sp.Sysc_lin.lo, Option.get e.c_sp.Sysc_lin.len) in
            Hashtbl.replace d key (e :: Option.value ~default:[] (Hashtbl.find_opt d key))) l;
          (s, Hashtbl.fold (fun k es acc -> (k, es) :: acc) d []) :: acc) t [] in
      let dx = distinct sx and dy = distinct sy in
      List.iter (fun (s, xk) -> List.iter (fun (s', yk) -> if s <> s' then begin
        (* `separated` holds when y lies above x (`geq_by s x.hi s' y.lo`) or below it
           (`geq_by s' y.hi s x.lo`).  When the first form is `rising` (Sysc_lin), its answer
           at a constant settles every larger one: the least constant it proves, found by
           bisection, separates every pair whose y.lo - x.hi reaches it, with no call per
           pair (the same answer: `separated` is true as soon as one direction is).
           Likewise below, in x.lo - y.hi. *)
        let his = List.map (fun ((lo, n), _) -> lo + n) xk and los = List.map (fun ((lo, _), _) -> lo) xk in
        let his' = List.map (fun ((lo, n), _) -> lo + n) yk and los' = List.map (fun ((lo, _), _) -> lo) yk in
        let mn = List.fold_left min max_int and mx = List.fold_left max min_int in
        (* the least c in [a, b] with `prove c`, for a monotone `prove` (None: none) *)
        let least prove a b =
          if a > b || not (prove b) then None
          else begin
            let rec go a b = if a >= b then a else
              let m = a + (b - a) / 2 in if prove m then go a m else go (m + 1) b in
            Some (go a b)
          end in
        let above = if Sysc_lin.rising s s' then
            least (fun c -> Sysc_lin.geq_by s 0 s' c) (mn los' - mx his) (mx los' - mn his) else None in
        let below = if Sysc_lin.rising s' s then
            least (fun c -> Sysc_lin.geq_by s' 0 s c) (mn los - mx his') (mx los - mn his') else None in
        let settled lo n lo' n' =
          (match above with Some c -> lo' - (lo + n) >= c | None -> false)
          || (match below with Some c -> lo - (lo' + n') >= c | None -> false) in
        (* y sorted by its start: above a threshold, the pairs left for x are a prefix *)
        let yk = List.sort (fun ((a, _), _) ((b, _), _) -> compare a b) yk in
        List.iter (fun ((lo, n), xes) ->
          let rec walk = function
            | [] -> ()
            | ((lo', n'), yes) :: rest ->
                (match above, below with
                 | Some c, None when lo' - (lo + n) >= c -> ()    (* every later y too *)
                 | _ ->
                     if not (settled lo n lo' n') then begin
                       let open_pair = List.exists (fun x -> List.exists (fun y ->
                           not (Bitmat.get res x.c_item y.c_item) && eligible x y) yes) xes in
                       if open_pair && Sysc_lin.may_overlap { Sysc_lin.sig_ = s; lo; len = Some n } { Sysc_lin.sig_ = s'; lo = lo'; len = Some n' } then
                         List.iter (fun x -> List.iter (fun y -> if eligible x y then Bitmat.set res x.c_item y.c_item) yes) xes
                     end;
                     walk rest) in
          walk yk) xk
      end) dy) dx
    end) spaces;
  res

(* ---- the least start of a later conflicting item ----

   The late placement asks, for an item i, the least start of an item j > i with
   `conflict acc_i acc_j`.  `Late_index` holds the items already passed (each with its final
   start) and answers that question from the cases of `may_overlap` above: the least start
   among the symbolic spans of the space, among the same signature's intervals that meet the
   query's (a cell table for short intervals, a list for long ones), among another
   signature's negative lengths, and among another signature's distinct positive spans in
   increasing start, the prover asked until the first that is not proved apart.  A read
   meets only writes; a write meets every access (`conflict` without member blocks). *)
module IS = Set.Make (Int)
module SpanSet = Set.Make (struct type t = int * int * int let compare = compare end)

type lsig =
  { mutable s_min_nz : int                        (* any nonzero span *)
  ; mutable s_min_neg : int                       (* a negative literal length *)
  ; s_cells : (int, int) Hashtbl.t                (* short positive intervals: cell -> least start *)
  ; mutable s_long : (int * int * int) list       (* long positive intervals: lo, hi, start *)
  ; s_spans : (int * int, int) Hashtbl.t          (* distinct positive spans (lo, len) -> least start *)
  ; mutable s_order : SpanSet.t }                 (* the same, as (start, lo, len) *)

type lstore = { mutable l_min_any : int; mutable l_min_sym : int; l_sigs : (string, lsig) Hashtbl.t }

let late_cells = 4096

module Late_index = struct
  type t = (string, lstore * lstore) Hashtbl.t     (* per space: every access, the writes *)
  let create () : t = Hashtbl.create 8
  let store () = { l_min_any = max_int; l_min_sym = max_int; l_sigs = Hashtbl.create 8 }
  let add_to (st : lstore) (sp : Sysc_lin.span) (start : int) =
    match sp.Sysc_lin.len with
    | Some 0 -> ()
    | len ->
        st.l_min_any <- min st.l_min_any start;
        let s = match Hashtbl.find_opt st.l_sigs sp.Sysc_lin.sig_ with
          | Some s -> s
          | None ->
              let s = { s_min_nz = max_int; s_min_neg = max_int; s_cells = Hashtbl.create 64; s_long = []
                      ; s_spans = Hashtbl.create 16; s_order = SpanSet.empty } in
              Hashtbl.replace st.l_sigs sp.Sysc_lin.sig_ s; s in
        s.s_min_nz <- min s.s_min_nz start;
        (match len with
         | None -> st.l_min_sym <- min st.l_min_sym start
         | Some n when n < 0 -> s.s_min_neg <- min s.s_min_neg start
         | Some n ->
             let lo = sp.Sysc_lin.lo in
             if n <= late_cells then
               for c = lo to lo + n - 1 do
                 match Hashtbl.find_opt s.s_cells c with
                 | Some v when v <= start -> ()
                 | _ -> Hashtbl.replace s.s_cells c start
               done
             else s.s_long <- (lo, lo + n, start) :: s.s_long;
             (match Hashtbl.find_opt s.s_spans (lo, n) with
              | Some v when v <= start -> ()
              | old ->
                  (match old with Some v -> s.s_order <- SpanSet.remove (v, lo, n) s.s_order | None -> ());
                  Hashtbl.replace s.s_spans (lo, n) start;
                  s.s_order <- SpanSet.add (start, lo, n) s.s_order))
  let add (t : t) (acc : access list) (start : int) =
    List.iter (fun (a : access) ->
      let all, w = match Hashtbl.find_opt t a.space with
        | Some p -> p | None -> let p = (store (), store ()) in Hashtbl.replace t a.space p; p in
      add_to all a.sp start;
      if a.write then add_to w a.sp start) acc
  (* the least start of an access passed that `may_overlap` x and meets it (max_int: none) *)
  let query_one (t : t) (x : access) : int =
    match Hashtbl.find_opt t x.space, x.sp.Sysc_lin.len with
    | None, _ | _, Some 0 -> max_int
    | Some (all, w), len ->
        let st = if x.write then all else w in
        let best = ref st.l_min_sym in
        (match len with
         | None -> best := min !best st.l_min_any
         | Some n when n < 0 ->
             Hashtbl.iter (fun s' s -> if s' <> x.sp.Sysc_lin.sig_ then best := min !best s.s_min_nz) st.l_sigs
         | Some n ->
             let lo = x.sp.Sysc_lin.lo and hi = x.sp.Sysc_lin.lo + n in
             Hashtbl.iter (fun s' s ->
               if s' = x.sp.Sysc_lin.sig_ then begin
                 if n <= late_cells then
                   for c = lo to hi - 1 do
                     match Hashtbl.find_opt s.s_cells c with Some v -> best := min !best v | None -> ()
                   done
                 else Hashtbl.iter (fun c v -> if lo <= c && c < hi then best := min !best v) s.s_cells;
                 List.iter (fun (l, h, v) -> if l < hi && lo < h then best := min !best v) s.s_long
               end else begin
                 best := min !best s.s_min_neg;
                 if s.s_min_nz < !best then begin
                   let exception Found in
                   (try SpanSet.iter (fun (v, l, n') ->
                       if v >= !best then raise Found;
                       if Sysc_lin.may_overlap x.sp { Sysc_lin.sig_ = s'; lo = l; len = Some n' } then begin
                         best := v; raise Found
                       end) s.s_order
                    with Found -> ())
                 end
               end) st.l_sigs);
        !best
  let query (t : t) (acc : access list) : int =
    List.fold_left (fun m x -> min m (query_one t x)) max_int acc
end

(* `memory-tails`: the tail of one trip of a placed segment: its items' changes of live ancillas,
   a call that opens ancillas by its callee's tail (`call_events`) instead of its box. *)
let trip_tail (seg : placed list) : (int * int) list =
  tail_of_events (List.concat_map (fun x -> match x.p_item with
    | SCall pk when x.p_dl > 0 && x.p_dur > 0 -> call_events pk.pname x.p_t pk.pspan x.p_dl
    | SCall _ when x.p_dl < 0 && x.p_dur = 0 -> []
    | _ -> if x.p_dl <> 0 then [ (x.p_t, x.p_dl) ] else []) seg)

(* `memory-tails`: the tail of a scheduled unit, read from its listing: a request, a release and a
   factory's workspace at its time, a call as `call_events`, a loop of a literal count and period
   as its trips, a guard's body as taken.  None when a statement that holds ancillas has a time,
   a count or a span that is not a number, when a `case` arm holds ancillas, or when a loop's
   trips are too many to write out. *)
let unit_tail ctx (body : S.prog) : (int * int) list option =
  let exception Unknown in
  let sites (ss : S.site list) : int =
    List.fold_left (fun acc (s : S.site) -> match s.S.shi with
      | None -> acc + 1
      | Some h -> (match lit (fold (Sub (h, s.S.sidx))) with Some d -> acc + d + 1 | None -> raise Unknown)) 0 ss in
  let rec go acc : S.prog list -> (int * int) list = function
    | [] -> acc
    | S.Skip :: rest -> go acc rest
    | S.Seq (a, b) :: rest -> go acc (a :: b :: rest)
    | S.Op o :: rest ->
        let at () = match lit o.S.at with Some t -> t | None -> raise Unknown in
        let ev = match o.S.kind with
          | S.RequestAncilla n -> (match lit n with Some k -> [ (at (), k) ] | None -> raise Unknown)
          | S.ReleaseAncilla n -> (match lit n with Some k -> [ (at (), - k) ] | None -> raise Unknown)
          | S.RequestMagic _ -> let w = sites o.S.work in if w = 0 then [] else [ (at (), w) ]
          | _ -> [] in
        go (ev @ acc) rest
    | S.Call (name, _, at) :: rest ->
        let n = match Hashtbl.find_opt live_peaks name with Some (Some pk) -> pk | _ -> raise Unknown in
        if n = 0 then go acc rest else
        (match lit at, Option.bind (Hashtbl.find_opt ctx.spans name) lit with
         | Some t, Some span -> go (call_events name t span n @ acc) rest
         | _ -> raise Unknown)
    | S.ForRange (_, lo, hi, per, b) :: rest ->
        let one = go [] [ b ] in
        if one = [] then go acc rest else
        (match lit (fold (Sub (hi, lo))), lit per with
         | Some n, Some p when n >= 0 && n * List.length one <= 4096 ->
             go (List.concat (List.init n (fun j -> List.map (fun (t, d) -> (t + j * p, d)) one)) @ acc) rest
         | _ -> raise Unknown)
    | (S.Guard (_, b) | S.GuardNot (_, b)) :: rest -> go (go [] [ b ] @ acc) rest
    | S.Case (_, arms) :: rest ->
        if List.for_all (fun (_, b) -> go [] [ b ] = []) arms then go acc rest else raise Unknown in
  match go [] [ body ] with
  | ev -> Some (tail_of_events ev)
  | exception Unknown -> None

(* `reserve-maintenance`: the maintenance the VM charges the `patch` requests of a segment of
   [span] ns whose items start at the given times, as timed loads (start, duration, services, 0):
   a request's blocks of [block] qubits at [load] each, from the request to the first later
   release of its base (to [span] when there is none).  With whether a request's size is not a
   number (it is left out) and the blocks still held at [span]. *)
(* The times of the `patch` releases (or, [requests], requests) of each base among [xs], the base
   folded once, each list in the order of [xs] *)
let release_times ?(requests = false) (xs : (item * int) list) : (idx, int list) Hashtbl.t =
  let h = Hashtbl.create 16 in
  List.iter (fun (it, u) -> match it with
    | SOp (RelA (b, _, true), _) when not requests ->
        let k = fold b in Hashtbl.replace h k (u :: Option.value ~default:[] (Hashtbl.find_opt h k))
    | SOp (ReqA (b, _, true), _) when requests ->
        let k = fold b in Hashtbl.replace h k (u :: Option.value ~default:[] (Hashtbl.find_opt h k))
    | _ -> ()) (List.rev xs);
  h
let request_holds ~(block : int) ~(load : int array) (span : int) (xs : (item * int) list)
    : (int * int * int array * int) list * bool * int =
  let symbolic = ref false and open_blocks = ref 0 in
  (* each release's base folded once: the times of the releases of each base, in the order of
     [xs] (a scan of [xs] per request, folding at every comparison, was quadratic per segment) *)
  let releases = release_times xs in
  let held = List.filter_map (fun (it, t) -> match it with
    | SOp (ReqA (base, n, true), _) ->
        (match lit n with
         | Some k ->
             let blocks = (k + block - 1) / block in
             let until = match List.find_opt (fun u -> u >= t)
                                 (Option.value ~default:[] (Hashtbl.find_opt releases (fold base))) with
               | Some u -> u | None -> open_blocks := !open_blocks + blocks; span in
             if until > t then Some (t, until - t, Array.map (fun v -> v * blocks) load, 0) else None
         | None -> symbolic := true; None)
    | _ -> None) xs in
  (held, !symbolic, !open_blocks)

(* Do the superposed trips (starts 0, P, 2P, ...) fit every service and the budget? *)
let superposed ?(count : int option) (seg : placed list) (p : int) (span : int) : (int * int * int array * int) list =
  (* a trip's decoders from its windows (`fits_lead`), which may open before the trip; and no more
     trips than the loop has (its literal [count]), as the VM counts them.  One trip's peaks are
     read with [count] 1: trips one span apart overlap through their windows, and
     superposed they would make one cell decode's peak ten decoders (Gidney2025's `gLoop1`: its
     289 cell decodes 2,197 ns apart instead of 22) *)
  let lead = seg_lead seg in
  let trips = (span + lead + p - 1) / p + 1 in
  let trips = match count with Some c when c >= 1 -> min c trips | _ -> trips in
  (* `reserve-maintenance`: the maintenance of each patch the trip holds, while it holds it *)
  let patches = match !patch_maintenance with
    | None -> []
    | Some (block, load) ->
        let held, _, _ = request_holds ~block ~load span (List.map (fun x -> (x.p_item, x.p_t)) seg) in
        held in
  List.concat (List.init trips (fun k ->
    List.concat_map (fun x ->
      let l = if x.p_d.(2) > 0 then item_lead x.p_item else 0 in
      if l = 0 then [ (x.p_t + k * p, x.p_dur, x.p_d, x.p_dl) ]
      else
        let dec, rest = decoder_part x.p_d in
        [ (x.p_t - l + k * p, x.p_dur + l, dec, 0); (x.p_t + k * p, x.p_dur, rest, x.p_dl) ]) seg
    @ List.map (fun (t, dur, d, dl) -> (t + k * p, dur, d, dl)) patches))

(* One trip's peak of every service (the trips placed from 0, `superposed ~count:1 seg span span`). *)
let trip_peaks (one : (int * int * int array * int) list) : int array =
  Array.init M.n_services (fun i ->
    let ev = List.concat_map (fun (t, dur, d, _) ->
      if dur > 0 && d.(i) > 0 then [ (t, d.(i)); (t + dur, - d.(i)) ] else []) one in
    let ev = List.sort (fun (t, a) (u, b) -> if t <> u then compare t u else compare a b) ev in
    snd (List.fold_left (fun (l, m) (_, x) -> let l = l + x in (l, max m l)) (0, 0) ev))

let loads_fit (cap : int array) ~(budget : int option) (timed : (int * int * int array * int) list) : bool =
  let ok = ref true in
  for i = 0 to M.n_services - 1 do
    let ev = List.concat_map (fun (t, dur, d, _) ->
      if dur > 0 && d.(i) > 0 then [ (t, d.(i)); (t + dur, - d.(i)) ] else []) timed in
    (* ends before starts at one instant *)
    let ev = List.sort (fun (t, a) (u, b) -> if t <> u then compare t u else compare a b) ev in
    ignore (List.fold_left (fun l (_, x) -> let l = l + x in if l > cap.(i) then ok := false; l) 0 ev)
  done;
  (match budget with
   | None -> ()
   | Some b ->
       let ev = List.sort compare (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) timed) in
       ignore (List.fold_left (fun l (_, x) -> let l = l + x in if l > b then ok := false; l) 0 ev));
  !ok

(* Each unit's frame facts (set by the driver from P5's record extents): its invented syndrome
   and record frames lie above its `.qec` frames' extents (Sysc_alloc places the program's
   invented frames after the `.qec` extents, and every call passes a callee frames inside its
   caller's), so an invented band never meets a `.qec` band. *)
let frame_facts : (string, (string * string * idx) list) Hashtbl.t = Hashtbl.create 64

(* The frame facts of the unit being scheduled, as expressions: re-derived whenever more facts
   come into force (a loop's range, a pipelined trip's existence), since a monus in an extent,
   `78624 * (n - 1)`, is linear only once the facts show that it does not truncate. *)
let current_frames : (string * string * idx) list ref = ref []
let frames_now () : Sysc_lin.form list =
  List.map (fun (inv, qec, ext) ->
    Sysc_lin.fsub (Sysc_lin.form_of (Var inv)) (Sysc_lin.fadd (Sysc_lin.form_of (Var qec)) (Sysc_lin.form_of ext)))
    !current_frames
(* The loop indices in scope (the terms a quantified clause is instantiated at). *)
let binders_in_scope : idx list ref = ref []

(* facts, then the frame facts re-derived under them, then the unit's quantified clauses
   instantiated at the indices in scope *)
(* `reuse-instances` (off unless named): an instance of a quantified or conditional clause is
   derived once on the way in, in the outermost scope where its bounds and premise are proved; the
   scopes inside keep its facts (they are in force there) and do not derive it again under their
   richer facts.  Sound (each fact is the clause at a valid assignment); a form it would linearize
   further inside stays the outer one.  Pinnacle's pnReverseStep (74 clauses) derived every
   instance again at every nested scope: most of its 3 hours of P6. *)
let reuse_instances = ref false
let instantiated : (int * idx list, unit) Hashtbl.t = Hashtbl.create 64

let with_more_facts ?(frames = true) ?(terms = []) (ge : Sysc_lin.form list) (k : unit -> 'a) : 'a =
  let saved = !binders_in_scope and added = ref [] in
  binders_in_scope := terms @ saved;
  Fun.protect ~finally:(fun () ->
    binders_in_scope := saved; List.iter (Hashtbl.remove instantiated) !added) @@ fun () ->
  Sysc_lin.with_facts ~ge (fun () -> Sysc_lin.with_facts ~ge:(if frames then frames_now () else []) (fun () ->
    let qg, qn =
      if !Sysc_lin.quantified = [] then ([], [])
      else if !reuse_instances then
        Sysc_lin.instances ~seen:(Hashtbl.mem instantiated)
          ~note:(fun key -> if not (Hashtbl.mem instantiated key) then begin
                   Hashtbl.replace instantiated key (); added := key :: !added end)
          !binders_in_scope
      else Sysc_lin.instances !binders_in_scope in
    Sysc_lin.with_facts ~ge:qg ~ne:qn k))

(* What the pipeliner found: the pitch, whether no two trips conflict at any distance, and the
   most trips whose peaks fit every service and the budget together (max_int: no bound). *)
type piped = { pitch : int; free : bool; most : int }

(* The most items of a loop's body the pipeliner takes.  It compares the items of two trips pair by
   pair, so its work grows with the square of this number; a body above it keeps one trip after
   another.  Optimization `wide-loops` (off unless named) raises it from 256 to 1,024: the AND of
   Gidney2025's power product is 496 items (a magic state, three merges with their rounds and
   decodes, the corrections), and its trips, which wait 150 us each for a state of their own, ran
   one after another. *)
let wide_loops = ref false
let pipeline_items () = if !wide_loops then 1024 else 256

let pipeline ctx ~(budget : int option) (v : string) (lo : idx) (hi : idx) (seg : placed list) (span : int) : piped option =
  let arr = Array.of_list seg in
  let n = Array.length arr in
  let ptrace = match Sys.getenv_opt "SYSC_PIPE_TRACE" with
    | Some n -> List.mem !current_unit (String.split_on_char '+' n) | None -> false in
  if ptrace then Printf.eprintf "[pipe] %s: loop %s: %d items, span %d, dl %d\n%!" !current_unit v n span
      (List.fold_left (fun a x -> a + x.p_dl) 0 seg);
  if n = 0 || n > pipeline_items () || span <= 1
     || List.fold_left (fun a x -> a + x.p_dl) 0 seg <> 0 then None else begin
    (* trips compared in the offset w = v - lo >= 0: an address `c*(v - lo)` is a
       truncated subtraction, opaque to the linear forms until v is written lo + w *)
    let w = Var "rv_pipetrip" in
    let at d = [ (v, fold (Add (Add (lo, w), Lit d))) ] in
    (* the trips compared both exist: lo + w + d < hi (w, and a distance's fresh natural, are
       naturals), a fact for the disjointness prover *)
    let exists_at (d : idx) = [ Sysc_lin.fsub (Sysc_lin.below_form hi)
        (Sysc_lin.fadd (Sysc_lin.form_of (fold (Add (Add (lo, w), d)))) ([], 1)) ]
      @ Sysc_lin.choice_facts lo @ Sysc_lin.choice_facts hi in
    (* the base trip's accesses, taken under the facts of the comparison at hand *)
    let base_accs () = Array.map (fun x -> item_accesses ctx ~shift:(at 0) x.p_item) arr in
    let memo = Hashtbl.create 8 in
    (* In a family loop, a data access that moves with the binder is to the trip's member
       block (the only binder-dependent data a family loop body touches), and members are
       distinct blocks. *)
    let family = Hashtbl.mem Sysc_expand.family_binders v in
    let moved = if not family then [||] else
      Array.map (fun x ->
        let a0 = Array.of_list (item_accesses ctx ~shift:(at 0) x.p_item)
        and a1 = Array.of_list (item_accesses ctx ~shift:(at 1) x.p_item) in
        Array.mapi (fun p (y : access) -> y.space = "data" && p < Array.length a1 && a1.(p).sp <> y.sp) a0) arr in
    let member i p = family && i < Array.length moved && p < Array.length moved.(i) && moved.(i).(p) in
    (* Trips at every distance at once: the index advanced by 1 + e, e a fresh natural.  A
       pair of items proved apart there is apart at every literal distance d >= 1 (the
       instance e = d - 1, whose facts are an instance of these), so `need d` examines only
       the other pairs: one pass over all pairs instead of one per distance (a fused family
       loop of 200 items spent hours here, F56). *)
    let book0 x = x.p_dur = 0 && (match x.p_item with SCall _ | SLoop _ -> true | _ -> false) in
    (* A packed guard is the read of its selector and then its body (`selector_reads`): against
       an earlier trip it starts at its read.  Otherwise a guard that conflicts with the
       earlier trip's guard would follow it at the body's length, its read inside the earlier
       body: trips that overlap by one read, which the trip check then has to compare (F67). *)
    let from =
      let read, _ = selector_reads (Array.map (fun x -> if book0 x then None else Some x.p_item) arr) in
      Array.mapi (fun j y -> if read.(j) >= 0 then min y.p_t arr.(read.(j)).p_t else y.p_t) arr in
    let suspect : Bitmat.t Lazy.t = lazy (prof "pipeline all_free" @@ fun () ->
      with_more_facts ~terms:[ fold (Add (lo, w)); fold (Add (Add (lo, w), Add (Var "rv_pipedist", Lit 1))) ]
        (exists_at (Add (Var "rv_pipedist", Lit 1))) @@ fun () ->
      (let base_acc = prof "pipeline all_free base" base_accs in
       let at_any = [ (v, fold (Add (Add (lo, w), Add (Var "rv_pipedist", Lit 1)))) ] in
       let sh = prof "pipeline all_free shifted" (fun () -> Array.map (fun x -> item_accesses ctx ~shift:at_any x.p_item) arr) in
       (* every pair at once: `conflict ~member_a:(member i) ~member_b:(member j)` of the base
          trip's item i and the shifted trip's item j, a bookkeeping entry on either side
          meeting nothing (the hours of F56/F62 were these pairs, each access against each) *)
       let skip i = book0 arr.(i) in
       prof "pipeline all_free matrix" @@ fun () ->
       conflict_matrix ~member_a:member ~member_b:member ~skip_a:skip ~skip_b:skip base_acc sh)) in
    (* the least d*P over every conflicting pair at distance d *)
    let need d = match Hashtbl.find_opt memo d with
      | Some r -> r
      | None when !frames_only_loop || Sysc_expand.trips_independent v -> 0
      (* no pair that can meet at any distance overlaps in time: nothing to read (F56) *)
      | None when (let sus = Lazy.force suspect and n = Array.length arr in
                   let rec row i = i < n && (col i 0 || row (i + 1))
                   and col i j = j < n && ((Bitmat.get sus i j && arr.(i).p_end - from.(j) > 0) || col i (j + 1)) in
                   not (row 0)) ->
          Hashtbl.replace memo d 0; 0
      | None -> prof "pipeline need" @@ fun () ->
          with_more_facts ~terms:[ fold (Add (lo, w)); fold (Add (Add (lo, w), Lit d)) ] (exists_at (Lit d)) @@ fun () ->
          (* each item's accesses at the base trip and at trip + d, read only for the items of a
             suspect pair (F56: reading every item at every distance was the cost) *)
          let base_c = Array.make (Array.length arr) None and sh_c = Array.make (Array.length arr) None in
          let lazy_get cache shift i = match cache.(i) with
            | Some a -> a
            | None -> let a = item_accesses ctx ~shift arr.(i).p_item in cache.(i) <- Some a; a in
          let base_acc = Array.init (Array.length arr) (fun i -> lazy (lazy_get base_c (at 0) i))
          and sh = Array.init (Array.length arr) (fun i -> lazy (lazy_get sh_c (at d) i)) in
          let m = ref 0 in
          (* a packed call's release entry (zero duration) only carries its live count; the
             call's own entry holds its accesses over the whole window *)
          let book x = x.p_dur = 0 && (match x.p_item with SCall _ | SLoop _ -> true | _ -> false) in
          (* a packed call's access p is used only within its port window; a packed guard's, with
             `guard-windows`, within its window *)
          let win x = match x.p_item with
            | SCall pk -> Hashtbl.find_opt windows pk.pname
            | SLoop lp -> lp.lwin
            | SOp _ -> None in
          (* pairs in decreasing order of the most they can need, x's end minus y's start (a
             windowed access ends no later and starts no earlier; a guard starts at its read,
             `from`), so that the first pairs that conflict settle m and the rest are skipped
             by the test below: the same m *)
          let visit (i : int) (j : int) = let x = arr.(i) and y = arr.(j) in
            if not (book x) && not (book y) && x.p_end - from.(j) > !m && Bitmat.get (Lazy.force suspect) i j then begin
              let wx = win x and wy = win y in
              if wx = None && wy = None then begin
                if conflict ~member_a:(member i) ~member_b:(member j) (Lazy.force base_acc.(i)) (Lazy.force sh.(j))
                then begin
                  m := x.p_end - from.(j);
                  if ptrace then begin
                    let show (a : access) = Printf.sprintf "%s%s[%s%+d, len %s]" (if a.write then "w " else "r ")
                        a.space a.sp.Sysc_lin.sig_ a.sp.Sysc_lin.lo
                        (match a.sp.Sysc_lin.len with Some n -> string_of_int n | None -> "?") in
                    let found = ref 0 in
                    List.iter (fun (a : access) -> List.iter (fun (b : access) ->
                      if !found < 3 && a.space = b.space && (a.write || b.write) && Sysc_lin.may_overlap a.sp b.sp then begin
                        incr found;
                        Printf.eprintf "[pipe] %s: loop %s d=%d: item %d vs %d: %s  ~  %s\n%!" !current_unit v d i j (show a) (show b)
                      end) (Lazy.force sh.(j))) (Lazy.force base_acc.(i))
                  end
                end
              end else begin
                (* windowed accesses: the pair's own window bounds first (cheap), the overlap
                   prover only for a pair that could raise m, and stop once m reaches the most
                   this pair of items can give, x's end less y's start (F62: a fan helper's
                   thousands of accesses, every pair through the prover, 1,450 s per loop) *)
                let cap = x.p_end - from.(j) in
                let exception Capped in
                (try
                  List.iteri (fun p (a : access) -> List.iteri (fun q (b : access) ->
                    if a.space = b.space && (a.write || b.write) then begin
                      let xe = match wx with
                        | Some w when p < Array.length w -> x.p_t + snd w.(p) | _ -> x.p_end in
                      (* a window that opens with its item opens where the item does: a guard at
                         its read (`from`) *)
                      let ys = match wy with
                        | Some w when q < Array.length w && fst w.(q) > 0 -> y.p_t + fst w.(q) | _ -> from.(j) in
                      if xe - ys > !m && not (member i p && member j q) && Sysc_lin.may_overlap a.sp b.sp then begin
                        m := xe - ys;
                        if ptrace then begin
                          let show (a : access) = Printf.sprintf "%s%s[%s%+d, len %s]" (if a.write then "w " else "r ")
                              a.space a.sp.Sysc_lin.sig_ a.sp.Sysc_lin.lo
                              (match a.sp.Sysc_lin.len with Some n -> string_of_int n | None -> "?") in
                          let kind it = match it with SCall pk -> "call " ^ pk.pname | SLoop _ -> "loop" | SOp _ -> "op" in
                          Printf.eprintf "[pipe] %s: loop %s d=%d: item %d vs %d (windowed, need %d): %s  ~  %s [%s, %d accesses, window %s; access %d]\n%!"
                            !current_unit v d i j !m (show a) (show b) (kind x.p_item)
                            (List.length (Lazy.force base_acc.(i)))
                            (match wx with Some w -> string_of_int (Array.length w) | None -> "none") p
                        end;
                        if !m >= cap then raise Capped
                      end
                    end) (Lazy.force sh.(j))) (Lazy.force base_acc.(i))
                with Capped -> ())
              end
            end in
          (* The pairs in decreasing order of x's end less y's start, read off the items sorted by
             end and by start through a heap of one entry per item (the list of every pair, sorted,
             was 56 n^2 bytes and its sorted copy as many again: IonQ's loop bodies of thousands of
             items).  A pair's need is at most its value, so m is the most of the needs in any
             order, and once the largest value left is at most m no pair can raise it. *)
          let n = Array.length arr in
          let by_end = Array.init n Fun.id and by_from = Array.init n Fun.id in
          Array.stable_sort (fun a b -> compare arr.(b).p_end arr.(a).p_end) by_end;
          Array.stable_sort (fun a b -> compare from.(a) from.(b)) by_from;
          let hv = Array.make (max n 1) 0 and hr = Array.make (max n 1) 0 and hk = Array.make (max n 1) 0 in
          let size = ref 0 in
          let swap a b =
            let t = hv.(a) in hv.(a) <- hv.(b); hv.(b) <- t;
            let t = hr.(a) in hr.(a) <- hr.(b); hr.(b) <- t;
            let t = hk.(a) in hk.(a) <- hk.(b); hk.(b) <- t in
          let push v r k =
            let c = ref !size in
            hv.(!c) <- v; hr.(!c) <- r; hk.(!c) <- k; incr size;
            while !c > 0 && hv.((!c - 1) / 2) < hv.(!c) do swap !c ((!c - 1) / 2); c := (!c - 1) / 2 done in
          let pop () =
            decr size; swap 0 !size;
            let c = ref 0 and go_on = ref true in
            while !go_on do
              let l = 2 * !c + 1 and r = 2 * !c + 2 in
              let big = ref !c in
              if l < !size && hv.(l) > hv.(!big) then big := l;
              if r < !size && hv.(r) > hv.(!big) then big := r;
              if !big = !c then go_on := false else (swap !c !big; c := !big)
            done in
          let value r k = arr.(by_end.(r)).p_end - from.(by_from.(k)) in
          for r = 0 to n - 1 do push (value r 0) r 0 done;
          while !size > 0 && hv.(0) > !m do
            let r = hr.(0) and k = hk.(0) in
            pop ();
            visit by_end.(r) by_from.(k);
            if k + 1 < n then push (value r (k + 1)) r (k + 1)
          done;
          Hashtbl.replace memo d !m; !m in
    let ceil_div a b = (a + b - 1) / b in
    (* Trips at every distance at once: the index advanced by 1 + e, e a fresh natural.  When
       no pair conflicts there, no distance does, and only the services bound the period. *)
    let all_free =
      !frames_only_loop || Sysc_expand.trips_independent v ||
      not (Bitmat.any (Lazy.force suspect)) in
    (* otherwise at most 64 distances are examined: a period is never below span/64 *)
    let reach = if n <= 4 then 4096 else 64 in
    (* at most 512 trips superposed when no distance conflicts (the superposition is checked
       copy by copy) *)
    (* at most 512 trips superposed, or up to 8192 / body-size for a tiny body (the
       superposition is checked copy by copy, so its cost is copies times operations) *)
    let cap = max 512 (min 8192 (8192 / max 1 n)) in
    (* `adaptive-pitch`: an `all_free` loop's copies are not superposed one by one (below), so
       its pitch has no copy cap *)
    let uncapped = !adaptive_pitch && all_free in
    let floor_p = if uncapped then 1
      else if all_free then max 1 (ceil_div span cap) else max 1 (ceil_div span reach) in
    let rec settle p =
      if all_free then p else
      let reach = ceil_div span p in
      let p' = List.fold_left (fun p d -> max p (ceil_div (need d) d)) p (List.init (max 0 (reach - 1)) (fun i -> i + 1)) in
      if p' = p then p else settle p' in
    let t_loop = Unix.gettimeofday () in
    let p = settle (max floor_p (if all_free then 1 else need 1)) in
    (* SYSC_PROFILE: a loop whose pitch search took over 10 s: its distances and suspect pairs *)
    (let dt = Unix.gettimeofday () -. t_loop in
     if dt > 10.0 && Sys.getenv_opt "SYSC_PROFILE" = Some "1" then begin
       let sus = if Lazy.is_val suspect then
           Bitmat.count (Lazy.force suspect) else -1 in
       Printf.eprintf "[sysc]     pipeline %s: %d items, span %d, pitch %d, %d distances examined, %d suspect pairs, %.1f s
%!"
         v n span p (Hashtbl.length memo) sus dt
     end);
    let cap = capacity_of ctx.m in
    (* The VM admits a loop whose trips overlap by charging each of the ceil(S/P)
       overlapping trips its whole peak (services, private qubits) over the whole trip,
       whether or not the uses meet in time: the period also keeps that product within
       the machine and the budget. *)
    let one = superposed ~count:1 seg span span in
    let peaks = trip_peaks one in
    let trip_peak i = peaks.(i) in
    let live_peak = List.fold_left (fun (l, m) (_, x) -> let l = l + x in (l, max m l)) (0, 0)
        (List.sort compare (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) one)) |> snd in
    (* `memory-tails`: the trip's tail (not with `adaptive-pitch`, whose trips at once are k peaks) *)
    let tails = if !memory_tails && not !adaptive_pitch && live_peak > 0 then Some (trip_tail seg) else None in
    let tail_fits p = match tails, budget with
      | Some steps, Some b -> tail_sum steps span p <= b
      | _ -> true in
    let most = List.fold_left min max_int
        ((match budget, tails with Some b, None when live_peak > 0 -> [ b / live_peak ] | _ -> [])
         @ List.filter_map (fun i -> let pk = trip_peak i in
             if pk > 0 && cap.(i) < max_int then Some (cap.(i) / pk) else None) (List.init M.n_services Fun.id)) in
    (* `actual-services` changes only what a call is charged (its callee's use, not its
       contract); overlapping trips are charged ceil(S/P) peaks in either mode *)
    (* `adaptive-pitch=K` bounds the trips in flight too: P >= ceil(S/K) (max_int without K) *)
    let most_k = min most !adaptive_cap in
    (* the VM's trip is as wide as from its earliest decode window (`fits_lead`), and it charges
       min(count, ceil(S/P)) trips: a loop of no more trips than fit at once needs no wider pitch *)
    let wide = span + seg_lead seg in
    let count = lit (count_bound lo hi) in
    let p = if most_k = max_int then p
      else match count with
        | Some c when c <= most_k -> p
        | _ -> max p (ceil_div wide (max 1 most_k)) in
    let step = max 1 (span / 64) in
    (* no more trips than fit at once: at any pitch the superposed load is at most the trips in
       flight times one trip's peak, within every service (and the budget when it is in `most`),
       so the copies need not be superposed (up to 513 copies of the whole trip at the least
       pitch: hours for GE2021) *)
    let all_fit = match count with Some c -> c <= most_k | None -> false in
    let fits_at p = prof "pipeline fits" (fun () ->
      (* with a tail the ancillas in flight are bounded by its sum, as the VM charges them; the
         superposed copies count a call as a box at its peak *)
      tail_fits p && (all_fit || loads_fit cap ~budget:(if tails = None then budget else None) (superposed ?count seg p span))) in
    (* the least fitting period: coarse steps, then a bisection between the last period that
       did not fit and the first that did (more overlap only adds load) *)
    let rec bisect lo hi = if hi - lo <= 1 then hi
      else let mid = settle ((lo + hi) / 2) in
        if mid >= hi then hi else if fits_at mid then bisect lo mid else bisect mid hi in
    (* past the trip's whole width no two trips overlap; at that width itself only when the trip
       reaches back (a decode window): a plain loop at the period S would be charged two trips *)
    let beyond p = p > wide || (p = wide && wide = span) in
    let rec fit prev p = if beyond p then None
      else if fits_at p then Some (match prev with Some q -> bisect q p | None -> p)
      else fit (Some p) (settle (p + step)) in
    let found =
      if uncapped then
        (* trips with no conflicts at period P overlap at most ceil(S/P) at any instant, each
           within its peak, and P >= ceil(S/most) keeps that product within every service and
           the budget: the superposed load fits without a copy-by-copy walk *)
        (if beyond p then None else Some p)
      else fit None p in
    if ptrace then Printf.eprintf "[pipe] %s: loop %s: period %s (free %b, most %d)\n%!" !current_unit v
        (match found with Some p -> string_of_int p | None -> "none") all_free most;
    Option.map (fun p -> { pitch = p; free = all_free; most }) found
  end


(* `derive-contracts`: a placed segment with every call and packed loop at its printed peaks. *)
let printed_seg (seg : placed list) : placed list =
  List.map (fun x -> if x.p_dur = 0 then x else { x with p_d = item_printed x.p_item x.p_d }) seg
(* `derive-contracts`: one trip's peaks with every call and packed loop at its printed peaks.
   The maintenance of the patches a trip holds is not in them (`reserve-maintenance` adds it in
   `superposed` for the scheduler's own check): a printed contract adds the load of the most
   patch blocks the unit holds, once (Sysc, C1 `services`). *)
let printed_trip (seg : placed list) (s : int) : int array =
  let saved = !patch_maintenance in
  patch_maintenance := None;
  Fun.protect ~finally:(fun () -> patch_maintenance := saved)
    (fun () -> trip_peaks (superposed ~count:1 (printed_seg seg) s s))
(* The most patch qubits one trip holds at once. *)
let seg_patch_peak (seg : placed list) : int option =
  Option.map fst (patch_sweep (List.map (fun x -> (x.p_item, x.p_t, x.p_dur)) seg))

let rec schedule ctx ~(budget : int option) ~(live0 : int option) (base : idx) (p : prog)
    : S.prog * idx * int option =
  let out = ref [] and base = ref base and (seg : item list ref) = ref [] and live = ref live0 in
  (* The live count is unknown while a request of symbolic size is outstanding.  `shadow`
     counts the literal requests and releases throughout, so when every symbolic request
     has been released (the same number of symbolic releases) the count is known again. *)
  let shadow = ref live0 and sym_open = ref 0 and restore = ref false in
  let request_sym ?(what = "") ?size () =
    if what <> "" && Sys.getenv_opt "SYSC_PEAK_TRACE" <> None then
      Printf.eprintf "[peak] %s: a request of symbolic size %s\n%!" !current_unit what;
    match (match size with Some n when !bounded_peaks -> sym_term n | _ -> None) with
    | Some t -> unit_sym_sizes := t :: !unit_sym_sizes
    | None -> incr sym_open; live := None in
  (* under `bounded-peaks` a symbolic release keeps the literal count: an upper bound *)
  let release_sym () =
    if !bounded_peaks && !sym_open = 0 then ()
    else if !sym_open > 0 then (decr sym_open; if !sym_open = 0 then restore := true)
    else (live := None; shadow := None) in
  (* `derive-contracts`: the patch qubits this scope holds now *)
  let patch = ref (Some 0) in
  (* `reserve-maintenance`: the `patch` blocks this scope holds when a segment starts (None once
     a patch's size is not a number) *)
  let held_patches = ref (Some 0) in
  (* `derive-contracts`: a count that is 0 at every called instance *)
  let never (count : idx) = !derive_contracts && Sysc_box.upper (loop_env ()) (fold count) = Some 0 in
  (* `derive-contracts` (C1.4): a loop as the VM charges it: [k] trips in flight and never more
     than the loop runs at a called instance, each at one trip's printed peaks [d] and its
     patch qubits [pt] *)
  let printed_trips ~(count : idx) (k : int) (d : int array) (pt : int option) =
    if !derive_contracts then begin
      let k = match Sysc_box.upper (loop_env ()) (fold count) with Some c -> min k c | None -> k in
      raise_printed (Array.map (fun x -> k * x) d);
      note_patch (match !patch, pt with Some l, Some x -> Some (l + k * x) | _ -> None)
    end in
  let barriers = ref 0 and segments = ref [] in
  let flush () = prof "segment placement" @@ fun () ->
    let ops = List.rev !seg in
    let ops = if !yield_decodes then yield ctx ops else ops in
    seg := [];
    if ops <> [] then begin
      reset_segment ();
      live_events := [];
      live_profile := IM.empty;
      (* Route validity (F5).  The VM drops a route when an operation that opens,
         routes or releases one of its qubits starts, and a gate needs a route that
         covers it, completed and not dropped, when it starts.  Operations are placed in
         program order but may start earlier in time than earlier-placed ones, so the
         shadow of every route of the segment is kept, dead or alive: each route records
         its qubits once (per space and signature), a gate licensed by route r raises
         r's last gate end, and an invalidating operation (route, request, release,
         magic) starts no earlier than the last gate end of every route it may touch -
         by offset within its signature, and conservatively across signatures, as the
         qubit dependences are.  A gate costs O(1) whatever its route's size. *)
      let route_of : (string, int) Hashtbl.t = Hashtbl.create 64 in      (* live licensing *)
      let route_cells : (string * string, (int, int list) Hashtbl.t) Hashtbl.t = Hashtbl.create 8 in
      let route_sigs : (int, (string * string) list) Hashtbl.t = Hashtbl.create 16 in
      let route_last : (int, int) Hashtbl.t = Hashtbl.create 16 in
      let sig_last : (string * string, int) Hashtbl.t = Hashtbl.create 8 in
      let space_top : (string, (string * int) list) Hashtbl.t = Hashtbl.create 4 in
      let next_route = ref 0 in
      (* per (space, signature): the extent of its routed cells (unbounded when symbolic) *)
      let route_ext : (string * string, int * int * bool) Hashtbl.t = Hashtbl.create 8 in
      let register r (acc : access list) =
        List.iter (fun (x : access) ->
          let key = (x.space, x.sp.Sysc_lin.sig_) in
          let lo, hi, unb = Option.value ~default:(max_int, min_int, false) (Hashtbl.find_opt route_ext key) in
          Hashtbl.replace route_ext key (match x.sp.Sysc_lin.len with
            | Some n -> (min lo x.sp.Sysc_lin.lo, max hi (x.sp.Sysc_lin.lo + n), unb)
            | None -> (lo, hi, true));
          let cells = match Hashtbl.find_opt route_cells key with
            | Some c -> c | None -> let c = Hashtbl.create 16 in Hashtbl.replace route_cells key c; c in
          (match x.sp.Sysc_lin.len with
           | Some n when n <= 4096 ->
               for o = x.sp.Sysc_lin.lo to x.sp.Sysc_lin.lo + n - 1 do
                 Hashtbl.replace cells o (r :: Option.value ~default:[] (Hashtbl.find_opt cells o))
               done
           | _ -> Hashtbl.replace cells min_int (r :: Option.value ~default:[] (Hashtbl.find_opt cells min_int)));
          let sigs = Option.value ~default:[] (Hashtbl.find_opt route_sigs r) in
          if not (List.mem key sigs) then Hashtbl.replace route_sigs r (key :: sigs)) acc in
      let credit r fin =
        if fin > Option.value ~default:0 (Hashtbl.find_opt route_last r) then begin
          Hashtbl.replace route_last r fin;
          List.iter (fun ((space, sg) as key) ->
            if fin > Option.value ~default:0 (Hashtbl.find_opt sig_last key) then begin
              Hashtbl.replace sig_last key fin;
              Hashtbl.replace space_top space
                (bump (Option.value ~default:[] (Hashtbl.find_opt space_top space)) sg fin)
            end) (Option.value ~default:[] (Hashtbl.find_opt route_sigs r))
        end in
      (* the latest end of a gate licensed by a route this access may touch *)
      let route_bound (x : access) =
        let space = x.space and sg = x.sp.Sysc_lin.sig_ in
        (* with facts, a signature whose routed cells are provably apart from the access is
           skipped; otherwise every other signature of the space counts *)
        let other = match x.sp.Sysc_lin.len with
          | Some n when n > 0 && (Sysc_lin.has_facts () || Sysc_lin.has_apart ()) ->
              let alo = x.sp.Sysc_lin.lo in
              Hashtbl.fold (fun (sp', sg') (lo', hi', unb) m ->
                if sp' <> space || sg' = sg then m else
                let e = Option.value ~default:0 (Hashtbl.find_opt sig_last (sp', sg')) in
                if e <= m then m
                else if not unb && lo' < hi'
                        && (Sysc_lin.declared_apart sg alo (alo + n) sg' lo' hi'
                            || Sysc_lin.separated sg alo (alo + n) sg' lo' hi') then m
                else e) route_ext 0
          | _ -> other_max (Option.value ~default:[] (Hashtbl.find_opt space_top space)) sg in
        let whole = Option.value ~default:0 (Hashtbl.find_opt sig_last (space, sg)) in
        let same = match Hashtbl.find_opt route_cells (space, sg) with
          | None -> 0
          | Some cells ->
              match x.sp.Sysc_lin.len with
              | Some n when n <= 4096 ->
                  let m = ref 0 in
                  let look o = List.iter (fun r ->
                    m := max !m (Option.value ~default:0 (Hashtbl.find_opt route_last r)))
                    (Option.value ~default:[] (Hashtbl.find_opt cells o)) in
                  for o = x.sp.Sysc_lin.lo to x.sp.Sysc_lin.lo + n - 1 do look o done;
                  look min_int; !m
              | _ -> whole in
        max other same in
      let finish = ref 0 in
      let l0 = !live in
      let timed = ref [] in
      let infos = ref [] in                  (* item, start, duration, route, services, live *)
      let held_at : (idx, int array) Hashtbl.t = Hashtbl.create 8 in
      (* `patch-loads`: the blocks held when the segment starts, as C6 counts them *)
      let carried = ref (match !held_patches, !patch_maintenance with
        | Some h, Some _ when !patch_loads -> h
        | _ -> 0) in
      (match !patch_maintenance with
       | Some (_, load) when !carried > 0 -> open_load (Array.map (fun v -> v * !carried) load) 0 1
       | _ -> ());
      let place_op (o, f) =
        let dur = match lit f.dur with Some d -> d | None -> assert false in
        let acc = accesses ctx o in
        (* the route that licenses a gate; an invalidating operation's route bound *)
        let license = match o with
          | G2 (_, a, b) ->
              (match Hashtbl.find_opt route_of (Sysc_syscall.qubit_key a),
                     Hashtbl.find_opt route_of (Sysc_syscall.qubit_key b) with
               | Some r, Some r' when r = r' -> Some r
               | _ -> None)
          | _ -> None in
        let invalidates = match o with Route _ | ReqA _ | RelA _ | Magic _ -> true | _ -> false in
        let earliest = List.fold_left (fun r a -> max r (ready a)) 0 acc in
        let earliest = if invalidates then List.fold_left (fun r a -> max r (route_bound a)) earliest acc
                       else earliest in
        (* `stream-records`: a band's rounds can run faster than the code's round its window is read at (a cat
           at its own pitch), so the rounds do not place the decode past its window, which the VM asks of a frame *)
        let earliest = if !stream_records then max earliest (item_lead (SOp (o, f))) else earliest in
        (match o with
         | Route qs ->
             let r = !next_route in
             incr next_route;
             register r acc;
             List.iter (fun q -> Hashtbl.replace route_of (Sysc_syscall.qubit_key q) r) qs
         | _ -> ());
        let d = match f.demand with Some d -> d | None -> assert false in
        (* `factory-supply`: one factory slot over [t, t + output_period), which the unit's span holds;
           the output is held for `dur` only *)
        let slot = match o with Magic (k, _, _) -> M.slot_ns ctx.m k | _ -> None in
        let d = if slot = None then d else (let s = Array.copy d in s.(1) <- 1; s) in
        let hold = dur in
        let dur = match slot with Some p -> max p dur | None -> dur in
        let grow = match o with
          | ReqA (_, n, p) -> request_live n p | Magic (_, _, work) -> Some (List.length work) | _ -> Some 0 in
        (* The unit's live-ancilla budget, when one is known. *)
        let held_load = match o, !patch_maintenance with
          | ReqA (_, n, true), Some (block, load) when !patch_loads ->
              Option.map (fun k -> Array.map (fun v -> v * ((k + block - 1) / block)) load) (lit n)
          | _ -> None in
        let earliest = match held_load with
          | Some l -> place_holding ctx d l earliest dur
          | None -> earliest in
        let t = match budget, !live, grow with
          | Some b, Some l0, Some n when n > 0 ->
              if l0 + n > b then
                refuse "a request of %d ancillas exceeds the live-qubit budget %d (%d already live)" n b l0;
              let rec go t =
                let t = place_probe ctx d t dur in
                if live_fits b l0 t n then t
                else match List.filter (fun (u, dl) -> u > t && dl < 0) !live_events with
                  | [] -> refuse "no schedule keeps the live-qubit budget %d" b
                  | l -> go (List.fold_left (fun m (u, _) -> min m u) max_int l) in
              let t = go earliest in
              commit d t dur; t
          | _ -> place_lead ctx d earliest dur (lead_of f) in
        (match o, !patch_maintenance with
         | ReqA (b, _, true), Some _ when !patch_loads ->
             Option.iter (fun l -> open_load l t 1; Hashtbl.replace held_at (fold b) l) held_load
         | RelA (b, n, true), Some _ when !patch_loads ->
             (match Hashtbl.find_opt held_at (fold b) with
              | Some l -> open_load l t (-1); Hashtbl.remove held_at (fold b)
              | None ->
                  (* a block of the segment's start: its load from here on *)
                  (match lit n, !patch_maintenance with
                   | Some k, Some (block, load) when !carried > 0 ->
                       let blocks = min !carried ((k + block - 1) / block) in
                       open_load (Array.map (fun v -> v * blocks) load) t (-1);
                       carried := !carried - blocks
                   | _ -> ()))
         | _ -> ());
        (match o, grow with
         | (ReqA _ | Magic _), Some n when n > 0 -> note_live t n
         | RelA (_, n, p), _ -> (match request_live n p with
             | Some k -> note_live t (- k)
             | None -> release_sym ())
         | ReqA (_, n, _), None -> request_sym ~what:(pp n) ~size:n ()
         | _ -> ());
        List.iter (fun a -> record a (t + hold)) acc;
        (match license with Some r -> credit r (t + hold) | None -> ());
        let dl = (match o, grow with
          | (ReqA _ | Magic _), Some n -> n
          | RelA (_, n, p), _ -> (match request_live n p with Some k -> - k | None -> 0)
          | _ -> 0) in
        timed := (t, dur, d, dl) :: !timed;
        infos := (SOp (o, f), t, dur, (match o with Route _ -> Some (!next_route - 1) | _ -> None), d, dl) :: !infos;
        finish := max !finish (t + dur);
        (t, fun t -> emit o f (fold (Add (!base, Lit t)))) in
      (* A packed call: its footprint as writes over its window, its contract profile
         as demand, its private ancillas live over its window. *)
      let place_call (pk : packed) =
        if exact_peak_at ctx pk.pname pk.pargs = None then begin
          if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None && !unit_peak_exact then
            Printf.eprintf "[peak] %s: inexact at the packed call of %s\n%!" !current_unit pk.pname;
          unit_peak_exact := false end;
        let acc = pk.pacc and dur = pk.pspan and d = pk.pdemand and n = pk.pslots in
        (* `call-windows`: access p is used in [fst w.(p), snd w.(p)) of the call's span *)
        let win = if !call_windows then Hashtbl.find_opt windows pk.pname else None in
        let win = match win with Some w when Array.length w = List.length acc -> Some w | _ -> None in
        let opens p = match win with Some w -> fst w.(p) | None -> 0
        and closes p = match win with Some w -> snd w.(p) | None -> dur in
        let earliest = List.fold_left max 0 (List.mapi (fun p a -> max 0 (max (ready a) (route_bound a) - opens p)) acc) in
        let t = match budget, !live with
          | Some b, Some l0 when n > 0 ->
              if l0 + n > b then
                refuse "a call opening %d ancillas exceeds the live-qubit budget %d (%d already live)" n b l0;
              let rec go t =
                let t = place_probe ctx d t dur in
                if live_fits b l0 t n then t
                else match List.filter (fun (u, dl) -> u > t && dl < 0) !live_events with
                  | [] -> refuse "no schedule keeps the live-qubit budget %d" b
                  | l -> go (List.fold_left (fun m (u, _) -> min m u) max_int l) in
              let t = go earliest in
              commit d t dur; t
          | _ when n > 0 -> refuse "a packed call opening ancillas needs a live budget"
          | _ -> place ctx d earliest dur in
        if n > 0 then (note_live t n; note_live (t + dur) (- n));
        List.iteri (fun p a -> record a (t + closes p)) acc;
        timed := (if n > 0 then [ (t, dur, d, n); (t + dur, 0, M.zero_services (), - n) ]
                  else [ (t, dur, d, 0) ]) @ !timed;
        infos := (if n > 0 then [ (SCall pk, t + dur, 0, None, M.zero_services (), - n) ] else [])
                 @ ((SCall pk, t, dur, None, d, n) :: !infos);
        finish := max !finish (t + dur);
        (t, fun t -> S.Call (pk.pname, call_args ctx pk.pname pk.pargs, fold (Add (!base, Lit t)))) in
      (* A packed loop: as a packed call, its listing shifted to its start. *)
      let place_loop ?(after = 0) (lp : lpacked) =
        let acc = lp.lacc and dur = lp.lspan and d = lp.ldemand and n = lp.lslots in
        let earliest = List.fold_left (fun r a -> max (max r (ready a)) (route_bound a)) after acc in
        let t = match budget, !live with
          | Some b, Some l0 when n > 0 ->
              if l0 + n > b then
                refuse "a loop holding %d ancillas exceeds the live-qubit budget %d (%d already live)" n b l0;
              let rec go t =
                let t = probe_lead ctx d t dur lp.llead in
                if live_fits b l0 t n then t
                else match List.filter (fun (u, dl) -> u > t && dl < 0) !live_events with
                  | [] -> refuse "no schedule keeps the live-qubit budget %d" b
                  | l -> go (List.fold_left (fun m (u, _) -> min m u) max_int l) in
              let t = go earliest in
              commit_lead d t dur lp.llead 1; t
          | _ when n > 0 -> refuse "a packed loop holding ancillas needs a live budget"
          | _ -> place_lead ctx d earliest dur lp.llead in
        if n > 0 then (note_live t n; note_live (t + dur) (- n));
        List.iter (fun a -> record a (t + dur)) acc;
        timed := (if n > 0 then [ (t, dur, d, n); (t + dur, 0, M.zero_services (), - n) ]
                  else [ (t, dur, d, 0) ]) @ !timed;
        infos := (if n > 0 then [ (SLoop lp, t + dur, 0, None, M.zero_services (), - n) ] else [])
                 @ ((SLoop lp, t, dur, None, d, n) :: !infos);
        finish := max !finish (t + dur);
        (t, fun t ->
          let at = fold (Add (!base, Lit t)) in
          S.map_indices (fun e ->
            if occurs lp.lvar e then clean (subst_idx [ (lp.lvar, at) ] e) else e) lp.lprog) in
      let n_timed = ref 0 and n_infos = ref 0 in
      let tpos = ref [] and ipos = ref [] in
      let added before now = let rec go l k = if l == before then k else match l with
        | _ :: r -> go r (k + 1) | [] -> k in go now 0 in
      (* A packed guard starts no earlier than the read of its selector ends (`selector_reads`),
         and the late placement below keeps the read before it.  Without this the body started
         when the selector's cells were decoded, without the read's time, and the late placement
         moved the read to the segment's end (F67).  Reads of one selector do not wait for one
         another, so guards on one selector still run side by side. *)
      let op_arr = Array.of_list ops in
      let sel_read, sel_guard = selector_reads (Array.map Option.some op_arr) in
      let ends = Array.make (Array.length op_arr) 0 in
      let placed = prof "placement items" (fun () -> Array.mapi (fun j it ->
        let t0 = !timed and i0 = !infos in
        let (t, _) as r = match it with
          | SOp (o, f) -> place_op (o, f) | SCall pk -> place_call pk
          | SLoop lp -> place_loop ?after:(if sel_read.(j) >= 0 then Some ends.(sel_read.(j)) else None) lp in
        ends.(j) <- t + (match it with
          | SOp (_, f) -> (match lit f.dur with Some d -> d | None -> 0)
          | SCall pk -> pk.pspan | SLoop lp -> lp.lspan);
        n_timed := !n_timed + added t0 !timed; n_infos := !n_infos + added i0 !infos;
        tpos := (!n_timed - 1) :: !tpos; ipos := (!n_infos - 1) :: !ipos;
        r) op_arr) in
      let tpos = Array.of_list (List.rev !tpos) and ipos = Array.of_list (List.rev !ipos) in
      (* As late as possible (always on): a classical record operation (a parity or a decode)
         moves to the latest start that delays no later operation it depends with and keeps the
         segment's end and every service within the machine.  A read of records another unit
         or trip writes then waits where it is used, not at the segment's start, so a pipelined
         caller's port windows stay short. *)
      let items = Array.of_list ops in
      let start = Array.map fst placed in
      let n_items = Array.length items in
      let acc_of = Array.map (fun it -> lazy (item_accesses ctx it)) items in
      let dur_of = Array.map (function
        | SOp (_, f) -> (match lit f.dur with Some d -> d | None -> 0)
        | SCall pk -> pk.pspan | SLoop lp -> lp.lspan) items in
      let late = !late_items in
      (* moves keep the unit within its authored contract too; a routes entry of 0 means the
         machine sets no route limit *)
      let move_cap = match !unit_contract with
        | Some c when late ->
            Array.mapi (fun k m -> if k = 6 && c.(k) = 0 then m else min m c.(k)) (capacity_of ctx.m)
        | None when late && !unit_derived ->
            let seg = segment_peaks () in
            Array.mapi (fun k m -> min m (max unit_peaks.(k) seg.(k))) (capacity_of ctx.m)
        | _ -> capacity_of ctx.m in
      (* `late-prep`: the rounds that follow a preparation (`Sysc_expand.reencode`), on a block that
         is no data block *)
      let private_prep (lp : lpacked) =
        !late_prep
        && (match lp.lprog with
            | S.ForRange (v, _, _, _, _) -> String.starts_with ~prefix:Sysc_expand.reencode_binder v
            | _ -> false)
        && List.for_all (fun (a : access) -> a.space <> "data") lp.lacc in
      (* `late-requests`: a release of a request's workspace *)
      let workspace_release = lazy (
        let bases = Array.fold_left (fun acc it -> match it with
            | SOp (Magic (_, _, (QA e | QP e) :: _), _) -> fold e :: acc
            | _ -> acc) [] items in
        fun base -> !late_requests && List.mem (fold base) bases) in
      (* `spacelike-trips`: whether some item of the segment reads a record band *)
      let read_bands = lazy (
        let reads = Array.to_list (Array.map (fun a -> List.filter (fun (x : access) -> not x.write) (Lazy.force a)) acc_of) in
        let reads = List.concat reads in
        fun (b : band) ->
          let w = baccess true b in
          List.exists (fun (x : access) -> x.space = w.space && Sysc_lin.may_overlap x.sp w.sp) reads) in
      let round_unit n = Sysc_expand.is_round_helper n || Sysc_expand.is_window_unit n || Sysc_expand.is_lattice_unit n in
      let movable = function
        (* `call-windows`: an outcome another unit reads is published as soon as it is decoded *)
        | SOp (Parity (_, _, _, _, BS _, _), _) when !call_windows -> false
        (* `spacelike-trips`: in a trip, a parity whose record no item of the segment reads is the carry's frame
           condition for the next trip (the export copy): it is published as soon as it is computed, so the next
           trip may read it then, not at this trip's end *)
        | SOp (Parity (_, _, _, _, dst, _), _) when !spacelike_trips && is_spacelike_trip !current_unit
                                                    && not (Lazy.force read_bands dst) -> false
        | SOp ((Parity _ | Decode _), f) -> f.demand <> None && lit f.dur <> None
        | SOp (Meas _, _) when !early_readouts && not (round_unit !current_unit) -> false
        | SLoop lp when !early_readouts && not (round_unit !current_unit) && measures_only lp.lprog -> false
        | SOp ((Meas _ | Frame _ | G1 _), f) when late -> f.demand <> None && lit f.dur <> None
        | SOp (Magic _, f) when late && !late_requests -> f.demand <> None && lit f.dur <> None
        | SOp (RelA (base, _, _), _) when !prompt_releases && not (Lazy.force workspace_release base) -> false
        (* a later release would hold a patch past the load `patch-loads` gave back *)
        | SOp (RelA (_, _, true), _) when !patch_loads -> false
        | SOp ((ReqA (_, n, _) | RelA (_, n, _)), f) when late ->
            f.demand <> None && lit f.dur <> None && lit n <> None
        | SLoop lp when late -> lp.lslots = 0 || !late_holders || private_prep lp
        | SCall pk when late -> pk.pslots = 0 || !late_holders
        | _ -> false in
      (* the ancillas an item holds over its own window (a packed call or loop) *)
      let slots_of = function SCall pk -> pk.pslots | SLoop lp -> lp.lslots | SOp _ -> 0 in
      let demand_of = function
        | SOp (_, f) -> Option.get f.demand | SCall pk -> pk.pdemand | SLoop lp -> lp.ldemand in
      (* a request opens its ancillas where it starts, a release closes them *)
      let live_delta = function
        | SOp (ReqA (_, n, p), _) -> Option.value ~default:0 (request_live n p)
        | SOp (RelA (_, n, p), _) -> - (Option.value ~default:0 (request_live n p))
        | SOp (Magic (_, _, work), _) when !late_requests -> List.length work
        | _ -> 0 in
      let moved = ref false in
      let tarr = Array.of_list (List.rev !timed) and iarr = Array.of_list (List.rev !infos) in
      prof "placement late" (fun () ->
      (* the items after i with their final starts, indexed: the least start of one that
         conflicts with i, as the scan over every later item found it (`Late_index`) *)
      let passed = Late_index.create () in
      let first_movable = let rec go k = if k >= n_items || movable items.(k) then k else go (k + 1) in go 0 in
      (* the live events by position, and the positions of each (time, delta): a move shifts the
         first entry of the list that matches, the least position of its key (the list is
         rebuilt in its order after the loop) *)
      let lev = Array.of_list !live_events in
      let lev_at : (int * int, IS.t) Hashtbl.t Lazy.t = lazy (
        let h = Hashtbl.create (2 * Array.length lev + 1) in
        Array.iteri (fun p e -> Hashtbl.replace h e (IS.add p (Option.value ~default:IS.empty (Hashtbl.find_opt h e)))) lev;
        h) in
      let lev_moved = ref false in
      for i = n_items - 1 downto 0 do
        if movable items.(i) then begin
          let dur = dur_of.(i) and t = start.(i) in
          let n = slots_of items.(i) in
          let latest = ref (!finish - dur) in
          let used = ref false in
          prof "placement late scan" (fun () ->
            let s = Late_index.query passed (Lazy.force acc_of.(i)) in
            if s < max_int then used := true;
            if s < max_int && s - dur < !latest then latest := s - dur);
          (* an item that holds ancillas moves only toward a later item that uses it *)
          if n > 0 && not !used then latest := t;
          (* a guard's selector read ends by the guard's start (its final one: the guard is a
             later item) *)
          (if sel_guard.(i) >= 0 && start.(sel_guard.(i)) - dur < !latest then
             latest := start.(sel_guard.(i)) - dur);
          if !latest > t then begin
            let d = demand_of items.(i) and dl = live_delta items.(i) in
            (* a release held later keeps its ancillas live meanwhile, within the budget *)
            let live_ok t' =
              if n > 0 then (match budget, l0 with
                (* its ancillas at the new window, the old window given back *)
                | Some b, Some l ->
                    l + max_level_in (add_range !live_profile t (t + dur) (- n)) t' (t' + dur) + n <= b
                | _ -> true)
              else dl >= 0 || (match budget, l0 with
              | Some b, Some l -> l + max_level_in !live_profile t t' - dl <= b
              | _ -> true) in
            let lead = item_lead items.(i) in
            commit_lead d t dur lead (-1);
            let t' = match fits_lead move_cap d !latest dur lead with
              | None when live_ok !latest -> !latest | _ -> t in
            commit_lead d t' dur lead 1;
            if t' <> t then begin
              start.(i) <- t'; moved := true;
              (* the first entry matching (time, delta) moves; equal entries are interchangeable *)
              if dl <> 0 then begin
                (* -dl from t on, then +dl from t' > t on: the levels in [t, t') less dl, with
                   breakpoints at t and t' (the same map, touching only [t, t')) *)
                live_profile := add_range !live_profile t t' (- dl);
                let h = Lazy.force lev_at in
                match Hashtbl.find_opt h (t, dl) with
                | Some ps when not (IS.is_empty ps) ->
                    let p = IS.min_elt ps in
                    Hashtbl.replace h (t, dl) (IS.remove p ps);
                    Hashtbl.replace h (t', dl) (IS.add p (Option.value ~default:IS.empty (Hashtbl.find_opt h (t', dl))));
                    lev.(p) <- (t', dl); lev_moved := true
                | _ -> ()
              end;
              if n > 0 then begin
                (* the window of its own ancillas moves with it: both live events *)
                live_profile := add_range (add_range !live_profile t (t + dur) (- n)) t' (t' + dur) n;
                let h = Lazy.force lev_at in
                let shift key u' = match Hashtbl.find_opt h key with
                  | Some ps when not (IS.is_empty ps) ->
                      let p = IS.min_elt ps in
                      let key' = (u', snd key) in
                      Hashtbl.replace h key (IS.remove p ps);
                      Hashtbl.replace h key' (IS.add p (Option.value ~default:IS.empty (Hashtbl.find_opt h key')));
                      lev.(p) <- key'; lev_moved := true
                  | _ -> () in
                shift (t, n) t'; shift (t + dur, - n) (t' + dur)
              end;
              prof "placement late lists" @@ fun () ->
              (* the item's own entries (one each for a movable item; an item with ancillas of
                 its own has a second one, the end of their window), by position *)
              (let (u, du, dd, dl) = tarr.(tpos.(i)) in
               if u = t && dd == d then tarr.(tpos.(i)) <- (t', du, dd, dl));
              (if n > 0 && tpos.(i) > 0 then
                 let (u, du, dd, dl) = tarr.(tpos.(i) - 1) in
                 if u = t + dur && du = 0 && dl = - n then tarr.(tpos.(i) - 1) <- (t' + dur, du, dd, dl));
              let same it = match it, items.(i) with
                | SOp (_, f1), SOp (_, f2) -> f1 == f2
                | SLoop a, SLoop b -> a == b
                | SCall a, SCall b -> a == b
                | _ -> false in
              let main = if n > 0 then ipos.(i) - 1 else ipos.(i) in
              let (it, u, du, r, dd, dl) = iarr.(main) in
              if same it && u = t && du = dur then iarr.(main) <- (it, t', du, r, dd, dl);
              if n > 0 then begin
                let (it, u, du, r, dd, dl) = iarr.(ipos.(i)) in
                if same it && u = t + dur && du = 0 then iarr.(ipos.(i)) <- (it, t' + dur, du, r, dd, dl)
              end
            end
          end
        end;
        (* i at its final start, for the movable items before it *)
        if i > first_movable then prof "placement late index" (fun () ->
          Late_index.add passed (Lazy.force acc_of.(i)) start.(i))
      done;
      if !lev_moved then live_events := Array.to_list lev);
      timed := List.rev (Array.to_list tarr);
      infos := List.rev (Array.to_list iarr);
      ignore !moved;
      let placed = Array.to_list (Array.mapi (fun i (_, emit_at) -> emit_at start.(i)) placed) in
      Array.iteri (fun i v -> unit_peaks.(i) <- max unit_peaks.(i) v) (segment_peaks ());
      note_peak (Option.map (fun l -> l + IM.fold (fun _ v acc -> max acc v) !live_profile 0) l0);
      if !derive_contracts then begin
        (* the segment as placed, every call and packed loop at its printed peaks (C1.4) *)
        let pd (it, _, dur, _, d, _) = if dur = 0 then d else item_printed it d in
        let item_flag = !busy_flag in
        let sweep = if not (tracks_holds ()) then
            List.rev_map (fun ((_, t, dur, _, _, dl) as x) -> (t, dur, pd x, dl)) !infos
          else begin
            (* F82: each item's decoders from its window's start, and the holds placed before the
               segment under the windows that open before it *)
            let windowed = List.concat_map (fun ((it, t, dur, _, _, dl) as x) ->
                let d = pd x in
                let l = if d.(2) > 0 then item_lead it else 0 in
                if l = 0 then [ (t, dur, d, dl) ]
                else let dec, rest = decoder_part d in [ (t - l, dur + l, dec, 0); (t, dur, rest, dl) ]) !infos in
            let lead = List.fold_left (fun m ((it, t, _, _, _, _) as x) ->
                if (pd x).(2) > 0 then max m (item_lead it - t) else m) 0 !infos in
            let earlier = window_holds ~env:(loop_env ()) !base lead !holds in
            if earlier <> [] && Lazy.force f82_trace then
              Printf.eprintf "[f82] %s: a segment's windows open %d ns before it over %d holds\n%!"
                !current_unit lead (List.length earlier);
            List.map (fun (a, b, n) -> let d = M.zero_services () in d.(2) <- n; (a, b - a, d, 0)) earlier @ windowed
          end in
        segment_sweep := sweep;
        let printed_sweep = trip_peaks sweep in
        raise_printed printed_sweep;
        (* the reserved peaks stay at least the printed ones (a caller reserves a callee's) *)
        if tracks_holds () then unit_peaks.(2) <- max unit_peaks.(2) printed_sweep.(2);
        (* a top-level segment is logged below; a nested one marks its enclosing item *)
        if !win_depth = 1 then busy_flag := item_flag;
        let patch0 = !patch in
        (match !patch, patch_sweep (List.rev_map (fun (it, t, dur, _, _, _) -> (it, t, dur)) !infos) with
         | Some a, Some (pk, fin) -> note_patch (Some (a + pk)); patch := Some (a + fin)
         | _ -> note_patch None; patch := None);
        if !win_depth = 1 then begin
          (* the service window (C1.7): this segment's items that hold a service; a packed loop is a
             statement the VM may time by intervals, as a barrier is *)
          let lo = ref max_int and hi = ref 0 in
          List.iter (fun ((it, t, dur, _, _, _) as x) ->
            if dur > 0 && has_service (pd x) then (lo := min !lo t; hi := max !hi (t + dur));
            match it, lit !base with
            | SLoop _, Some b when dur > 0 ->
                first_block := Some (match !first_block with Some f -> min f (b + t) | None -> b + t)
            | _ -> ()) !infos;
          (* a maintained patch is charged to the unit while it is held, whether or not an
             operation holds a service then: from its request (the segment's start when it
             was held before) to its release (the segment's end when it is still held) *)
          let held = List.filter_map (fun (it, t, _, _, _, _) -> match it with
            | SOp (ReqA (_, _, true), _) -> Some (t, false)
            | SOp (RelA (_, _, true), _) -> Some (t, true)
            | _ -> None) !infos in
          if patch0 <> Some 0 || held <> [] then begin
            let from = if patch0 <> Some 0 then 0 else List.fold_left (fun m (t, _) -> min m t) max_int held in
            let until = if !patch <> Some 0
              then List.fold_left (fun m (_, t, dur, _, _, _) -> max m (t + dur)) 0 !infos
              else List.fold_left (fun m (t, released) -> if released then max m t else m) 0 held in
            if until > from then (lo := min !lo from; hi := max !hi until)
          end;
          if !lo < max_int then
            busy_log := (fold (Add (!base, Lit !lo)), fold (Add (!base, Lit !hi))) :: !busy_log
        end
      end;
      (* `reserve-maintenance`: the VM charges every live `patch` block its maintenance, so C6
         checks the segment with those loads: each request's blocks until its release, and the
         blocks held when the segment starts from its start, until the release of a base no
         request of the segment opened (to the segment's end for the rest) *)
      let held_loads = match !patch_maintenance with
        | None -> []
        | Some (block, load) ->
            let span = List.fold_left (fun m (_, t, dur, _, _, _) -> max m (t + dur)) 0 !infos in
            let xs = List.rev_map (fun (it, t, _, _, _, _) -> (it, t)) !infos in
            let own, symbolic, open_blocks = request_holds ~block ~load span xs in
            let timed t u b = if u > t && b > 0 then [ (t, u - t, Array.map (fun v -> v * b) load, 0) ] else [] in
            let requested = release_times ~requests:true xs in
            let opened base t =
              List.exists (fun u -> u <= t) (Option.value ~default:[] (Hashtbl.find_opt requested (fold base))) in
            let earlier = List.filter_map (fun (it, t) -> match it with
              | SOp (RelA (base, n, true), _) when not (opened base t) ->
                  Some (t, Option.map (fun k -> (k + block - 1) / block) (lit n))
              | _ -> None) xs in
            let early = List.concat_map (fun (t, b) -> match b with Some b -> timed 0 t b | None -> []) earlier in
            (match !held_patches with
             | Some held0 when not symbolic && List.for_all (fun (_, b) -> b <> None) earlier ->
                 let released = List.fold_left (fun a (_, b) -> a + Option.value ~default:0 b) 0 earlier in
                 let rest = max 0 (held0 - released) in
                 held_patches := Some (rest + open_blocks);
                 timed 0 span rest @ early @ own
             | _ -> held_patches := None; early @ own) in
      prof "c6_segment" (fun () -> c6_segment (check_capacity_of ctx.m)
        ~budget:(match budget, l0 with Some b, Some l -> Some (b, l) | _ -> None) (held_loads @ !timed));
      if !patch_loads && !derive_contracts then begin
        if !held_patches = None then patch_tight_ok := false;
        List.iter (fun (it, _, dur, _, _, _) -> match it with
          | SCall pk when dur > 0 ->
              if Option.join (Hashtbl.find_opt printed_patch_peaks pk.pname) <> Some 0
              && not (Hashtbl.mem patches_in_printed pk.pname) then patch_tight_ok := false
          | SLoop lp when dur > 0 -> if lp.lpatch <> Some 0 && not lp.lpatch_tight then patch_tight_ok := false
          | _ -> ()) !infos;
        let extras = List.filter_map (fun (it, t, dur, _, _, _) -> match it with
            | SCall pk when dur > 0 -> (match Hashtbl.find_opt patch_extra pk.pname with
                | Some e when Array.exists (( <> ) 0) e ->
                    let l = if e.(2) > 0 && tracks_holds () then item_lead it else 0 in Some (t - l, dur + l, e, 0)
                | _ -> None)
            | _ -> None) !infos in
        Array.iteri (fun i x -> patch_combined.(i) <- max patch_combined.(i) x)
          (trip_peaks (held_loads @ !segment_sweep @ extras))
      end;
      live := Option.map (fun l -> List.fold_left (fun a (_, d) -> a + d) l !live_events) !live;
      shadow := Option.map (fun l -> List.fold_left (fun a (_, d) -> a + d) l !live_events) !shadow;
      if !restore && !sym_open = 0 then (live := !shadow; restore := false);
      segments := List.rev_map (fun (it, t, dur, route, d, dl) ->
        let e = match route with
          | Some r -> max (t + dur) (Option.value ~default:0 (Hashtbl.find_opt route_last r))
          | None -> t + dur in
        if !win_depth = 1 then begin
          let acc = window_accesses ctx it in
          match it with
          | SCall pk when !call_windows && dur > 0
                          && (match Hashtbl.find_opt windows pk.pname with
                              | Some w -> Array.length w = List.length acc | None -> false) ->
              (* the callee's own windows: its contract exports when it uses each block *)
              let w = Hashtbl.find windows pk.pname in
              List.iteri (fun p a ->
                win_log := ([ a ], fold (Add (!base, Lit (t + fst w.(p)))), fold (Add (!base, Lit (t + snd w.(p))))) :: !win_log) acc
          | _ -> win_log := (acc, fold (Add (!base, Lit t)), fold (Add (!base, Lit e))) :: !win_log
        end;
        if !win_depth = !gwin_depth then begin
          let acc = window_accesses ctx it in
          match it with
          (* `spacelike-trips`: a trip called inside a presence loop or a guard logs its own windows, so the
             loop's window on the carry's records is the trip's (else the loop holds them over the whole trip) *)
          | SCall pk when !spacelike_trips && !call_windows && is_spacelike_trip pk.pname && dur > 0
                          && (match Hashtbl.find_opt windows pk.pname with
                              | Some w -> Array.length w = List.length acc | None -> false) ->
              let w = Hashtbl.find windows pk.pname in
              List.iteri (fun p a ->
                gwin_log := ([ a ], fold (Add (!base, Lit (t + fst w.(p)))), fold (Add (!base, Lit (t + snd w.(p))))) :: !gwin_log) acc
          (* its release entry (zero duration) carries only the live count, as the pipeliner reads it *)
          | SCall pk when !spacelike_trips && !call_windows && is_spacelike_trip pk.pname && dur = 0 -> ()
          | _ -> gwin_log := (acc, fold (Add (!base, Lit t)), fold (Add (!base, Lit e))) :: !gwin_log
        end;
        { p_item = it; p_t = t; p_dur = dur; p_end = e; p_d = d; p_dl = dl }) !infos :: !segments;
      out := List.rev_append placed !out;
      if tracks_holds () then
        List.iter (fun (it, t, dur, _, d, _) ->
          let p = (if dur = 0 then d else item_printed it d).(2) in
          if dur > 0 && p > 0 then begin
            let l = item_lead it in
            let from = if t >= l then fold (Add (!base, Lit (t - l))) else fold (Sub (!base, Lit (l - t))) in
            holds := { h_from = from; h_to = fold (Add (!base, Lit (t + dur))); h_dec = p } :: !holds
          end) !infos;
      base := fold (Add (!base, Lit !finish))
    end;
    stmt_decoders := 0 in
  let barrier ?(what = "") ?(ledger = false) ?(lead = 0) (prog, span) =
    let own = !stmt_decoders in
    flush (); incr barriers; out := prog :: !out;
    let start = !base in
    base := clean (Add (!base, span_bound span));
    (* `software-frames`: a loop, guard or dispatch whose body writes the ledger exports its guards' reads up to
       its end; what follows starts one ns later (`ledger_writers`, #34), and after a loop also its trips' lead
       (`ledger_lead`) *)
    if ledger && !software_frames then base := fold (Add (!base, Lit (1 + lead)));
    (* F82: the statement's decoders over its span (a loop records its own, `loop_at`) *)
    if tracks_holds () && own > 0 then holds := { h_from = start; h_to = !base; h_dec = own } :: !holds;
    if !derive_contracts && !win_depth = 1 then begin
      (match lit start, !first_block with
       | Some b, None -> first_block := Some b
       | Some b, Some f -> first_block := Some (min f b)
       | None, _ -> ());
      (* a statement run while a maintained patch is held is charged that patch's load *)
      if !busy_flag || !patch <> Some 0 then busy_log := (start, !base) :: !busy_log
    end;
    if !win_depth = 1 then begin
      match !win_item with
      | Some src ->
          (match summarize ctx.formals src with
           | Some fps ->
               let acc = List.map (fun f -> { space = f.fspace; sp = Sysc_lin.span_of f.fbase f.flen; write = f.fwrite }) fps in
               win_log := (acc, start, !base) :: !win_log
           | None -> win_ok := false)
      | None -> win_ok := false
    end;
    if !win_depth = !gwin_depth then begin
      match Option.bind !gwin_item (summarize ctx.formals) with
      | Some fps ->
          let acc = List.map (fun f -> { space = f.fspace; sp = Sysc_lin.span_of f.fbase f.flen; write = f.fwrite }) fps in
          gwin_log := (acc, start, !base) :: !gwin_log
      | None -> gwin_ok := false
    end in
  let inner_budget () = match budget, !live with Some b, Some l -> Some (b - l) | _ -> None in
  let nested ctx ~budget ~live0 base body =
    let saved = !live_offset in
    (match !live with Some l -> live_offset := saved + l | None -> unit_live_peak := None);
    let ptsaved = !patch_offset in
    if !derive_contracts then
      (match !patch with Some l -> patch_offset := ptsaved + l | None -> unit_patch_peak := None);
    let r = schedule ctx ~budget ~live0 base body in
    live_offset := saved; patch_offset := ptsaved; r in
  (* `independent-trips` (see `independent_trips`): the period and the total of a loop whose body
     is only barrier calls with trips proved disjoint, or None (the loop stays serial).  Called
     after the body was scheduled (`last_body` is the body's). *)
  let independent_loop v lo hi (body : prog) (trip : idx) (live_after : int option) : (idx * idx) option =
    (* `closed-spans`: a closed trip span is its value *)
    let trip = match closed_value trip with Some n -> Lit n | None -> trip in
    let trace m = if Sys.getenv_opt "SYSC_TRIPS_TRACE" <> None then
        Printf.eprintf "[independent] %s: loop %s < %s: %s\n%!" !current_unit v (pp (count_bound lo hi)) m in
    let no m = trace m; None in
    let calls = List.filter (fun p -> p <> Skip) (items body) in
    let calls = List.filter_map (function Call (name, args) -> Some (name, args) | _ -> None) calls
                |> fun cs -> if List.length cs = List.length (List.filter (fun p -> p <> Skip) (items body)) then cs else [] in
    let binders = List.map (fun (w, _, _) -> w) !enclosing_loops in
    let count = count_bound lo hi in
    let rec has_sum (e : idx) = match e with
      | Sum _ -> true
      | Lit _ | Var _ -> false
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> has_sum a || has_sum b
      | Arr (_, a) | TableMax (_, a) -> has_sum a
      | _ -> true in
    if calls = [] then None
    else if fst !last_body <> List.length calls || snd !last_body <> [] then no "the body is not only barrier calls"
    else if List.mem v (expr_vars lo @ expr_vars hi) then no "the bounds read the index"
    else if live_after <> Some 0 then no "the body changes the live count"
    else if List.mem v (expr_vars trip) || has_sum trip then no "the trip span reads the index or a sum"
    else if List.exists (fun w -> List.mem w (expr_vars trip @ expr_vars count)) binders then
      no "the trip span or count reads an enclosing index"
    else
    let cap = capacity_of ctx.m in
    let facts = List.map (fun (name, args) ->
        match Hashtbl.find_opt footprints name, Hashtbl.find_opt ctx.formals name,
              call_services name, private_bound ctx name args with
        | Some (Some fps), Some fs, Some d, Some s
          when List.length fs = List.length args && Array.for_all2 ( <= ) d cap ->
            Some (fps, List.combine fs args, d, s)
        | _ -> None) calls in
    if List.mem None facts then no (String.concat "; " (List.map (fun (name, args) ->
        Printf.sprintf "%s: footprint %s, formals %b, contract %s, private %s" name
          (match Hashtbl.find_opt footprints name with Some (Some _) -> "yes" | Some None -> "none" | None -> "absent")
          (match Hashtbl.find_opt ctx.formals name with Some fs -> List.length fs = List.length args | None -> false)
          (match Hashtbl.find_opt contract_services name with
           | Some d -> if Array.for_all2 ( <= ) d cap then "within" else
               "above machine (" ^ String.concat ", " (List.filter_map (fun i ->
                 if d.(i) > cap.(i) then Some (Printf.sprintf "%s %d > %d" M.service_names.(i) d.(i) cap.(i))
                 else None) (List.init M.n_services Fun.id)) ^ ")"
           | None -> "absent")
          (match private_bound ctx name args with Some s -> string_of_int s | None -> "none")) calls)) else
    let facts = List.filter_map Fun.id facts in
    let d = Array.init M.n_services (fun i -> List.fold_left (fun m (_, _, d, _) -> max m d.(i)) 0 facts) in
    let priv = List.fold_left (fun m (_, _, _, s) -> max m s) 0 facts in
    let room = inner_budget () in
    let k = List.fold_left min !trips_cap
        (List.filter_map (fun i -> if d.(i) > 0 && cap.(i) < max_int then Some (cap.(i) / d.(i)) else None)
           (List.init M.n_services Fun.id)
         @ (if priv = 0 then [] else [ (match room with Some r -> r / priv | None -> 0) ])) in
    if k < 2 then no (Printf.sprintf "at most %d trip at once (%s; private %d, room %s)" k
        (String.concat ", " (List.filter_map (fun i ->
           if d.(i) > 0 && cap.(i) < max_int then
             Some (Printf.sprintf "%s %d/%d" M.service_names.(i) cap.(i) d.(i)) else None)
           (List.init M.n_services Fun.id)))
        priv (match room with Some r -> string_of_int r | None -> "none")) else
    let n_entries = List.fold_left (fun a (fps, _, _, _) -> a + List.length fps) 0 facts in
    if n_entries > 512 then no (Printf.sprintf "%d footprint entries" n_entries) else
    (* the two trips, at the index advanced by 1 + e (e a fresh natural), both existing *)
    let w = Var "rv_pipetrip" and e = Var "rv_pipedist" in
    let dist = Add (e, Lit 1) in
    let at dd = [ (v, fold (Add (Add (lo, w), dd))) ] in
    let exists = [ Sysc_lin.fsub (Sysc_lin.below_form hi)
                     (Sysc_lin.fadd (Sysc_lin.form_of (fold (Add (Add (lo, w), dist)))) ([], 1)) ]
                 @ Sysc_lin.choice_facts lo @ Sysc_lin.choice_facts hi in
    let entries dd = List.concat_map (fun (fps, sub, _, _) ->
        let sub = List.map (fun (f, a) -> (f, fold (subst_idx dd a))) sub in
        let inst e = fold (subst_idx sub e) in
        List.map (fun f -> (f.fspace, f.fwrite, inst f.fbase, inst f.flen,
                            List.map (fun (h, l) -> (inst h, inst l)) f.fguard)) fps) facts in
    let t0 = Unix.gettimeofday () in
    let free = with_more_facts ~terms:[ fold (Add (lo, w)); fold (Add (Add (lo, w), dist)) ] exists @@ fun () ->
      Sysc_lin.with_fact_atoms @@ fun () ->
      let a = entries (at (Lit 0)) and b = entries (at dist) in
      let ge x y = Sysc_lin.provable_ge (Sysc_lin.fsub (Sysc_lin.form_of x) (Sysc_lin.form_of y)) in
      let apart_now (_, _, ba, la, _) (_, _, bb, lb, _) =
        lit la = Some 0 || lit lb = Some 0
        || (match lit la, lit lb with
            | Some x, Some y -> not (Sysc_lin.may_overlap (Sysc_lin.span_of ba (Lit x)) (Sysc_lin.span_of bb (Lit y)))
            | _ -> false)
        || ge bb (fold (Add (ba, la))) || ge ba (fold (Add (bb, lb))) in
      (* an entry's accesses happen only where its loops run: hi > lo for each of its guards, read
         as `loop_at` reads a loop's range (a presence `1 - (1 - x)` runs only when x >= 1, and
         `1 - (1 - (1 - y))` only when y = 0; otherwise hi does not truncate there) *)
      let guard_facts (h, l) =
        let below = Sysc_lin.fadd (Sysc_lin.fsub (Sysc_lin.below_form h) (Sysc_lin.form_of l)) ([], -1) in
        below :: (match fold l, fold h with
          | Lit 0, Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))) -> [ Sysc_lin.fneg (Sysc_lin.form_of y) ]
          | Lit 0, Sub (Lit 1, Sub (Lit 1, x)) -> [ Sysc_lin.fadd (Sysc_lin.form_of x) ([], -1) ]
          | _ -> []) in
      let apart ((_, _, _, _, gx) as x) ((_, _, _, _, gy) as y) =
        apart_now x y
        || ((gx <> [] || gy <> [])
            && Sysc_lin.with_facts ~ge:(List.concat_map guard_facts (gx @ gy))
                 (fun () -> apart_now x y)) in
      let conflicting ((sa, wa, _, _, _) as x) ((sb, wb, _, _, _) as y) =
        not (sa <> sb || not (wa || wb) || apart x y) in
      let report x y =
        trace (Printf.sprintf "not proved apart: %s [%s, +%s) and [%s, +%s)" (let (s, _, _, _, _) = x in s)
                 (pp (let (_, _, b, _, _) = x in b)) (pp (let (_, _, _, l, _) = x in l))
                 (pp (let (_, _, b, _, _) = y in b)) (pp (let (_, _, _, l, _) = y in l)));
        let pg g = String.concat ", " (List.map (fun (h, l) -> pp l ^ " < " ^ pp h) g) in
        trace (Printf.sprintf "  guards [%s] and [%s]" (pg (let (_, _, _, _, g) = x in g)) (pg (let (_, _, _, _, g) = y in g)));
        if Sys.getenv_opt "SYSC_TRIPS_TRACE" = Some "2" then begin
          let pf ((t, c) : Sysc_lin.form) =
            String.concat " + " (List.map (fun (a, k) -> Printf.sprintf "%d*%s" k a) t) ^ Printf.sprintf " + %d" c in
          let (_, _, ba, la, _) = x and (_, _, bb, lb, _) = y in
          Printf.eprintf "  goal1: %s >= 0\n  goal2: %s >= 0\n%!"
            (pf (Sysc_lin.fsub (Sysc_lin.form_of bb) (Sysc_lin.form_of (fold (Add (ba, la))))))
            (pf (Sysc_lin.fsub (Sysc_lin.form_of ba) (Sysc_lin.form_of (fold (Add (bb, lb))))));
          List.iter (fun f -> Printf.eprintf "  fact: %s >= 0\n" (pf f)) !Sysc_lin.facts_ge
        end in
      (* the same entry of the two trips first (a shared operand fails there at once), then
         every pair *)
      let diagonal = List.length a = List.length b
                     && List.for_all2 (fun x y -> not (conflicting x y) || (report x y; false)) a b in
      diagonal && List.for_all (fun x -> List.for_all (fun y ->
        not (conflicting x y) || (report x y; false)) b) a in
    trace (Printf.sprintf "independence %s (%d footprint entries, %.1f s)"
             (if free then "proved" else "not proved") n_entries (Unix.gettimeofday () -. t0));
    if not free then None else
    (* a literal bound of the count, when one exists *)
    let c = match lit count with Some c -> Some c | None -> Sysc_ir.upper count in
    let k, period = match c with
      | Some c when c <= k -> (c, Lit 0)
      | _ ->
          let x = fold (Sub (count, Lit k)) in
          (k, fold (Mul (Sub (x, Sub (x, Lit 1)), Div (Add (trip, Lit (k - 1)), Lit k)))) in
    if S.declared_step v period then no "the period would read as a declared step" else begin
      (* C6, closed form: k calls' contracts at once within every service, and k calls' private
         ancillas within the room the enclosing scopes leave *)
      Array.iteri (fun i x ->
        if x > 0 && cap.(i) < max_int && k * x > cap.(i) then
          refuse "C6: %s load %d of %d independent trips exceeds the machine's %d"
            M.service_names.(i) (k * x) k cap.(i)) d;
      (match room with
       | Some r when k * priv > r ->
           refuse "C6: %d private ancillas of %d independent trips exceed the room %d" (k * priv) k r
       | _ -> ());
      incr c6_checked;
      Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (k * x)) d;
      if priv > 0 then note_peak (Option.map (fun l -> l + k * priv) !live);
      (* k trips at once, each call at its printed peaks *)
      printed_trips ~count k
        (Array.init M.n_services (fun i -> List.fold_left (fun m (name, _) ->
           max m (printed_of name (Option.get (call_services name))).(i)) 0 calls))
        (List.fold_left (fun acc (name, _) ->
           match acc, Option.join (Hashtbl.find_opt printed_patch_peaks name) with
           | Some m, Some x -> Some (max m x) | _ -> None) (Some 0) calls);
      trace (Printf.sprintf "every %s, up to %d trips at once (contract %s, private %d, room %s)" (pp period) k
               (String.concat " " (Array.to_list (Array.mapi (fun i x -> Printf.sprintf "%s=%d/%d" M.service_names.(i) x cap.(i)) d)))
               priv (match room with Some r -> string_of_int r | None -> "none"));
      trip_conditions := Printf.sprintf "%s: the trips of the loop over `%s` (calls %s) touch disjoint cells at every distance, \
                                         proved by P6 (independent-trips); up to %d at once"
          !current_unit v (String.concat ", " (List.sort_uniq compare (List.map fst calls))) k :: !trip_conditions;
      let total = fold (Add (Mul (Sub (count, Lit 1), period), Mul (Sub (Lit 1, Sub (Lit 1, count)), trip))) in
      Some (period, total)
    end in
  (* A loop scheduled from `at`: its listing, its total span, and the live count its body
     leaves (relative to its entry). *)
  let loop_at_body ~(before : hold list) ~(trips : int option ref) ~(trip_span : idx option ref)
      (at : idx) v lo hi body : string * S.prog * idx * int option =
    (* in a unit with facts, the body also knows its binder's range: lo <= v < hi *)
    (* a presence loop (`for v < 1 - (1 - x)`) runs its body only when x >= 1; when x is
       itself `1 - y`, only when y = 0 *)
    let presence = match fold lo, fold hi with
      | Lit 0, Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, y))) -> [ Sysc_lin.fneg (Sysc_lin.form_of y) ]
      | Lit 0, Sub (Lit 1, Sub (Lit 1, x)) -> [ Sysc_lin.fadd (Sysc_lin.form_of x) ([], -1) ]
      | _ -> [] in
    let range = if not (Sysc_lin.has_facts ()) then [] else
      presence @
      [ Sysc_lin.fsub (Sysc_lin.form_of (Var v)) (Sysc_lin.form_of lo)
      ; Sysc_lin.fadd (Sysc_lin.fsub (Sysc_lin.below_form hi) (Sysc_lin.form_of (Var v))) ([], -1) ]
      @ Sysc_lin.choice_facts lo @ Sysc_lin.choice_facts hi in
    let saved_pipelined = !pipelined_inside and saved_plain = !pipelined_plain in
    pipelined_inside := []; pipelined_plain := [];
    let b, finish, live_after = with_enclosing v lo hi @@ fun () ->
      if range = [] then nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) at body
      else with_more_facts ~frames:false ~terms:[ Var v ] range (fun () ->
        nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) at body) in
    (* k trips of the segment in flight (the body was one segment, [s] its span) *)
    let loop_trips k (seg : placed list) (s : int) =
      if !derive_contracts then begin
        let d = printed_trip seg s in
        printed_trips ~count:(Sub (hi, lo)) k d (seg_patch_peak seg);
        if tracks_holds () then begin
          (* F82: k trips at once, and what was placed before the loop under their windows *)
          let k = match Sysc_box.upper (loop_env ()) (fold (Sub (hi, lo))) with Some c -> min k c | None -> k in
          trips := Some (k * d.(2));
          let prior = peak_of (window_holds ~env:(loop_env ()) at (seg_lead seg) before) in
          if prior > 0 && Lazy.force f82_trace then
            Printf.eprintf "[f82] %s: loop %s, %d trips of %d decoders, %d held before it under its windows\n%!"
              !current_unit v k d.(2) prior;
          if prior > 0 then begin
            let x = M.zero_services () in
            x.(2) <- k * d.(2) + prior;
            raise_printed x;
            unit_peaks.(2) <- max unit_peaks.(2) x.(2)
          end
        end
      end in
    let body_pipelined = !pipelined_inside and body_plain = !pipelined_plain in
    pipelined_inside := body_pipelined @ saved_pipelined;
    pipelined_plain := body_plain @ saved_plain;
    let span = relative_span finish at in
    trip_span := Some (span_bound span);
    let clocked = !trip_clocks && List.mem v (expr_vars (span_bound span))
                  && clockable v (span_bound span)
                  && not (List.mem v (expr_vars lo @ expr_vars hi))
                  && not (List.mem v body_pipelined) in
    let period_l = lazy (prof "period bound" (fun () -> Sysc_alloc.bound_over ~v ~lo ~hi (span_bound span))) in
    let inner_presence = !last_presence in
    let single = Sysc_ir.at_most_one lo hi in
    frames_only_loop := !frame_layers && only_frames body;
    (match Sys.getenv_opt "SYSC_PIPE_TRACE" with
     | Some n when List.mem !current_unit (String.split_on_char '+' n) ->
         Printf.eprintf "[pipe] %s: loop %s: body %d barriers, %d segments; clocked %b; period %s; inner presence %b\n%!"
           !current_unit v (fst !last_body) (List.length (snd !last_body)) clocked
           (match lit (Lazy.force period_l) with Some s -> string_of_int s | None -> "symbolic") (inner_presence <> None)
     | _ -> ());
    let piped = if (not !pipeline_loops && not (Hashtbl.mem Sysc_expand.decode_binders v))
                   || Hashtbl.mem Sysc_expand.seam_staggered v then None else begin
      match !last_body, (if clocked then None else lit (Lazy.force period_l)), inner_presence with
      | (0, [ seg ]), Some s, _ | (1, []), Some s, Some seg
        when not (List.mem v (expr_vars lo @ expr_vars hi)) && not single ->
          Option.map (fun p -> (p, s, seg)) (prof "pipeline" (fun () -> pipeline ctx ~budget:(inner_budget ()) v lo hi seg s))
      | _ -> None end in
    last_presence := (match !last_body with
      | (0, [ seg ]) when single -> Some seg
      | _ -> None);
    if piped <> None then begin
      pipelined_inside := expr_vars lo @ expr_vars hi @ !pipelined_inside;
      pipelined_plain := vars_outside_pow lo @ vars_outside_pow hi @ !pipelined_plain end;
    let indep = if !independent_trips && piped = None && not clocked && not single
      then independent_loop v lo hi body (span_bound span) live_after else None in
    match piped with
    | Some (pd, s, seg) when not (!adaptive_pitch && pd.free) ->
        if !adaptive_pitch && Sys.getenv_opt "SYSC_ADAPTIVE_TRACE" = Some "1" then
          Printf.eprintf "[adaptive] loop %s: trips conflict, P=%d kept\n%!" v pd.pitch;
        let p = pd.pitch in
        (* `memory-tails`: the trip's tail, as `pipeline` took it *)
        let tails = if !memory_tails && not !adaptive_pitch then Some (trip_tail seg) else None in
        (* the superposed trips, re-checked; their peaks are the unit's *)
        let count = lit (count_bound lo hi) in
        (* the unit's peaks as the VM charges the loop: ceil(S/P) trips at one trip's peak (S from
           the trip's earliest decode window), at most the loop's trips *)
        let overlap = (s + seg_lead seg + p - 1) / p in
        let overlap = match count with Some c when c >= 1 -> min c overlap | _ -> overlap in
        (* the superposed trips, copy by copy while that is cheap, else the closed form (overlap
           times one trip's peak, an upper bound of the superposed load), as for `adaptive-pitch` *)
        if (overlap + 1) * List.length seg <= 65536 then begin
          let sup = superposed ?count seg p s in
          c6_segment (check_capacity_of ctx.m)
            ~budget:(if tails = None then Option.map (fun b -> (b, 0)) (inner_budget ()) else None) sup;
          reset_segment ();
          List.iter (fun (t, dur, d, _) -> if dur > 0 then commit d t dur) sup;
          Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) (segment_peaks ());
          reset_segment ()
        end else begin
          let cap = check_capacity_of ctx.m in
          Array.iteri (fun i x ->
            if overlap * x > cap.(i) then begin
              let msg = Printf.sprintf "C6: %s load %d of %d overlapping trips exceeds the machine's %d"
                  M.service_names.(i) (overlap * x) overlap cap.(i) in
              last_over := Some (i, overlap * x - cap.(i), msg);
              refuse "%s" msg
            end) (trip_peaks (superposed ~count:1 seg s s));
          incr c6_checked
        end;
        Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (overlap * x))
          (trip_peaks (superposed ~count:1 seg s s));
        loop_trips overlap seg s;
        (* the overlapping trips' private ancillas, all held at once, as in the adaptive branch
           (F59): the body's own segment recorded one trip's, and a caller's packing room
           (`private_bound`) reads this peak *)
        (let live_peak = List.fold_left (fun (l, m) (_, x) -> let l = l + x in (l, max m l)) (0, 0)
             (List.sort compare (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None)
                (superposed ~count:1 seg s s))) |> snd in
         if live_peak > 0 then note_peak (Option.map (fun l -> l + (match tails with
           | Some steps -> tail_sum steps s p
           | None -> overlap * live_peak)) !live));
        let n = count_bound lo hi in
        let total = fold (Add (Mul (Sub (n, Lit 1), Lit p), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
        ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit p, b), total, live_after)
    | Some (pd, s, seg) ->
        (* `adaptive-pitch` on a loop whose trips conflict at no distance (see `adaptive_pitch`) *)
        let p = pd.pitch in
        let cap = check_capacity_of ctx.m and budget = inner_budget () in
        let one = superposed ~count:1 seg s s in
        let peaks = trip_peaks one in
        let live_peak = List.fold_left (fun (l, m) (_, x) -> let l = l + x in (l, max m l)) (0, 0)
            (List.sort compare (List.filter_map (fun (t, _, _, dl) -> if dl <> 0 then Some (t, dl) else None) one)) |> snd in
        let n = count_bound lo hi in
        (* k trips at once: C6 on k times one trip's profile (O(operations), no copies), and
           the unit's peaks and live count as the VM charges them *)
        let together k =
          c6_segment cap ~budget:(Option.map (fun b -> (b, 0)) budget)
            (List.map (fun (t, dur, d, dl) -> (t, dur, Array.map (fun x -> k * x) d, k * dl)) one);
          Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (k * x)) peaks;
          loop_trips k seg s;
          if live_peak > 0 then note_peak (Option.map (fun l -> l + k * live_peak) !live) in
        (* trips at pitch p, as the pipeliner placed them: copy by copy while that is cheap,
           else the closed form ceil(S/p) * peak (an upper bound of the superposed load) *)
        let at_pitch () =
          let overlap = (s + seg_lead seg + p - 1) / p in
          let count = lit (count_bound lo hi) in
          let overlap = match count with Some c when c >= 1 -> min c overlap | _ -> overlap in
          if (overlap + 1) * List.length seg <= 65536 then begin
            let sup = superposed ?count seg p s in
            c6_segment cap ~budget:(Option.map (fun b -> (b, 0)) budget) sup;
            reset_segment ();
            List.iter (fun (t, dur, d, _) -> if dur > 0 then commit d t dur) sup;
            Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) (segment_peaks ());
            reset_segment ()
          end else begin
            Array.iteri (fun i x ->
              if overlap * x > cap.(i) then begin
                let msg = Printf.sprintf "C6: %s load %d of %d overlapping trips exceeds the machine's %d"
                    M.service_names.(i) (overlap * x) overlap cap.(i) in
                last_over := Some (i, overlap * x - cap.(i), msg);
                refuse "%s" msg
              end) peaks;
            (match budget with
             | Some bd when overlap * live_peak > bd ->
                 refuse "C6: %d live ancillas of %d overlapping trips exceed the budget %d" (overlap * live_peak) overlap bd
             | _ -> ());
            incr c6_checked
          end;
          Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) (overlap * x)) peaks;
          loop_trips overlap seg s;
          (* the overlapping trips' private ancillas, all held at once (CHECK_T15 F2) *)
          if live_peak > 0 then note_peak (Option.map (fun l -> l + overlap * live_peak) !live) in
        let today () =
          at_pitch ();
          let total = fold (Add (Mul (Sub (n, Lit 1), Lit p), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
          ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit p, b), total, live_after) in
        let most = min pd.most !adaptive_cap in
        let trace m = if Sys.getenv_opt "SYSC_ADAPTIVE_TRACE" = Some "1" then
            Printf.eprintf "[adaptive] loop %s < %s: S=%d P=%d B=%d: %s\n%!" v (pp n) s p most m in
        let today () = trace "keeps P"; today () in
        if live_peak > 0 && budget = None then today ()
        else if most = max_int then begin
          (* no trip holds a capacity-limited service or a budgeted ancilla: every trip at
             once, at no load of a limited service *)
          trace "no limited service: every trip at once";
          let total = fold (Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s)) in
          ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit 0, b), total, live_after)
        end else begin
          (* a bound of the count free of the enclosing indices (innermost first) *)
          let bound = List.fold_left (fun acc (w, l, h) -> match acc with
              | Some e -> Gexpr.bound_over ~v:w ~lo:l ~hi:h e
              | None -> None) (Some n) !enclosing_loops in
          let bound = Option.map fold bound in
          let binders = v :: List.map (fun (w, _, _) -> w) !enclosing_loops in
          (* a literal bound: presences at most 1, `x % m` at most m - 1, `a - b` at most a *)
          let literal nb = match lit nb with Some k -> Some k | None -> Sysc_ir.upper nb in
          match bound with
          | Some nb when (match literal nb with Some k -> k <= most | None -> false) ->
              let k = Option.get (literal nb) in
              trace (Printf.sprintf "every trip at once (at most %d)" k);
              together k;
              let total = fold (Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s)) in
              ("pipelined loop " ^ v, S.ForRange (v, lo, hi, Lit 0, b), total, live_after)
          | Some nb when literal nb = None
                         && not (List.exists (fun w -> List.mem w binders) (expr_vars nb)) ->
              (* min(N - B, 1) * p: 0 where N <= B, p elsewhere *)
              let x = fold (Sub (nb, Lit most)) in
              let period = fold (Mul (Sub (x, Sub (x, Lit 1)), Lit p)) in
              if S.declared_step v period then today ()
              else begin
                trace ("period " ^ pp period);
                together most;
                at_pitch ();
                let total = fold (Add (Mul (Sub (n, Lit 1), period), Mul (Sub (Lit 1, Sub (Lit 1, n)), Lit s))) in
                ("pipelined loop " ^ v, S.ForRange (v, lo, hi, period, b), total, live_after)
              end
          | _ -> today ()
        end
    | None when indep <> None ->
        let period, total = Option.get indep in
        pipelined_inside := expr_vars lo @ expr_vars hi @ !pipelined_inside;
        pipelined_plain := vars_outside_pow lo @ vars_outside_pow hi @ !pipelined_plain;
        ("independent loop " ^ v, S.ForRange (v, lo, hi, period, b), total, live_after)
    | None ->
        let trip = span_bound span in
        if clocked && not single then begin
          let w = fresh_sum "rv_trip" in
          let total = Sum (w, count_bound lo hi, fold (subst_idx [ v, Add (lo, Var w) ] trip)) in
          ("clocked loop " ^ v, S.ForRange (v, lo, hi, trip, b), total, live_after)
        end else
        (* `dyadic-clocks`: the fallback's own alternative, before the widest trip *)
        let dyadic = if !dyadic_clocks && not single && List.mem v (expr_vars trip)
                        && not (List.mem v (expr_vars lo @ expr_vars hi))
                        (* `level-clocks` lifts the veto of an inner pipelined count that reads the index (a copy
                           tree's d - 1 - k words per level); the VM's step check decides whether its trips fit *)
                        && (not (List.mem v body_plain) || !level_clocks)
          then dyadic_clock v lo hi trip else None in
        match dyadic with
        | Some (step, total) when S.declared_step v step ->
            ("dyadic-clocked loop " ^ v, S.ForRange (v, lo, hi, step, b), total, live_after)
        | _ ->
        let period = Lazy.force period_l in
        ("loop " ^ v, S.ForRange (v, lo, hi, period, b), fold (Mul (count_bound lo hi, period)), live_after) in
  (* F82: the loop's holds are its trips' (`loop_trips`: k at once), else its body's; a serial loop
     whose trips issue streamed decodes opens each trip's windows over the trip before *)
  (* `set-bits`: a presence loop on a point table's bit, `for v < T[e]/2^k % 2`, lasts its bound read
     through the bits table, so an enclosing loop's trip span reads its index by a table read *)
  let rec loop_at (at : idx) v lo hi body : string * S.prog * idx * int option =
    let (what, prog, total, live) as r = loop_at_plain at v lo hi body in
    match (if fold lo = Lit 0 then selected_bit ~upper:(fun k -> snd (Sysc_box.eval (loop_env ()) k)) hi else None) with
    | Some b ->
        let target = fold hi in
        let hit = ref false in
        let rec go e = if e = target then (hit := true; b) else match e with
          | Add (x, y) -> Add (go x, go y) | Sub (x, y) -> Sub (go x, go y) | Mul (x, y) -> Mul (go x, go y)
          | Div (x, y) -> Div (go x, go y) | Mod (x, y) -> Mod (go x, go y) | e -> e in
        let total' = go (fold total) in
        if !hit && not (List.mem v (expr_vars total')) then (what, prog, fold total', live) else r
    | None -> r
  and loop_at_plain (at : idx) v lo hi body : string * S.prog * idx * int option =
    if not (tracks_holds ()) then loop_at_body ~before:[] ~trips:(ref None) ~trip_span:(ref None) at v lo hi body
    else begin
      let before = !holds and trips = ref None and trip_span = ref None and streamed0 = !streamed_placed in
      let (_, _, total, _) as r = loop_at_body ~before ~trips ~trip_span at v lo hi body in
      let body = holds_since before !holds in
      let own = match !trips with Some n -> n | None -> holds_peak at body in
      (match !trips, !trip_span with
       | None, Some span when !streamed_placed > streamed0 && not (Sysc_ir.at_most_one lo hi) ->
           (* the trips run one after another, trip v from [at] to [at + span]: the next trip's
              windows that open before it (the body's holds that may start before [at]) overlap
              what this trip may still hold in its last [lead] ns *)
           let env = (match Sysc_box.eval (loop_env ()) lo, Sysc_box.eval (loop_env ()) hi with
             | (l, _), (_, h) -> (v, (l, Option.map (fun x -> max l (x - 1)) h)) :: loop_env ()) in
           let opening = List.filter (fun h -> not (at_most ~env at h.h_from)) body in
           if opening <> [] then begin
             let lead = List.fold_left (fun m h -> match offset_from at h.h_from with
                 | Some c -> max m (- c) | None -> max m !longest_window) 0 opening in
             (* this trip's holds under the next trip's windows, and those windows *)
             let tail = window_holds ~env (fold (Add (at, span))) lead body in
             let two = peak_of (tail @ window_holds ~env at lead opening) in
             if Lazy.force f82_trace then
               Printf.eprintf "[f82] %s: serial loop %s, one trip %d decoders; a trip's windows (%d ns) over the trip \
                               before: %d (%d of its holds)\n%!" !current_unit v own lead two (List.length tail);
             if two > 0 then begin
               let x = M.zero_services () in
               x.(2) <- two;
               raise_printed x;
               unit_peaks.(2) <- max unit_peaks.(2) x.(2)
             end
           end
       | _ -> ());
      holds := { h_from = at; h_to = fold (Add (at, total)); h_dec = own } :: before;
      stmt_decoders := 0;
      r
    end in
  (* Exclusive alternatives: each is scheduled from the same entry; the construct lasts as long as
     the longest. *)
  let case_at (entry : idx) sel alts : string * S.prog * idx * int option =
    (* an arm of a presence selector 1 - (1 - x) runs where x >= 1 (arm 1: 1 - x is 0) or
       x = 0 (arm 0: 1 - x is 1), as the presence loop it replaces knew *)
    let arm_facts j = match fold sel with
      | Sub (Lit 1, Sub (Lit 1, x)) when Sysc_lin.has_facts () ->
          let fx = Sysc_lin.form_of x and f1x = Sysc_lin.form_of (Sub (Lit 1, x)) in
          if j = 1 then [ Sysc_lin.fadd fx ([], -1); Sysc_lin.fneg f1x ]
          else if j = 0 then [ Sysc_lin.fneg fx; Sysc_lin.fadd f1x ([], -1) ] else []
      | _ -> [] in
    (* F82: each arm sees the holds before the entry; afterwards the arms' together *)
    let entry_holds = !holds and arm_holds = ref [] and balanced = ref true in
    let arms = List.map (fun (j, b) ->
      holds := entry_holds;
      let run () = prof "case arm" (fun () ->
          printed_unless (!derive_contracts && not (List.mem !current_unit !every_arm)
                          && not (Sysc_box.selects (loop_env ()) sel j))
            (fun () -> nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) entry b)) in
      let body, finish, after = match arm_facts j with
        | [] -> run ()
        | fs -> with_more_facts ~frames:false fs run in
      if after <> Some 0 then balanced := false;
      arm_holds := holds_since entry_holds !holds @ !arm_holds;
      (j, body, prof "case arm span" (fun () -> span_bound (relative_span finish entry)))) alts in
    holds := !arm_holds @ entry_holds;
    let rank = List.exists (fun r -> List.mem r (expr_vars sel)) !exact_ranks in
    let bit = if rank then None else
        selected_bit ~upper:(fun k -> snd (Sysc_box.eval (loop_env ()) k)) sel in
    if !set_bits && Sys.getenv_opt "SYSC_SETBITS_TRACE" <> None then
      Printf.eprintf "[set-bits] case %s: %s, arms %s\n%!" (pp sel) (match bit with Some b -> pp b | None -> "no point bit")
        (String.concat "," (List.map (fun (j, _, sp) -> Printf.sprintf "%d:%s" j (pp sp)) arms));
    let span = match rank, arms with
      | true, [ (1, _, s1); (0, _, s0) ] | true, [ (0, _, s0); (1, _, s1) ] ->
          (* the selector is 0 or 1: the recursion's span stays the selected arm's *)
          fold (Add (Mul (sel, s1), Mul (Sub (Lit 1, sel), s0)))
      (* `set-bits`: the arm a point table's bit selects *)
      | false, ([ (1, _, s1); (0, _, s0) ] | [ (0, _, s0); (1, _, s1) ]) when bit <> None ->
          let b = Option.get bit in fold (Add (Mul (b, s1), Mul (Sub (Lit 1, b), s0)))
      | false, [ (1, _, s1) ] when bit <> None -> fold (Mul (Option.get bit, s1))
      | _ -> prof "case wmax" (fun () -> List.fold_left (fun acc (_, _, sp) -> case_max acc sp) (Lit 0) arms) in
    (* The listing's `case` (docs/design/DECLARED_TRIP_CLOCKS.md): the VM runs the one
       arm whose literal equals the selector, so the arms' services are a maximum, not
       a sum. *)
    ("case", S.Case (sel, List.map (fun (j, body, _) -> (j, body)) arms), span, if !balanced then Some 0 else None) in
  (* `pack-loops`: the loop as a segment item, when its trips are a literal count and its
     footprint, span, services and private ancillas are all known (see `pack_loops`).  The
     body is scheduled once from a fresh symbolic base; a loop that cannot be packed is
     scheduled again as a barrier. *)
  let rec try_pack_loop v lo hi body : lpacked option =
    let presence = !case_windows && Sysc_ir.at_most_one lo hi in
    if not !pack_loops || ctx.helper || (lit (fold (Sub (hi, lo))) = None && not presence)
       || List.mem v (expr_vars lo @ expr_vars hi) then None
    else try_pack (For (v, lo, hi, body)) (fun at -> loop_at at v lo hi body)
  (* A guard is packed the same way: its footprint (the bands it reads and its body's), its
     body's span (an upper bound: a guard not taken takes no time), its body's services. *)
  and try_pack_guard ~neg bs body : lpacked option =
    if not !pack_loops || ctx.helper then None
    else try_pack (if neg then GuardNot (bs, body) else Guard (bs, body)) (fun at ->
      let b, finish, live_after = nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) at body in
      ("guard", sguard neg (List.map rband bs) b, relative_span finish at, live_after))
  (* `case-windows`: a `case` of a selector that reads no record, packed the same way *)
  and try_pack_case sel alts : lpacked option =
    if not !case_windows || not !pack_loops || ctx.helper
       || List.exists (fun r -> List.mem r (expr_vars sel)) !exact_ranks then None
    else try_pack (Cases (sel, alts)) (fun at -> case_at at sel alts)
  and try_pack (src : prog) (sched : idx -> string * S.prog * idx * int option) : lpacked option =
    match Option.bind (summarize ctx.formals src) compress, !live with
    | None, _ | _, None -> None
    | Some fps, Some l ->
        let n = M.n_services in
        let saved_peaks = Array.copy unit_peaks and saved_sym = Array.copy unit_symbolic in
        let saved_live_peak = !unit_live_peak and saved_calls = !barrier_calls in
        let saved_printed = Array.copy unit_printed and saved_fallback = !unit_fallback in
        let saved_flag = !busy_flag in
        let saved_patch = !unit_patch_peak in
        let saved_combined = Array.copy patch_combined and saved_tight = !patch_tight_ok in
        Array.fill patch_combined 0 n 0; patch_tight_ok := true;
        (* F82: the item's windows are charged by the segment that places it (`llead`) *)
        let saved_holds = !holds and saved_stmt = !stmt_decoders in
        holds := []; stmt_decoders := 0;
        Array.fill unit_peaks 0 n 0; Array.fill unit_symbolic 0 n false;
        Array.fill unit_printed 0 n 0; unit_patch_peak := Some 0;
        unit_live_peak := Some 0; barrier_calls := 0;
        let lv = fresh ctx "rv_lb" in
        (* `guard-windows`: the items of a guard's body are logged while it is scheduled (an inner
           guard has its own log) *)
        let logging = match src with
          | Guard _ | GuardNot _ -> !guard_windows
          | Cases _ -> !case_windows
          | For (_, lo, hi, _) -> !case_windows && Sysc_ir.at_most_one lo hi
          | _ -> false in
        let outer_depth = !gwin_depth and outer_item = !gwin_item and outer_log = !gwin_log and outer_ok = !gwin_ok in
        gwin_depth := (if logging then !win_depth + 1 else -1); gwin_item := None; gwin_log := []; gwin_ok := true;
        let result, glog =
          Fun.protect ~finally:(fun () ->
              gwin_depth := outer_depth; gwin_item := outer_item; gwin_log := outer_log; gwin_ok := outer_ok)
            (fun () ->
              let r = try Some (sched (Var lv)) with Refused _ -> None in
              (* the guard's read of its selector: its entries open with the guard (`entry_windows`,
                 [opens]); a selector whose footprint cannot be read leaves the guard without windows *)
              let selector = match src with
                | Guard (bs, _) | GuardNot (bs, _) ->
                    Option.map (List.map (fun f ->
                        { space = f.fspace; sp = Sysc_lin.span_of f.fbase f.flen; write = f.fwrite }))
                      (summarize ctx.formals (Guard (bs, Skip)))
                | Cases _ | For _ -> Some []
                | _ -> None in
              (r, if logging && !gwin_ok then Option.map (fun sel -> (sel, !gwin_log)) selector else None)) in
        let peaks = Array.copy unit_peaks and symbolic = Array.exists Fun.id unit_symbolic in
        (* the windows before the loop's start, read on its body's segments: exact for a
           body of one segment, else as if each segment began with the body *)
        let llead = match !last_body with
          | 0, [ seg ] -> seg_lead seg
          | _, segs -> List.fold_left (fun m seg -> max m (seg_lead seg)) 0 segs in
        let live_peak = !unit_live_peak and calls = !barrier_calls in
        let printed = Array.copy unit_printed in
        let lpatch = match !unit_patch_peak, !patch with
          | Some pk, Some l -> Some (max 0 (pk - (!patch_offset + l))) | _ -> None in
        unit_patch_peak := saved_patch;
        (* `patch-loads`: its printed peaks and its demand hold the patches its body holds *)
        let lpatch_tight = !patch_loads && !derive_contracts && !patch_tight_ok in
        if lpatch_tight then
          Array.iteri (fun i x -> printed.(i) <- max printed.(i) x; peaks.(i) <- max peaks.(i) x) patch_combined;
        Array.blit saved_combined 0 patch_combined 0 n; patch_tight_ok := saved_tight;
        Array.blit saved_peaks 0 unit_peaks 0 n; Array.blit saved_sym 0 unit_symbolic 0 n;
        Array.blit saved_printed 0 unit_printed 0 n;
        holds := saved_holds; stmt_decoders := saved_stmt;
        unit_fallback := saved_fallback; busy_flag := saved_flag;
        unit_live_peak := saved_live_peak; barrier_calls := saved_calls + calls;
        match result, live_peak with
        | Some (_, prog, total, Some 0), Some pk when not symbolic && calls = 0 ->
            (match lit total with
             | Some span when span > 0 && Array.for_all2 ( <= ) peaks (capacity_of ctx.m)
                              && (let slots = max 0 (pk - (!live_offset + l)) in
                                  slots = 0 || (match budget with Some b -> l + slots <= b | None -> false)) ->
                 (* a loop holding private ancillas is packed only under a live budget with room
                    (as a packed call); otherwise it stays a barrier *)
                 last_presence := None;
                 let slots = max 0 (pk - (!live_offset + l)) in
                 let lacc = List.map (fun f ->
                   { space = f.fspace; sp = Sysc_lin.span_of f.fbase f.flen; write = f.fwrite }) fps in
                 (* the windows, when every logged time is a literal offset from the guard's start *)
                 let lwin = Option.bind glog (fun (opens, glog) ->
                   let rel e = lit (relative_span e (Var lv)) in
                   let log = List.filter_map (fun (acc, a, b) -> match rel a, rel b with
                     | Some a, Some b -> Some (acc, a, b) | _ -> None) glog in
                   if List.length log = List.length glog then Some (entry_windows ~opens fps span log) else None) in
                 Some { lprog = prog; lvar = lv; lspan = span; ldemand = peaks
                      ; lfps = fps; lacc; lslots = slots; lprinted = printed; lpatch; lpatch_tight; lwin; llead
                      ; lsel = (match src with Guard (bs, _) | GuardNot (bs, _) -> bs | _ -> []) }
             | _ -> None)
        | _ -> None in
  incr win_depth;
  Fun.protect ~finally:(fun () -> decr win_depth) @@ fun () ->
  (* An if/else the `.qec` writes as two complementary presence loops, `for v < [X = 0]` then
     `for w < [X >= 1]` (either order), is one choice: a `case` on the presence, both arms from
     the same entry, lasting the longer.  A recursion's rank dispatch is a `case` too (the VM
     then counts one arm's services, not both), lasting exactly its selected arm. *)
  let presence_of e = match fold e with Sub (Lit 1, Sub (Lit 1, x)) -> Some x | _ -> None in
  let rec merge_exclusive = function
    | (For (v1, Lit 0, p1, b1) as a) :: (For (v2, Lit 0, p2, b2) as b) :: rest ->
        let pair x_zero x_pos bz bp vz vp =
          Cases (fold (Sub (Lit 1, Sub (Lit 1, x_pos))),
                 [ (1, Sysc_opt.subst_prog [ (vp, Lit 0) ] bp); (0, Sysc_opt.subst_prog [ (vz, Lit 0) ] bz) ]) in
        (match presence_of p1, presence_of p2 with
         | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) ->
             pair x1 x2 b1 b2 v1 v2 :: merge_exclusive rest
         | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) ->
             pair x2 x1 b2 b1 v2 v1 :: merge_exclusive rest
         | _ -> a :: merge_exclusive (b :: rest))
    | x :: rest -> x :: merge_exclusive rest
    | [] -> [] in
  List.iter (fun it ->
    if !win_depth = 1 then (win_item := Some it; busy_flag := false);
    if !win_depth = !gwin_depth then gwin_item := Some it;
    match it with
    | Op o ->
        let f = prof "op facts" (fun () -> facts ctx o) in
        (* A decode of a band whose width is symbolic runs only when it is nonempty. *)
        let present = match o with
          | Decode (_, bs, _) -> (match lit (bits_of bs) with Some _ -> None
              | None -> Some (fold (Sub (Lit 1, Sub (Lit 1, bits_of bs)))))
          | _ -> None in
        (match present, o with
         | Some pr, Decode (r, bs, _) ->
             (* The plain decode is valid while its input fits the decoder's latency,
                bits <= cap * latency / 1000; a wider band needs the input phase.  The two
                forms are exclusive presences, so the span is exact for every width. *)
             flush ();
             note_symbolic o;
             if not (never pr) then printed_symbolic ctx o;
             let bits = bits_of bs and m = ctx.m in
             (* every width up to t fits the latency of the narrowest band (the latency only grows
                with the width): the plain form there, at the latency of its own width *)
             let t = decode_fit m in
             let pres e = Sub (Lit 1, Sub (Lit 1, e)) in
             let plain = { f with kind = S.DecodeSyndrome r; dur = M.decode_latency_idx m bits } in
             let v = fresh ctx "rv_present" in
             (* a literal upper bound of the width: presences at most 1, `x % m` at most m - 1 *)
             let width_bound = match lit (bound_all_presence bits) with
               | Some hi -> Some hi | None -> upper (fold bits) in
             (match width_bound with
              | Some hi when hi <= t ->
                  (* every width the band can have fits: the plain decode only *)
                  barrier (S.ForRange (v, Lit 0, pr, plain.dur, emit o plain !base), fold (Mul (pr, plain.dur)))
              | _ ->
                  let small = fold (Mul (pr, pres (Sub (Lit (t + 1), bits)))) and big = fold (pres (Sub (bits, Lit t))) in
                  let w = fresh ctx "rv_present" in
                  let input = fold (Sub (f.dur, plain.dur)) in
                  (* exactly one form runs when the band is nonempty: the latency once, the
                     input phase only for the wide form *)
                  barrier (S.Seq (S.ForRange (v, Lit 0, small, plain.dur, emit o plain !base),
                                  S.ForRange (w, Lit 0, big, f.dur, emit o f !base)),
                           fold (Add (Mul (pr, plain.dur), Mul (big, input)))))
         | Some pr, _ ->
             flush ();
             if f.demand = None then note_symbolic o;
             if not (never pr) then
               (match f.demand with Some d -> raise_printed d | None -> printed_symbolic ctx o);
             let v = fresh ctx "rv_present" in
             barrier (S.ForRange (v, Lit 0, pr, f.dur, emit o f !base), fold (Mul (pr, f.dur)))
         | None, _ ->
        match o, f.demand, lit f.dur with
         | ReqA (b, n, false), _, _ when (match lit n with Some k -> k > ctx.batch_limit | None -> true) ->
             flush ();
             (match lit n, !live, budget with
              | Some k, Some l, Some bud when l + k > bud ->
                  refuse "a request of %d ancillas exceeds the live-qubit budget %d (%d already live)" k bud l
              | Some k, Some l, _ -> live := Some (l + k); shadow := Option.map (( + ) k) !shadow
              | Some k, None, _ -> shadow := Option.map (( + ) k) !shadow
              | None, _, _ -> request_sym ~what:(pp n) ~size:n ());
             note_peak !live;
             if !derive_contracts then begin
               (* the batches run one after another, each at most the batch limit *)
               let ub = Sysc_box.upper (loop_env ()) n in
               let d = M.zero_services () in
               d.(5) <- M.rate (match ub with Some k -> min k ctx.batch_limit | None -> ctx.batch_limit) ctx.m.M.reset_ns;
               raise_printed d
             end;
             barrier (batched_request ctx b n !base)
         | _, Some _, Some _ -> seg := SOp (o, f) :: !seg
         | _ ->
             flush ();
             if f.demand = None then note_symbolic o;
             (match f.demand with Some d -> raise_printed d | None -> printed_symbolic ctx o);
             (match o with
              | ReqA (_, _, true) | RelA (_, _, true) when !derive_contracts -> note_patch None; patch := None
              | _ -> ());
             barrier (emit o f !base, f.dur))
    | For (v, lo, hi, body) when declared_step ctx v body <> None ->
        (* A declared-step loop (DECLARED_TRIP_CLOCKS.md): each trip lasts exactly as long
           as the arm its position selects, read from a derived table of arm spans; the
           loop lasts their sum. *)
        flush ();
        let b, _, _ = printed_unless (never (Sub (hi, lo))) (fun () -> with_enclosing v lo hi (fun () ->
            nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) !base body)) in
        let step = Option.get (declared_step ctx v body) in
        let w = fresh_sum "rv_step" in
        let total = Sum (w, count_bound lo hi, fold (subst_idx [ v, Add (lo, Var w) ] step)) in
        barrier ~what:("step " ^ v) ~ledger:(writes_ledger it) ~lead:(ledger_lead body) (S.ForRange (v, lo, hi, step, b), total)
    | For (v, lo, hi, Skip) when !case_windows || !frame_layers ->
        (* an empty presence takes no time and separates nothing: it stays in the listing (K6) but
           is no barrier, so a bit test with an empty else stays one presence to the pipeliner *)
        let presence = !last_presence and body = !last_body in
        let _, prog, _, _ = loop_at !base v lo hi Skip in
        last_presence := presence; last_body := body;
        out := prog :: !out
    | For (v, lo, hi, body) ->
        let dead = never (Sub (hi, lo)) in
        (match printed_unless dead (fun () -> try_pack_loop v lo hi body) with
         | Some lp ->
             seg := SLoop (if dead then { lp with lprinted = M.zero_services (); lpatch = Some 0 }
                           else lp) :: !seg
         | None ->
             flush ();
             let what, prog, total, _ = printed_unless dead (fun () -> loop_at !base v lo hi body) in
             barrier ~what ~ledger:(writes_ledger it) ~lead:(ledger_lead body) (prog, total))
    | Guard (bs, body) | GuardNot (bs, body) ->
        let neg = (match it with GuardNot _ -> true | _ -> false) in
        (match (if !guard_cuts && one_band_guard bs then None else try_pack_guard ~neg bs body) with
         | Some lp -> seg := SLoop lp :: !seg
         | None ->
             flush ();
             let b, finish, _ = nested ctx ~budget:(inner_budget ()) ~live0:(Some 0) !base body in
             barrier ~ledger:(writes_ledger it) (sguard neg (List.map rband bs) b, relative_span finish !base))
    | Cases (sel, alts) ->
        (match try_pack_case sel alts with
         | Some lp -> seg := SLoop lp :: !seg
         | None ->
             flush ();
             let what, prog, span, _ = case_at !base sel alts in
             barrier ~what ~ledger:(writes_ledger it) (prog, span))
    | Call (name, args) ->
        (match pack ctx ~room:(match budget, !live with Some b, Some l -> Some (b - l) | _ -> None) name args with
         | Some pk -> seg := SCall pk :: !seg
         | None ->
             flush ();
             incr barrier_calls;
             let span = callee_span ctx name args in
             (* an unpacked call holds its private ancillas over its window: within the unit's
                live budget like a request (F50).  The callee's measured live peak only: the width of
                the addresses it opens (`private_bound`'s other bound) counts single-assignment
                names, not qubits held at once, and refused a correct program (F58).  Not
                compared when the peak or the live count is not a number (a symbolic count, a
                self call). *)
             (* `bounded-peaks`: a callee whose peak expression is not a number at the arguments
                adds it, in the caller's names, to the caller's own expression (outside loops) *)
             let sym = match exact_peak_at ctx name args, peak_expr_at ctx name args with
               | None, Some e when name <> !current_unit -> sym_term e
               | _ -> None in
             if name = !current_unit || (exact_peak_at ctx name args = None && sym = None) then begin
               if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None && !unit_peak_exact then
                 Printf.eprintf "[peak] %s: inexact at the call of %s(%s): expression %s, peak %s\n%!"
                   !current_unit name (String.concat ", " (List.map pp args))
                   (match peak_expr_at ctx name args with Some e -> pp e | None -> "none")
                   (match Option.join (Hashtbl.find_opt live_peaks name) with
                    | Some k -> string_of_int k | None -> "none");
               unit_peak_exact := false end;
             (match budget, !live, (if name = !current_unit then None else exact_peak_at ctx name args) with
              | Some b, Some l, Some k when k > 0 && l + k > b ->
                  refuse "a call of `%s` holding %d ancillas exceeds the live-qubit budget %d (%d already live)" name k b l
              | _ -> ());
             (match sym with Some e -> unit_sym_sizes := e :: !unit_sym_sizes | None -> ());
             note_peak (match !live, private_bound ctx name args, sym with
               | Some l, Some k, _ -> Some (l + k) | Some l, None, Some _ -> Some l | _ -> None);
             if !derive_contracts then begin
               (* the callee at its printed peaks; a self call holds the recursion's own *)
               (* a self call made while this level holds nothing adds nothing to the recursion's
                  own peaks (P = max(own, P)); made while it holds something, no constant bounds it *)
               if name = !current_unit then begin
                 busy_flag := true;
                 if not (!patch = Some 0 && !patch_offset = 0) then note_patch None
               end else begin
                 note_patch (match !patch, Option.join (Hashtbl.find_opt printed_patch_peaks name) with
                   | Some l, Some k -> Some (l + k) | _ -> None);
                 match Hashtbl.find_opt printed_services name with
                 | Some d ->
                     raise_printed d;
                     (* `patch-loads`: the call runs alone, beside the patches this unit holds; the callee at its
                        contract (`patch_extra`).  A callee whose patches its sweep does not hold leaves the unit's
                        sweep without them, as a packed call does *)
                     if !patch_loads && !derive_contracts then
                       (match !patch_maintenance, !patch with
                        | Some (bn, load), Some l ->
                            if Option.join (Hashtbl.find_opt printed_patch_peaks name) <> Some 0
                               && not (Hashtbl.mem patches_in_printed name) then patch_tight_ok := false;
                            let e = Hashtbl.find_opt patch_extra name and held = (l + bn - 1) / bn in
                            Array.iteri (fun i x -> if i < Array.length load then
                              patch_combined.(i) <- max patch_combined.(i)
                                  (x + (match e with Some e -> e.(i) | None -> 0) + held * load.(i))) d
                        | _ -> patch_tight_ok := false)
                 | None -> printed_mark [ 0; 1; 2; 3; 4; 5 ] ("call " ^ name)
               end
             end;
             (* F33: the callee's services are the caller's too,
                while the barrier runs; without this a unit whose body is barrier calls derived
                a zero contract (`actual-services`), and a caller's packing reserved zero for
                it.  The callee's contract when known, else every service symbolic (charged at
                capacity); a self call is the recursion's own peak *)
             if name <> !current_unit then
               (match call_services name with
                | Some d -> Array.iteri (fun i x -> unit_peaks.(i) <- max unit_peaks.(i) x) d
                | None -> Array.fill unit_symbolic 0 (Array.length unit_symbolic) true);
             barrier ~what:("call " ^ name) (S.Call (name, call_args ctx name args, !base), span))
    | Skip -> ()
    | Seq _ | Def _ | IDef _ -> refuse "an unplaced statement reached scheduling") (merge_exclusive (items p));
  flush ();
  last_body := (!barriers, List.rev !segments);
  (balanced_seq (List.rev !out), !base, !live)

let self_span = "rv_selfspan"

let requires_facts = Sysc_lin.facts_of_requires

let rec calls_spacelike_trip (p : prog) = match p with
  | Call (n, _) -> is_spacelike_trip n
  | Seq _ -> List.exists calls_spacelike_trip (items p)
  | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> calls_spacelike_trip b
  | Cases (_, arms) -> List.exists (fun (_, b) -> calls_spacelike_trip b) arms
  | _ -> false

let unit_ ctx ~(budget : int option) (u : unit_) : S.prog * idx =
  current_unit := u.uname;
  current_unit_name := u.uname;
  (* `spacelike-trips`: fine footprints in a trip and in a unit that calls one (its loop's entries) *)
  spacelike_fine_now := !spacelike_trips && (is_spacelike_trip u.uname || calls_spacelike_trip u.ubody);
  Hashtbl.reset clean_memo;
  PhysProg.reset summary_memo;
  Sysc_lin.reset_memos ();
  let ctx = { ctx with helper = Sysc_expand.is_round_helper u.uname } in
  Hashtbl.replace ctx.formals u.uname u.uformals;
  let ge, ne = match Hashtbl.find_opt Sysc_expand.unit_requires u.uname with
    | Some r -> requires_facts r | None -> ([], []) in
  Sysc_lin.quantified := (match Hashtbl.find_opt Sysc_expand.unit_requires u.uname with
    | Some r -> Sysc_lin.quantified_of r | None -> []);
  binders_in_scope := [];
  Hashtbl.reset instantiated;
  (* the frame facts' forms are taken under the precondition, as every address will be *)
  Sysc_lin.with_facts ~ge ~ne @@ fun () ->
  current_frames := Option.value ~default:[] (Hashtbl.find_opt frame_facts u.uname);
  let frames = frames_now () in
  Sysc_lin.with_facts ~ge:frames @@ fun () ->
  (* A self-recursive unit: its span is the stationary per-level recurrence
     S(r) <= levels(r) * L, L the per-level span with self calls free (design 4.6). *)
  unit_contract := (if u.uprogram then None else Hashtbl.find_opt contract_services u.uname);
  unit_derived := not u.uprogram && !unit_contract = None;
  round_contract := (match !Sysc_expand.local_rounds_code with
    | Some code when Sysc_expand.patch_local_helper code u.uname -> !unit_contract
    | _ -> None);
  (match Hashtbl.find_opt background_caps u.uname with
   | None -> ()
   | Some cap -> round_contract := Some (match !round_contract with
       | None -> cap
       | Some k -> Array.mapi (fun i x -> if i < Array.length cap then min x cap.(i) else x) k));
  cap_share := max (if u.uprogram then 1
                    else match !share_units with
                      | Some t when not (Hashtbl.mem t u.uname) -> 1
                      | _ -> !unit_share)
    (match Hashtbl.find_opt Sysc_alloc.recursions u.uname with
    | Some r when !recursion_share -> max 1 r.Sysc_alloc.children | _ -> 1);
  Fun.protect ~finally:(fun () -> cap_share := 1) @@ fun () ->
  (match Hashtbl.find_opt Sysc_alloc.recursions u.uname with
   | None -> ()
   | Some r ->
       Hashtbl.replace ctx.spans u.uname (Var self_span);
       (* the rank's presences exact, so the step and the base case can be told apart *)
       exact_ranks := [ r.Sysc_alloc.rank ];
       let _, f1, _ = Fun.protect ~finally:(fun () -> exact_ranks := [])
           (fun () -> schedule ctx ~budget ~live0:(Some 0) (Lit 0) u.ubody) in
       let rank = r.Sysc_alloc.rank in
       let at k = fold (bound_all_presence (fold (subst_idx [ (self_span, Lit 0); (rank, Lit k) ] f1))) in
       let l = fold (bound_all_presence (fold (subst_idx [ self_span, Lit 0 ] f1))) in
       if List.mem rank (expr_vars l) then
         refuse "gadget `%s`: its per-level span `%s` depends on the rank" u.uname (pp l);
       (* S(r) = T + k S(r - 1) for r >= 1, S(0) = B: a node at rank >= 1 takes the step T
          (its k self calls are its sequential barriers), a leaf the base case B.  Solved:
          (2^r - 1) T + 2^r B for k = 2, r T + B for k = 1.  The per-level bound (levels
          times T + B, every presence bounded) remains when T depends on the rank. *)
       let b = at 0 and t1 = at 1 and t2 = at 2 in
       let rv = Var rank in
       let span =
         if Sysc_lin.equal t1 t2 && not (List.mem rank (expr_vars t1 @ expr_vars b)) then
           (match r.Sysc_alloc.children with
            | 1 -> fold (Add (Mul (rv, t1), b))
            | _ -> fold (Add (Mul (Sub (Pow (Lit 2, rv), Lit 1), t1), Mul (Pow (Lit 2, rv), b))))
         else
           let levels = match r.Sysc_alloc.children with
             | 1 -> fold (Add (rv, Lit 1))
             | _ -> fold (Sub (Pow (Lit 2, Add (rv, Lit 1)), Lit 1)) in
           fold (Mul (levels, l)) in
       Hashtbl.replace ctx.spans u.uname span);
  Array.fill unit_peaks 0 (Array.length unit_peaks) 0;
  Array.fill unit_symbolic 0 (Array.length unit_symbolic) false;
  unit_live_peak := Some 0; live_offset := 0; unit_peak_exact := true; unit_sym_sizes := [];
  Array.fill unit_printed 0 (Array.length unit_printed) 0;
  unit_fallback := [];
  holds := []; stmt_decoders := 0;
  unit_patch_peak := Some 0; patch_offset := 0;
  Array.fill patch_combined 0 (Array.length patch_combined) 0; patch_tight_ok := true;
  busy_flag := false; busy_log := []; first_block := None;
  exact_ranks := (match Hashtbl.find_opt Sysc_alloc.recursions u.uname with
    | Some r -> [ r.Sysc_alloc.rank ] | None -> []);
  win_log := []; win_ok := true; win_item := None;
  let lead = if !software_frames && not (Hashtbl.mem Sysc_alloc.recursions u.uname) && starts_with_ledger u.ubody
    then 1 else 0 in
  let body, finish, _ =
    Fun.protect ~finally:(fun () -> exact_ranks := [])
      (fun () -> schedule ctx ~budget ~live0:(Some 0) (Lit lead) u.ubody) in
  Hashtbl.replace live_peaks u.uname !unit_live_peak;
  Hashtbl.replace peak_exact u.uname (!unit_peak_exact && !unit_live_peak <> None);
  (* `bounded-peaks`: with symbolic sizes the literal peak is no bound; the expression is *)
  if !unit_sym_sizes <> [] then begin
    (match !unit_live_peak with
     | Some p when !unit_peak_exact ->
         Hashtbl.replace live_peak_exprs u.uname
           (fold (List.fold_left (fun a n -> Add (a, n)) (Lit p) !unit_sym_sizes))
     | _ -> ());
    Hashtbl.replace live_peaks u.uname None;
    Hashtbl.replace peak_exact u.uname false
  end;
  if Sys.getenv_opt "SYSC_PEAK_TRACE" <> None then
    Printf.eprintf "[peak] %s: live peak %s%s\n%!" u.uname
      (match Hashtbl.find_opt live_peak_exprs u.uname, !unit_live_peak with
       | Some e, _ when !unit_sym_sizes <> [] -> pp e
       | _, Some p -> string_of_int p | _, None -> "unknown")
      (if !unit_peak_exact then "" else " (inexact)");
  if !memory_tails then
    (match unit_tail ctx body with
     | Some steps -> Hashtbl.replace live_tails u.uname steps
     | None -> Hashtbl.remove live_tails u.uname);
  (* `patch-loads`: the patches swept with the services, for this unit's contract and its callers *)
  if !patch_loads && !derive_contracts && !patch_tight_ok && !patch_maintenance <> None then begin
    Hashtbl.replace patches_in_printed u.uname ();
    Array.iteri (fun i x ->
      unit_printed.(i) <- max unit_printed.(i) x;
      unit_peaks.(i) <- max unit_peaks.(i) x) patch_combined
  end;
  Hashtbl.replace last_peaks u.uname (Array.copy unit_peaks);
  Hashtbl.replace last_symbolic u.uname (Array.copy unit_symbolic);
  if !derive_contracts then begin
    (* the printed peaks: a service with no literal bound at the machine's capacity (reported) *)
    let cap = M.capacity ctx.m in
    Hashtbl.replace printed_services u.uname (Array.mapi (fun i x ->
      if i < 6 && List.exists (fun (j, _) -> j = i) !unit_fallback then cap.(i) else x) unit_printed);
    Hashtbl.replace printed_fallbacks u.uname (List.rev !unit_fallback);
    Hashtbl.replace printed_patch_peaks u.uname !unit_patch_peak;
    (match !patch_maintenance, !unit_patch_peak with
     | Some (bn, load), Some q when Hashtbl.mem patches_in_printed u.uname ->
         let b = (q + bn - 1) / bn and pr = Hashtbl.find printed_services u.uname in
         let bg i = match !background_reserve with Some r -> r.(i) | None -> 0 in
         Hashtbl.replace patch_extra u.uname (Array.mapi (fun i x ->
           if i >= Array.length load || List.exists (fun (j, _) -> j = i) !unit_fallback then 0
           else if x + b * load.(i) + bg i <= cap.(i) then b * load.(i) else 0) pr)
     | _ -> Hashtbl.remove patch_extra u.uname);
    (* the service window: from the earliest start of an item that holds a service, but no later
       than the first statement the VM may time by intervals (everything after it is laid at an
       upper bound); the ends are bounded over the instance box by the driver *)
    let starts = List.filter_map (fun (a, _) -> lit a) !busy_log in
    let later = List.exists (fun (a, _) -> match lit a, !first_block with
      | Some x, Some f -> x >= f | None, _ -> true | Some _, None -> false) !busy_log in
    let starts = match !first_block with Some f when later -> f :: starts | _ -> starts in
    Hashtbl.replace printed_windows u.uname
      ((match starts with [] -> 0 | x :: r -> List.fold_left min x r), List.map snd !busy_log);
    if not !pack_calls then begin
      let fr = if Sysc_expand.is_round_helper u.uname then round_frame else no_frame in
      Hashtbl.replace contract_footprints u.uname
        (Option.bind (summarize ~fr ~table:contract_footprints ctx.formals u.ubody) compress)
    end
  end;
  if !pack_calls then begin
    let fr = if Sysc_expand.is_round_helper u.uname then round_frame else no_frame in
    fp_why := None;
    Hashtbl.replace footprints u.uname (prof "footprint" (fun () -> Option.bind (summarize ~fr ctx.formals u.ubody) compress));
    (match Sys.getenv_opt "SYSC_FP_DUMP", Hashtbl.find_opt footprints u.uname with
     | Some n, Some (Some fps) when List.mem u.uname (String.split_on_char '+' n) ->
         List.iter (fun f -> Printf.eprintf "[footprint] %s: %s %s[%s, +%s)%s\n%!" u.uname
             (if f.fwrite then "w" else "r") f.fspace (pp f.fbase) (pp f.flen)
             (if f.fguard = [] then "" else " guarded")) fps
     | _ -> ());
    if Sys.getenv_opt "SYSC_FP_TRACE" = Some "1" && Hashtbl.find_opt footprints u.uname = Some None then
      Printf.eprintf "[footprint] %s: none: %s\n%!" u.uname
        (match !fp_why with Some m -> m | None -> "more entries than the limit, or an operation not summarized");
    if !derive_contracts then Hashtbl.replace contract_footprints u.uname (Hashtbl.find footprints u.uname);
    (* port windows: every logged time literal, the frame-local helpers excepted *)
    Hashtbl.remove windows u.uname;
    (match Hashtbl.find_opt footprints u.uname, lit finish with
     | Some (Some fps), Some span when !win_ok && fr == no_frame ->
         let log = List.filter_map (fun (acc, a, b) -> match lit a, lit b with
           | Some a, Some b -> Some (acc, a, b) | _ -> None) !win_log in
         if List.length log = List.length !win_log then
           Hashtbl.replace windows u.uname (entry_windows fps span log);
     | _ -> ());
    (match Sys.getenv_opt "SYSC_PIPE_TRACE" with
     | Some n when List.mem u.uname (String.split_on_char '+' n) ->
         Printf.eprintf "[pipe] %s: port windows %s (win_ok %b, %d logged, literal finish %b)\n%!" u.uname
           (if Hashtbl.mem windows u.uname then "kept" else "none") !win_ok (List.length !win_log) (lit finish <> None)
     | _ -> ());
    (* a compiler-introduced unit's profile is derived, as its contract is *)
    if (!actual_services && not u.uprogram)
       || (not (Hashtbl.mem contract_services u.uname)
           && (Sysc_expand.is_derived_helper u.uname || Sysc_expand.is_walk u.uname
               || Sysc_expand.is_round_helper u.uname)) then
      Hashtbl.replace contract_services u.uname
        (let reserved = derived_services ctx.m ~walk:(Sysc_expand.is_walk u.uname) u.uname in
         (* `printed-reservations` (with `derive-contracts`): a service of symbolic demand is
            reserved at its printed peak (bounded over the unit's instance box), not the machine:
            the VM holds the unit to its printed contract *)
         match !printed_reservations, Hashtbl.find_opt printed_services u.uname with
         | true, Some p -> Array.mapi (fun i r -> if i < Array.length p then min r p.(i) else r) reserved
         | _ -> reserved)
  end;
  (* `derive-contracts`: no authored profile exists; a call that is not packed charges its
     caller the callee's derived profile too (F33, `independent-trips`) *)
  if !derive_contracts && not !pack_calls && not u.uprogram then
    Hashtbl.replace contract_services u.uname
      (derived_services ctx.m ~walk:(Sysc_expand.is_walk u.uname) u.uname);
  let finish = match Hashtbl.find_opt Sysc_alloc.recursions u.uname with
    | Some _ -> Hashtbl.find ctx.spans u.uname   (* the declared span is the solved bound *)
    | None when !software_frames && writes_ledger u.ubody ->
        Hashtbl.replace ledger_writers u.uname ();
        let padded = fold (Add (finish, Lit 1)) in
        (* the declared service window keeps the ns: the VM holds a last stepped loop's services to the
           unit's end (its horizon), GidneyEkera2021's `synthRotpZZ`: busy to 128,029,476 ns, declared to
           128,029,475 (GADGET_WINDOW) *)
        (match Hashtbl.find_opt printed_windows u.uname with
         | Some (lo, (_ :: _ as ends)) -> Hashtbl.replace printed_windows u.uname (lo, padded :: ends)
         | _ -> ());
        padded
    | None -> finish in
  Hashtbl.replace ctx.spans u.uname finish;
  Hashtbl.replace ctx.formals u.uname u.uformals;
  PhysProg.reset summary_memo;
  prof_report u.uname;
  (body, finish)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_shared calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
(* ---- P6 checkpoints (SYSC_P6_CACHE, Sysc.compile_shared) ----
   What scheduling a unit leaves for the units after it and for the later phases: its scheduled
   body and span, its entries in the per-unit tables, the two name counters and the trip
   conditions.  A unit restored from a checkpoint puts them back as scheduling it would have; K6
   is run again on it.  A long compile killed in P6 then loses only the unit it was in (Pinnacle's
   System compile lost 18 hours to a time cap 7 hours into its entry contract). *)
type unit_checkpoint =
  { ck_name : string; ck_body : S.prog; ck_span : idx
  ; ck_spans : idx option; ck_formals : string list option
  ; ck_live_peaks : int option option; ck_peak_exact : bool option; ck_live_tails : (int * int) list option
  ; ck_last_peaks : int array option; ck_last_symbolic : bool array option
  ; ck_printed_services : int array option; ck_printed_fallbacks : (int * string) list option
  ; ck_printed_patch_peaks : int option option; ck_printed_windows : (int * idx list) option
  ; ck_contract_footprints : fp list option option; ck_footprints : fp list option option
  ; ck_windows : (int * int) array option; ck_contract_services : int array option
  ; ck_patches_in_printed : unit option; ck_patch_extra : int array option
  ; ck_counter : int; ck_sum_counter : int; ck_trip_conditions : string list }

let checkpoint_of ctx (name : string) ((body, span) : S.prog * idx) : unit_checkpoint =
  let f t = Hashtbl.find_opt t name in
  { ck_name = name; ck_body = body; ck_span = span
  ; ck_spans = f ctx.spans; ck_formals = f ctx.formals
  ; ck_live_peaks = f live_peaks; ck_peak_exact = f peak_exact; ck_live_tails = f live_tails
  ; ck_last_peaks = f last_peaks; ck_last_symbolic = f last_symbolic
  ; ck_printed_services = f printed_services; ck_printed_fallbacks = f printed_fallbacks
  ; ck_printed_patch_peaks = f printed_patch_peaks; ck_printed_windows = f printed_windows
  ; ck_contract_footprints = f contract_footprints; ck_footprints = f footprints
  ; ck_windows = f windows; ck_contract_services = f contract_services
  ; ck_patches_in_printed = f patches_in_printed; ck_patch_extra = f patch_extra
  ; ck_counter = ctx.counter; ck_sum_counter = !sum_counter; ck_trip_conditions = !trip_conditions }

let restore_checkpoint ctx (u : unit_) (c : unit_checkpoint) : S.prog * idx =
  (* the unit's context as `unit_` leaves it for the checks after it (K6 reads the unit's
     quantified clauses and frame facts) *)
  current_unit := u.uname;
  current_unit_name := u.uname;
  spacelike_fine_now := !spacelike_trips && (is_spacelike_trip u.uname || calls_spacelike_trip u.ubody);
  Hashtbl.reset clean_memo;
  PhysProg.reset summary_memo;
  Sysc_lin.reset_memos ();
  Sysc_lin.quantified := (match Hashtbl.find_opt Sysc_expand.unit_requires u.uname with
    | Some r -> Sysc_lin.quantified_of r | None -> []);
  binders_in_scope := [];
  Hashtbl.reset instantiated;
  current_frames := Option.value ~default:[] (Hashtbl.find_opt frame_facts u.uname);
  unit_contract := (if u.uprogram then None else Hashtbl.find_opt contract_services u.uname);
  unit_derived := not u.uprogram && !unit_contract = None;
  let put t v = match v with Some x -> Hashtbl.replace t c.ck_name x | None -> Hashtbl.remove t c.ck_name in
  put ctx.spans c.ck_spans; put ctx.formals c.ck_formals;
  put live_peaks c.ck_live_peaks; put peak_exact c.ck_peak_exact; put live_tails c.ck_live_tails;
  put last_peaks c.ck_last_peaks; put last_symbolic c.ck_last_symbolic;
  put printed_services c.ck_printed_services; put printed_fallbacks c.ck_printed_fallbacks;
  put printed_patch_peaks c.ck_printed_patch_peaks; put printed_windows c.ck_printed_windows;
  put contract_footprints c.ck_contract_footprints; put footprints c.ck_footprints;
  put windows c.ck_windows; put contract_services c.ck_contract_services;
  put patches_in_printed c.ck_patches_in_printed; put patch_extra c.ck_patch_extra;
  ctx.counter <- c.ck_counter; sum_counter := c.ck_sum_counter; trip_conditions := c.ck_trip_conditions;
  (c.ck_body, c.ck_span)

(* The tables a scheduled body's declared-step loops step by (`declared_step` registers the
   derived ones while P6 schedules the unit). *)
let step_tables (p : S.prog) : string list =
  let rec go acc = function
    | S.ForRange (_, _, _, Arr (t, _), b) -> go (if List.mem t acc then acc else t :: acc) b
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> go acc b
    | S.Seq (a, b) -> go (go acc a) b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> go acc b) acc arms
    | S.Skip | S.Op _ | S.Call _ -> acc in
  go [] p

(* A checkpoint written without the tables its unit registered (Sysc: `.tables`): the step
   tables its scheduled body reads and no unit has registered are derived again from the unit's
   loops, as P6 derived them (the callees' spans are restored before it).  false: one is still
   missing, and the unit is scheduled again. *)
let rederive_step_tables ctx (u : unit_) (body : S.prog) : bool =
  let needed = List.filter (fun t -> not (Hashtbl.mem Sys_ast.listing_tables t)) (step_tables body) in
  let rec go p = match p with
    | For (v, _, _, b) ->
        (match List.filter (fun p -> p <> Skip) (items b) with
         | [ Cases (Arr (t, _), _) ] when List.mem (t ^ "Step") needed
                                         && not (Hashtbl.mem Sys_ast.listing_tables (t ^ "Step")) ->
             ignore (declared_step ctx v b)
         | _ -> ());
        go b
    | Seq _ -> List.iter go (items p)
    | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | Skip | Op _ | Call _ | Def _ | IDef _ -> () in
  if needed <> [] then go u.ubody;
  List.for_all (Hashtbl.mem Sys_ast.listing_tables) needed

let reset () =
  every_arm := [];
  spacelike_trips := false;
  spacelike_fine_now := false;
  merge_maintenance := false;
  set_bits := false;
  Hashtbl.reset point_tables;
  Hashtbl.reset bits_registered;
  software_frames := false;
  Hashtbl.reset ledger_writers;
  frames_only_loop := false;
  stream_records := false;
  sum_counter := 0;
  stream_decodes := false;
  derive_decoders := false;
  maintenance_routing := false;
  Hashtbl.reset deps;
  Hashtbl.reset dominates_memo;
  Array.fill profile 0 (Array.length profile) IM.empty;
  recursion_share := false;
  cap_share := 1;
  patch_maintenance := None;
  patch_measure := None;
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
  wide_loops := false;
  guard_windows := false;
  guard_cuts := false;
  case_windows := false;
  exact_clocks := false;
  bit_slots := false; parity_hulls := false;
  call_windows := false;
  gwin_depth := (-1);
  gwin_item := None;
  gwin_log := [];
  gwin_ok := true;
  memory_tails := false;
  Hashtbl.reset live_tails;
  Hashtbl.reset last_peaks;
  Array.fill unit_peaks 0 (Array.length unit_peaks) 0;
  Array.fill unit_symbolic 0 (Array.length unit_symbolic) false;
  Hashtbl.reset last_symbolic;
  decoder_bw_bound := None;
  derive_contracts := false;
  Hashtbl.reset printed_services;
  Hashtbl.reset patch_extra;
  Array.fill unit_printed 0 (Array.length unit_printed) 0;
  unit_fallback := [];
  holds := []; stmt_decoders := 0; streamed_placed := 0; longest_window := 0;
  Hashtbl.reset printed_fallbacks;
  box_env := [];
  busy_flag := false;
  busy_log := [];
  first_block := None;
  Hashtbl.reset printed_windows;
  c6_checked := 0;
  Hashtbl.reset prof_times;
  Hashtbl.reset occurs_memo;
  occurs_entries := 0;
  Hashtbl.reset clean_memo;
  exact_ranks := [];
  min_arms := false;
  reuse_instances := false;
  Hashtbl.reset instantiated;
  pack_calls := false;
  closed_spans := false;
  actual_services := false;
  yield_decodes := false;
  fp_guards := false;
  Hashtbl.reset footprints;
  Hashtbl.reset contract_footprints;
  Hashtbl.reset live_peaks;
  Hashtbl.reset live_peak_exprs;
  unit_sym_sizes := [];
  unit_live_peak := (Some 0);
  unit_peak_exact := true;
  Hashtbl.reset peak_exact;
  live_offset := 0;
  unit_patch_peak := (Some 0);
  patch_offset := 0;
  Hashtbl.reset printed_patch_peaks;
  Hashtbl.reset contract_services;
  current_unit := "";
  current_unit_name := "";
  prof_open := [];
  prof_last_live := 0.;
  prof_last_sizes := 0.;
  unit_contract := None;
  unit_derived := false;
  PhysProg.reset summary_memo;
  win_depth := 0;
  win_item := None;
  win_log := [];
  win_ok := true;
  Hashtbl.reset windows;
  pipeline_loops := false;
  pipelined_inside := [];
  pipelined_plain := [];
  adaptive_pitch := false;
  adaptive_cap := max_int;
  enclosing_loops := [];
  independent_trips := false;
  trips_cap := max_int;
  trip_conditions := [];
  pack_loops := false;
  barrier_calls := 0;
  trip_clocks := false;
  dyadic_clocks := false;
  level_clocks := false;
  unit_share := 1;
  share_units := None;
  bounded_peaks := false;
  fp_limit_ref := 4096;
  coarse_footprints := false;
  printed_reservations := false;
  split_hulls := false;
  fp_why := None;
  last_body := (0, []);
  last_presence := None;
  Hashtbl.reset frame_facts;
  current_frames := [];
  binders_in_scope := []
