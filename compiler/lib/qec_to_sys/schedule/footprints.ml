(* P6 schedule, call footprints: the qubits and records a unit touches, in its formals. *)

open Gexpr
open Sysc_ir
open Service_demand
open Dependences
open Service_load
open Derived_contract
open Schedule_profile
open Span_bounds

(* Call footprints (optimization `pack-calls`, design 4.6a)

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
   the item may run beside it (a decode between two extraction rounds does not hold
   the next round back).  A later plain decode does not count, since it yields in turn;
   the last decode of a segment keeps its plain form. *)
let yield_decodes = ref false

(* `fguard`: (hi, lo) pairs, each a loop around the entry's accesses that must run (hi > lo)
   for any of them to happen; filled only under `independent-trips` (empty otherwise), and read
   only by its independence proof *)
type fp = { fspace : string; fbase : idx; flen : idx; fwrite : bool; fopen : bool; fguard : (idx * idx) list }

(* a footprint entry as the dependences read it *)
let access_of (f : fp) : access =
  { space = f.fspace; sp = Linear_terms.span_of f.fbase f.flen; write = f.fwrite }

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
   so they all keep the gap. *)
let ledger_writers : (string, unit) Hashtbl.t = Hashtbl.create 16

let rec writes_ledger (p : prog) : bool =
  match p with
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
  | first :: _ -> (
      match first with
      | Guard _ | GuardNot _ | Op (Frame _) -> true
      (* not a loop: its trips are laid from the loop's origin, so a lead before its body would move every trip *)
      | Cases (_, arms) -> List.exists (fun (_, b) -> starts_with_ledger b) arms
      | _ -> false)

(* ... and how far after a trip's start its first operation may lie: a leading loop of the body that writes the
   ledger may run no trip (Jacinto2026's and Beverland2022's semiclassical readouts: the guards on earlier outcomes,
   none in the first trip), and the ns after it still moves what follows.  The VM lays a loop's last region from its
   first event and for the sum of its steps, so the loop may end that much after the sum; what follows a loop that
   writes the ledger waits for it too. *)
let rec ledger_lead (body : prog) : int =
  let rec go n = function
    | (For (_, _, _, b) as it) :: rest when writes_ledger it -> go (n + 1 + ledger_lead b) rest
    | _ -> n
  in
  go 0 (List.filter (fun q -> q <> Skip) (items body))

(* ... and the span of a `case` whose arms neither provably bounds.  The ledger's ns make arms otherwise
   equal differ by a few ns (one arm 2^kL trips of 2^kH, the other 2^kH of 2^kL), and the sum of the arms
   doubles the case.  Atoms denote naturals, so the coefficient-wise maximum of the arms' sums of atoms
   bounds both arms. *)
let case_max (a : idx) (b : idx) : idx =
  let rec summands k e acc =
    match e with
    | Add (x, y) -> summands k x (summands k y acc)
    | Mul (Lit c, x) | Mul (x, Lit c) -> summands (k * c) x acc
    | Lit n -> ("", Lit 1, k * n) :: acc
    | e -> (Linear_terms.atom_name e, e, k) :: acc
  in
  let coeffs e =
    List.fold_left
      (fun m (key, at, k) ->
        let k0 = match List.assoc_opt key m with Some (_, k0) -> k0 | None -> 0 in
        (key, (at, k0 + k)) :: List.remove_assoc key m)
      [] (summands 1 e [])
  in
  if not !software_frames then Sysc_alloc.wmax a b
  else
    match (fold a, fold b) with
    | Lit x, Lit y -> Lit (max x y)
    | x, y when Polynomial_forms.geq x y -> x
    | x, y when Polynomial_forms.geq y x -> y
    | x, y ->
        let cx = coeffs x and cy = coeffs y in
        if List.exists (fun (_, (_, k)) -> k < 0) (cx @ cy) then Sysc_alloc.wmax x y
        else
          let keys = List.sort_uniq compare (List.map fst cx @ List.map fst cy) in
          Sysc_alloc.exact
            (List.fold_left
               (fun acc key ->
                 let at, k =
                   match (List.assoc_opt key cx, List.assoc_opt key cy) with
                   | Some (at, i), Some (_, j) -> (at, max i j)
                   | Some (at, i), None | None, Some (at, i) -> (at, i)
                   | None, None -> (Lit 0, 0)
                 in
                 if k = 0 then acc else Add (acc, Mul (Lit k, at)))
               (Lit 0) keys)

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
   unit counts its literal requests and records the symbolic sizes; its peak is then
   the expression `literal peak + the sum of those sizes` in its formals (every symbolic request
   taken as held at the literal peak: an upper bound), and a caller reads it at the call's
   arguments (`peak_at`).  The unit's own live-budget refusals see only the literal count; the
   VM judges the qubits. *)
let bounded_peaks = ref false
let unit_sym_sizes : idx list ref = ref []
let live_peak_exprs : (string, idx) Hashtbl.t = Hashtbl.create 16

let exact_peak (name : string) : int option =
  if Hashtbl.find_opt peak_exact name = Some true then Option.join (Hashtbl.find_opt live_peaks name)
  else None

let live_offset = ref 0

let note_peak (v : int option) =
  unit_live_peak :=
    match (!unit_live_peak, v) with Some p, Some v -> Some (max p (!live_offset + v)) | _ -> None

(* `derive-contracts`: the most qubits of maintained patches a unit holds at once, its callees'
   included (None: unknown).  The VM charges a live patch's background maintenance (the load and
   the measure qubits of `spec maintenance`) to the frame that holds it, so the printed contract
   adds that load for this many blocks; the scheduler reserves no maintenance load. *)
let unit_patch_peak : int option ref = ref (Some 0)
let patch_offset = ref 0

let note_patch (v : int option) =
  if !derive_contracts then
    unit_patch_peak :=
      match (!unit_patch_peak, v) with Some p, Some v -> Some (max p (!patch_offset + v)) | _ -> None

let printed_patch_peaks : (string, int option) Hashtbl.t = Hashtbl.create 16
let contract_services : (string, int array) Hashtbl.t = Hashtbl.create 16

(* Option `merge-maintenance` (off by default; the VM's rule is in
   docs/design/VM_MERGE_MAINTENANCE_PROPOSAL.md): a call of a block's round helper measures every check of that block, so while it
   runs it is that block's maintenance round, and the block's maintenance, already held for it (a data
   block's for the whole run, `background_reserve`; a live patch's from its request to its release,
   `patch-loads`), is not charged again.  Its services are the contract's less one block's maintenance
   load (`patch_maintenance`) in the rates of a round: gates, classical data, routing and ancilla
   bandwidth.  Not its decoders (the block's last background batch may still be decoding when the call
   starts), its factories or routes; its qubits are not a service here, and its measure qubits are its own. *)
let merge_maintenance = ref false
let credited_services = [ 0; 3; 4; 5 ]

let call_services (name : string) : int array option =
  match (Hashtbl.find_opt contract_services name, !patch_maintenance) with
  | Some d, Some (_, load) when !merge_maintenance && Expand_env.round_helper_kind name <> None ->
      Some
        (Array.mapi
           (fun i x ->
             if List.mem i credited_services && i < Array.length load then max 0 (x - load.(i)) else x)
           d)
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
   entry, `b = X + 3*((n - 1) - (n - 2)) + 4` and `e = X + 3*(n - 1) + 5` over 12 trips, is
   40 + 98 - 4 = 134 blocks for a step that writes 98, wider than a lane's 105 *)
let split_hulls = ref false

let hull_over (v : string) (lo : idx) (hi : idx) (f : fp) : fp option =
  let mentions e = List.mem v (expr_vars e) in
  (* the loop must run for the entry's accesses to happen; a guard of an inner loop that reads
     v is dropped (it held for some trip, not for every one) *)
  let f =
    if not !fp_guards then f
    else
      let g = List.filter (fun (h, l) -> not (mentions h || mentions l)) f.fguard in
      { f with fguard = (if mentions lo || mentions hi then g else (hi, lo) :: g) }
  in
  if not (mentions f.fbase || mentions f.flen) then Some f
  else
    (* equal linear forms are equal naturals *)
    let top =
      match f.flen with
      | Sub (e, b) when !split_hulls && Linear_terms.split b = Linear_terms.split f.fbase -> e
      | _ -> Add (f.fbase, f.flen)
    in
    match
      ( prof "footprint extremes" (fun () -> Gexpr.extremes ~v ~lo ~hi f.fbase),
        prof "footprint extremes" (fun () -> Gexpr.extremes ~v ~lo ~hi top) )
    with
    | Some (l, _), Some (_, h) ->
        (* the length exactly simplified: `(14s + 393) - (14s + 379)` is 14.  Left as a monus,
           an enclosing loop's hull bounds its two sides apart (interval arithmetic), and a
           band of 27 * 14 bits is hulled to 742 *)
        Some { f with fbase = fold l; flen = clean (Sub (h, l)) }
    | _ -> None

(* A round helper is built frame-local: the printer adds `abase` to its check ancillas and
   `cbase` to its syndrome bits (Sys_census.extraction_body_for_export).  Its footprint takes
   the same shift; every other unit's addresses are explicit. *)
type frame = { qa : idx -> idx; syn : idx -> idx }

let no_frame = { qa = Fun.id; syn = Fun.id }

let round_frame =
  { qa = (fun e -> fold (Add (Var "abase", e))); syn = (fun e -> fold (Add (Var "cbase", e))) }

let op_footprint ?(fr = no_frame) (o : op) : fp list option =
  let q opn = function
    | QD e -> { fspace = "data"; fbase = e; flen = Lit 1; fwrite = true; fopen = opn; fguard = [] }
    | QA e -> { fspace = "ancilla"; fbase = fr.qa e; flen = Lit 1; fwrite = true; fopen = opn; fguard = [] }
    | QP e -> { fspace = "ancilla"; fbase = e; flen = Lit 1; fwrite = true; fopen = opn; fguard = [] }
    | QG (g, _) -> refuse "an unallocated group `%s` reached scheduling" g
  in
  let b write = function
    | BA (Syn, base, n) ->
        {
          fspace = ckind_pretty Syn;
          fbase = fr.syn base;
          flen = n;
          fwrite = write;
          fopen = false;
          fguard = [];
        }
    | BA (k, base, n) ->
        { fspace = ckind_pretty k; fbase = base; flen = n; fwrite = write; fopen = false; fguard = [] }
    | BS (r, i) ->
        {
          fspace = "source " ^ Qppm_ast.creg_pretty r;
          fbase = i;
          flen = Lit 1;
          fwrite = write;
          fopen = false;
          fguard = [];
        }
    | bd -> refuse "unallocated band %s" (band_pretty bd)
  in
  match o with
  | ReqA (base, n, _) ->
      Some
        ({ fspace = "ancilla"; fbase = fr.qa base; flen = n; fwrite = true; fopen = true; fguard = [] }
        ::
        (if !software_frames then
           [
             {
               fspace = target_space "ancilla";
               fbase = fr.qa base;
               flen = n;
               fwrite = true;
               fopen = false;
               fguard = [];
             };
           ]
         else []))
  | RelA (base, n, _) ->
      Some
        ({ fspace = "ancilla"; fbase = fr.qa base; flen = n; fwrite = true; fopen = false; fguard = [] }
        ::
        (if !software_frames then
           [
             {
               fspace = target_space "ancilla";
               fbase = fr.qa base;
               flen = n;
               fwrite = true;
               fopen = false;
               fguard = [];
             };
           ]
         else []))
  | Magic (_, out, work) -> Some (List.map (q false) out @ List.map (q true) work)
  | Decode (_, bs, _) -> Some (List.map (b true) bs)
  | Frame (bs, sites) when !software_frames ->
      Some
        (List.map (b false) bs
        @ [
            {
              fspace = ledger_space;
              fbase = Lit 0;
              flen = Lit 1;
              fwrite = sites = [];
              fopen = false;
              fguard = [];
            };
          ]
        @ List.map
            (fun (x, _) ->
              let f = q false x in
              { f with fspace = target_space f.fspace; fwrite = false })
            sites)
  | Frame (bs, sites) -> Some (List.map (b false) bs @ List.map (fun (x, _) -> q false x) sites)
  | Parity (v, n, _, bs, d, _) ->
      (* a small literal family: each member band exactly (as `accesses` reads them) *)
      let reads =
        List.concat_map
          (fun x ->
            match family_members n with
            | Some ks -> List.map (fun k -> Some (b false (band_at v k x))) ks
            | None -> (
                match if !Expand_windows.layered_windows then table_hull v n x else None with
                | Some h -> [ Some (b false h) ]
                | None -> [ hull_over v (Lit 0) n (b false x) ]))
          bs
      in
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
type cgroup = {
  mutable g0 : fp;
  mutable glo : int;
  mutable givs : (int * int) list;
  mutable gguard : (idx * idx) list;
}

(* `closed-spans`: an entry's closed base or length (a sum, a listing-table read) as its value,
   so the overlap prover reads it as a number; and a length that is a number only under the
   unit's own facts (a truncated subtraction its `requires` keeps from truncating), as that
   number: the footprint is summarized inside the unit's facts, a caller's comparison is not *)
let fold_closed (f : fp) : fp =
  let c e = match Sysc_ir.closed_value e with Some n -> Lit n | None -> e in
  if not !Sysc_ir.closed_spans then f
  else
    let f = { f with fbase = c f.fbase; flen = c f.flen } in
    match lit f.flen with
    | Some _ -> f
    | None -> (
        (* the exact linear form under the facts: no atom left means every truncated subtraction
         was proved not to truncate *)
        match Exact_forms.exact f.flen with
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
  List.exists
    (fun p -> String.starts_with ~prefix:p name)
    [ "spacelikeTrip_"; "spacelikeFirst_"; "spacelikeLast_" ]

let compress (fps : fp list) : fp list option =
  prof "footprint compress" @@ fun () ->
  let fps = List.map fold_closed fps in
  if profiling then List.iter (fun _ -> prof_count "footprint entries calls") fps;
  let groups = Hashtbl.create 16 and keys = ref [] and rest = ref [] in
  List.iter
    (fun f ->
      let sp = prof "footprint span_of" (fun () -> Linear_terms.span_of f.fbase f.flen) in
      match sp.Linear_terms.len with
      | Some 0 -> ()
      | Some n -> (
          let key = (f.fspace, f.fwrite, f.fopen, sp.Linear_terms.sig_) in
          let lo = sp.Linear_terms.lo in
          match Hashtbl.find_opt groups key with
          | None ->
              keys := key :: !keys;
              Hashtbl.replace groups key { g0 = f; glo = lo; givs = [ (lo, lo + n) ]; gguard = f.fguard }
          | Some g ->
              (* under `independent-trips`: a run keeps its members' loop guards only when they all agree *)
              if !fp_guards && g.gguard <> f.fguard then g.gguard <- [];
              if lo < g.glo then (
                g.g0 <- f;
                g.glo <- lo);
              g.givs <- (lo, lo + n) :: g.givs)
      | None -> rest := f :: !rest)
    fps;
  (* Overlapping runs are merged.  Adjacent runs are kept apart while the footprint stays small,
     so each keeps its own port window (a trip's carry records, written last, are then not one
     run with the records it reads first); a large footprint merges them too. *)
  let groups =
    List.rev_map
      (fun key ->
        let g = Hashtbl.find groups key in
        (g, List.sort compare_ints g.givs))
      !keys
  in
  let runs adjacent ivs =
    List.fold_left
      (fun acc (a, e) ->
        match acc with
        | (a', e') :: tl when a < e' || (adjacent && a = e') -> (a', max e e') :: tl
        | _ -> (a, e) :: acc)
      [] ivs
  in
  let merged adjacent =
    List.concat_map
      (fun ((g : cgroup), ivs) ->
        let f0 = if !fp_guards then { g.g0 with fguard = g.gguard } else g.g0 in
        List.map
          (fun (a, e) -> { f0 with fbase = fold (Add (f0.fbase, Lit (a - g.glo))); flen = Lit (e - a) })
          (runs adjacent ivs))
      groups
  in
  let rest =
    if not !fp_guards then List.sort_uniq compare !rest
    else begin
      (* the same entries as without guards (an entry met under two guard sets is one entry,
         kept with its guards only when they agree) *)
      let g = Hashtbl.create 16 in
      List.iter
        (fun f ->
          let k = { f with fguard = [] } in
          Hashtbl.replace g k
            (match Hashtbl.find_opt g k with
            | None -> f.fguard
            | Some x when x = f.fguard -> x
            | Some _ -> []))
        !rest;
      List.map
        (fun k -> { k with fguard = Hashtbl.find g k })
        (List.sort_uniq compare (List.map (fun f -> { f with fguard = [] }) !rest))
    end
  in
  (* the runs are counted before any entry is built: a large footprint builds only its merged ones *)
  let n_fine = List.fold_left (fun acc (_, ivs) -> acc + List.length (runs false ivs)) 0 groups in
  let all =
    if n_fine + List.length rest <= if !spacelike_fine_now then spacelike_fine_limit else fine_limit then
      List.rev_append (List.rev (merged false)) rest
    else List.rev_append (List.rev (merged true)) rest
  in
  (* with `coarse-footprints` a footprint is hulled above 512 entries, the most `independent-trips`
     compares *)
  if List.length all <= if !coarse_footprints then min 512 !fp_limit_ref else !fp_limit_ref then Some all
  else if not !coarse_footprints then None
  else begin
    (* `coarse-footprints`: over the limit, each group (one space, mode and address signature) is
       one entry, the hull of its runs: a superset of every access it had *)
    let hulls =
      List.map
        (fun ((g : cgroup), ivs) ->
          let hi = List.fold_left (fun m (_, e) -> max m e) g.glo ivs in
          let f0 = if !fp_guards then { g.g0 with fguard = g.gguard } else g.g0 in
          { f0 with flen = Lit (hi - g.glo) })
        groups
    in
    let all = List.rev_append hulls rest in
    if List.length all > !fp_limit_ref then None else Some all
  end

(* SYSC_FP_TRACE=1: the first construct that left a unit without a footprint *)
let fp_why : string option ref = ref None

let fp_fail (m : string) =
  if !fp_why = None then fp_why := Some m;
  None

let rec summarize_node ?(fr = no_frame) ?(table = footprints) (formals : (string, string list) Hashtbl.t)
    (p : prog) : fp list option =
  let ( let* ) = Option.bind in
  let summarize = summarize_node ~fr ~table in
  let all ps =
    List.fold_left
      (fun acc p ->
        let* a = acc in
        let* b = summarize formals p in
        Some (List.rev_append b a))
      (Some []) ps
  in
  match p with
  | Skip -> Some []
  | Seq _ ->
      let* fps = all (items p) in
      compress fps
  | Op o -> op_footprint ~fr o
  | For (v, lo, hi, body) ->
      let* fps = summarize formals body in
      let hs = List.map (hull_over v lo hi) fps in
      if List.mem None hs then
        fp_fail
          (Printf.sprintf "loop over %s < %s: an address not hulled (%s)" v (pp hi)
             (match List.find_opt (fun (_, h) -> h = None) (List.combine fps hs) with
             | Some (f, _) -> f.fspace ^ " " ^ pp f.fbase
             | None -> "?"))
      else compress (List.filter_map Fun.id hs)
  | Guard (bs, body) | GuardNot (bs, body) ->
      let* fps = summarize formals body in
      Some
        (List.map
           (fun b ->
             match b with
             | BA (Syn, base, n) ->
                 {
                   fspace = ckind_pretty Syn;
                   fbase = fr.syn base;
                   flen = n;
                   fwrite = false;
                   fopen = false;
                   fguard = [];
                 }
             | BA (k, base, n) ->
                 {
                   fspace = ckind_pretty k;
                   fbase = base;
                   flen = n;
                   fwrite = false;
                   fopen = false;
                   fguard = [];
                 }
             | BS (r, i) ->
                 {
                   fspace = "source " ^ Qppm_ast.creg_pretty r;
                   fbase = i;
                   flen = Lit 1;
                   fwrite = false;
                   fopen = false;
                   fguard = [];
                 }
             | bd -> refuse "unallocated band %s" (band_pretty bd))
           bs
        (* `software-frames`: the VM reads the whole table at a guard's start, so an update of another item
           issued by then must be complete by then; the guard writes the ledger, as its selector's read does *)
        @ (if !software_frames then
             [
               {
                 fspace = ledger_space;
                 fbase = Lit 0;
                 flen = Lit 1;
                 fwrite = true;
                 fopen = false;
                 fguard = [];
               };
             ]
           else [])
        @ fps)
  | Cases (_, arms) ->
      let* fps = all (List.map snd arms) in
      compress fps
  | Call (name, args) -> (
      match (Hashtbl.find_opt table name, Hashtbl.find_opt formals name) with
      | Some (Some fps), Some fs when List.length fs = List.length args ->
          let sub = List.combine fs args in
          prof "footprint call subst" (fun () ->
              Some
                (List.map
                   (fun f ->
                     {
                       f with
                       fbase = fold (subst_idx sub f.fbase);
                       flen = fold (subst_idx sub f.flen);
                       fguard =
                         List.map (fun (h, l) -> (fold (subst_idx sub h), fold (subst_idx sub l))) f.fguard;
                     })
                   fps))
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
   of ~1,700 gates) the unit's footprint would summarize the whole body a second time. *)
module PhysProg = Hashtbl.Make (struct
  type t = prog

  let equal = ( == )
  let hash = Hashtbl.hash
end)

type summary_key = {
  k_fr : frame;
  k_table : (string, fp list option) Hashtbl.t;
  k_formals : (string, string list) Hashtbl.t;
  k_ge : Linear_facts.form list;
  k_ne : Linear_facts.form list;
  k_ranks : string list;
}

let summary_memo : (summary_key * fp list option) list PhysProg.t = PhysProg.create 1024

let summarize ?(fr = no_frame) ?(table = footprints) (formals : (string, string list) Hashtbl.t) (p : prog) :
    fp list option =
  let ( let* ) = Option.bind in
  let memo (q : prog) : fp list option =
    match q with
    | Skip | Op _ -> summarize_node ~fr ~table formals q
    | _ when !Linear_bounds.fact_atoms || !Linear_facts.in_lemmas -> summarize_node ~fr ~table formals q
    | _ -> (
        let key =
          {
            k_fr = fr;
            k_table = table;
            k_formals = formals;
            k_ge = !Linear_facts.facts_ge;
            k_ne = !Linear_facts.facts_ne;
            k_ranks = !exact_ranks;
          }
        in
        let same ((k, _) : summary_key * fp list option) =
          k.k_fr == key.k_fr && k.k_table == key.k_table && k.k_formals == key.k_formals && k.k_ge == key.k_ge
          && k.k_ne == key.k_ne && k.k_ranks == key.k_ranks
        in
        let known = Option.value ~default:[] (PhysProg.find_opt summary_memo q) in
        match List.find_opt same known with
        | Some (_, r) -> r
        | None ->
            let r = summarize_node ~fr ~table formals q in
            let known = Option.value ~default:[] (PhysProg.find_opt summary_memo q) in
            PhysProg.replace summary_memo q ((key, r) :: known);
            r)
  in
  match p with
  | Seq _ ->
      (* as `summarize_node` reads a sequence: its items' footprints in order, compressed *)
      let* fps =
        List.fold_left
          (fun acc q ->
            let* a = acc in
            let* b = memo q in
            Some (List.rev_append b a))
          (Some []) (items p)
      in
      compress fps
  | _ -> memo p

let reset () =
  spacelike_trips := false;
  spacelike_fine_now := false;
  merge_maintenance := false;
  Hashtbl.reset ledger_writers;
  pack_calls := false;
  actual_services := false;
  yield_decodes := false;
  fp_guards := false;
  Hashtbl.reset footprints;
  Hashtbl.reset contract_footprints;
  Hashtbl.reset live_peaks;
  Hashtbl.reset live_peak_exprs;
  unit_sym_sizes := [];
  unit_live_peak := Some 0;
  unit_peak_exact := true;
  Hashtbl.reset peak_exact;
  live_offset := 0;
  unit_patch_peak := Some 0;
  patch_offset := 0;
  Hashtbl.reset printed_patch_peaks;
  Hashtbl.reset contract_services;
  current_unit := "";
  unit_contract := None;
  unit_derived := false;
  PhysProg.reset summary_memo;
  bounded_peaks := false;
  fp_limit_ref := 4096;
  coarse_footprints := false;
  printed_reservations := false;
  split_hulls := false;
  fp_why := None
