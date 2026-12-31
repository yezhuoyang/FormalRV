(* P2 expand, decoding of complete rounds and the maintenance of idle blocks. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Round_helpers

(* The decode of `rounds` complete syndrome rounds of invented group `syn` from element
   `off`, as decoder jobs whose input fits the classical bandwidth times the decoder
   latency (Decode_batch).  When one round
   alone exceeds that product, each job is one round.  Authored decodes are not split. *)
(* the most decode jobs a re-encoding writes out instead of looping over them *)
let job_unroll = 64

(* `per`: the checks of one round, every declared check unless a check phase's round is
   decoded (YOKED_COLD_STORAGE_PROPOSAL.md, P3). *)
let job_limit ?per (e : env) : int =
  let m = e.machine in
  let per = match per with Some p -> p | None -> per_round e in
  match
    Decode_batch.rounds_per_job ~bits_per_us:m.Sysc_machine.classical_bw ~latency_ns:m.Sysc_machine.decoder_ns
      ~checks:per
  with
  | Ok l -> l
  | Error _ -> 1

let decode_jobs ?per (e : env) (rounds : idx) (syn : string) (off : idx) : prog =
  let limit = job_limit ?per e in
  let per = match per with Some p -> p | None -> per_round e in
  match fold rounds with
  | Lit 0 -> Skip
  | Lit r when r <= limit -> Op (Decode (Lit r, [ BI (syn, off, Lit (r * per)) ], None))
  | Lit r ->
      seq_all
        (List.init (Decode_batch.count r limit) (fun j ->
             let size = Decode_batch.size r limit j in
             Op
               (Decode
                  (Lit size, [ BI (syn, fold (Add (off, Lit (j * limit * per))), Lit (size * per)) ], None))))
  | r ->
      (* r / limit full jobs (every trip alike, so the loop needs no trip clock), then the
         remainder r % limit as one more job when it is nonzero *)
      let j = fresh e "rv_job" in
      let full = fold (Div (r, Lit limit)) and rest = fold (Mod (r, Lit limit)) in
      let tail = fold (Add (off, Mul (full, Lit (limit * per)))) in
      seq_all
        [
          For
            ( j,
              Lit 0,
              full,
              Op
                (Decode
                   ( Lit limit,
                     [ BI (syn, fold (Add (off, Mul (Var j, Lit (limit * per)))), Lit (limit * per)) ],
                     None )) );
          when_present e
            (fold (Sub (Lit 1, Sub (Lit 1, rest))))
            (Op (Decode (rest, [ BI (syn, tail, fold (Mul (rest, Lit per))) ], None)));
        ]

(* `--maintenance explicit`: while an extraction runs
   `rounds` rounds, every other block of the unit's data register gets the same rounds of its
   checks, decoded in jobs, so an idle block is not left uncorrected.  [covered] lists the
   extracted blocks with the presence of each.  The machine then needs no background
   maintenance service. *)
let explicit_maintenance = ref false

(* The idle patch indices of [0, count), as disjoint ranges between the covered indices:
   [0, min e) and, for each first occurrence e_i, [e_i + 1, next_i)
   with next_i the least covered index above e_i, or count.  Monus arithmetic makes the
   ranges correct for any order, repetition, or index at or above count. *)
let idle_segments (count : idx) (excl : idx list) : (idx * idx) list =
  let sub a b = fold (Sub (a, b)) and add a b = fold (Add (a, b)) and mul a b = fold (Mul (a, b)) in
  let gt a b = sub (Lit 1) (sub (Lit 1) (sub a b)) in
  let lower a b = sub a (sub a b) in
  let indexed = List.mapi (fun i x -> (i, x)) excl in
  let segment (i, x) =
    let first =
      List.fold_left
        (fun acc (j, f) -> if j >= i then acc else mul acc (add (gt f x) (gt x f)))
        (Lit 1) indexed
    in
    let next =
      List.fold_left
        (fun acc (j, f) -> if j = i then acc else lower acc (sub count (mul (gt f x) (sub count f))))
        count indexed
    in
    let lo = add x (Lit 1) in
    (lo, add lo (mul first (sub next lo)))
  in
  (Lit 0, List.fold_left lower count excl) :: List.map segment indexed

(* The scheduled span (ns) of each round helper of a multi-code file, compiled on its own before
   P2 when maintenance is explicit (Sysc.compile; the same passes as an emitted helper). *)
let helper_spans : (string, int) Hashtbl.t = Hashtbl.create 16

let helper_span (name : string) : int =
  match Hashtbl.find_opt helper_spans name with
  | Some s -> s
  | None ->
      refuse
        "explicit maintenance of a multi-code file needs the scheduled span of the round helper `%s`, and it \
         was not compiled"
        name

(* ceil(rounds * wall / span): the rounds of a helper of span [span] that cover [rounds] rounds of
   span [wall]; exactly [rounds] when the spans are equal. *)
let covering_rounds (rounds : idx) ~(wall : idx) ~(span : int) : idx =
  if fold wall = Lit span then rounds
  else fold (Div (Add (Mul (rounds, wall), Lit (span - 1)), Lit (max 1 span)))

(* What the idle cadence of one multi-code extraction assumed about the schedule: the loops of
   its slots (by binder) end within [cc_wall] ns of the first one's start.  Checked on the
   scheduled units after P6 (Sysc.compile, "C6 idle cadence"): the scheduler places the slot
   loops, P2 does not. *)
type cadence_cert = { cc_unit : string; cc_loops : string list; cc_wall : idx }

let cadence_certs : cadence_cert list ref = ref []

(* Explicit maintenance of one register of blocks of [code]: [count] blocks from patch
   [data_base], block at patch p addressed at [address p].  [wall] (multi-code files only): the
   scheduled span of one extraction round, the sum of the spans of the helpers its slots run
   (the scheduler runs the slot loops one after another); an idle block then gets the rounds of
   its own helpers that cover the extraction's wall time, rounds * wall, instead of [rounds]
   (in a single-code file every span is the same). *)
let maintain_register ?phase ?wall (e : env) ~(code : Code.block) ~(count : idx) ~(data_base : idx)
    ~(address : idx -> idx) (rounds : idx) (covered : (idx * idx) list) : prog =
  if fold rounds = Lit 0 || fold count = Lit 0 then Skip
  else begin
    (* a block whose slot is surely present is covered; one under a symbolic presence is
           maintained too (an over-count, never an omission) *)
    let excl =
      List.filter_map
        (fun (present, x) -> if fold present = Lit 1 then Some (fold (Sub (x, data_base))) else None)
        covered
    in
    (* `trips` rounds of `helper` (`per` checks each) on every block but `excl`, decoded
           in jobs *)
    let maintain ~helper ~per ~trips excl =
      let width = fold (Mul (trips, Lit per)) in
      let syn = fresh e "s" and work = fresh e "w" in
      let block (pi : idx) =
        let v = fresh e "rv_maint_round" in
        let patch = fold (Add (data_base, pi)) and off = fold (Mul (pi, width)) in
        seq_all
          [
            For
              ( v,
                Lit 0,
                trips,
                Call
                  ( helper,
                    [
                      address patch;
                      fold (Add (Add (Var (base_var work), off), Mul (Var v, Lit per)));
                      fold (Add (Add (Var (base_var syn), off), Mul (Var v, Lit per)));
                    ] ) );
            decode_jobs ~per e trips syn off;
          ]
      in
      let defs =
        [ IDef (syn, fold (Mul (count, width)), Syn); Def (work, fold (Mul (count, width)), GFrame) ]
      in
      match excl with
      | [ x ] ->
          (* one covered block, inside the register (it is one of its blocks): count - 1
                 trips, trip q maintaining block q + [q >= x], so the loop's length does not
                 move with x *)
          let q = fresh e "rv_maint_slot" in
          let skip = fold (Sub (Lit 1, Sub (Lit 1, Sub (Add (Var q, Lit 1), x)))) in
          seq_all (defs @ [ For (q, Lit 0, fold (Sub (count, Lit 1)), block (fold (Add (Var q, skip)))) ])
      | _ ->
          seq_all
            (defs
            @ List.filter_map
                (fun (lo, hi) ->
                  if fold (Sub (hi, lo)) = Lit 0 then None
                  else
                    let p = fresh e "rv_maint_patch" in
                    Some (For (p, lo, hi, block (Var p))))
                (idle_segments count excl))
    in
    let tag = code_tag code in
    match code.Code.phases with
    | [] ->
        let helper = round_helper_name ?code:tag ~port:false None in
        use_helper e helper;
        let trips =
          match wall with
          | None -> rounds
          | Some wall -> covering_rounds rounds ~wall ~span:(helper_span helper)
        in
        maintain ~helper ~per:(Code.check_count code) ~trips excl
    | phases ->
        (* A phased code (YOKED_COLD_STORAGE_PROPOSAL.md, P3): each phase with its own round
               helper and decode jobs.  A period-1 phase runs every one of the `rounds` rounds;
               a phase of period P runs once every P rounds, at rounds 0, P, 2P, ... below
               `rounds`: ceil(rounds / P) times, so a short extraction still maintains it (an
               over-count, never an omission).  The extracted blocks are covered only for the
               phase the extraction measures (all phases when it measures every check).
               With [wall] (multi-code), `rounds` above is counted in base rounds: the period-1
               phase's (else the phase with the shortest helper, which counts the most rounds),
               ceil(rounds * wall / its span) of them; so an extraction of another phase, or of
               every check, keeps the cadence its own wall time asks for. *)
        let base_rounds =
          match wall with
          | None -> rounds
          | Some wall ->
              let span (ph : Code.phase) =
                helper_span (round_helper_name ?code:tag ~port:false (Some ph.Code.pname))
              in
              let base =
                match List.find_opt (fun (ph : Code.phase) -> fold ph.Code.period = Lit 1) phases with
                | Some ph -> span ph
                | None -> List.fold_left (fun m ph -> min m (span ph)) max_int phases
              in
              covering_rounds rounds ~wall ~span:base
        in
        seq_all
          (List.map
             (fun (ph : Code.phase) ->
               let helper = round_helper_name ?code:tag ~port:false (Some ph.Code.pname) in
               use_helper e helper;
               let per = List.length (Code.phase_checks code (Some ph.Code.pname)) in
               let trips =
                 match fold ph.Code.period with
                 | Lit 1 -> base_rounds
                 | p -> fold (Div (Add (base_rounds, Sub (p, Lit 1)), p))
               in
               let covers = match phase with None -> true | Some q -> q = ph.Code.pname in
               maintain ~helper ~per ~trips (if covers then excl else []))
             phases)
  end

let idle_maintenance ?phase (e : env) (rounds : idx) (covered : (idx * idx) list) : prog =
  match e.data_count with
  | _ when not !explicit_maintenance -> Skip
  | None -> Skip
  | Some count ->
      maintain_register ?phase e ~code:e.code ~count ~data_base:e.data_base
        ~address:(fun patch -> fold (Mul (patch, Lit (n_of e))))
        rounds covered

(* Multi-code (P2-sys): every data family of the unit, with its own code's helpers and cadence;
   [covered] names each extracted block's family.  A family's patches are its global indices
   (Qec_families: every gadget keeps the global binding), so its register starts at patch 0. *)
let idle_maintenance_families ?phase (e : env) ~(wall : idx) (rounds : idx)
    (covered : (string * idx * idx) list) : prog =
  if not !explicit_maintenance then Skip
  else
    match e.families with
    | None -> Skip
    | Some fs ->
        seq_all
          (List.map
             (fun (fam, count) ->
               let code = code_of_family e fam in
               let address patch =
                 family_address e
                   {
                     Qec_ast.lfam = fam;
                     patch;
                     logical = Lit 0;
                     lkind = Qppm_ast.Z;
                     bound_depth = 0;
                     lsel = None;
                   }
               in
               ignore fs;
               maintain_register ?phase ~wall e ~code ~count ~data_base:(Lit 0) ~address rounds
                 (List.filter_map
                    (fun (f, present, x) -> if f = fam then Some (present, x) else None)
                    covered))
             e.family_counts)

(* The binder of `reencode`'s round loops; the scheduler's `late-prep` knows them by it. *)
let reencode_binder = "rv_round"

(* `r` rounds of the declared checks on one block, into fresh invented syndrome
   bits, and their decode: the re-encoding after a preparation or a destructive
   read.  The workspace is a frame the helper requests from.  [code]: the block's code (the
   file's one code, or in a multi-code file its family's). *)
let reencode ?code (e : env) ~(port : bool) (base : idx) : prog =
  let code = Option.value ~default:e.code code in
  let r = Code.rounds code and per = Code.check_count code in
  let helper = round_helper_name ?code:(code_tag code) ~port None in
  use_helper e helper;
  let syn = fresh e "s" and work = fresh e "w" and v = fresh e reencode_binder in
  let round at =
    Call
      ( helper,
        [
          base;
          fold (Add (Var (base_var work), Mul (at, Lit per)));
          fold (Add (Var (base_var syn), Mul (at, Lit per)));
        ] )
  in
  let limit = job_limit ~per e in
  let body =
    if r <= limit then [ For (v, Lit 0, Lit r, round (Var v)); decode_jobs ~per e (Lit r) syn (Lit 0) ]
    else begin
      (* job by job, each job's rounds then its decode, so one job's decode can run while
         the next job's rounds do *)
      let j = fresh e "rv_job" and full = r / limit and rest = r mod limit in
      let job (jx : idx) =
        seq_all
          [
            For (v, Lit 0, Lit limit, round (Add (Mul (jx, Lit limit), Var v)));
            Op (Decode (Lit limit, [ BI (syn, fold (Mul (jx, Lit (limit * per))), Lit (limit * per)) ], None));
          ]
      in
      (* a few jobs are written out, so they share one segment and a job's decode can run
         beside the next job's rounds; `unroll-small` keeps longer loops whole *)
      (if full <= job_unroll then List.init full (fun i -> job (Lit i))
       else [ For (j, Lit 0, Lit full, job (Var j)) ])
      @
      if rest = 0 then []
      else
        let w = fresh e reencode_binder in
        [
          For (w, Lit 0, Lit rest, round (Add (Lit (full * limit), Var w)));
          Op (Decode (Lit rest, [ BI (syn, Lit (full * limit * per), Lit (rest * per)) ], None));
        ]
    end
  in
  seq_all ([ IDef (syn, Lit (r * per), Syn); Def (work, Lit (r * per), GFrame) ] @ body)

let reset () =
  Hashtbl.reset helper_spans;
  cadence_certs := []
