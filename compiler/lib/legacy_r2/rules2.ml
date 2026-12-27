(* ────────────────────────────────────────────────────────────────────────────
   rule table R2 :  .qec  →  .sysprog

   The exhaustive lower_reserved/lower_stmt_reserved matches define the supported
   cases. Missing cases are build errors; unsupported descriptors fail explicitly.

     Alloc / PrepPlus / PrepState → allocation and declared state preparation
     MergeOp with descriptor     → canonical product measurement circuit
     Extract                     → code-dependent routed check circuits
     Split                       → measure/consume the live surgery ancilla
     Decode / Magic / Frame      → named record/state/Pauli system operations
     PpmRot                      → retained symbolic rotation resource operation
     Seq / Call / For / Guard    → retained structural control flow
     Release                     → legacy corridor delimiter (no physical action)

   Ancilla and factory workspace releases are inserted by release_at_last_use;
   they are explicit operations, separate from the legacy QEC Release delimiter.
   Descriptor-free MergeOp, CondMerge and MergeBatch are refused, as are legacy
   Request/Release forms. Routing alone cannot implement a requested measurement.

   ## Owner's decision (D-b), and why it makes R2.6 AND R2.* Different things

     .qec      extraction appears only at a lattice-surgery seam
     .sysprog  plus parallel extraction + decoding for every idle logical qubit

   R2.6 lowers an extraction the SOURCE asked for.  R2.* inserts the ones the
   source could not express: at the `.qec` layer there is no parallelism, so an
   idle extraction there would be an unschedulable claim about everything
   happening at once.  Here it is one instruction with a start time.

   ## (D-a): no fault-tolerance claim is made here

   The CNOT order within a check is the user's — read off the declared code's
   stabiliser support, in declaration order.  Hook-error avoidance is NOT proved
   and is NOT claimed; owner's decision, recorded so its absence is a decision
   rather than an oversight.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Sys_ast

(* A new QEC constructor must not leave an unhandled lowering case. *)
[@@@warnerror "+8"]

exception Refuse2 of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refuse2 s)) fmt

(* ── §1.  The machine — latencies are the user's, supplied with the code. ─── *)

type machine =
  { gate1q_ns : int
  ; gate2q_ns : int
  ; measure_ns : int
  ; reset_ns : int
  ; route_latency_ns : int
  ; decoder_latency_ns : int
  ; magic_state_latency_ns : int
  ; factories : int
  (* [!!] `pauli_frame_update` has no declared field anywhere - not in the four
     languages, not in `FormalRV/System/Machine.lean`.  `mhdr` filled the slot
     with `gate1q_ns`, i.e. it aliased it, and every shipped listing carries that
     alias.  `None` keeps the alias, so the corpus is unchanged; a source that
     declares the field gets its own number.  An alias said out loud is a
     modelling choice; an alias said nowhere is a measurement that never
     happened. *)
  ; pauli_frame_ns : int option }

let default_machine =
  { gate1q_ns = 25; gate2q_ns = 50; measure_ns = 550; reset_ns = 250
  ; route_latency_ns = 1000; decoder_latency_ns = 10000
  ; magic_state_latency_ns = 135000
  ; factories = 1; pauli_frame_ns = None }

let frame_hold_ns (m : machine) =
  match m.pauli_frame_ns with Some ns -> ns | None -> m.gate1q_ns

(* Nominal opaque-service window, shared by lowering and schedule endpoints.
   This is not a physical rotation cost law. Refuse unrepresentable durations. *)
let rotation_hold_ns (m : machine) =
  checked_add m.magic_state_latency_ns m.decoder_latency_ns

let machine_header distance (m : machine) =
  [ Printf.sprintf "# schedule d=%d react=%d factories=%d" distance
      m.decoder_latency_ns m.factories
  ; Printf.sprintf
      "# holds gate1q=%d gate2q=%d measure=%d transit=%d request_ancilla=%d \
       request_magic=%d decode_syndrome=%d pauli_frame_update=%d"
      m.gate1q_ns m.gate2q_ns m.measure_ns m.route_latency_ns m.reset_ns
      m.magic_state_latency_ns m.decoder_latency_ns (frame_hold_ns m) ]

(* The exact IdleExtract window from QParamSpecSys.opHoldNsAt. Natural
   subtraction makes 1 + (rounds - 1) exactly max 1 rounds, also at zero.
   Its only subtraction has a constant right side, preserving loop bounds. *)
let idle_hold_idx (m : machine) (rounds : idx) : idx =
  let cycle = checked_add (checked_add (checked_mul 4 m.gate2q_ns) m.measure_ns) m.reset_ns in
  fold (Mul (Add (Lit 1, Sub (rounds, Lit 1)), Lit cycle))

(** The authored machine, field by field. The production driver first calls
    [Machine_decl.require_complete], so every machine input is explicit. This
    helper also permits partial overrides of [default_machine] for internal tests;
    those overrides are not accepted as standalone production machine inputs.

    [!] `d` is not a FIELD.  It comes from the `code` declaration and always has
      (`mhdr` reads `code.Code.d`); declaring it twice is exactly the drift
      `FormalRV/System/Machine.lean` `ge2021_distance_matches_code` exists to
      forbid. *)
let machine_of_kvs (kvs : (string * int) list) : machine =
  List.fold_left
    (fun m (k, v) ->
      match k with
      | "react" -> { m with decoder_latency_ns = v }
      | "factories" -> { m with factories = v }
      | "gate1q" -> { m with gate1q_ns = v }
      | "gate2q" -> { m with gate2q_ns = v }
      | "measure" -> { m with measure_ns = v }
      | "transit" -> { m with route_latency_ns = v }
      | "request_ancilla" -> { m with reset_ns = v }
      | "request_magic" -> { m with magic_state_latency_ns = v }
      (* [!] one decoder constant, two header slots.  `# schedule react=` and
         `# holds decode_syndrome=` are BOTH printed from `decoder_latency_ns`,
         and always have been.  So declaring both is allowed only when they
         Agree: otherwise the listing would print one of the two numbers in both
         slots and silently lose the other, which is a source saying one thing
         and an artifact saying another. *)
      | "decode_syndrome" ->
          (match List.assoc_opt "react" kvs with
           | Some r when r <> v ->
               refuse
                 "`machine`: react=%d and decode_syndrome=%d disagree, but this layer carries ONE decoder constant and prints it in BOTH header slots"
                 r v
           | _ -> ());
          { m with decoder_latency_ns = v }
      | "pauli_frame_update" -> { m with pauli_frame_ns = Some v }
      (* The supply keys are not timing.  They reach the `machine { … }` block
         verbatim (see [machine_block]); nothing in the R2 clock reads them, so they are
         skipped here rather than refused. *)
      | "qubits" | "decoders" | "bandwidth" | "routes" | "max_parallel_gates"
      | "classical_data_bandwidth" | "qubit_routing_bandwidth" | "ancilla_bandwidth"
      | "decoder_bandwidth" | "classical_memory" | "decoder_window_rounds" -> m
      | _ -> refuse "`machine`: unknown field `%s`" k)
    default_machine kvs

(* The API accepts a full timing record and a partial authored declaration.
   Compare only authored timing/footprint fields; supply-only fields do not
   replace explicit API timing values with legacy defaults. *)
let validate_machine_declaration (m : machine) (kvs : (string * int) list) =
  ignore (machine_of_kvs kvs);
  let field = function
    | "react" | "decode_syndrome" -> Some m.decoder_latency_ns
    | "factories" -> Some m.factories
    | "gate1q" -> Some m.gate1q_ns
    | "gate2q" -> Some m.gate2q_ns
    | "measure" -> Some m.measure_ns
    | "transit" -> Some m.route_latency_ns
    | "request_ancilla" -> Some m.reset_ns
    | "request_magic" -> Some m.magic_state_latency_ns
    | "pauli_frame_update" -> Some (frame_hold_ns m)
    | _ -> None in
  List.iter (fun (key, declared) ->
    if declared < 0 then refuse "`machine`: `%s` is negative" key;
    match field key with
    | Some actual when actual <> declared ->
        refuse "`machine`: authored %s=%d disagrees with the compiler machine value %d"
          key declared actual
    | _ -> ()) kvs

type ctx2 =
  { mutable code : Code.block    (* Temporarily specialized for a maintenance block. *)
  ; families : Qec_families.t option
  ; data_family : string
  ; m : machine
  ; factory : Factory_decl.t option
  ; decoder_bandwidth : int option (* authored classical bits/us for complete-round batching *)
  ; ancilla_bandwidth : int option (* authored physical qubits/us for preparation batches *)
  ; routing_bandwidth : int option (* authored physical qubits/us for routed gate groups *)
  ; share_extraction : bool (* production reuses the existing extraction interface *)
  ; maintenance_contract : Extraction_contract.contract option
  ; addressed_contract : Extraction_contract.contract option
  ; mutable pending_addressed : (idx * Qec_ast.band * rec_band list) option
  (* [!!!] the clock is an `idx`, not an `int`, and that is what makes the serial
     schedule true of a parametric program.  `pa_next` and `mr_next` have been
     symbolic all along and are advanced by `trips * width`; `t` was the one cursor
     left as a machine integer, and it is therefore the one that was wrong.  An
     `int` cannot hold `(hi - lo) * period`, so a loop could only advance the clock
     by ONE trip, and it cannot hold a callee's symbolic span, so a CALL advanced it
     by nothing at all.  Measured before this change: 0 of 146 / 165 / 642 call sites
     in primer / DJ / Gidney2025 advanced the clock, and the top of
     Gidney2025.sysprog scheduled `gApproxModexp` (the whole modular
     exponentiation), `mzDescending`, `gGradientPrep` and BOTH `gQftMeasure` calls at
     one instant, @141225 ns.  `fresh_pa`'s own docstring says what that broke: "a
     conforming serial time - every instruction starts after its predecessor
     finishes". *)
  ; mutable t : idx              (* the serial clock, ns — see §2 *)
  ; scalar_scope : string list   (* source names visible at generated loop boundaries *)
  ; recursive_owner : (string * string) option (* self name and decreasing rank *)
  ; mutable live : int           (* live logical patches — B0a *)
  ; mutable maintained_blocks : (idx * idx) list (* physical base, 0/1 live predicate *)
  ; mutable maintained_ranges : (idx * idx * idx list) list (* base, count, retired blocks *)
  ; inherited_blocks : bool
  (* The physical ancilla cursor — SSA, no reuse.
     Owner: ancillas follow SSA style.  So every ancilla the listing touches gets
     a fresh index and none is ever reallocated: this layer emits unlimited
     virtual ancillas, exactly as `QEC/Parametric/Lower.lean` does for magic
     patches ("unlimited virtual ancillas, so no reuse and no scheduling
     constraint"), and mapping them onto a finite pool is a later allocation
     pass with its own liveness analysis.
     I had this wrong: I argued a measured ancilla may be reused because the
       measurement destroys its state.  That is true of the hardware and false of
       this IR — reuse here bakes an allocation decision into the program text
       and makes "the ancillas are disjoint" unstatable. *)
  ; mutable pa_next : idx
  ; mutable patch_bases : (string * idx) list
  (* Allocation extent is a capability, not merely a live physical base. *)
  ; mutable allocation_extents : (string * (idx * idx)) list
  (* The program's own data patches — the `q:` width from the `.qec` header.
     Without this the idle pass covered nothing that matters.  `live` counts
       `.qec` `alloc`/`free`, which are ANCILLA patches; a program's DATA qubits
       are never `alloc`ed — they are declared in `program[q: n + 2, ...]` and
       are live for the whole program.  So "extraction and decoding for every
       IDLE logical qubit" (owner, D-b) was being applied to the one set of
       qubits it was NOT about.  This is symbolic (`n + 2`), so the idle count
       stays parametric. *)
  ; mutable data_patches : idx
  (* The merge readout cursor.
     The joint measurement recorded no outcome at all.  merge_circuit measured k
     ancillas and wrote no band, so the eigenvalue of the operator the whole seam
     exists to measure went nowhere - the program performed the measurement and
     discarded the answer.  Every count stayed right.
     These bits are compiler-invented: QECStmt.mergeOp declares no destination
     band, so unlike a syndrome (whose band R1 allocates and the SSA checker
     verifies) there is nothing in the .qec to derive them from.  Reported by
     check_guards, not hidden. *)
  ; mutable mr_next : idx
  ; mutable record_floor : idx  (* explicit shared records reserved before fresh_bits *)
  ; mutable record_reserved : idx list
  ; mutable record_floor_applied : bool
  (* Scratch (FORMALRV_TRIP_RECORDS=1): a loop body's context, whose explicit records the caller's floor
     already clears for every trip; its own explicit ends never raise its floor. *)
  ; mutable trip_local_records : bool
  (* The last merge's outcome bit — what the split's frame fixup is
     conditioned on.  `None` between merges: a split with no open merge has no
     parity to correct for, and emitting an unconditional frame update there
     applies a Pauli nobody measured. *)
  ; mutable last_out : rec_band option
  (* The surgery ancilla of the open merge — the new DATA qubit the merged code
     gained.  The split must measure it out to return to the operand codes; it is
     not freed like a scratch qubit, it is measured, and its result joins the
     frame fixup. *)
  (** The last merge's parity, which outlives the split.       [owner, 2026-09-04]

      `last_out` is consumed by the split — it has to be, so a second split with no merge emits
        nothing.  But the parity is classical data that was measured during the rounds, and it does
        not stop existing when the seam is cut: the `.qppm` writes `measure Z .. X .. -> m[0]`, then
        the split, then `when m[0]: frame ...`.  Clearing the only record of those bits made every
        such guard unresolvable, which is why `frame on seam` refused on the first artifact.
      Set where `last_out` is set, cleared by nothing — the next merge overwrites it, which is
        the same last-writer rule R1 uses for the source slots. *)
  ; mutable last_seam : rec_band option
  ; mutable last_sa : site option
  (* The open merge's factors.  `extract <merged>[0][0]` names the merged block and
     R2 used to expand it into `eblocks` consecutive data patches - which is right
     only when every operand is a data block.  A T-teleport merges a data patch with
     a port, and the port lives in the `ancilla` register at an unrelated base, so it
     was silently skipped and never extracted. *)
  ; mutable last_tgt : Qec_ast.ltarget option
  ; mutable last_name : string option }

(** The declared bound is the cursor, not a walk of the body.

    The first version computed each bound by walking the body and taking a symbolic
    max.  `max_idx` has no order to appeal to on two symbolic expressions, so its
    fallback is their sum — fine over three bands, and over the fifty data sites of
    one extraction round it produced

        gadget surfaceRound[data: dbase + 2 + (dbase + 3) + (dbase + 2) + ... ]

    a 900-character bound that is arithmetically valid, useless to a reader, and —
    because loop binders were accumulated with everything else — not even
    well-scoped.

    The compiler already knows the answer.  Every virtual resource comes from a
      monotone cursor, so the cursor's final value is the bound, exactly and
      parametrically: `pa_next` is one past the last ancilla index handed out,
      `mr_next` one past the last syndrome bit.  Data is not a cursor because data is
      not handed out — it is the program's own register, and its bound is the width
      the header declares times the code's block size.

    This is what makes the check mean something.  A bound derived from the same
      walk that produced the accesses cannot be violated by them.  A bound taken from
      the allocator is a claim the emitter commits to for structural reasons, and
      `check_declared` then tests every access against it. *)
(* The ambient data width a library does not state, as a reserved name.

   It was spelled `dim`, which source may write — and two artifacts do.
     `CainXu2026.qppm:2798` and `GE2021.qppm:1326` both open with
     `program[q: dim, c: dim+recSlots]`, so their data-patch count is the symbol
     `dim`, and every `idle_extract patches=dim` and `data: dim*9` header in their
     listings is the ARTIFACT's parameter.  The compiler was writing the SAME
     symbol to mean "a width this file never stated", and no reader of a `.sysprog`
     — or of a `WALK ABORTED ... parameter `dim` has no witness value` — could tell
     the two apart.  Worse, an artifact that DID witness `dim` would have grounded
     the compiler's sentinel at its own number and turned "unstated" into a claim.
   The compiler already owns a namespace for exactly this: `Qec_ast.reserved_prefix`
     is refused in source by `Qppm_parse` (:174-187), so `rv_datawidth` cannot
     collide with any parameter of any artifact, now or later. *)
let ambient_data_width : idx = Var (Qec_ast.reserved_prefix ^ "datawidth")

let bounds_of (c : ctx2) (cbits : idx) : Sys_ast.totals =
  { (* No silent caps.  A LIBRARY declares no `program[q: ...]`, so the width of the
       data register its gadgets run on is not in the file and this bound cannot be
       computed.  Emitting `data: 0` for a body that addresses `data[18]` is a false
       claim, and `check_declared` rightly refused it; the symbolic `rv_datawidth` says "the
       ambient data width, which this file does not state" - true, and the bound check
       skips it rather than pretending to verify it. *)
    Sys_ast.t_data =
      (match c.families with Some fs -> Qec_families.physical_width fs | None -> match fold c.data_patches with
       | Lit 0 -> ambient_data_width
       | dp -> fold (Mul (dp, Lit c.code.Code.n)))
  ; t_anc = fold c.pa_next
  (* R2 scratch records share the invented-bit cursor with syndrome storage.
     This is a conservative address bound; unused c indices are not traffic. *)
  ; t_c = Qec_ast.max_idx (fold cbits) (fold c.mr_next)
  ; t_syn = fold c.mr_next }

let ctx2_of ?(m = default_machine) ?factory ?decoder_bandwidth ?ancilla_bandwidth ?routing_bandwidth
    ?maintenance_contract ?extraction_contract ?(share_extraction=false) ?(scalar_scope=[])
    ?recursive_owner ?families ?(data_family="LogicData") (code : Code.block) : ctx2 =
  { code; families; data_family; m; factory; decoder_bandwidth; ancilla_bandwidth; routing_bandwidth;
    share_extraction;
    maintenance_contract=(match extraction_contract with Some _ -> extraction_contract
      | None -> maintenance_contract);
    addressed_contract=extraction_contract; pending_addressed=None; scalar_scope; recursive_owner;
    t = Lit 0; live = 0; maintained_blocks = []; maintained_ranges = [];
    inherited_blocks = false;
    pa_next = Lit 0; patch_bases = []; allocation_extents = []
  ; data_patches = Lit 0; mr_next = Lit 0; record_floor = Lit 0;
    record_reserved = []; record_floor_applied = false; trip_local_records = false;
    last_out = None; last_seam = None; last_sa = None
  ; last_tgt = None; last_name = None }

let code_for (c:ctx2) family = match c.families with
  | None -> c.code | Some fs -> Qec_families.code fs family

let factor_base (c:ctx2) (f:Qec_ast.lfactor) = match c.families with
  | None -> Mul(f.patch,Lit c.code.n) | Some fs -> Qec_families.base fs f

let with_code c code make =
  let saved=c.code in c.code<-code;
  Fun.protect make ~finally:(fun()->c.code<-saved)

let extraction_name (c:ctx2) code reg =
  let name=if reg=RData then "surfaceRound" else "surfaceRoundLogicalAncilla" in
  match c.families with None -> name | Some _ -> name ^ "__" ^ code.Code.name

let maintenance_name c code reg =
  let name=if reg=RData then "rv_maintenance_data" else "rv_maintenance_ancilla" in
  match c.families with None -> name | Some _ -> name ^ "__" ^ code.Code.name

(** Take [w] fresh physical ancilla indices.  The cursor only moves forward,
    so no index is ever handed out twice. *)
(** Physical-ancilla width per gadget, filled in as gadgets are lowered.

    `idx`, NOT `int`, and that was the bug.  A gadget containing a loop with
      parametric bounds has a symbolic width — `(hi - lo) * W` — and storing it
      as an int meant `match fold w with Lit k -> k | _ -> 0`: every such gadget
      was recorded as width zero, so the caller's cursor never advanced past it
      and the next call started at the same base.  A silent 0 for "I could not
      compute this" is the failure mode this whole project keeps paying for. *)
let pa_width : (string, idx) Hashtbl.t = Hashtbl.create 32

(** Which self-recursive gadgets got a solved closed form for each width, so the
    post-lowering write does not clobber it — and so a gadget whose recurrence did
    not fit is measured the ordinary way instead of refused. *)
let solved_widths : (string * (bool * bool)) list ref = ref []

let solved_of (nm : string) : bool * bool =
  match List.assoc_opt nm !solved_widths with Some x -> x | None -> (false, false)

(** **The callee's span — how long a `call` occupies the caller's clock.**

    Its absence is why a call cost nothing.  `Qec_ast.Call` lowered to
    `tick c 0`, and the comment above `tick` said so in as many words: "the
    remaining `tick c 0` sites are a CALL (whose duration is the callee's span, a
    separate gap)".  The gap is this table.  Without it the caller's next statement
    was stamped at the instant the call started, so a listing whose work lives in
    gadgets was scheduled as if every gadget were instantaneous: the top of
    Gidney2025.sysprog placed `gApproxModexp`, `mzDescending`, `gGradientPrep`
    and both `gQftMeasure` calls at @141225 ns - the whole of Shor at one instant.

    Filled in declaration order, which is sound only for A DAG.  A `.qec` gadget
    may name a callee declared LATER (`formals_of` is pre-filled for exactly that),
    and a SELF-recursive gadget can never be filled before its own body is lowered.
    Both cases are REFUSED at the call site rather than defaulted to zero - see the
    `Qec_ast.Call` arm.  `pa_width`'s own docstring is the reason: "A silent 0 for
    'I could not compute this' is the failure mode this whole project keeps paying
    for", and a silent 0 here does not merely mis-size a register, it deletes the
    callee's entire duration from the schedule. *)
let g_span : (string, idx) Hashtbl.t = Hashtbl.create 32
(* Keyed by the code's identity, not its name: two codes may share a name (`rotated_surface 3` and `5`). *)
let y_plus_cache : (string * int * int * int * Code.oper list,
                    Css_prep.gate list * Css_prep.gate list list Lazy.t) Hashtbl.t =
  Hashtbl.create 4
let y_plus_key (code : Code.block) = (code.Code.name, code.Code.n, code.Code.k, code.Code.d, code.Code.stabs)

(** The classical twin of `pa_width`, and its absence was a collision.

    A gadget's classical bits are gadget-local, exactly like its ancillas, and
    the call site supplies the base — that is what the `rv_synbase` formal is
    for.  But R2 invents bits of its own (a seam's syndrome, an idle pass's
    syndrome) from `mr_next`, which started at gadget-local zero and therefore
    landed on top of the band R1 had already allocated for the same gadget:
    `jointZZ` decoded `syndrome[0:6]` for its seam and `syndrome[0:48]` for its
    extraction, six bits inside forty-eight.  Worse, the call site advanced
    `rv_synbase` by R1's total alone, so the second call site's invented bits
    landed on the first's.

    Two things had to change together — seeding `mr_next` above R1's total
      fixes the overlap within a gadget and does nothing about the overlap
      between call sites, and vice versa.  Fixing either alone still ships a
      listing whose decoder reads bits two measurements wrote. *)
let lowered_gadgets : (string, gadget) Hashtbl.t = Hashtbl.create 32

(** The classical twin of `pa_width`, and its absence was a collision.

    A gadget's classical bits are gadget-local, exactly like its ancillas, and
    the call site supplies the base — that is what the `rv_synbase` formal is
    for.  But R2 invents bits of its own (a seam's syndrome, an idle pass's
    syndrome) from `mr_next`, which started at gadget-local zero and therefore
    landed on top of the band R1 had already allocated for the same gadget:
    `jointZZ` decoded `syndrome[0:6]` for its seam and `syndrome[0:48]` for its
    extraction, six bits inside forty-eight.  Worse, the call site advanced
    `rv_synbase` by R1's total alone, so the second call site's invented bits
    landed on the first's.

    Two things had to change together — seeding `mr_next` above R1's total
      fixes the overlap within a gadget and does nothing about the overlap
      between call sites, and vice versa.  Fixing either alone still ships a
      listing whose decoder reads bits two measurements wrote. *)
let syn_width : (string, idx) Hashtbl.t = Hashtbl.create 32

(** Which formal of a gadget carries its classical base, by name.  Looked up
    rather than assumed positional: `surfaceRound` predates the convention. *)
let syn_pos : (string, int) Hashtbl.t = Hashtbl.create 32

(** Where a `.qec` ancilla band actually landed in the ONE `ancilla` register.

    The `.qec` names a patch by its band base in tile units (`alloc ancilla[6,7)`);
    the listing names qubits.  Since both are now the same register, R2 allocates the
    patch from its own cursor and remembers the correspondence, so a later
    `magic |T> -> ancilla[6,7)` injects onto the patch that `alloc` actually created
    rather than onto qubit 6. *)
let find_patch (c : ctx2) key = List.assoc_opt key c.patch_bases
let bind_patch (c : ctx2) key base = c.patch_bases <- (key, base) :: c.patch_bases

(** The key carries the register.  Two ancilla registers both index from zero, so
    `alloc LogicalAncilla[0,1)` and `alloc ancilla[0,5)` had the SAME key `"0"` and
    the later overwrote the earlier.  The port block was then extracted at the
    corridor's base: `call surfaceRoundLogicalAncilla(9, …)` for a block living at
    `ancilla[0..8]`. *)
let pkey (r : Qec_ast.areg) (lo : idx) : string =
  Qec_ast.areg_pretty r ^ "|" ^ pp (fold lo)

(** A deliberately conservative symbolic comparison: identical normalized expressions or
    ordered literals. Unknown inequalities are refused, never sampled at one valuation. *)
let allocation_normal_form e = norm(Add(fold e,Lit 0))

let allocation_count_equal left right =
  let left,right = allocation_normal_form left,allocation_normal_form right in
  equal_shared left right || Index_equivalence.equal left right

(* Check endpoints before Nat subtraction erases an invalid reversal. Shared by
   allocation, preparation, extraction and service consumers. *)
let port_width label (b : Qec_ast.band) =
  match Service_ports.half_open_width ~lo:b.lo ~hi:b.hi with
  | Ok width -> width
  | Error message -> refuse "%s: %s" label message

let allocation_count_fits used available =
  let used,available=allocation_normal_form used,allocation_normal_form available in
  equal_shared used available || match used,available with
    | Lit n,Lit capacity -> 0<=n && n<=capacity
    | _ -> false

(** Capacities use the source register's units; physical bases always count qubits. *)
let bind_allocation (c : ctx2) reg (b : Qec_ast.band) base =
  let width=fold(port_width "allocation" b) in
  let key=pkey reg b.lo in
  bind_patch c key base;
  c.allocation_extents <- (key,(base,width)) :: c.allocation_extents

let bind_physical c band base = bind_allocation c Qec_ast.APhys band base

let declared_allocation_base (c : ctx2) reg (b : Qec_ast.band) : idx =
  let key=pkey reg b.lo in
  match find_patch c key,List.assoc_opt key c.allocation_extents with
  | Some base,Some(bound,capacity) when base=bound ->
      let used=fold(port_width "allocated operand" b) in
      if not(allocation_count_fits used capacity) then
        refuse "%s band [%s,%s) exceeds or cannot be proved within its allocation (capacity %s)"
          (Qec_ast.areg_pretty reg) (pp b.lo) (pp b.hi) (pp capacity);
      base
  | found,ext ->
      if Sys.getenv_opt "FORMALRV_ALLOC_DEBUG" = Some "1" then begin
        prerr_endline ("ALLOC_DEBUG key " ^ key ^ " found=" ^ (match found with Some x -> pp x | None -> "-")
                       ^ " extent=" ^ (match ext with Some (x, _) -> pp x | None -> "-"));
        List.iter (fun (k, x) -> prerr_endline ("  patch " ^ k ^ " -> " ^ pp x)) c.patch_bases;
        List.iter (fun (k, (x, _)) -> prerr_endline ("  extent " ^ k ^ " -> " ^ pp x)) c.allocation_extents
      end;
      refuse "%s band [%s,%s) has no bounded allocation in this unit"
      (Qec_ast.areg_pretty reg) (pp b.lo) (pp b.hi)

(** Map a same-base physical sub-band only within its original allocation. *)
let declared_anc_base c band = declared_allocation_base c Qec_ast.APhys band

(* Generated binders must not capture source parameters, inherited addresses or clocks.
   Checking expressions also protects direct lowering clients that have no whole-file scope. *)
let flag name = Sys.getenv_opt name = Some "1"

(* Linear forms (sorted variable coefficients and a constant); truncated
   subtraction is read as subtraction.  Used by call port timing and by
   FORMALRV_EXACT_PARITY. *)
let port_merge a b =
  let tbl = Hashtbl.create 8 in
  List.iter (fun (v, k) ->
    Hashtbl.replace tbl v (k + Option.value ~default:0 (Hashtbl.find_opt tbl v))) (a @ b);
  Hashtbl.fold (fun v k acc -> if k = 0 then acc else (v, k) :: acc) tbl []
  |> List.sort compare

let port_scale k (t, c) = port_merge [] (List.map (fun (v, a) -> v, a * k) t), c * k

let port_linear (e : idx) : ((string * int) list * int) option =
  let rec go = function
    | Lit n -> Some ([], n)
    | Var v -> Some ([ v, 1 ], 0)
    | Add (a, b) -> (match go a, go b with
        | Some (t, c), Some (u, d) -> Some (port_merge t u, c + d) | _ -> None)
    | Sub (a, b) -> (match go a, go b with
        | Some (t, c), Some (u, d) -> Some (port_merge t (fst (port_scale (-1) (u, d))), c - d)
        | _ -> None)
    | Mul (a, b) -> (match go a, go b with
        | Some ([], k), Some l | Some l, Some ([], k) -> Some (port_scale k l)
        | _ -> None)
    | _ -> None in
  go (fold e)

let summary e = if flag "FORMALRV_COLLECT_SUMMARY" then collect_sum e else e
let current_gadget = ref ""

let fresh_binder scope stem expressions =
  let rec choose suffix =
    let name = if suffix=0 then stem else stem ^ "_" ^ string_of_int suffix in
    if List.mem name scope || List.exists (mention_test name) expressions
    then choose (suffix+1) else name in
  choose 0

let local_binder c stem expressions = fresh_binder c.scalar_scope stem expressions

let wrapper_binder c stem expressions body =
  let rec choose scope =
    let name = fresh_binder scope stem expressions in
    if Sys_scope.mentions_name name body then choose (name :: scope) else name in
  choose c.scalar_scope

(* A loop borrows live outer blocks for maintenance but owns its fresh scratch.
   Private address variables keep those two spaces distinct during rebasing.
   They are substituted away before the loop leaves this lowering rule. *)
let borrow_maintenance c binder source =
  if c.maintained_blocks=[] && c.maintained_ranges=[] then
    [],[],[],(fun _->false),(fun e->e)
  else
  let rec scan scope expressions = function
    | [] -> scope,expressions
    | Qec_ast.Skip :: rest -> scan scope expressions rest
    | Qec_ast.Stmt s :: rest -> scan scope (Qec_scalar_scope.statement s @ expressions) rest
    | Qec_ast.Seq(a,b) :: rest -> scan scope expressions (a::b::rest)
    | Qec_ast.Guard(sel,b) :: rest -> scan scope (Qec_scalar_scope.selectors sel @ expressions) (b::rest)
    | Qec_ast.ForRange(v,lo,hi,b) :: rest -> scan (v::scope) (lo::hi::expressions) (b::rest)
    | Qec_ast.Call(_,args) :: rest -> scan scope (args @ expressions) rest in
  let inherited=c.t::c.pa_next::c.mr_next::
    List.concat_map(fun(b,l)->[b;l]) c.maintained_blocks @
    List.concat_map(fun(b,n,rs)->b::n::rs) c.maintained_ranges in
  let scope,expressions=scan (binder::c.scalar_scope) inherited [source] in
  let scope=ref scope and bindings=ref [] in
  let borrow base =
    let name=fresh_binder !scope "rv_borrowed_patch" (base::expressions) in
    scope:=name::!scope;bindings:=(name,base)::!bindings;Var name in
  let blocks=List.map(fun(base,live)->borrow base,live) c.maintained_blocks in
  let ranges=List.map(fun(base,count,retired)->borrow base,count,retired) c.maintained_ranges in
  let bindings= !bindings in
  let tests=List.map(fun(name,_)->mention_test name) bindings in
  let fixed e=List.exists(fun occurs->occurs e) tests in
  let memo=IndexNodes.create 127 in
  let restore e=if fixed e then fold(subst_idx ~memo bindings e) else e in
  blocks,ranges,List.map fst bindings,fixed,restore

let logical_patch (c : ctx2) (patch : idx) : idx =
  declared_allocation_base c Qec_ast.ALogical {lo=patch;hi=Add(patch,Lit 1)}

(** Each gadget's INDEX formals, in order — needed to instantiate its stored widths
    at a call site. *)
let formals_of : (string, string list) Hashtbl.t = Hashtbl.create 32

(* Full source signatures retain family positions until actuals have been paired. *)
let source_formals_of : (string, Qec_ast.formal list) Hashtbl.t = Hashtbl.create 32

(* Scratch (FORMALRV_PARALLEL_TRIPS=1): the factories one run of a lowered
   gadget may hold at once, a conservative estimate filled after each gadget is
   lowered (see [factory_peak_of_body]). *)
let factory_peak_tbl : (string, int) Hashtbl.t = Hashtbl.create 32

(* Retain the complete declaration for look-ahead record reservation. Looking only
   at statements misses a future call's reads before earlier scratch is allocated. *)
let source_records_of : (string, Qec_ast.gadget) Hashtbl.t = Hashtbl.create 32

let source_call_env name actuals =
  match Hashtbl.find_opt source_formals_of name with
  | None -> refuse "call to `%s`: no QEC gadget declaration" name
  | Some formals ->
      match Qec_call_arguments.project_identity formals actuals with
      | Ok bindings -> bindings
      | Error message -> refuse "call to `%s`: %s" name message

(** A stored width is written in the callee's namespace, and using it verbatim
    leaks that namespace into the caller.

    `syn_width` and `pa_width` hold `fold c'.mr_next` / `fold c'.pa_next` for a body
    lowered with its formals free.  A gadget whose width is `159*i + 3` (because its
    own loop runs `i` times) then advanced the CALLER's cursor by an expression
    naming `i` — a variable bound nowhere at the call site, or, worse, bound to
    something else entirely.

    Measured on MeasAdder: the program header came out as `c: i*159 + …` and the
    grounded checkers aborted with "parameter `i` has no witness value", collecting
    nothing and reporting `0 bits written` as a pass.

    So the width is instantiated: formals substituted by the call's actual
      arguments, exactly as the body's own indices are.
    The substitution itself is `Gexpr.subst_idx` — the ONE copy.  R1's call
      arm and `Sys_ast.totals_env` need the same nine lines, and while this file
      owned a private copy R1 had none (see `Gexpr` §8). *)

(** Emitted-system scalar binding; its final private-frame argument is administrative.
    Source QEC calls use source_call_env before any family positions are erased. *)
(* Inverses have explicit declarations produced upstream. Their formals, physical
   widths and spans are looked up by exact name, independently of the forward body. *)
let call_env (nm : string) (args : idx list) : (string * idx) list =
  match Hashtbl.find_opt formals_of nm with
  | None -> []
  | Some fs ->
      let n = min (List.length fs) (List.length args) in
      List.init n (fun i -> (List.nth fs i, List.nth args i))

(** `surfaceRound` predates the `rv_` convention and carries its classical base
    third, as `cbase`.  It is registered by hand rather than discovered, exactly
    as `shift_pa_regs` special-cases its ancilla base. *)
let () = Hashtbl.replace syn_pos "surfaceRound" 2

let seam_argpos (nm : string) : int option =
  Hashtbl.find_opt syn_pos nm

(** R2-created classical bits.  The seam's own syndrome, the idle pass's
    syndrome, and the merge outcome are bits the `.qec` does not declare, so this
    compiler allocates them — from ONE monotone cursor, so they are SSA against
    each other, and `check_guards` reports that they are compiler-invented. *)
(* Once applied, mr_next >= record_floor. Every subsequent cursor update adds
   a natural width, so only a newly reserved endpoint can invalidate this fact.
   Avoid re-encoding the same symbolic maximum at every allocation. *)
let apply_record_floor (c : ctx2) : unit =
  if not c.record_floor_applied then begin
    c.mr_next <- Qec_ast.max_idx (fold c.mr_next) (fold c.record_floor);
    c.record_floor_applied <- true
  end

let fresh_bits ?(reg = CSeam) (c : ctx2) (w : idx) : rec_band =
  apply_record_floor c;
  let b = c.mr_next in
  c.mr_next <- fold (Add (b, w));
  { rreg = reg; rbase = b; rlen = w }

(* Explicit records may be incoming data or future writes. Reserve their whole
   enclosing subtree before allocating any compiler-owned scratch, rather than
   discovering a collision only when that later statement is lowered. PpmRot's
   private synthesis rbits is deliberately not a placed shared-register band. *)
let selector_record_ends (sels : Qec_ast.csel list) : idx list =
  List.filter_map (function
    | Qec_ast.SelBits (_, b, _) | Qec_ast.SelNot (Qec_ast.SelBits (_, b, _)) -> Some b.Qec_ast.hi
    | Qec_ast.SelSeam | Qec_ast.SelSrc _ | Qec_ast.SelNot _ -> None) sels

let stmt_record_ends : Qec_ast.stmt -> idx list = function
  | Qec_ast.MergeOp (_, Some m) -> [m.Qec_ast.mout.Qec_ast.hi]
  | Qec_ast.Extract (_, Some s) -> [s.Qec_ast.edst.Qec_ast.hi]
  | Qec_ast.MeasLogical (_, b) | Qec_ast.Decode (_, Some (_, b))
  | Qec_ast.ParityRec (_, _, _, _, b) -> [b.Qec_ast.hi]
  | Qec_ast.CondFrame (sels, _) | Qec_ast.CondMerge (sels, _, _) -> selector_record_ends sels
  | Qec_ast.StoreSrc (_, _, s) -> selector_record_ends [ s ]
  | _ -> []

let rec explicit_record_ends (p : Qec_ast.prog) : idx list =
  let rec gather acc = function
    | Qec_ast.Skip -> acc
    | Qec_ast.Call (name,args) ->
        let g = match Hashtbl.find_opt source_records_of name with
          | Some g -> g
          | None -> refuse "call `%s`: no declared record window for look-ahead reservation" name in
        (match Qec_call_records.instantiate g args with
         | Ok window -> Qec_call_records.endpoint window :: acc
         | Error message -> refuse "call `%s`: %s" name message)
    | Qec_ast.Stmt s -> List.rev_append (stmt_record_ends s) acc
    | Qec_ast.Seq (a,b) -> gather (gather acc a) b
    | Qec_ast.Guard (sels,b) -> gather (List.rev_append (selector_record_ends sels) acc) b
    | Qec_ast.ForRange (v,lo,hi,b) ->
        List.fold_left (fun acc endpoint -> match Gexpr.bound_over ~v ~lo ~hi endpoint with
          | Some bound -> bound :: acc
          | None -> refuse "loop `%s` has an explicit record endpoint `%s` whose bound cannot be closed"
              v (pp endpoint)) acc (explicit_record_ends b)
  in gather [] p

let reserve_record_ends (c : ctx2) (ends : idx list) : unit =
  if c.trip_local_records then () else
  let fresh = List.map (fun e -> fold (norm (fold e))) ends |> List.sort_uniq compare
    |> List.filter (fun e -> not (List.mem e c.record_reserved)) in
  (* A reservation alone does not allocate R2-owned storage. In particular an
     extraction-only loop must not acquire an invented per-trip record width. *)
  if fresh <> [] then begin
    let floor = List.fold_left Qec_ast.max_idx c.record_floor fresh in
    if floor <> c.record_floor then c.record_floor_applied <- false;
    c.record_floor <- floor;
    c.record_reserved <- List.rev_append fresh c.record_reserved
  end

let fresh_pa (c : ctx2) (w : idx) : idx =
  let b = c.pa_next in
  c.pa_next <- fold (Add (b, w));
  b

(* Scratch (FORMALRV_EXACT_CLOCK_MAX=1): the maximum of two clock values.  `Qec_ast.max_idx` falls back to
   the sum of two symbolic values, which is sound but charges both operands; under natural-number
   subtraction max(a, b) = a + (b - a) exactly, for every valuation.  The exact form repeats `a`, so a
   chain of maxima doubles in tree size at every step; beyond `exact_max_tree` nodes the sum is kept. *)
let exact_max_tree = 200_000

let clock_max (a : idx) (b : idx) : idx =
  if Sys.getenv_opt "FORMALRV_EXACT_CLOCK_MAX" <> Some "1" then Qec_ast.max_idx a b
  else match fold a, fold b with
    | Lit x, Lit y -> Lit (max x y)
    | x, y when x = y -> x
    | x, y when snd (Gexpr.dag_stats x) + snd (Gexpr.dag_stats y) <= exact_max_tree ->
        fold (Add (x, Sub (y, x)))
    | x, y -> fold (Add (x, y))

(* Lowering first constructs a serial dependency baseline. At the end of compile,
   Resource_schedule searches for parallel schedules under the declared machine's capacities.
   Its result still requires canonical resource admission and quantum correctness evidence. *)
(** Evaluation order is unspecified in OCaml, AND `tick` mutates a clock.

    `List.map` / `List.init` / `a :: f x` / `xs @ ys` give no left-to-right
    guarantee, so building ops with `~at:(tick c dur)` inside them stamped times
    in whatever order the compiler chose.  Measured on the emitted merge: a
    `route` at @2225 licensing CZ gates stamped @2075..@2175 — the corridor
    granted AFTER the gates it authorises.  That breaks B4a ("the route precedes
    the joint operation it licenses") in the artifact while every count stays
    right, so nothing else would have caught it.

    `map_ordered` forces left-to-right by threading through an explicit
      accumulator.  Use it for any list whose elements call `tick`. *)
let map_ordered (f : 'a -> 'b) (xs : 'a list) : 'b list =
  List.rev (List.fold_left (fun acc x -> f x :: acc) [] xs)

(** Sequence thunks left-to-right.  Use this for any block whose statements
    stamp times: a list literal `[ a; b; c ]`, a cons `a :: b` and `a @ b` are
    ALL right-to-left in OCaml, so the only reliable way to order side effects is
    to make them explicit. *)
let seq_ordered (fs : (unit -> prog) list) : prog =
  Sys_ast.seq_all (map_ordered (fun f -> f ()) fs)

(** Left-to-right `List.init`. *)
let init_ordered (n : int) (f : int -> 'a) : 'a list =
  map_ordered f (List.init n (fun i -> i))

(* [!!!] a zero `dur` is the cheat the layer below forbids.  `System/Compile.lean`s
   `opHold` records it: a zero-duration occupancy "overlaps nothing, so a prover could
   hide every conflict by declaring it", which is why `VM.Occ.OK` requires `0 < dur`.
   R2 ticked three `PauliFrameUpdate` sites at 0 while `opHoldNs` charges each
   `frameUpdateNs`, so every gadget span came out SHORT by its trailing frame updates.
   Measured, and only visible once a listing declared a machine to check against:
   `primer.sysprog under-declares a gadget span - probe: declares 131150, body needs
   131175` - exactly one `gate1q_ns`.  [!] The remaining `tick c 0` sites are a CALL
   (whose duration is the callee's span, a separate gap) and `InjectState` (whose
   latency is charged on the `request_magic` before it). *)
let tick (c : ctx2) (dur : int) : idx =
  let at = c.t in
  c.t <- fold (Add (c.t, Lit dur));
  at

(** Advance the clock by a symbolic duration and return the start instant.
    Its only two callers are a loop and a CALL, which are exactly the two
      constructs whose duration is not a machine integer. *)
let tick_idx (c : ctx2) (dur : idx) : idx =
  let at = c.t in
  c.t <- fold (Add (c.t, dur));
  at

let route_limit (c : ctx2) = match c.routing_bandwidth with
  | None -> max_int
  | Some bandwidth -> (match Routing_ladder.capacity ~qubits_per_us:bandwidth
      ~latency_ns:c.m.route_latency_ns with
    | Ok n -> n | Error message -> refuse "%s" message)

let routed_ladder (c : ctx2) (gates : (string * site list) list) : prog list =
  let groups = Routing_ladder.groups ~limit:(route_limit c) ~sites:snd gates in
  List.concat (map_ordered (fun (sites, gates) ->
    let route = Op (mk Route ~at:(tick c c.m.route_latency_ns) ~sites) in
    let body = map_ordered (fun (gate,sites) ->
      Op (mk (Gate2q gate) ~at:(tick c c.m.gate2q_ns) ~sites)) gates in
    route :: body) groups)

(* ── §2.  R2.6 — syndrome extraction as a Clifford circuit.        [B1] ──

   One round, one check `h`:

     alloc_ancilla [a]                        -- reset to |0>
     H [a]                          (X-check only)
     route [a, d_i ...]                       -- bring the support together
     CNOT [a, d_i]  or  CNOT [d_i, a]         -- the ladder
     measure basis=1/0 [a] -> s[...]  consumes [a]

   B1a: the ladder's support is the check's support, read off the declared
     code — `h.support` — not from a constant.  A user-supplied qLDPC block with
     weight-6 checks emits six CNOTs here with no change to this function.

   The control direction is the check's type, and it is not a convention:
     - X-check: ancilla in |+> (the H), ancilla is the CONTROL, measure in X.
     - Z-check: ancilla in |0>,        data    is the CONTROL, measure in Z.
     Reversing either makes the round measure the wrong operator, silently. *)

(* The extraction circuit is parametric in the register it maintains.  [owner] ──

   Owner: *"the new problem you should face is lower `LogicalAncilla[0,1)` to actual
   ancilla!!"*

   And the answer is not only "REQUEST ITS QUBITS".  A logical ancilla is a code
     Block: while it is live it must be error-corrected like any other, or it is an
     encoded qubit maintained by nothing.  The listing requested the port's nine
     physical qubits and injected a |T> onto them, and then ran syndrome extraction
     on `data[0..8]` and `data[9..17]` only - the two data patches.  `surfaceRound`
     addresses `data[dbase + i]`, so there was no circuit that could maintain a block
     living in the `ancilla` register at all.

   So the round takes the register as a parameter and two extraction gadgets are
     emitted: `surfaceRound` over `data`, `surfaceRoundLogicalAncilla` over `ancilla`.
     They are the same circuit over the same declared checks; only the register the
     CNOT ladder reaches differs. *)
let local_checks = ref false

let check_round ?(dreg = RData) ?(creg = CSyn) (c : ctx2) (dbase : idx) (abase : idx) (cbase : idx)
    (j : int) (h : Code.oper) : prog =
  let a = { sreg = RAnc; sidx = Add (abase, Lit j); shi = None; spauli = None } in
  let d i = { sreg = dreg; sidx = Add (dbase, Lit i); shi = None; spauli = None } in
  (* Three schedules, one per row shape.  A uniform X row: |+>, ancilla-controlled
     CNOT ladder, read X.  A uniform Z row: |0>, data-controlled CNOT ladder, read Z
     — the two CSS circuits the corpus was emitted with, byte for byte.  Any other
     row — mixed letters, or a Y — is the general stabiliser measurement: |+>, an
     ancilla-controlled ladder of CNOT/CY/CZ chosen per site by the row's letter,
     read X.
     A negative row is the same circuit with the ancilla prepared in the opposite
     eigenstate (`Z` after the `H`, using the general ladder for signed Z rows). Then the Heisenberg
       pullback of the readout is the signed row, so a syndrome bit of 0 means "in
       the codespace" for every row alike; `test/stabilizer_extraction.ml` checks
       exactly that equation, sign included. *)
  let kind = Code.uniform_kind h in
  let is_x = kind = Some Code.PX in
  (* Signed Z rows use the same H/Z/controlled-P pattern as mixed rows. This
     preserves their signed observable while keeping the emitted preparation
     inside the common independently verified check-instrument grammar. *)
  let general = h.Code.negative || not (kind = Some Code.PX || kind = Some Code.PZ) in
  let read_x = is_x || general in
  (* Request, then reset.  The request is the claim on the OS's pool; the
     alloc is the reset that makes the qubit usable; the `measure ... consumes`
     below returns it.  All three, every check, every round. *)
  let req = Op (mk (RequestAncilla (Lit 1)) ~at:(tick c c.m.reset_ns) ~sites:[ a ]) in
  let hgate =
    if read_x then [ Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ a ]) ] else []
  in
  let sign =
    if h.Code.negative then
      [ Op (mk (Gate1q "Z") ~at:(tick c c.m.gate1q_ns) ~sites:[ a ]) ]
    else []
  in
  (* B4a: the route precedes the joint operation it licenses. *)
  let gates =
    if general then
      List.map
        (fun (i, p) ->
          let gate = match p with Code.PX -> "CNOT" | Code.PZ -> "CZ" | Code.PY -> "CY" in
          (gate, [ a; d i ]))
        h.Code.sites
    else
      List.map
        (fun i ->
          let ctrl, tgt = if is_x then (a, d i) else (d i, a) in
          ("CNOT", [ ctrl; tgt ]))
        (Code.support h)
  in
  let sites = a :: List.map d (Code.support h) in
  (* Opt-in local checks (`--local-checks`): the caller asserts that every
     declared check is nearest-neighbour on the patch layout (a planar surface
     code), so its ladder needs no routed connection.  Routing remains charged
     where qubits connect non-adjacently: surgery ladders and routed encoders.
     Off by default. *)
  let ladder = if !local_checks then
    map_ordered (fun (gate,sites) ->
      Op (mk (Gate2q gate) ~at:(tick c c.m.gate2q_ns) ~sites)) gates
    else if List.length sites <= route_limit c then
    let route = Op (mk Route ~at:(tick c c.m.route_latency_ns) ~sites) in
    let body = map_ordered (fun (gate,sites) ->
      Op (mk (Gate2q gate) ~at:(tick c c.m.gate2q_ns) ~sites)) gates in
    route :: body
    else routed_ladder c gates in
  let meas =
    Op
      (mk
         (Measure (if read_x then BX else BZ))
         ~at:(tick c c.m.measure_ns) ~sites:[ a ]
         ~writes:[ { rreg = creg; rbase = Add (cbase, Lit j); rlen = Lit 1 } ]
         (* B1c: the ancilla is consumed — measured, so it must be reset before
            the next round rather than read across rounds. *)
         ~consumes:[ a ])
  in
  (* The check's own corridor is released when its ancilla is measured.
     Omitting this leaked exactly `checkCount` routes per extraction — 8 on the
       d=3 patch — and the syscall guard caught it as `73 taken, 65 released`.
       A corridor inside a gadget is as real as one around a merge. *)
  seq_all ((req :: hgate) @ sign @ ladder @ [ meas ])

(** One full round of the declared code's checks.  `check_count` comes from
    the declaration, so this is `d^2 - 1` for the rotated surface patch and
    whatever the user declared for anything else. *)
(* Opt-in coloured rounds.  Emitting a round in declaration order chains each
   check to the earlier checks that share one of its data qubits, because a route
   bundle stays authorised until its gates finish.  On a distance-d surface patch
   that chain is about d checks long, so the round becomes about d sequential waves.
   `--colored-rounds` emits the checks grouped by a greedy colouring of their
   support-conflict graph instead; checks of one colour touch disjoint data and are
   routed together.  Each check keeps its declared index, ancilla and syndrome slot.
   Every check is a complete measurement of a commuting stabiliser, so the order of
   whole checks does not change the measured syndrome.
   Off by default: existing listings and the certificates written about them keep
     their declared-order rounds byte for byte. *)
let colored_rounds = ref false

let conflict_order (stabs : Code.oper list) : (int * Code.oper) list =
  let checks = Array.of_list stabs in
  let owners = Hashtbl.create 1024 in
  Array.iteri (fun j h -> List.iter (fun i ->
    Hashtbl.replace owners i (j :: Option.value ~default:[] (Hashtbl.find_opt owners i)))
    (Code.support h)) checks;
  let colour = Array.make (Array.length checks) (-1) in
  Array.iteri (fun j h ->
    let used = Hashtbl.create 8 in
    List.iter (fun i -> List.iter (fun k -> if colour.(k) >= 0 then Hashtbl.replace used colour.(k) ())
      (Hashtbl.find owners i)) (Code.support h);
    let next = ref 0 in
    while Hashtbl.mem used !next do incr next done;
    colour.(j) <- !next) checks;
  List.stable_sort (fun (a, _) (b, _) -> compare colour.(a) colour.(b))
    (List.mapi (fun j h -> (j, h)) stabs)

(* Scratch (FORMALRV_STANDARD_ROUND=1, with --local-checks): the
   standard four-layer schedule of the rotated surface code.  Data qubit q sits
   at row q/d, column q mod d.  Every check is a plaquette (or a boundary half
   plaquette) whose corners are NW, NE, SW, SE; an X check touches them in
   layers 1,2,3,4 and a Z check in layers 1,3,2,4 (NW, SW, NE, SE), the
   distance-preserving N/Z order.  The schedule is used only when it is
   verified here: no data qubit is touched twice in one layer, and every X/Z
   pair of checks touches all of its shared qubits in the same relative order,
   so each check still measures its own stabilizer.  The round is emitted
   layer by layer (all requests and H, then layers 1..4, then the reads), so
   the extraction scheduler can pack it into four CNOT layers. *)
let standard_layers (code : Code.block) : (int * (int * int) list) list option =
  let d = code.Code.d in
  if d < 2 || code.Code.n <> d * d then None else
  try
    let role kind (q : int) (r0, c0) =
      let r = q / d - r0 and col = q mod d - c0 in
      let corner = match r, col with
        | 0, 0 -> `NW | 0, 1 -> `NE | 1, 0 -> `SW | 1, 1 -> `SE | _ -> raise Exit in
      match kind, corner with
      | Code.PX, `NW -> 1 | Code.PX, `NE -> 2 | Code.PX, `SW -> 3 | Code.PX, `SE -> 4
      | Code.PZ, `NW -> 1 | Code.PZ, `SW -> 2 | Code.PZ, `NE -> 3 | Code.PZ, `SE -> 4
      | _ -> raise Exit in
    let checks = List.mapi (fun j (h : Code.oper) ->
      if h.Code.negative then raise Exit;
      let kind = match Code.uniform_kind h with Some (Code.PX | Code.PZ as k) -> k | _ -> raise Exit in
      let supp = Code.support h in
      let rows = List.sort_uniq compare (List.map (fun q -> q / d) supp) in
      let cols = List.sort_uniq compare (List.map (fun q -> q mod d) supp) in
      let origin = match List.length supp, rows, cols with
        | 4, [ r; r' ], [ c; c' ] when r' = r + 1 && c' = c + 1 -> (r, c)
        | 2, [ r ], [ c; c' ] when c' = c + 1 ->
            if r = 0 then (-1, c) else if r = d - 1 then (r, c) else raise Exit
        | 2, [ r; r' ], [ c ] when r' = r + 1 ->
            if c = 0 then (r, -1) else if c = d - 1 then (r, c) else raise Exit
        | _ -> raise Exit in
      (j, kind, List.map (fun q -> (role kind q origin, q)) supp)) code.Code.stabs in
    for layer = 1 to 4 do
      let seen = Hashtbl.create 1024 in
      List.iter (fun (_, _, sites) -> List.iter (fun (l, q) ->
        if l = layer then (if Hashtbl.mem seen q then raise Exit; Hashtbl.replace seen q ()))
        sites) checks
    done;
    let by_qubit = Hashtbl.create 1024 in
    List.iter (fun (j, kind, sites) -> List.iter (fun (l, q) ->
      Hashtbl.replace by_qubit q ((j, kind, l) :: Option.value ~default:[] (Hashtbl.find_opt by_qubit q)))
      sites) checks;
    let order = Hashtbl.create 1024 in
    Hashtbl.iter (fun _ touches -> List.iter (fun (j, kj, lj) -> List.iter (fun (k, kk, lk) ->
      if kj = Code.PX && kk = Code.PZ then begin
        let before = lj < lk in
        match Hashtbl.find_opt order (j, k) with
        | Some b when b <> before -> raise Exit
        | _ -> Hashtbl.replace order (j, k) before
      end) touches) touches) by_qubit;
    Some (List.map (fun (j, _, sites) -> (j, sites)) checks)
  with Exit -> None

let standard_round ?(dreg = RData) ?(creg = CSyn) (c : ctx2) (dbase : idx) (abase : idx) (cbase : idx)
    (layers : (int * (int * int) list) list) : prog =
  let anc j = { sreg = RAnc; sidx = Add (abase, Lit j); shi = None; spauli = None } in
  let data i = { sreg = dreg; sidx = Add (dbase, Lit i); shi = None; spauli = None } in
  let is_x j = Code.uniform_kind (List.nth c.code.Code.stabs j) = Some Code.PX in
  let prepare = List.concat_map (fun (j, _) ->
    Op (mk (RequestAncilla (Lit 1)) ~at:(tick c c.m.reset_ns) ~sites:[ anc j ])
    :: (if is_x j then [ Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ anc j ]) ] else []))
    layers in
  let gates = List.concat_map (fun layer -> List.concat_map (fun (j, sites) ->
    List.filter_map (fun (l, q) -> if l <> layer then None else
      let ctrl, tgt = if is_x j then (anc j, data q) else (data q, anc j) in
      Some (Op (mk (Gate2q "CNOT") ~at:(tick c c.m.gate2q_ns) ~sites:[ ctrl; tgt ]))) sites)
    layers) [ 1; 2; 3; 4 ] in
  let reads = List.map (fun (j, _) ->
    Op (mk (Measure (if is_x j then BX else BZ)) ~at:(tick c c.m.measure_ns) ~sites:[ anc j ]
      ~writes:[ { rreg = creg; rbase = Add (cbase, Lit j); rlen = Lit 1 } ] ~consumes:[ anc j ]))
    layers in
  seq_all (prepare @ gates @ reads)

let surface_round ?(dreg = RData) ?(creg = CSyn) (c : ctx2) (dbase : idx) (abase : idx) (cbase : idx)
    : prog =
  match (if flag "FORMALRV_STANDARD_ROUND" && !local_checks then standard_layers c.code else None) with
  | Some layers -> standard_round ~dreg ~creg c dbase abase cbase layers
  | None ->
  let order = if !colored_rounds then conflict_order c.code.Code.stabs
    else List.mapi (fun j h -> (j, h)) c.code.Code.stabs in
  seq_all (List.map (fun (j, h) -> check_round ~dreg ~creg c dbase abase cbase j h) order)

(** The gadget that maintains a block of the `data` register. *)
let extraction_gadget_name = "surfaceRound"

(** ...and of the `ancilla` register — a logical ancilla, an encoded block. *)
let lanc_extraction_gadget_name = "surfaceRoundLogicalAncilla"

let y_plus_encoder_name = "prepareYPlusEncoder"

(* FORMALRV_SHARED_ENCODER: the verified ASAP layers of the declared code's |Y+> encoder on the
   block at formal `dbase` (tagged RAncPatch, as the logical-ancilla extraction helper tags its
   maintained block). No ancilla or record of its own; `abase`/`cbase` keep the helper
   calling convention. *)
let y_plus_layers_of (code : Code.block) = match Hashtbl.find_opt y_plus_cache (y_plus_key code) with
  | Some (_, layers) -> Lazy.force layers
  | None ->
      let gates = try Css_prep.y_plus code with Invalid_argument e -> refuse "%s" e in
      let layers = lazy (
        let layers = Css_prep.asap_layers code gates in
        (match Css_prep.verify_y_plus code (List.concat layers) with
         | Ok () -> () | Error e -> refuse "layered |Y+> encoder failed validation: %s" e);
        layers) in
      Hashtbl.replace y_plus_cache (y_plus_key code) (gates, layers);
      Lazy.force layers

(** The extraction gadget, emitted once and called at every site.        [B5a]
    Flat, `primer` is of order 10^5 lines.  This is what keeps it readable
      AND what makes the listing's size independent of the parameters. *)
let extraction_gadget ?(dreg = RData) ?(name = "surfaceRound") ?(m = default_machine) ?routing_bandwidth
    (code : Code.block) : gadget =
  let c = ctx2_of ~m ?routing_bandwidth code in
  (* Local ancilla and syndrome indices: `ancilla[0..7]`, `syndrome[0..7]`.
     `dbase` stays a formal because a data index genuinely depends on which
     patch — it is a global physical address, not a gadget-local slot. *)
  (* `Lit 0`, NOT `Var "abase"` — A gadget's ancillas start at 0.  [owner, 2026-09-04]

     Owner: *"The ancilla index doesn't follow our convention: Always start from 0!!
     … the ancilla should start from 0."*

     This is the same rule the gadget's SYNDROME bits and CLASSICAL bits already
     follow (`cbase` is a formal here and the body passes `Lit 0` for it): a unit
     addresses its own virtual resource from zero and the call site supplies the
     base.  Ancillas were the one register that did not, so `surfaceRound` opened
     with `request_ancilla count=1 ancilla[abase]` while every other gadget in every
     listing opened at `ancilla[0]`.

     The objection this replaces was real and is answered, not dropped.  Naming
       the formal made every site absolute so that no consumer had to tell a
       frame-local ancilla from a caller-owned one — which mattered because the
       LogicalAncilla variant maintains a code block that ITSELF lives in `ancilla`,
       at the caller's base `dbase`.  Those two kinds of site are now distinguished
       by the thing that was already in the type and was being thrown away: the
       maintained block is tagged `RAncPatch` (a logical patch, which is what it is)
       and the round's own ancillas `RAnc`.  Both still print `ancilla`, so the
       internal checker asks the tag, not a position. The executable SysProg
       printer now makes these bases explicit before erasing the tags:
       RAnc uses abase, CSyn uses cbase, and the maintained RAncPatch retains
       its existing dbase. Local-zero is the builder convention, not an
       additional implicit calling convention imposed on the emitted text.
     `Ssa_check.call_anc_offsets` is the ONE place that reads the split, and the
       three walks share it rather than repeating a name test. *)
  let body = surface_round ~dreg c (Var "dbase") (Lit 0) (Lit 0) in
  (* One patch's worth of data, `checkCount` ancillas, `checkCount` syndrome bits. *)
  c.data_patches <- Lit 1;
  { gname = name
  ; gformals = [ "dbase"; "abase"; "cbase" ]
  ; gspan = c.t
  ; gbody = body
  ; gtotals =
      (* The bounds depend on which register the block lives in.  For the ancilla
         variant the maintained block is ITSELF in `ancilla`, at the symbolic base
         `dbase`, so the ancilla bound covers both the block and this round's
         syndrome ancillas - and `dbase` is a formal, so the honest bound is the
         ambient width `rv_datawidth`, which the bound check skips rather than pretends to
         verify.  Declaring `ancilla: 8` there was a false claim: the body reaches
         `ancilla[dbase + 8]`. *)
      (* The data variant can state its ancilla bound again, and it is a number.
         The body is gadget-local from zero, so it reaches `ancilla[checkCount - 1]`
         and nothing further; `rv_datawidth` there was the sentinel for "a width this
         file does not state", which `check_declared` skips rather than verifies.  A
         literal is a bound the checker actually tests.
         The ancilla variant still cannot.  Its maintained block lives in `ancilla`
           too, at the symbolic caller base `dbase`, so the honest bound is still the
           ambient width - the round's own eight ancillas are only half of what it
           touches. *)
      (match dreg with
       | RData ->
           { Sys_ast.t_data = Add (Var "dbase", Lit code.Code.n)
           ; t_anc = Add (Var "abase", Lit (Code.check_count code))
           ; t_c = Lit 0
           ; t_syn = Add (Var "cbase", Lit (Code.check_count code)) }
       | _ ->
           { Sys_ast.t_data = Lit 0
           ; t_anc = Add (Add (Var "dbase", Lit code.Code.n),
                        Add (Var "abase", Lit (Code.check_count code)))
           ; t_c = Lit 0
           ; t_syn = Add (Var "cbase", Lit (Code.check_count code)) }) }

let y_plus_encoder_gadget ?(m = default_machine) (code : Code.block) : gadget =
  let c = ctx2_of ~m code in
  let at q = { sreg = RAncPatch; sidx = add_normalized (Var "dbase") (Lit q); shi = None;
               spauli = None } in
  let ops = List.concat (map_ordered (fun layer ->
    let t0 = c.t in
    let two = List.exists (function Css_prep.Cnot _ -> true | _ -> false) layer in
    let ops = List.map (function
      | Css_prep.H q -> Op (mk (Gate1q "H") ~at:t0 ~sites:[ at q ])
      | Css_prep.S q -> Op (mk (Gate1q "S") ~at:t0 ~sites:[ at q ])
      | Css_prep.Sdg q -> Op (mk (Gate1q "Sdg") ~at:t0 ~sites:[ at q ])
      | Css_prep.X q -> Op (mk (Gate1q "X") ~at:t0 ~sites:[ at q ])
      | Css_prep.Cnot (q, r) -> Op (mk (Gate2q "CNOT") ~at:t0 ~sites:[ at q; at r ])) layer in
    c.t <- fold (Add (t0, Lit (if two then max c.m.gate1q_ns c.m.gate2q_ns else c.m.gate1q_ns)));
    ops) (y_plus_layers_of code)) in
  { gname = y_plus_encoder_name
  ; gformals = [ "dbase"; "abase"; "cbase" ]
  ; gspan = c.t
  ; gbody = seq_all ops
  ; gtotals = { Sys_ast.t_data = Lit 0; t_anc = Add (Var "dbase", Lit code.Code.n);
                t_c = Lit 0; t_syn = Var "cbase" } }

(* ── §3.  R2.* — the idle-extraction insertion pass.              [B0*] ──

   Owner (D-b): at the system level we also add parallel syndrome extraction and
   decoding for every idle logical qubit.

   B0a  liveness = allocs minus frees, tracked through loops and calls
   B0b  every live patch, every round, is extracted AND decoded
   B0c  a patch inside a surgery is extracted by the surgery, not additionally
   B0d  decoder load = surgery extraction + idle extraction

   Exactly what Grover got wrong: ~76 live patches, `peak_decoders: 1`. ── *)

(* Emit the actual declared checks. Fresh quantum and record identities are
   reserved for every round; zero rounds perform no allocation or decode. The
   decoder sees the exact records produced by these measurements. *)
let shift_clock base program =
  (* The origin may be a large shared symbolic clock. It is identical at every
     instruction in this frame. Keep normalization lazy for an instruction-free frame. *)
  let origin = lazy (fold base) in
  let at local = add_normalized (Lazy.force origin) (fold local) in
  let rec shift p =
    let result = match p with
    | Skip -> Skip
    | Op o -> Op {o with at=at o.at}
    | Call (name,args,time) -> Call (name,args,at time)
    | Seq (a,b) -> Seq (shift a,shift b)
    | Guard (select,body) -> Guard (select,shift body)
    | GuardNot (select,body) -> GuardNot (select,shift body)
    | Case (sel,arms) -> Case (sel,List.map (fun (k,b) -> k,shift b) arms)
    | ForRange (v,lo,hi,period,body) ->
        ForRange (v,lo,hi,period,shift body) in
    preserve_loop_end ~map:at p result in
  shift program

(* Build a local schedule at zero and translate its endpoints once. Recovering a duration by
   subtracting a large inherited symbolic clock duplicates that clock under Nat subtraction;
   nested conditional maintenance then grows exponentially although the local work is fixed. *)
(* The declared-step clock: trip v starts sum over lo <= w < v of the period after the first, so
   the loop ends sum over its trips of the period after it starts.  The binder is fresh. *)
let step_sum_counter = ref 0
let step_sum v lo hi period =
  incr step_sum_counter;
  let w = "rv_sum" ^ string_of_int !step_sum_counter in
  fold (Sum (w, fold (Sub (hi, lo)), subst_idx [v, Add (lo, Var w)] period))

(* Can the VM sum this period over its binder?  Polynomials, floors and remainders by
   literals, table reads and nested sums; not an exponent or divisor that moves with it. *)
let summable_step v period =
  let rec ok = function
    | Lit _ | Var _ -> true
    | Add (a, b) | Sub (a, b) | Mul (a, b) -> ok a && ok b
    | Div (a, Lit k) | Mod (a, Lit k) when k > 0 -> ok a
    | Div (a, b) | Mod (a, b) -> ok a && not (mentions v b) && ok b
    | Pow (a, Lit _) -> ok a
    | Pow (a, b) -> not (mentions v a) && not (mentions v b)
    | Arr (_, i) -> ok i
    | Sum (_, n, b) -> ok n && ok b
    | TableMax (_, i) -> not (mentions v i)
    | IfLt _ | RecBand _ -> false in
  ok period

let relative_clock (c : ctx2) make =
  let start = c.t in
  c.t <- Lit 0;
  let body = make () in
  let duration = c.t in
  c.t <- fold (Add (start,duration));
  (shift_clock start body,duration)

let maintenance_widths (c : ctx2) rounds =
  let a,b = match c.maintenance_contract with
    | None -> let checks=Code.check_count c.code in checks,checks
    | Some profile -> profile.ancillas_per_round,profile.records_per_round in
  fold(Mul(rounds,Lit a)),fold(Mul(rounds,Lit b))

(* Scratch (FORMALRV_STREAM_DECODE=1, docs/design/STREAMED_DECODE.md): a streamed decode's input.
   The window is the span of the rounds that wrote the records it decodes, ending when it starts; the
   volume is the syndrome volume of the decoded region: rounds x the checks per round of every block
   it covers (from the declared code), plus a merge's own product checks.  Every emitting site derives
   both from its own clock and code; an authored decode looks up the producers of its bands in
   [stream_producers], which the record-writing sites fill.  Records are single-assignment within a
   gadget, so a band has one producer; the table is reset per gadget.  A one-shot readout's decode has
   nothing to stream and a decode whose input is not derived is not guessed: both are printed
   non-streamed. *)
type stream_producer =
  | Rounds of idx * idx option   (* window; volume, when derived *)
  | Readout                      (* written at one instant by a readout *)
let stream_input_of ~window ~bits : stream_input option =
  if not (Sys_ast.streamed_decodes ()) then None else
  match fold window, fold bits with
  | Lit 0, _ | _, Lit 0 -> None
  | w, n -> Some { swindow = w; sbits = n }
let stream_producers : ((creg * idx * idx) * stream_producer) list ref = ref []
let stream_band_key (b : rec_band) = (b.rreg, fold b.rbase, fold b.rlen)
let note_stream_producer (b : rec_band) (p : stream_producer) =
  if Sys_ast.streamed_decodes () then
    stream_producers := (stream_band_key b, p) :: !stream_producers
let source_band reg (b : Qec_ast.band) =
  { rreg = reg; rbase = b.Qec_ast.lo; rlen = Sub (b.Qec_ast.hi, b.Qec_ast.lo) }
(* An extraction's syndrome band: its volume is exactly its records. *)
let note_extract_producer (site : Qec_ast.extract_site option) (window : idx) =
  match site with
  | Some st -> let b = source_band CSyn st.Qec_ast.edst in
      note_stream_producer b (Rounds (window, Some b.rlen))
  | None -> ()
(* The last merge (or batch) built: its rounds' span and its outcome band. *)
let last_merge : (idx * rec_band) option ref = ref None
(* The merge's parents are decoded by their own decodes (their extraction band, or the per-block
   decodes of FORMALRV_MERGE_IDLE): its outcome decode then covers only its product checks. *)
let note_merge_parents_decoded () = match !last_merge with
  | Some (span, outs) -> note_stream_producer outs (Rounds (span, Some outs.rlen))
  | None -> ()
(* The checks per round of the distinct blocks a merge acts on, from each block's declared code. *)
let block_checks code_of (tgt : Qec_ast.ltarget) =
  let blocks = List.sort_uniq compare
    (List.map (fun (f : Qec_ast.lfactor) -> (f.Qec_ast.lfam, fold f.Qec_ast.patch)) tgt) in
  List.fold_left (fun n (fam, _) -> n + Code.check_count (code_of fam)) 0 blocks
let stream_log site (s : stream_input option) why =
  if Sys.getenv_opt "FORMALRV_STREAM_WINDOW_LOG" = Some "1" && Sys_ast.streamed_decodes () then
    Printf.eprintf "STREAMWIN %s %s %s\n%!" !current_gadget site
      (match s with Some s -> "window=" ^ pp s.swindow ^ " bits=" ^ pp s.sbits | None -> "batch " ^ why)
(* The input of an authored decode reading [reads]: every band needs a producer (the equal band, or a
   literal band inside a literal producer band).  Any readout band makes it a batch decode.  The
   windows must agree or all be literal (the largest); the volume sums the distinct producers'. *)
let stream_input_for_reads (reads : rec_band list) : stream_input option * string =
  if not (Sys_ast.streamed_decodes ()) || reads = [] then None, "no input" else
  let producer (b : rec_band) =
    let (reg, base, len) as key = stream_band_key b in
    match List.assoc_opt key !stream_producers with
    | Some p -> Some (key, p)
    | None -> (match base, len with
      | Lit lo, Lit n -> List.find_opt (fun ((r, pb, pl), _) -> match pb, pl with
          | Lit plo, Lit pn -> r = reg && plo <= lo && lo + n <= plo + pn
          | _ -> false) !stream_producers
      | _ -> None) in
  let found = List.map producer reads in
  if List.mem None found then None, "unknown producer" else
  let found = List.sort_uniq compare (List.map Option.get found) in
  if List.exists (fun (_, p) -> p = Readout) found then None, "readout" else
  let rounds = List.filter_map (function (_, Rounds (w, n)) -> Some (w, n) | _ -> None) found in
  if List.exists (fun (_, n) -> n = None) rounds then None, "volume not derived" else
  let window = match List.map fst rounds with
    | [] -> None
    | w :: rest when List.for_all (fun x -> x = w) rest -> Some w
    | all -> List.fold_left (fun acc w -> match acc, w with
        | Some (Lit a), Lit b -> Some (Lit (max a b)) | _ -> None) (Some (Lit 0)) all in
  match window with
  | None -> None, "windows differ"
  | Some w ->
      let bits = List.fold_left (fun acc (_, n) -> Add (acc, Option.get n)) (Lit 0) rounds in
      (match stream_input_of ~window:w ~bits with
       | Some s -> Some s, ""
       | None -> None, "zero window or volume")

(* Keep a coupled decode intact and charge transfer of every check/flag record. *)
let coupled_decode_shape (c : ctx2) rounds (ports : Service_ports.bits Service_ports.t) =
  let width=Service_ports.width ports in
  if Sys_ast.streamed_decodes () then DecodeSyndrome rounds,Lit c.m.decoder_latency_ns else
  match fold width,c.decoder_bandwidth with
  | Lit records,Some bits_per_us when Result.is_ok (Decode_batch.atomic ~bits_per_us
      ~latency_ns:c.m.decoder_latency_ns ~records) ->
      DecodeSyndrome rounds,Lit c.m.decoder_latency_ns
  | _,Some bits_per_us when bits_per_us>0 ->
      let input=fold(Div(Add(Mul(width,Lit 1000),Lit(bits_per_us-1)),Lit bits_per_us)) in
      DecodeSyndromeInput(rounds,input),fold(Add(input,Lit c.m.decoder_latency_ns))
  | _,Some _ -> refuse "coupled decode requires positive classical bandwidth"
  | _,None -> DecodeSyndrome rounds,Lit c.m.decoder_latency_ns

(* Bind the charged input and emitted input at one construction site. *)
let coupled_decode ?stream (c : ctx2) rounds ports =
  let kind,duration=coupled_decode_shape c rounds ports in
  mk kind ~at:c.t ~reads:(Service_ports.record_items ports) ?stream,duration

(* Contracted maintenance is a whole job, not a bare one-ancilla check with an FT label.
   Symbolic rounds need a domain proof; refuse them here rather than use one witness.
   Surrounding source loops and the physical/record bases remain parametric. *)
let contracted_maintenance (c : ctx2) dreg base rounds profile =
  if not(Extraction_contract.valid profile) || profile.code<>c.code then
    refuse "maintenance contract does not bind the declared signed code";
  let count=match fold rounds with Lit n when n>=profile.minimum_rounds -> n
    | _ -> refuse "contracted maintenance requires a literal round count at least %d"
        profile.minimum_rounds in
  let hold=idle_hold_idx c.m rounds in
  (match fold hold with
   | Lit ns when ns>=checked_mul count profile.minimum_round_ns -> ()
   | _ -> refuse "maintenance window is shorter than the selected contract");
  if c.m.reset_ns<=0 || c.m.decoder_latency_ns<=0 then
    refuse "contracted maintenance needs positive reset and decoder latency";
  let aw=fold(Mul(rounds,Lit profile.ancillas_per_round)) in
  let sw=fold(Mul(rounds,Lit profile.records_per_round)) in
  let abase=fresh_pa c aw in
  let bits=fresh_bits c sw in
  let allocate=Op(mk (RequestAncilla aw) ~at:(tick c c.m.reset_ns)
    ~sites:[site_at RAnc abase]) in
  let extract=Op(mk (IdleExtract(Lit 1,rounds)) ~at:(tick_idx c hold)
    ~sites:[site_block dreg base (Lit c.code.n);site_block RAnc abase aw] ~writes:[bits]) in
  let ports=Service_ports.records [bits] in
  (* Streamed input: the extraction's hold wrote all rounds x records-per-round records. *)
  let stream=stream_input_of ~window:hold ~bits:sw in
  stream_log "contracted-maintenance" stream "";
  let decode,duration=coupled_decode ?stream c rounds ports in
  ignore(tick_idx c duration);
  (* The normal last-use pass inserts the physical return after extraction. *)
  seq_all [allocate;extract;Op decode]

let maintain_block (c : ctx2) dreg base rounds : prog =
  if Sys_ast.background_maintenance () then begin
    let name = if dreg = RAncPatch then lanc_extraction_gadget_name else extraction_gadget_name in
    let span = match Hashtbl.find_opt g_span name with
      | Some span -> span
      | None -> (extraction_gadget ~dreg ~name ~m:c.m ?routing_bandwidth:c.routing_bandwidth c.code).gspan in
    c.t <- fold (Add (c.t, Mul (fold rounds, span)));
    Skip
  end else
  match c.maintenance_contract with
  | Some profile when fold rounds<>Lit 0 -> contracted_maintenance c dreg base rounds profile
  | _ ->
  let rounds = fold rounds in
  let checks = Lit (Code.check_count c.code) in
  let width = fold (Mul (rounds, checks)) in
  match rounds, checks with
  | Lit 0, _ | _, Lit 0 -> Skip
  | _ ->
      let abase = fresh_pa c width in
      let bits = fresh_bits c width in
      let round offset =
        let name = maintenance_name c c.code dreg in
        match c.share_extraction, Hashtbl.find_opt g_span name with
        | true, Some span when bits.rreg = CSeam ->
            let at = tick_idx c span in
            Call(name,[base;Add(abase,offset);Add(bits.rbase,offset)],at)
        | _ -> surface_round ~dreg ~creg:bits.rreg c base (Add(abase,offset))
            (Add(bits.rbase,offset)) in
      let at = c.t in
      let limit, sized_input = match c.decoder_bandwidth with
        | _ when Sys_ast.streamed_decodes () -> None, false
        | None -> None, false
        | Some bits_per_us ->
            (match Decode_batch.rounds_per_job ~bits_per_us
                ~latency_ns:c.m.decoder_latency_ns ~checks:(Code.check_count c.code) with
             | Ok limit -> Some limit, false
             | Error _ when bits_per_us>0 && c.m.decoder_latency_ns>0 &&
                 bits_per_us<=max_int/c.m.decoder_latency_ns ->
                 (* Keep an oversized round intact and charge its input transfer.
                    One complete round per job bounds record age without pretending
                    that starting later changes the required input bandwidth. *)
                 Some 1, true
             | Error message -> refuse "idle maintenance: %s" message) in
      (* Streamed input: [span], the rounds that wrote [records] (rounds x this block's checks). *)
      let decode_job span rounds records =
        let stream = stream_input_of ~window:span ~bits:records.rlen in
        stream_log "idle-maintenance-job" stream "";
        if sized_input then coupled_decode ?stream c rounds (Service_ports.records [records])
        else mk (DecodeSyndrome rounds) ~at:c.t ~reads:[records] ?stream,Lit c.m.decoder_latency_ns in
      let decode_span = if sized_input then
          snd(coupled_decode_shape c (Lit 1) (Service_ports.records [{bits with rlen=checks}]))
        else Lit c.m.decoder_latency_ns in
      let streamed = match limit, rounds with
        | Some limit, Lit count -> count > limit
        | Some _, _ -> true
        | None, _ -> false in
      if streamed then begin
        let limit = Option.get limit in
        let job = local_binder c "rv_maint_decode" [rounds;bits.rbase;at;base;abase] in
        let first = Mul (Var job, Lit limit) in
        let size = fold (Sub (Lit limit, Sub (Lit limit, Sub (rounds, first)))) in
        let rv = local_binder c "rv_maint_round"
          [base;rounds;abase;bits.rbase;at;Var job] in
        let offset = Mul (Add (first, Var rv), checks) in
        let present = fold (Sub (Lit 1, Sub (Lit 1, rounds))) in
        let jobs = fold (Add (present, Div (Sub (rounds, Lit 1), Lit limit))) in
        let period = ref (Lit 0) in
        let batch, _ = relative_clock c (fun () ->
          let body, span = relative_clock c (fun () -> round offset) in
          period := span;
          c.t <- fold (Mul (size, span));
          let records = {bits with rbase=fold (Add (bits.rbase, Mul (first, checks)));
            rlen=fold (Mul (size, checks))} in
          let decode, duration = decode_job (Mul (size, span)) size records in
          c.t <- fold (Add (c.t, duration));
          mk_seq (ForRange (rv, Lit 0, size, span, body)) (Op decode)) in
        (* A completed batch is decoded before the next batch. The last batch may be
           shorter, but the outer pitch is constant. Record/ancilla addresses retain
           the original global round number, including through nested source frames. *)
        let pitch = fold (Add (Mul (Lit limit, !period), decode_span)) in
        c.t <- fold (Add (at, Add (Mul (rounds, !period),
          Mul (jobs, decode_span))));
        ForRange (job, Lit 0, jobs, pitch, batch)
      end else begin
      let rv = local_binder c "rv_maint_round" [base;rounds;abase;bits.rbase;at] in
      let offset = Mul (Var rv, checks) in
      (* Compiler-owned maintenance records must use the same relocatable namespace on
         both writes and decoder reads. CSyn writes with CSeam reads diverged in loops. *)
      let body, period = relative_clock c (fun () -> round offset) in
      c.t <- fold (Add (at, Mul (rounds, period)));
      let decoder_binder = local_binder c "rv_maint_decode" [rounds;bits.rbase;c.t] in
      let present = fold (Sub (Lit 1, Sub (Lit 1, rounds))) in
      let decode = match limit, rounds with
        | None, _ | Some _, Lit 0 ->
            (* Streamed input: the [rounds] rounds of [period] just emitted, rounds x checks records. *)
            let stream = stream_input_of ~window:(Mul (rounds, period)) ~bits:width in
            stream_log "idle-maintenance" stream "";
            let decode = Op (mk (DecodeSyndrome rounds) ~at:c.t ~reads:[bits] ?stream) in
            c.t <- fold (Add (c.t, Mul (present, Lit c.m.decoder_latency_ns)));
            (match present with Lit 1 -> decode
             | _ -> ForRange (decoder_binder, Lit 0, present,
                      Lit c.m.decoder_latency_ns, decode))
        | Some limit, Lit count when count <= limit ->
            let decode, duration = decode_job (Mul (rounds, period)) rounds bits in
            c.t <- fold (Add (c.t, duration));
            Op decode
        | Some _, _ -> assert false in
      mk_seq (ForRange (rv, Lit 0, rounds, period, body)) decode
      end

(* Exclusions name physical blocks, not a count. Their predicates handle
   symbolic aliases without dropping a different idle block. *)
let maintenance_window count max_excluded uncovered =
  (* Trim only excluded endpoints. Interior holes retain their fixed loop pitch,
     so no binder-dependent period or implicit timing convention is introduced.
     At most [max_excluded] distinct endpoints can be covered. The live-range
     predicate is essential when exclusions outnumber the actual blocks. *)
  let rec endpoint trailing j enabled total =
    if j = max_excluded then total else
    let present = fold (Sub (Lit 1, Sub (Lit 1, Sub (count, Lit j)))) in
    let index = if trailing then fold (Sub (count, Lit (j + 1))) else Lit j in
    let covered = fold (Sub (Lit 1, uncovered index)) in
    let enabled = fold (Mul (enabled, Mul (present, covered))) in
    endpoint trailing (j + 1) enabled (fold (Add (total, enabled))) in
  endpoint false 0 (Lit 1) (Lit 0),
  fold (Sub (count, endpoint true 0 (Lit 1) (Lit 0)))

(* Scratch (FORMALRV_CONCURRENT_IDLE): the idle patches of a family as disjoint
   loop ranges between its excluded patch indices, so an idle loop running
   concurrently with the parents' extraction never has a parent inside its hull.
   Indices are symbolic; with monus arithmetic the ranges are [0, min e) and, for
   each first occurrence e_i, [e_i + 1, next_i) where next_i is the least excluded
   index above e_i, or [count].  An index at or above [count] contributes nothing. *)
let idle_segments count (excl : idx list) : (idx * idx) list =
  let sub a b = fold (Sub (a, b)) and add a b = fold (Add (a, b)) and mul a b = fold (Mul (a, b)) in
  let gt a b = sub (Lit 1) (sub (Lit 1) (sub a b)) in
  let lower a b = sub a (sub a b) in
  let indexed = List.mapi (fun i e -> (i, e)) excl in
  let segment (i, e) =
    let first = List.fold_left (fun acc (j, f) ->
      if j >= i then acc else mul acc (add (gt f e) (gt e f))) (Lit 1) indexed in
    let next = List.fold_left (fun acc (j, f) ->
      if j = i then acc else lower acc (sub count (mul (gt f e) (sub count f)))) count indexed in
    let lo = add e (Lit 1) in
    (lo, add lo (mul first (sub next lo))) in
  (Lit 0, List.fold_left lower count excl) :: List.map segment indexed

(* Scratch: inside a concurrent `rv_pgroup` the idle maintenance is the GROUP's.  Each member would otherwise
   maintain the same idle blocks (its non-parents) at the same time as the others.  A member's
   `idle_addressed` records its parents and rounds here and emits nothing; the group then maintains the blocks
   that no member's merge used, once, after its members (the same after-the-merge model as a single merge). *)
let group_idle = ref None

let idle_addressed_inner (c : ctx2) rounds excluded : prog =
  if c.inherited_blocks then
    refuse "idle maintenance needs an enclosing encoded ancilla whose allocation frame cannot be relocated into this loop";
  let uncovered reg base = List.fold_left (fun enabled (rg, other) ->
    if reg_pretty reg <> reg_pretty rg then enabled
    else fold (Mul (enabled, Sub (Lit 1, Qec_ast.idx_equal base other))))
    (Lit 1) excluded in
  (* Parallel idle maintenance: every idle block/family starts at [origin]; each
     trip already owns distinct ancilla/record identities and a distinct block.
     The clock advances by the longest group. The VM charges the concurrent
     gate/decoder/bandwidth/qubit demand of all simultaneous trips. *)
  let parallel = flag "FORMALRV_PARALLEL_IDLE" in
  let origin = c.t and spans = ref [] in
  let start_group () = if parallel then c.t <- origin in
  let conditional c enabled make =
    start_group ();
    match fold enabled with
    | Lit 0 -> Skip
    | enabled ->
        let at = c.t in
        let body, span = Compile_profile.stage "R2 idle local clock" (fun () ->
          relative_clock c make) in
        if parallel then spans := span :: !spans;
        c.t <- Compile_profile.stage "R2 idle clock advance" (fun () ->
          fold (Add (at, if flag "FORMALRV_CONSERVATIVE_IDLE_CLOCK" then span else Mul (enabled, span))));
        match enabled with Lit 1 -> body
          | _ -> ForRange (wrapper_binder c "rv_maint_present" [enabled;span] body,
              Lit 0, enabled, span, body) in
  (* Fixed slots keep the loop pitch independent of its binder. The subsequent
     resource scheduler can compact/overlap concrete independent operations. *)
  let data_family base count code = let fbase = base in with_code c code (fun () ->
    Compile_profile.stage "R2 idle data" (fun () -> match fold count with
    | Lit 0 -> Skip
    | count ->
        start_group ();
        let first, last = maintenance_window count (List.length excluded)
          (fun p -> uncovered RData (fold (Add(base,Mul (p, Lit c.code.Code.n))))) in
        let trips = fold (Sub (last, first)) in
        if trips = Lit 0 then Skip else
        let at = c.t and abase = c.pa_next in
        apply_record_floor c;
        let cbase = c.mr_next in
        let awidth,swidth = maintenance_widths c rounds in
        let binder = local_binder c "rv_maint_patch"
          (count :: rounds :: at :: abase :: cbase :: List.map snd excluded) in
        let p = Var binder in
        c.pa_next <- fold (Add (abase, Mul (p, awidth)));
        c.mr_next <- fold (Add (cbase, Mul (p, swidth)));
        let base = fold (Add(base,Mul (p, Lit c.code.Code.n))) in
        let body, period = relative_clock c (fun () -> maintain_block c RData base rounds) in
        let enabled = uncovered RData base in
        let body = match enabled with Lit 1 -> body
          | _ -> ForRange (wrapper_binder c "rv_maint_data_present" [enabled;period] body,
              Lit 0, enabled, period, body) in
        c.pa_next <- fold (Add (abase, Mul (count, awidth)));
        c.mr_next <- fold (Add (cbase, Mul (count, swidth)));
        if parallel then begin
          spans := period :: !spans;
          c.t <- fold (Add (at, period));
          if flag "FORMALRV_CONCURRENT_IDLE" then
            let n = Lit c.code.Code.n in
            let patch_of addr =
              let inside = fold (Mul (Sub (Lit 1, Sub (fbase, addr)),
                Sub (Lit 1, Sub (Lit 1, Sub (Add (fbase, Mul (count, n)), addr))))) in
              fold (Sub (count, Mul (inside, Sub (count, Div (Sub (addr, fbase), n))))) in
            let excl = List.filter_map (fun (rg, addr) ->
              if reg_pretty rg = reg_pretty RData then Some (patch_of addr) else None) excluded in
            seq_all (List.map (fun (lo, hi) -> ForRange (binder, lo, hi, Lit 0, body))
              (idle_segments count excl))
          else
          ForRange (binder, first, last, Lit 0, body)
        end else begin
        c.t <- fold (Add (at, Mul ((if flag "FORMALRV_CONSERVATIVE_IDLE_CLOCK" then count else trips), period)));
        ForRange (binder, first, last, period, body) end)) in
  let data = match c.families with
    | None -> data_family (Lit 0) c.data_patches c.code
    | Some fs -> seq_all (map_ordered (fun (f:Qec_families.family) ->
        data_family f.base f.count f.code) (Qec_families.data fs)) in
  let ancilla = Compile_profile.stage "R2 idle ancilla" (fun () -> map_ordered (fun (base, live) ->
    let enabled = Compile_profile.stage "R2 idle ancilla alias" (fun () ->
      fold (Mul (live, uncovered RAncPatch base))) in
    conditional c enabled
      (fun () -> Compile_profile.stage "R2 idle ancilla circuit" (fun () ->
        maintain_block c RAncPatch base rounds))) c.maintained_blocks) in
  let ranges = Compile_profile.stage "R2 idle families" (fun () -> map_ordered (fun (base,count,retired) ->
    start_group ();
    let at = c.t and abase = c.pa_next in
    apply_record_floor c;
    let cbase = c.mr_next in
    let awidth,swidth = maintenance_widths c rounds in
    let binder = local_binder c "rv_maint_family"
      (base :: count :: rounds :: at :: abase :: cbase :: retired @ List.map snd excluded) in
    let p = Var binder in
    c.pa_next <- fold (Add (abase, Mul (p, awidth)));
    c.mr_next <- fold (Add (cbase, Mul (p, swidth)));
    let block = fold (Add (base, Mul (p, Lit c.code.Code.n))) in
    let body, period = relative_clock c (fun () -> maintain_block c RAncPatch block rounds) in
    let live = List.fold_left (fun enabled other ->
      fold (Mul (enabled, Sub (Lit 1, Qec_ast.idx_equal block other))))
      (uncovered RAncPatch block) retired in
    let body = ForRange (wrapper_binder c "rv_maint_family_present" [live;period] body,
      Lit 0, live, period, body) in
    c.pa_next <- fold (Add (abase, Mul (count, awidth)));
    c.mr_next <- fold (Add (cbase, Mul (count, swidth)));
    if parallel then begin
      spans := period :: !spans;
      c.t <- fold (Add (at, period));
      ForRange (binder, Lit 0, count, Lit 0, body)
    end else begin
    c.t <- fold (Add (at, Mul (count, period)));
    ForRange (binder, Lit 0, count, period, body) end) c.maintained_ranges) in
  if parallel then
    c.t <- (match !spans with
      | [] -> origin
      | first :: rest -> fold (Add (origin, List.fold_left clock_max first rest)));
  seq_all (data :: ancilla @ ranges)

(* Kept for callers requesting maintenance of the whole known scope. A count
   of excluded blocks cannot identify which stabilizers must be extracted. *)
(* Scratch (FORMALRV_BACKGROUND=1): idle blocks are the background service's. *)
let idle_addressed (c : ctx2) rounds excluded : prog =
  match !group_idle with
  | None -> if Sys_ast.background_maintenance () then Skip else idle_addressed_inner c rounds excluded
  | Some acc ->
      let seen, most = !acc in
      let rounds = fold rounds in
      acc := (seen @ excluded, Some (match most with
        | None -> rounds
        | Some r when r = rounds -> r
        | Some r -> fold (Add (r, Sub (rounds, r)))));
      Skip

(* Kept for callers requesting maintenance of the whole known scope. A count
   of excluded blocks cannot identify which stabilizers must be extracted. *)
let idle_block c rounds excluded =
  if fold excluded <> Lit 0 then
    refuse "idle maintenance exclusions must name addressed blocks, not a count";
  idle_addressed c rounds []

(* ── §4.  The walk. ───────────────────────────────────────────────────── *)

(** A `.qec` logical factor's physical data base: patch `p` of a `k=1` family
    starts at physical data qubit `p * n`.  The naive map again (owner's rule
    2), one level down: logical patch → physical block. *)
let data_base (c : ctx2) (patch : idx) : idx = Mul (patch, Lit c.code.Code.n)

(** A logical patch, as the data qubits it is.                    [owner, names]

    Owner: *"all data qubits share the same name `data`"* - and `patch[a]` was a
    register of its own, spelled differently, indexed differently (patch `a` versus
    qubit `a`), and naming the same physical objects.  Exactly the `ancilla_patch`
    defect one register over: two names for one thing, and two index spaces that a
    reader has to keep apart by hand.

    The resolution is the same one.  A patch is a range of `data`: patch `a` is
      `data[a*n .. a*n + n - 1]`.  `data_base` was already computing exactly that
      mapping for every merge and every readout; the frame updates and routes were
      the only sites that kept the patch index raw. *)
(* Family-aware, like `merge_circuit` and the logical readout.  A `frame` or a
   `split` can name an ANCILLA-family factor - the port patch of a T-teleport is one -
   and mapping its index through `data_base` puts VM-provided qubits into the
   program's data register.  Third site with the same cause; the test is centralised
   here so there is not a fourth. *)
(** The physical qubits of one logical factor's patch.

    [ax] is the factor's Pauli and it is not optional decoration.  A `route` over a merge's
      operands is axis-free — a corridor has no operator — but a frame update is a Pauli product
      and its axis lives per factor (`Z[LogicData[0][0]] X[LogicData[1][0]]`).  Passing `~ax:true`
      is what makes the product readable in the listing; see `paxis`. *)
let patch_sites ?(ax : (Code.pauli -> Code.pauli) option) (c : ctx2)
    (f : Qec_ast.lfactor) : site list =
  (* [ax] is a transform, not a flag.  It was introduced because a frame statement
     carries the Pauli it applies (`fun k -> k`) while the split fixup carried the
     conjugate — and the split fixup is gone (see the `Split` arm: this gadget's
     split needs no data-side correction).  The transform stays because the one
     surviving caller shape is still `fun k -> k` and a boolean would only
     re-introduce the assumption that a printed axis equals the factor's. *)
  let p =
    Option.map
      (fun (g : Code.pauli -> Code.pauli) ->
        let k =
          match f.Qec_ast.lkind with
          | Qppm_ast.X -> Code.PX | Qppm_ast.Y -> Code.PY | Qppm_ast.Z -> Code.PZ
        in
        match g k with Code.PX -> PaX | Code.PY -> PaY | Code.PZ -> PaZ)
      ax
  in
  if String.equal f.Qec_ast.lfam "LogicalAncilla" then
    let base = logical_patch c f.Qec_ast.patch in
    List.init (code_for c f.Qec_ast.lfam).Code.n (fun q ->
        { sreg = RSurg; sidx = fold (Add (base, Lit q)); shi = None; spauli = p })
  else
    List.init (code_for c f.Qec_ast.lfam).Code.n (fun q ->
        { sreg = RData; sidx = fold (Add (factor_base c f, Lit q))
        ; shi = None; spauli = p })

(** The .qec Pauli kind as the code layer names it. *)
let kind_of : Qppm_ast.pkind -> Code.pauli = function
  | Qppm_ast.X -> Code.PX
  | Qppm_ast.Y -> Code.PY
  | Qppm_ast.Z -> Code.PZ

(** The product of two rows as Pauli operators, with its phase `i^k`: letters
    multiply site by site (`X·Z = -iY`, `Z·X = iY`, `X·Y = iZ`, `Y·X = -iZ`,
    `Y·Z = iX`, `Z·Y = -iX`, equal letters cancel), and the rows' signs add.
    The returned row is unsigned; the caller folds `k` into a sign or refuses. *)
let row_product (a : Code.oper) (b : Code.oper) : Code.oper * int =
  let phase = ref ((if a.Code.negative then 2 else 0) + (if b.Code.negative then 2 else 0)) in
  let mul p q =
    match p, q with
    | Code.PX, Code.PZ -> (Some Code.PY, 3) | Code.PZ, Code.PX -> (Some Code.PY, 1)
    | Code.PX, Code.PY -> (Some Code.PZ, 1) | Code.PY, Code.PX -> (Some Code.PZ, 3)
    | Code.PY, Code.PZ -> (Some Code.PX, 1) | Code.PZ, Code.PY -> (Some Code.PX, 3)
    | _ -> (None, 0)
  in
  let first =
    List.filter_map
      (fun (q, p) ->
        match Code.letter_at b q with
        | None -> Some (q, p)
        | Some p' ->
            let r, k = mul p p' in
            phase := !phase + k;
            Option.map (fun r -> (q, r)) r)
      a.Code.sites
  in
  let rest = List.filter (fun (q, _) -> Code.letter_at a q = None) b.Code.sites in
  ({ Code.negative = false; sites = first @ rest }, !phase mod 4)

(** The signed row a logical factor names on its block: the declared X or Z
    representative as written — sign and per-site letters — or, for Y, the
    Hermitian product `Ȳ = i X̄ Z̄` folded into one signed row.  This is the
    ONE place the seam ladder, the transversal readout and the parametric
    rotation read a factor's physical operator from, so they cannot disagree.
    `i X̄ Z̄` with an imaginary phase is not an observable; it is refused, not
      emitted with a dropped phase (an even X̄/Z̄ overlap on uniform rows). *)
let factor_row (code : Code.block) (f : Qec_ast.lfactor) : Code.oper =
  let j = match fold f.Qec_ast.logical with
    | Lit j when j >= 0 && j < code.Code.k -> j
    | Lit j -> refuse "logical index %d is outside code `%s` (k=%d)" j code.Code.name code.Code.k
    | _ when code.Code.k > 1 && flag "FORMALRV_REPRESENTATIVE_LOGICAL" -> 0
    | _ -> refuse "symbolic logical index requires guarded representative dispatch" in
  let row k =
    match Code.logical_row code k j with
    | Some r -> r
    | None -> refuse "code `%s` declares no %s representative for logical %d"
        code.Code.name (Code.pauli_pretty k) j
  in
  match f.Qec_ast.lkind with
  | Qppm_ast.X -> row Code.PX
  | Qppm_ast.Z -> row Code.PZ
  | Qppm_ast.Y ->
      let r, k = row_product (row Code.PX) (row Code.PZ) in
      (match (k + 1) mod 4 with
       | 0 -> r
       | 2 -> { r with Code.negative = true }
       | _ -> refuse "logical Y of code `%s` at index %d is not Hermitian: i X̄ Z̄ carries an \
                      imaginary phase, so the declared X̄/Z̄ pair cannot name an observable"
                code.Code.name j)

(** The sign of the operator a factor names — the row's own sign for X/Z, and
    the folded `(-1)^((|X̄∩Z̄|-1)/2)` of `i X̄ Z̄` for Y on uniform rows. *)
let factor_negative (code : Code.block) (f : Qec_ast.lfactor) : bool =
  match fold f.Qec_ast.logical with
  | Lit _ -> (factor_row code f).Code.negative
  | _ -> false

let factor_variants (code : Code.block) (f : Qec_ast.lfactor) =
  match fold f.Qec_ast.logical with
  | Lit _ -> [ (Lit 1, f) ]
  | _ when code.Code.k > 1 && flag "FORMALRV_REPRESENTATIVE_LOGICAL" ->
      [ (Lit 1, { f with Qec_ast.logical = Lit 0 }) ]
  | j -> List.init code.Code.k (fun i ->
      (Qec_ast.idx_equal j (Lit i), { f with Qec_ast.logical = Lit i }))

(** A rotation acts on the complete Pauli product. Dispatching each factor as a
    separate rotation changes that unitary, so enumerate complete representative
    combinations and guard the entire opcode. The limit is explicit to avoid an
    exponential output expansion for high-rate codes with many symbolic factors. *)
let rotation_variants (code : Code.block) (target : Qec_ast.ltarget) =
  let limit = 256 in
  let combinations = List.fold_left (fun count f ->
    let choices = match fold f.Qec_ast.logical with Lit _ -> 1 | _ -> code.Code.k in
    if choices <= 0 || count > limit / choices then
      refuse "symbolic rotation representative dispatch exceeds %d alternatives for code `%s`"
        limit code.Code.name;
    count * choices) 1 target in
  ignore combinations;
  List.fold_left (fun prefixes f ->
    List.concat_map (fun (enabled, reversed) ->
      List.map (fun (condition, representative) ->
        (fold (Mul (enabled, condition)), representative :: reversed))
        (factor_variants code f)) prefixes)
    [ (Lit 1, []) ] target
  |> List.map (fun (enabled, reversed) -> (enabled, List.rev reversed))

let paxis_of : Code.pauli -> paxis = function
  | Code.PX -> PaX
  | Code.PY -> PaY
  | Code.PZ -> PaZ

(** The two-qubit gate that applies `P` to the target controlled on the syndrome
    ancilla.  This is the half that decides which observable is measured. *)
let ctrl_gate_of : Code.pauli -> string = function
  | Code.PX -> "CNOT"
  | Code.PZ -> "CZ"
  | Code.PY -> "CY"

(** A6c on the operator the seam actually measures.  A logical representative
    must commute with every declared check of its block, or the merge disturbs
    the code space.  `Code.check_wf` asserts this of the DECLARED logicals; this
    asserts it of the representative this merge picked, which is the one the
    emitted circuit implements — the distinction the X-for-everything defect
    lived in. *)
let check_representative (code : Code.block) (o : Code.oper) : unit =
  if o.Code.sites <> [] then
    match List.find_opt (fun (st : Code.oper) -> not (Code.commutes o st)) code.Code.stabs with
    | None -> ()
    | Some st ->
        refuse
          "the merge's representative %s does NOT commute with the declared check %s of \
           code `%s`: the seam would measure an operator that leaves the code space.  The \
           representative is the CODE's to fix, not the compiler's to adjust."
          (Code.oper_pretty o) (Code.oper_pretty st) code.Code.name

(** **The physical sites one logical factor acts on, with their axes.**

    One rule, one place: the seam ladder and the parametric rotation must agree
    about what `Z[LogicData[a][0]]` means physically, or the two instructions
    describe different operators on the same declared factor.  Each factor
    contributes its own declared representative and its own Pauli kind (a `Y`
    contributes both halves), and every site carries its axis in `spauli`.
    NOT `patch_sites`, which spreads one Pauli over ALL `code.n` qubits of the
      patch — that is the very thing the merge stopped doing. *)
let factor_logical_sites (c : ctx2) (f : Qec_ast.lfactor) : (site * Code.pauli) list =
  let is_anc = String.equal f.Qec_ast.lfam "LogicalAncilla" in
  (* Each site carries its own letter from the signed row (`factor_row`); the
     row's sign is read separately by `factor_negative`. *)
  let sites = (factor_row (code_for c f.Qec_ast.lfam) f).Code.sites in
  if is_anc then
    (* The bare key never hit.  `patch_base` is keyed by `pkey` — register
       AND base — since the two ancilla registers were told apart; a bare
       `pp (fold patch)` misses on every lookup and falls back to the raw
       patch index as a physical address. *)
    let base = logical_patch c f.Qec_ast.patch in
    (* `RSurg`, NOT `RAnc`: a port patch holds its state across the whole
       seam, so it must not move with `shift_pa_anc`'s rounds. *)
    List.map
      (fun (q, kd) ->
        ({ sreg = RSurg; sidx = fold (Add (base, Lit q)); shi = None
         ; spauli = Some (paxis_of kd) }, kd))
      sites
  else
    let dbase = factor_base c f in
    List.map
      (fun (q, kd) ->
        ({ sreg = RData; sidx = Add (dbase, Lit q); shi = None
         ; spauli = Some (paxis_of kd) }, kd))
      sites

(* Scratch FORMALRV_COMBINE_SITES: the product of a joint check's per-site Paulis, one entry per
   physical site, and whether the product carries a -1. *)
let combine_sites (ops : (site * Code.pauli) list) : ((site * Code.pauli) list * bool) option =
  let letter = function Code.PX -> (1, 0, 0) | Code.PZ -> (0, 1, 0) | Code.PY -> (1, 1, 1) in
  let keyed = List.map (fun (st, kd) -> ((reg_pretty st.sreg, pp (fold st.sidx)), st, letter kd)) ops in
  let order = List.fold_left (fun acc (k, st, _) ->
    if List.mem_assoc k acc then acc else acc @ [ (k, st) ]) [] keyed in
  let total = ref 0 and out = ref [] in
  List.iter (fun (k, st) ->
    let x, z, ph = List.fold_left (fun (x, z, ph) (k', _, (bx, bz, bph)) ->
      if k' <> k then (x, z, ph)
      else (x lxor bx, z lxor bz, (ph + bph + 2 * (z land bx)) land 3)) (0, 0, 0) keyed in
    let y = x land z in
    total := (!total + ph - y) land 3;
    if x = 1 || z = 1 then
      out := !out @ [ ({ st with spauli = Some (paxis_of (if y = 1 then Code.PY else if x = 1 then Code.PX else Code.PZ)) },
                       (if y = 1 then Code.PY else if x = 1 then Code.PX else Code.PZ)) ]) order;
  if !total land 1 = 1 then None else Some (!out, !total = 2)

let require_band_count label (b : Qec_ast.band) count =
  if not(allocation_count_equal (port_width label b) (Lit count)) then
    refuse "%s must declare exactly %d entries, got [%s,%s)"
      label count (pp b.lo) (pp b.hi)

(* One member of a scratch fan family, renamed to a fresh binder so it cannot
   capture or be captured by surrounding scalars. *)
let fan_member (c : ctx2) (fam : Qec_ast.fan) (stem : string) =
  let fresh = local_binder c stem
    [ fam.Qec_ast.flo; fam.Qec_ast.fhi; fam.Qec_ast.fmask; fam.Qec_ast.ffactor.Qec_ast.patch;
      fam.Qec_ast.ffactor.Qec_ast.logical; c.t ] in
  let rn e = fold (subst_idx [ fam.Qec_ast.fbinder, Var fresh ] e) in
  let member = { fam.Qec_ast.ffactor with
    Qec_ast.patch = rn fam.Qec_ast.ffactor.Qec_ast.patch;
    logical = rn fam.Qec_ast.ffactor.Qec_ast.logical } in
  (fresh, member, rn fam.Qec_ast.fmask)

(* Scratch: a separate CCZ factory contract (`spec factory_ccz:`), read by
   qec_sys from the machine file.  CCZ requests use it; T requests keep the
   ordinary `spec factory:`. *)
let factory_ccz : Factory_decl.t option ref = ref None

(* Scratch FORMALRV_MAGIC_BATCH / FORMALRV_MAGIC_BATCH_NS: trip count of the enclosing `__par` loop. *)
let par_trips : idx option ref = ref None

(* Scratch (FORMALRV_PLUS_FOLD_ROUNDS=1, with FORMALRV_MERGED_ROUND and FORMALRV_MERGE_IDLE): a transversal
   |+> on a fresh logical-ancilla block leaves its Z-type checks unprojected, and its own `rounds` rounds
   project them.  When the block's next use is a merge, the merged rounds (`all_block_cells`) measure every
   live block's checks, this block's included, so they project the same checks; the preparation's own
   rounds are then dropped.  Holds only when nothing between the preparation and that merge touches the
   block: the statements in between may allocate, prepare other blocks or allocate check space. *)
let plus_fold = ref false

(* `items.(i)` for i >= from, in program order: does block `b`'s next use start a merge that names it? *)
let plus_fold_applies (b : Qec_ast.band) (items : Qec_ast.prog array) (from : int) : bool =
  flag "FORMALRV_PLUS_FOLD_ROUNDS" && flag "FORMALRV_MERGED_ROUND" && flag "FORMALRV_MERGE_IDLE" &&
  let same (b' : Qec_ast.band) = fold b'.Qec_ast.lo = fold b.Qec_ast.lo in
  let rec scan i = i < Array.length items && match items.(i) with
    | Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys, _)) | Qec_ast.Stmt (Qec_ast.PrepPlus _) -> scan (i + 1)
    | Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical, b'))
    | Qec_ast.Stmt (Qec_ast.PrepState (_, Qec_ast.PFresh b')) -> not (same b') && scan (i + 1)
    | Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some _)) ->
        List.exists (fun (f : Qec_ast.lfactor) ->
          String.equal f.Qec_ast.lfam "LogicalAncilla" && fold f.Qec_ast.patch = fold b.Qec_ast.lo) tgt
    | _ -> false in
  scan from

(* Statement-pair rules need the statement that follows a leaf, but `seq_all` nests sequences to the
   left, so no single `Seq` node holds a statement and its successor.  A pre-pass flattens each sequence
   once and records the qualifying leaves by physical identity; the leaf arms of `lower_reserved_inner`
   consult these tables.  The program tree is not rewritten. *)
let phys_find (t : (int, (Qec_ast.prog * 'a) list) Hashtbl.t) (k : Qec_ast.prog) : 'a option =
  match Hashtbl.find_opt t (Hashtbl.hash k) with
  | None -> None
  | Some l -> List.find_map (fun (k', v) -> if k' == k then Some v else None) l

let phys_add (t : (int, (Qec_ast.prog * 'a) list) Hashtbl.t) (k : Qec_ast.prog) (v : 'a) : unit =
  let h = Hashtbl.hash k in
  let l = Option.value ~default:[] (Hashtbl.find_opt t h) in
  if not (List.exists (fun (k', _) -> k' == k) l) then Hashtbl.replace t h ((k, v) :: l)

let prefetch_pair : (int, (Qec_ast.prog * Qec_ast.prog) list) Hashtbl.t = Hashtbl.create 64
let fold_mark : (int, (Qec_ast.prog * unit) list) Hashtbl.t = Hashtbl.create 64
let marked_root : (int, (Qec_ast.prog * unit) list) Hashtbl.t = Hashtbl.create 64
(* The preparation the prefetch arm has just lowered with its allocation; the next leaf. *)
let prefetch_done : Qec_ast.prog option ref = ref None

let rec mark_peepholes (p : Qec_ast.prog) : unit =
  if (flag "FORMALRV_PLUS_PREFETCH" || flag "FORMALRV_PLUS_FOLD_ROUNDS") && phys_find marked_root p = None
  then begin
    phys_add marked_root p ();
    let rec flat acc = function
      | Qec_ast.Seq (x, y) -> flat (flat acc x) y | Qec_ast.Skip -> acc | x -> x :: acc in
    let items = Array.of_list (List.rev (flat [] p)) in
    Array.iteri (fun i x ->
      (match x with
       | Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical, b1)) when i + 1 < Array.length items ->
           (match items.(i + 1) with
            | Qec_ast.Stmt (Qec_ast.PrepState (_, Qec_ast.PFresh b2)) when b1 = b2 -> phys_add prefetch_pair x items.(i + 1)
            | _ -> ())
       | Qec_ast.Stmt (Qec_ast.PrepState (Qec_ast.PSPlus, Qec_ast.PFresh b)) when plus_fold_applies b items (i + 1) ->
           phys_add fold_mark x ()
       | _ -> ());
      match x with
      | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> mark_peepholes b
      | _ -> ()) items
  end
let magic_batch = match Sys.getenv_opt "FORMALRV_MAGIC_BATCH", Sys.getenv_opt "FORMALRV_MAGIC_BATCH_NS" with
  | Some p, Some l -> Some (int_of_string p, int_of_string l) | _ -> None

(* Scratch (FORMALRV_MERGED_ROUND=1): a canonical merge is held back until the
   next statement.  When that statement is the merge's own extraction, both are
   lowered as one loop whose trip is one round of the merged region: the joint
   checks and every parent's own round.  Anything else emits the merge unchanged
   first. *)
let factory_autoccz : Factory_decl.t option ref = ref None

(* Scratch (FORMALRV_MERGED_ROUND=1): a canonical merge is held back until the
   next statement.  When that statement is the merge's own extraction, both are
   lowered as one loop whose trip is one round of the merged region: the joint
   checks and every parent's own round.  Anything else emits the merge unchanged
   first. *)
let pending_merge : (Qec_ast.ltarget * Qec_ast.merged_blk) option ref = ref None

(* Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B): a held-back `mergebatch`, and
   the batch mode in which `merge_circuit` hands one product's round body back instead of looping it. *)

let pending_batch : (Qec_ast.ltarget list * Qec_ast.merged_blk) option ref = ref None
let batch_mode = ref false
let batch_rv : string option ref = ref None
type round_parts = { rp_body : prog; rp_period : idx; rp_lstart : idx; rp_lend : idx
                   ; rp_sel : rec_band list; rp_sa : site }
let captured_round : round_parts option ref = ref None
let batch_sas : site list ref = ref []
(* Sites per cat member (see `merge_circuit`). *)
let cat_chunk_width = 4
(* In a batch every product's per-round cat helpers come from ONE block: trip `rv` of product i uses
   helper j at `base + rv*stride + off_i + j` (and the record at the same offset from `bits`), so a
   trip's private names of every product lie in one window of width `stride`.  (base, bits, stride, off_i). *)
let batch_helpers : (idx * idx * idx * idx) option ref = ref None

(* Scratch (FORMALRV_PLUS_PREFETCH=1): runtime-guard nesting depth of the statement being lowered.  A
   fresh block's preparation is moved earlier only at depth 0: a guarded operation cannot start before
   its selector is known. *)
let guard_depth = ref 0

(* Scratch (FORMALRV_MERGE_DECODE=1): after a merged-round group, the decodes
   that follow start together when the rounds end, instead of one after another
   after the idle maintenance.  (start, span): the clock is start + span, where
   span is the longest of the idle maintenance and the decodes so far, kept
   relative to start so the clock expression does not grow with each merge. *)
let fan_workspace (site : Qec_ast.extract_site option) : Qec_ast.band =
  match site with
  | Some { Qec_ast.eanc = Some ws; _ } -> ws
  | _ -> raise (Refuse2 "a family extraction names its workspace (`using ancilla[..]`)")
(* The family of the open merge, if its target has one: its extraction extracts
   every member's block too.  Closed by the merge's split. *)
let open_fan : Qec_ast.fan option ref = ref None

(* Scratch (FORMALRV_MERGE_DECODE=1): after a merged-round group, the decodes
   that follow start together when the rounds end, instead of one after another
   after the idle maintenance.  (start, span): the clock is start + span, where
   span is the longest of the idle maintenance and the decodes so far, kept
   relative to start so the clock expression does not grow with each merge. *)
let decode_window : (idx * idx) option ref = ref None

let disjoint_rep_cache : (string, int array) Hashtbl.t = Hashtbl.create 4

(* Up to 8 logical indices of [code] whose X and Z representative supports are pairwise
   disjoint (greedy, in index order). *)
let disjoint_reps (code : Code.block) : int array =
  match Hashtbl.find_opt disjoint_rep_cache code.Code.name with
  | Some reps -> reps
  | None ->
      let used = Hashtbl.create 4096 and reps = ref [] and j = ref 0 in
      let support j = List.sort_uniq compare (List.concat_map Code.support
        (List.filter_map (fun k -> Code.logical_row code k j) [ Code.PX; Code.PZ ])) in
      while List.length !reps < 8 && !j < code.Code.k do
        let s = support !j in
        if not (List.exists (Hashtbl.mem used) s) then begin
          List.iter (fun q -> Hashtbl.replace used q ()) s;
          reps := !j :: !reps end;
        incr j
      done;
      let reps = Array.of_list (List.rev !reps) in
      if Array.length reps = 0 then refuse "no representative logical for code `%s`" code.Code.name;
      Hashtbl.replace disjoint_rep_cache code.Code.name reps;
      reps

(* FORMALRV_REPRESENTATIVE_LOGICAL: the i-th symbolic factor of a product is charged on the
   i-th disjoint representative of its code, so distinct factors never share a support. *)
let representative_target (c : ctx2) (tgt : Qec_ast.ltarget) : Qec_ast.ltarget =
  if not (flag "FORMALRV_REPRESENTATIVE_LOGICAL") then tgt
  else List.mapi (fun i (f : Qec_ast.lfactor) -> match fold f.Qec_ast.logical with
    | Lit _ -> f
    | _ ->
        let code = code_for c f.Qec_ast.lfam in
        if code.Code.k <= 1 then f
        else let reps = disjoint_reps code in
          { f with Qec_ast.logical = Lit reps.(i mod Array.length reps) }) tgt

(** The record bands a `.qec` selector list names.  Shared by the conditional
    frame and the guarded block, because they mean the same thing: `SelBits`
    names a band R1 declared, whose XOR-parity is the outcome; `SelSeam` names
    the OPEN MERGE's parity, and only this layer knows those bits (`last_seam`
    is the final round's pair, the same two bits the decoder sees).
    A `SelSeam` with no open merge is a source defect and is REFUSED rather
      than pointed at `c[0]`, which is what the whole register mix-up was. *)


(* Combine constant selector bands only when their physical record identities are
   provably disjoint. Unknown bases are not assumed disjoint. Aliased internal tags
   can undergo different later relocation, so do not combine them even when their
   current intervals are separate. Sorting avoids expanding payloads or doing a
   quadratic pairwise scan. *)
let sel_bands (c : ctx2) (sel : Qec_ast.csel list) : rec_band list =
  List.map
    (function
      | Qec_ast.SelBits (rg, b, _) ->
          { rreg = (match rg with Qec_ast.CSyn -> CSyn | Qec_ast.CRec -> CRec)
          ; rbase = b.Qec_ast.lo
          ; rlen = fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) }
      (* One cell of the source record register, at its source index: no loop or
         call relocates it. *)
      | Qec_ast.SelSrc (r, i) -> { rreg = CSrc r; rbase = i; rlen = Lit 1 }
      | Qec_ast.SelSeam -> (
          match c.last_seam with
          | Some ob -> ob
          | None ->
              refuse
                "a guard names a merge's parity (`seam`) and no merge has been emitted in                  this unit: the outcome it reads was never measured")
      (* The listing has no negated guard.  A negated selector is lowered only
         on Pauli frames (expanded into positive ones before lowering) and as the
         else-branch of a complementary readout pair. *)
      | Qec_ast.SelNot _ ->
          refuse "a negated selector outside a Pauli frame or a complementary readout pair has no `.sysprog` form")
    sel


let merge_circuit ?resources ?fan ?round_cells ?(pipeline = true) (c : ctx2) (tgt : Qec_ast.ltarget) : prog =
  if tgt = [] then refuse "canonical surgery requires a nonempty Pauli product";
  let rounds = Qec_families.rounds (code_for c) tgt in
  let sa_idx, checks_base, seam_band, prep =
    match resources with
    | Some (m : Qec_ast.merged_blk) ->
        require_band_count "canonical surgery ancilla" m.manc 1;
        require_band_count "canonical surgery check workspace" m.mcheck_anc (2*rounds);
        require_band_count "canonical surgery outcomes" m.mout (2*rounds);
        reserve_record_ends c [m.mout.hi];
        (declared_anc_base c m.manc, declared_anc_base c m.mcheck_anc,
         { rreg = CRec; rbase = m.mout.lo; rlen = Sub (m.mout.hi, m.mout.lo) }, [])
    | None ->
        (* Standalone circuit API used by semantic regression tests. Production
           MergeOp always passes the resources declared by R1. *)
        let sa_idx = fresh_pa c (Lit 1) in
        let checks = fresh_pa c (Lit (2 * rounds)) in
        let sa = { sreg = RSurg; sidx = sa_idx; shi = None; spauli = None } in
        let rq = Op (mk (RequestAncilla (Lit 1)) ~at:(tick c c.m.reset_ns) ~sites:[ sa ]) in
        let h = Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ sa ]) in
        (sa_idx, checks, fresh_bits c (Lit (2 * rounds)), [ rq; h ])
  in
  let sa = { sreg = RSurg; sidx = sa_idx; shi = None; spauli = None } in
  let inherited = List.concat_map (fun f ->
    f.Qec_ast.patch :: f.Qec_ast.logical ::
      (if String.equal f.Qec_ast.lfam "LogicalAncilla"
       then [logical_patch c f.Qec_ast.patch] else [])) tgt in
  let rv = match !batch_rv with
    | Some v -> v
    | None -> local_binder c "rv_s"
        (sa_idx :: checks_base :: seam_band.rbase :: seam_band.rlen :: c.t :: inherited) in
  let offset j = fold (Add (Mul (Var rv, Lit 2), Lit j)) in
  let seam_bit j =
    { seam_band with rbase = fold (Add (seam_band.rbase, offset j)); rlen = Lit 1 } in
  let parity = { seam_band with
    rbase = fold (Add (seam_band.rbase, Lit (2 * (rounds - 1)))); rlen = Lit 2 } in
  c.last_out <- Some parity;
  c.last_seam <- Some parity;
  c.last_sa <- Some sa;
  c.last_tgt <- Some tgt;
  c.last_name <- Option.map (fun (m : Qec_ast.merged_blk) -> m.mname) resources;
  let controlled sy (st, kd) =
    Op (mk (Gate2q (ctrl_gate_of kd)) ~at:(tick c c.m.gate2q_ns) ~sites:[ sy; st ]) in
  let factor_ladder ~reroute sy f =
    seq_all (map_ordered (fun (enabled, f) ->
      let body, duration = relative_clock c (fun () ->
        let ops = factor_logical_sites c f in
        let ladder = if reroute then routed_ladder c
            (List.map (fun (st,kd) -> ctrl_gate_of kd, [sy;st]) ops)
          else map_ordered (controlled sy) ops in
        let phase = if factor_negative (code_for c f.Qec_ast.lfam) f then
          [ Op (mk (Gate1q "Z") ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ]) ] else [] in
        seq_all (ladder @ phase)) in
      let body = match f.Qec_ast.lsel with None -> body | Some s -> Guard (sel_bands c [ s ], body) in
      match fold enabled with
      | Lit 1 -> body
      | _ -> ForRange (wrapper_binder c "rv_logical_case" [enabled;duration] body,
          Lit 0, enabled, duration, body))
      (factor_variants (code_for c f.Qec_ast.lfam) f)) in
  (* FORMALRV_CAT_CHECK=1: measure the joint check through a cat state.  The
     syndrome qubit is spread into a k-qubit GHZ state by a log-depth CNOT tree,
     each member applies its slice (at most four sites) of the controlled-P
     ladder in parallel, the tree is undone, and the root is read in X exactly
     as before.  The helpers return to |0>, are read in Z into R2-owned records
     and are consumed.  Used only when every factor has one representative, no
     physical site repeats, and the check has more than four sites. *)
  let cat_chunk = cat_chunk_width in
  let cat_lead = ref None in
  let combined_negative = ref false in
  (* Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A): a record-selected
     factor's controlled Paulis run under a guard on its selector's bands.  Its sites must be disjoint from
     every other factor's, so presence never changes another site's letter. *)
  let selected = List.filter (fun f -> f.Qec_ast.lsel <> None) tgt in
  let site_key (st : site) = (reg_pretty st.sreg, fold st.sidx) in
  let site_guards = List.concat_map (fun f -> match f.Qec_ast.lsel with
    | None -> []
    | Some s -> let bands = sel_bands c [ s ] in
        List.map (fun (st, _) -> (site_key st, bands)) (factor_logical_sites c f)) tgt in
  (* A selected factor may share its logical with ONE unselected factor of another letter (the X/Y readout of
     an auto-corrected pi/8 injection): the ladder applies the earlier factor's controlled Paulis first, so on
     the all-ones branch it implements (-1)^m a_L b_L, m = the overlap sites where the unselected letter `a`
     acts first; the measured letter c_L = eps^-1 a_L b_L (a_L b_L = eps c_L, eps = +-i) needs the phase
     eps^-1 (-1)^m on the check qubit, under the selector.  `pair_fixes`: (selector bands, gate). *)
  let indexed = List.mapi (fun i f -> (i, f)) tgt in
  let same_logical (f : Qec_ast.lfactor) (g : Qec_ast.lfactor) =
    String.equal f.Qec_ast.lfam g.Qec_ast.lfam && fold f.Qec_ast.patch = fold g.Qec_ast.patch
    && fold f.Qec_ast.logical = fold g.Qec_ast.logical && f.Qec_ast.lkind <> g.Qec_ast.lkind in
  let pairs = List.concat_map (fun (j, g) -> match g.Qec_ast.lsel with
    | None -> []
    | Some _ -> List.filter_map (fun (i, f) ->
        if f.Qec_ast.lsel = None && same_logical f g then Some (i, j) else None) indexed) indexed in
  let keys_of f = List.map (fun (st, _) -> site_key st) (factor_logical_sites c f) in
  if selected <> [] then begin
    List.iter (fun (j, g) -> if g.Qec_ast.lsel <> None then begin
      let partners = List.filter (fun (_, j') -> j' = j) pairs in
      if List.length partners > 1 then refuse "merge: a record-selected factor has two partners on its logical";
      let others = List.concat_map (fun (i, f) ->
        if i = j || List.exists (fun (i', _) -> i' = i) partners then [] else keys_of f) indexed in
      let own = keys_of g in
      if List.exists (fun k -> List.mem k others) own
         || List.length (List.sort_uniq compare own) <> List.length own then
        refuse "merge: a record-selected factor shares a physical site with another factor" end) indexed
  end;
  let pair_fixes = List.map (fun (i, j) ->
    let f = List.nth tgt i and g = List.nth tgt j in
    if List.length (factor_variants (code_for c f.Qec_ast.lfam) f) <> 1
       || List.length (factor_variants (code_for c g.Qec_ast.lfam) g) <> 1 then
      refuse "merge: a selected same-logical pair needs single representatives";
    let overlap = List.length (List.filter (fun k -> List.mem k (keys_of g)) (keys_of f)) in
    let m = if i < j then overlap else 0 in
    (* i^e with a_L b_L = i^e' c_L: XZ = -iY, ZX = iY, XY = iZ, YX = -iZ, YZ = iX, ZY = -iX *)
    let eps = match f.Qec_ast.lkind, g.Qec_ast.lkind with
      | Qppm_ast.X, Qppm_ast.Z | Qppm_ast.Y, Qppm_ast.X | Qppm_ast.Z, Qppm_ast.Y -> 3
      | _ -> 1 in
    let e = ((4 - eps) + 2 * m) mod 4 in
    let bands = match g.Qec_ast.lsel with Some s -> sel_bands c [ s ] | None -> [] in
    (bands, match e with 1 -> Some "S" | 2 -> Some "Z" | 3 -> Some "Sdg" | _ -> None)) pairs in
  let guard_of (st : site) = List.assoc_opt (site_key st) site_guards in
  let cat_ops =
    if not (flag "FORMALRV_CAT_CHECK") || fan <> None then None
    else if List.exists (fun f -> List.length (factor_variants (code_for c f.Qec_ast.lfam) f) <> 1) tgt
    then None
    else
      let raw = List.concat_map (factor_logical_sites c) tgt in
      let raw = if not (flag "FORMALRV_COMBINE_SITES") || selected <> [] then raw else
        (match combine_sites raw with
         | Some (o, neg) -> combined_negative := neg; o
         | None -> refuse "joint check: the product of its factors is not Hermitian") in
      let ops = raw @ [ (sa, Code.PX) ] in
      let keys = List.map (fun (s, _) -> (reg_pretty s.sreg, fold s.sidx)) ops in
      let helpers = (List.length ops + cat_chunk - 1) / cat_chunk - 1 in
      if List.length ops <= cat_chunk
         || List.length (List.sort_uniq compare keys) <> List.length keys
         || List.length ops + helpers + 1 > route_limit c then None
      else Some ops in
  let cat_negative =
    (List.length (List.filter (fun f -> factor_negative (code_for c f.Qec_ast.lfam) f) tgt) mod 2 = 1)
    <> !combined_negative in
  (* Scratch (FORMALRV_MERGE_ROUTE_ONCE=1): one route licenses the merge's
     operands, its surgery ancilla and all of its declared check qubits for the
     whole merge, instead of one route per check per round.  The operands do not
     move between rounds.  Per-round cat helpers are requested next to the routed
     check qubit.  Kept only for a declared merge whose route fits the routing
     limit, and never for a fan family. *)
  let hoisted_route =
    if not (flag "FORMALRV_MERGE_ROUTE_ONCE") || fan <> None || resources = None then None
    else
      let operands = List.concat_map (fun f ->
        List.concat_map (fun (_, f) -> List.map fst (factor_logical_sites c f))
          (factor_variants (code_for c f.Qec_ast.lfam) f)) tgt in
      let sites = List.fold_left (fun acc st ->
        let st = { st with sidx = fold st.sidx; spauli = None } in
        if List.exists (fun seen -> reg_pretty seen.sreg = reg_pretty st.sreg &&
            fold seen.sidx = st.sidx && seen.shi = st.shi) acc then acc
        else acc @ [st]) [] (sa :: operands) in
      if List.length sites + 2 * rounds > route_limit c then None
      else Some (site_block RSurg checks_base (Lit (2 * rounds)) :: sites) in
  let routed = hoisted_route <> None || !batch_mode in
  (* The relative time, within one round, after the last gate that touches a
     parent's data.  The parents' own round is placed from here. *)
  let ladder_end = ref (Lit 0) in
  (* The relative time after the joint check's last gate on the surgery ancilla: the ancilla's own check
     starts there.  Through a cat the ancilla is one of the ladder's operands; otherwise the bare CNOT onto
     it follows the ladder. *)
  let sa_release = ref (Lit 0) in
  let cat_check j sy rq ops =
    let w = List.length ops in
    let k = (w + cat_chunk - 1) / cat_chunk in
    let hw = k - 1 in
    let hbase, hbits, stride, off = match !batch_helpers with
      | Some (b, bits, stride, off) -> b, { rreg = CSeam; rbase = bits; rlen = Lit 1 }, stride, off
      | None -> fresh_pa c (Lit (rounds * hw)), fresh_bits c (Lit (rounds * hw)), Lit hw, Lit 0 in
    let slot i = fold (Add (Add (Mul (Var rv, stride), off), Lit (i - 1))) in
    let member i = if i = 0 then sy else
      { sreg = RAnc; sidx = fold (Add (hbase, slot i)); shi = None; spauli = None } in
    let hreq = Op (mk (RequestAncilla (Lit hw)) ~at:(tick c c.m.reset_ns)
      ~sites:[ site_block RAnc (fold (Add (hbase, slot 1))) (Lit hw) ]) in
    let h = Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ]) in
    let route_sites = List.fold_left (fun acc st ->
      let st = { st with sidx = fold st.sidx; spauli = None } in
      if List.exists (fun seen -> reg_pretty seen.sreg = reg_pretty st.sreg &&
          fold seen.sidx = st.sidx && seen.shi = st.shi) acc then acc
      else acc @ [st]) [] (sy :: sa :: List.init hw (fun i -> member (i + 1)) @ List.map fst ops) in
    let route = if routed then Skip
      else Op (mk Route ~at:(tick c c.m.route_latency_ns) ~sites:route_sites) in
    let layer gates =
      let t = c.t in
      c.t <- fold (Add (t, Lit c.m.gate2q_ns));
      List.map (fun (g, sites) -> Op (mk (Gate2q g) ~at:t ~sites)) gates in
    let rec tree span acc = if span >= k then List.rev acc else
      tree (2 * span) (List.filter_map (fun i ->
        if i + span < k then Some ("CNOT", [ member i; member (i + span) ]) else None)
        (List.init span Fun.id) :: acc) in
    let tree = tree 1 [] in
    let spread = List.concat (map_ordered layer tree) in
    if j = 0 then cat_lead := Some c.t;
    let arr = Array.of_list ops in
    let steps = List.filter (( <> ) []) (List.init cat_chunk (fun s ->
      List.filter_map (fun i ->
        let index = i * cat_chunk + s in
        if index < w then (let st, kd = arr.(index) in Some (ctrl_gate_of kd, [ member i; st ], guard_of st))
        else None) (List.init k Fun.id))) in
    let glayer gates =
      let t = c.t in
      c.t <- fold (Add (t, Lit c.m.gate2q_ns));
      List.map (fun (g, sites, gd) ->
        let op = Op (mk (Gate2q g) ~at:t ~sites) in
        match gd with None -> op | Some bands -> Guard (bands, op)) gates in
    let ladders = List.concat (map_ordered glayer steps) in
    ladder_end := c.t;
    sa_release := c.t;
    let unspread = List.concat (map_ordered layer (List.rev tree)) in
    let phase = if cat_negative
      then [ Op (mk (Gate1q "Z") ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ]) ] else [] in
    let t = c.t in
    c.t <- fold (Add (t, Lit c.m.measure_ns));
    let ms = Op (mk (Measure BX) ~at:t ~sites:[ sy ] ~writes:[ seam_bit j ] ~consumes:[ sy ]) in
    let hms = List.init hw (fun i ->
      let m = member (i + 1) in
      Op (mk (Measure BZ) ~at:t ~sites:[ m ] ~consumes:[ m ]
        ~writes:[ { hbits with rbase = fold (Add (hbits.rbase, slot (i + 1))); rlen = Lit 1 } ])) in
    seq_all (rq @ [ hreq; h; route ] @ spread @ ladders @ unspread @ phase @ (ms :: hms)) in
  let measure_check j connection =
    let sy = { sreg = RSurg; sidx = fold (Add (checks_base, offset j)); shi = None; spauli = None } in
    let rq = match resources with
      | None -> [ Op (mk (RequestAncilla (Lit 1)) ~at:(tick c c.m.reset_ns) ~sites:[ sy ]) ]
      | Some _ -> [] in
    match (if connection then cat_ops else None) with
    | Some ops -> cat_check j sy rq ops
    | None ->
    let h = Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ]) in
    (* A route licenses the actual controlled operands of this check. Logical
       representatives can overlap, so reserve each physical site once while
       preserving every Pauli factor in the controlled ladder below. *)
    let operands = if connection then List.concat_map (fun f ->
      List.concat_map (fun (_, f) -> List.map fst (factor_logical_sites c f))
        (factor_variants (code_for c f.Qec_ast.lfam) f)) tgt else [] in
    let route_sites = List.fold_left (fun acc st ->
      let st = { st with sidx = fold st.sidx; spauli = None } in
      if List.exists (fun seen -> reg_pretty seen.sreg = reg_pretty st.sreg &&
          fold seen.sidx = st.sidx && seen.shi = st.shi) acc then acc
      else acc @ [st]) [] (sy :: sa :: operands) in
    let reroute = not routed && List.length route_sites > route_limit c in
    let route_at = c.t in
    let routes = if reroute || routed then [] else
      [Op (mk Route ~at:(tick c c.m.route_latency_ns) ~sites:route_sites)] in
    (* Scratch fan family: every selected member block is routed at the same
       instant as the fixed operands, then joins the ladder one block at a time. *)
    let fan_members stem = match fan with
      | Some fam when connection ->
          if reroute then refuse "a fan-out merge needs an unrouted-limit ladder";
          let fresh, member, mask = fan_member c fam stem in
          Some (fam, fresh, member, mask, local_binder c (stem ^ "_sel") [ mask; Var fresh ])
      | _ -> None in
    let fan_routes = match fan_members "rv_fan_route" with
      | None -> []
      | Some (fam, fresh, member, mask, sel) ->
          let sites = List.fold_left (fun acc (st, _) ->
            let st = { st with sidx = fold st.sidx; spauli = None } in
            if List.exists (fun seen -> reg_pretty seen.sreg = reg_pretty st.sreg &&
                fold seen.sidx = st.sidx) acc then acc else acc @ [ st ])
            [] (factor_logical_sites c member) in
          let route = Op (mk Route ~at:route_at ~sites) in
          [ ForRange (fresh, fam.Qec_ast.flo, fam.Qec_ast.fhi, Lit 0,
              ForRange (sel, Lit 0, mask, Lit 0, route)) ] in
    (* Scratch (FORMALRV_FAN_FIXED_CAT=1): in a fan-out merge measured through a cat, the fixed factors'
       sites join the same cat on helpers of their own (at most `cat_chunk` sites each) instead of a serial
       ladder from the check qubit.  The measured observable is unchanged: every helper's slice multiplies
       into the one product the cat reads.  Kept only for single-representative fixed factors whose
       physical sites are distinct; a negative fixed sign stays a Z on the check qubit. *)
    let fixed_variants = List.map (fun f -> factor_variants (code_for c f.Qec_ast.lfam) f) tgt in
    let fixed_ops =
      if not (connection && fan <> None && flag "FORMALRV_FAN_FIXED_CAT" && flag "FORMALRV_CAT_CHECK")
         || reroute
         || List.exists (function [ (e, _) ] -> fold e <> Lit 1 | _ -> true) fixed_variants then None
      else
        let ops = List.concat_map (function [ (_, f) ] -> factor_logical_sites c f | _ -> []) fixed_variants in
        let keys = List.map (fun (s, _) -> (reg_pretty s.sreg, fold s.sidx)) ops in
        if ops = [] || List.length (List.sort_uniq compare keys) <> List.length keys then None else Some ops in
    let ladder = match fixed_ops with
      | Some _ ->
          let negatives = List.length (List.filter (function
            | [ (_, f) ] -> factor_negative (code_for c f.Qec_ast.lfam) f | _ -> false) fixed_variants) in
          if negatives mod 2 = 1 then [ Op (mk (Gate1q "Z") ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ]) ] else []
      | None -> if connection then map_ordered (factor_ladder ~reroute sy) tgt else [] in
    if connection then ladder_end := c.t;
    let ladder = if not connection then ladder else ladder @ List.filter_map (function
      | bands, Some gate -> Some (Guard (bands, Op (mk (Gate1q gate) ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ])))
      | _, None -> None) pair_fixes in
    (* With FORMALRV_CAT_CHECK the family joins through a symbolic cat tree:
       the check qubit feeds helper h_0, a top-down doubling tree over 24
       unrolled layers spreads a GHZ state over one helper per family slot
       (layer l copies h[jS] into h[jS+S/2], S = 2^(24-l), for jS+S/2 < k, and is
       timed only when present, [S/2 < k]), every helper applies its member's
       ladder in parallel, the tree is undone, and the helpers are read in Z.
       Families of more than 2^24 members are outside the tree. *)
    let fan_ladder, fan_reads = match fan_members "rv_fan_member" with
      | None -> [], (fun _ -> [])
      | Some (fam, fresh, member, mask, sel) ->
          if factor_negative (code_for c member.Qec_ast.lfam) member then
            refuse "a fan-out family needs a positive representative";
          let lo = fam.Qec_ast.flo and hi = fam.Qec_ast.fhi in
          if not (flag "FORMALRV_CAT_CHECK") then begin
            let t0 = c.t in
            let body, period = relative_clock c (fun () ->
              seq_all (map_ordered (controlled sy) (factor_logical_sites c member))) in
            c.t <- fold (Add (t0, Mul (Sub (hi, lo), period)));
            [ ForRange (fresh, lo, hi, period, ForRange (sel, Lit 0, mask, period, body)) ],
            (fun _ -> [])
          end else begin
            (* Scratch FORMALRV_FAN_PRODUCT=1: the selected members' logicals multiply to ONE Pauli supported
               inside the data of the blocks the family spans (patch(lo) .. patch(hi-1)), so the joint check is
               one cat over every data qubit of those blocks -- an upper bound on the product's support, charged
               like the representative logical -- with one helper per `cat_chunk` data qubits, instead of one
               helper per member running the member's whole ladder (whose supports also collide). *)
            let product = flag "FORMALRV_FAN_PRODUCT" in
            let psub v = fold (subst_idx [ fresh, v ] member.Qec_ast.patch) in
            let p0 = psub lo and p1 = psub (fold (Sub (hi, Lit 1))) in
            let nblocks = fold (Add (Sub (p1, p0), Lit 1)) in
            let bn = (code_for c member.Qec_ast.lfam).Code.n in
            let chunks = (bn + cat_chunk - 1) / cat_chunk in
            let k = if product then fold (Mul (nblocks, Lit chunks)) else fold (Sub (hi, lo)) in
            let fixed = Option.value ~default:[] fixed_ops in
            let kf = (List.length fixed + cat_chunk - 1) / cat_chunk in
            let family_k = k in
            let k = fold (Add (k, Lit kf)) in
            let present e = fold (Sub (Lit 1, Sub (Lit 1, e))) in
            let hbase = fresh_pa c (fold (Mul (Lit rounds, k))) in
            let hbits = fresh_bits c (fold (Mul (Lit rounds, k))) in
            let slot i = fold (Add (Mul (Var rv, k), i)) in
            let helper i = { sreg = RAnc; sidx = fold (Add (hbase, slot i)); shi = None; spauli = None } in
            let t_req = c.t in
            c.t <- fold (Add (t_req, Lit c.m.reset_ns));
            let hreq = ForRange (local_binder c "rv_fan_req" [ k; t_req ], Lit 0, present k, Lit 0,
              Op (mk (RequestAncilla k) ~at:t_req
                ~sites:[ site_block RAnc (fold (Add (hbase, Mul (Var rv, k)))) k ])) in
            let link () =
              let t = c.t in
              c.t <- fold (Add (t, Lit c.m.gate2q_ns));
              ForRange (local_binder c "rv_fan_link" [ k; t ], Lit 0, present k, Lit 0,
                Op (mk (Gate2q "CNOT") ~at:t ~sites:[ sy; helper (Lit 0) ])) in
            let layer l =
              let stride = 1 lsl (24 - l) in
              let half = stride / 2 in
              let live = present (fold (Sub (k, Lit half))) in
              let t = c.t in
              c.t <- fold (Add (t, Mul (live, Lit c.m.gate2q_ns)));
              let j = local_binder c "rv_fan_j" [ k; t ] in
              let trips = fold (Div (Add (Sub (k, Lit half), Lit (stride - 1)), Lit stride)) in
              let at = Mul (Var j, Lit stride) in
              ForRange (j, Lit 0, trips, Lit 0,
                Op (mk (Gate2q "CNOT") ~at:t ~sites:[ helper at; helper (Add (at, Lit half)) ])) in
            let layers = List.init 24 Fun.id in
            let first = link () in
            let spread = map_ordered layer layers in
            let t0 = c.t in
            let ladders =
              if product then begin
                let bv = local_binder c "rv_fan_blk" [ nblocks; t0 ] in
                let jv = local_binder c "rv_fan_chunk" [ nblocks; t0 ] in
                let dbase = factor_base c { member with Qec_ast.patch = fold (Add (p0, Var bv)) } in
                let pauli = match member.Qec_ast.lkind with
                  | Qppm_ast.X -> Code.PX | Qppm_ast.Z -> Code.PZ | Qppm_ast.Y -> Code.PY in
                let hidx = fold (Add (Mul (Var bv, Lit chunks), Var jv)) in
                let body, period = relative_clock c (fun () ->
                  seq_all (List.init cat_chunk (fun s ->
                    let q = fold (Add (Mul (Lit cat_chunk, Var jv), Lit s)) in
                    let site = { sreg = RData; sidx = fold (Add (dbase, q)); shi = None
                               ; spauli = Some (paxis_of pauli) } in
                    let op = controlled (helper hidx) (site, pauli) in
                    if (s + 1) * 1 <= bn mod cat_chunk || bn mod cat_chunk = 0 then op
                    else ForRange (local_binder c "rv_fan_tail" [ q ], Lit 0,
                                   present (fold (Sub (Lit bn, q))), Lit 0, op)))) in
                c.t <- fold (Add (t0, period));
                ForRange (bv, Lit 0, nblocks, Lit 0, ForRange (jv, Lit 0, Lit chunks, Lit 0, body))
              end else begin
                let body, period = relative_clock c (fun () ->
                  seq_all (map_ordered (controlled (helper (Sub (Var fresh, lo)))) (factor_logical_sites c member))) in
                c.t <- fold (Add (t0, period));
                ForRange (fresh, lo, hi, Lit 0, ForRange (sel, Lit 0, mask, Lit 0, body))
              end in
            let ladders = if kf = 0 then ladders else begin
              let family_end = c.t in
              let fixed_arr = Array.of_list fixed in
              let chunk_ops i = List.filter_map (fun s ->
                let index = i * cat_chunk + s in
                if index < Array.length fixed_arr then Some fixed_arr.(index) else None) (List.init cat_chunk Fun.id) in
              let fixed_end = ref t0 in
              let parts = map_ordered (fun i ->
                c.t <- t0;
                let body = seq_all (map_ordered (controlled (helper (fold (Add (family_k, Lit i))))) (chunk_ops i)) in
                fixed_end := clock_max !fixed_end c.t;
                body) (List.init kf Fun.id) in
              c.t <- clock_max family_end !fixed_end;
              seq_all (ladders :: parts)
            end in
            let unspread = map_ordered layer (List.rev layers) in
            let last = link () in
            let reads t =
              let i = local_binder c "rv_fan_read" [ k; t ] in
              [ ForRange (i, Lit 0, k, Lit 0,
                  Op (mk (Measure BZ) ~at:t ~sites:[ helper (Var i) ] ~consumes:[ helper (Var i) ]
                    ~writes:[ { hbits with rbase = fold (Add (hbits.rbase, slot (Var i))); rlen = Lit 1 } ])) ] in
            ([ hreq; first ] @ spread @ [ ladders ] @ unspread @ [ last ]), reads
          end in
    let bare = if reroute then routed_ladder c ["CNOT", [sy;sa]]
      else [controlled sy (sa, Code.PX)] in
    if connection then sa_release := c.t;
    let t_ms = c.t in
    let ms = Op (mk (Measure BX) ~at:(tick c c.m.measure_ns) ~sites:[ sy ]
                   ~writes:[ seam_bit j ] ~consumes:[ sy ]) in
    seq_all (rq @ [ h ] @ routes @ fan_routes @ ladder @ fan_ladder @ bare @ [ ms ] @ fan_reads t_ms) in
  let hoisted = if !batch_mode then [] else match hoisted_route with
    | None -> []
    | Some sites -> [ Op (mk Route ~at:(tick c c.m.route_latency_ns) ~sites) ] in
  (* The parents' own round for one trip, from the extraction that follows this
     merge; see `pending_merge`.  Built after the merge's parents are known. *)
  let cells = Option.map (fun f -> f ()) round_cells in
  (* The selected factors' records are read (and must be decoded) before the merge starts. *)
  let sel_service = match List.concat_map snd site_guards with
    | _ when !batch_mode -> []
    | [] -> []
    | bands -> [ Op (mk PauliFrameUpdate ~at:(tick c (frame_hold_ns c.m)) ~reads:(List.sort_uniq compare bands)) ] in
  let t0 = c.t in
  let round_body () =
    let ca = measure_check 0 true in
    (* In a merged round the surgery ancilla's own check starts once the joint
       check's ladder has released that ancilla; the joint check's readout and
       this check then run side by side on disjoint qubits. *)
    let joint_end = c.t in
    if cells <> None then c.t <- !sa_release;
    let cb = measure_check 1 false in
    c.t <- clock_max joint_end c.t;
    match cells with
    | None -> seq_all [ca;cb]
    | Some (cell, span) ->
        (* The parents' round starts once the joint check has left their data,
           so the two never touch the same qubit at once; the round's measure
           and reset overlap the check's readout. *)
        let at = !ladder_end in
        let own = cell (Var rv) at in
        c.t <- clock_max c.t (fold (Add (at, span)));
        seq_all [ca;cb;own] in
  let body, period = relative_clock c round_body in
  if !batch_mode then begin
    captured_round := Some { rp_body = body; rp_period = period
                           ; rp_lstart = (match !cat_lead with Some l -> l | None -> Lit 0)
                           ; rp_lend = !ladder_end; rp_sel = List.concat_map snd site_guards; rp_sa = sa };
    Skip
  end else
  (* Pipelined trips overlap in time.  VM v42 admits that only when every two inputs overlapping trips
     borrow either have the same shape (then it checks the times) or disjoint whole-loop hulls.  The
     every-block cells of FORMALRV_MERGE_IDLE borrow `data[n*rv_all_block ..]`, whose hull meets the
     ladder's operands whenever their shape carries a caller's loop binder, which this layer cannot see
     inside a gadget body; those merges are not pipelined ([pipeline] = false) unless
     FORMALRV_PIPELINE_IDLE=1, whose listing must then pass the VM on its own. *)
  let lead = match !cat_lead, cells with
    | Some lead, Some _ when flag "FORMALRV_PIPELINE_CAT" && pipeline -> lead | _ -> Lit 0 in
  let pitch = fold (Sub (period, lead)) in
  let loop = ForRange (rv, Lit 0, Lit rounds, pitch, body) in
  let loop = seq_all (hoisted @ [ loop ]) in
  c.t <- fold (Add (t0, Add (Mul (Lit rounds, pitch), lead)));
  (* Streamed input: the merge's rounds, [rounds] at [pitch] after the [lead].  The merged region is
     every distinct parent block (its declared code's checks per round) and the product's own checks
     (the outcome band: P*X[a] and X[a] each round).  A family merge's members are not counted here,
     so its volume is not derived. *)
  let rounds_span = fold (Add (Mul (Lit rounds, pitch), lead)) in
  let volume = if fan <> None then None
    else Some (fold (Add (Mul (Lit rounds, Lit (block_checks (code_for c) tgt)), seam_band.rlen))) in
  last_merge := Some (rounds_span, seam_band);
  note_stream_producer seam_band (Rounds (rounds_span, volume));
  let dec = match resources with
    | Some _ -> []  (* R1 emits the decode against this same declared band. *)
    | None ->
        let stream = Option.bind volume (fun bits -> stream_input_of ~window:rounds_span ~bits) in
        stream_log "merge-rounds" stream "family merge";
        [ Op (mk (DecodeSyndrome (Lit rounds))
        ~at:(tick c c.m.decoder_latency_ns) ~reads:[ seam_band ] ?stream) ] in
  seq_all (sel_service @ prep @ [ loop ] @ dec)

(* Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B): a `mergebatch` as ONE loop of
   rounds.  Each product's round (its cat check and its helper check, as `merge_circuit` builds them) is shifted
   so that its data-touching ladder starts when the previous product's ladder ends: the products never use a
   physical qubit at the same time, and everything else in their rounds (cat spreads, readouts, helper checks)
   touches only per-product qubits and overlaps freely.  The parents' own round runs once, after the last
   ladder.  One selector service and one route precede the loop. *)
let batch_circuit ?round_cells (c : ctx2) (products : Qec_ast.ltarget list) (m : Qec_ast.merged_blk) : prog =
  let t = List.length products in
  if t = 0 then refuse "a joint measurement batch needs at least one product";
  let all = List.concat products in
  let rounds = Qec_families.rounds (code_for c) all in
  let per = 2 * rounds in
  require_band_count "joint surgery helpers" m.Qec_ast.manc t;
  require_band_count "joint surgery check workspace" m.Qec_ast.mcheck_anc (t * per);
  require_band_count "joint surgery outcomes" m.Qec_ast.mout (t * per);
  reserve_record_ends c [ m.Qec_ast.mout.Qec_ast.hi ];
  let hbase = declared_anc_base c m.Qec_ast.manc and cbase = declared_anc_base c m.Qec_ast.mcheck_anc in
  let slice (b : Qec_ast.band) w i =
    { Qec_ast.lo = fold (Add (b.Qec_ast.lo, Lit (i * w))); hi = fold (Add (b.Qec_ast.lo, Lit ((i + 1) * w))) } in
  List.iteri (fun i _ -> if i > 0 then begin
      bind_physical c (slice m.Qec_ast.manc 1 i) (fold (Add (hbase, Lit i)));
      bind_physical c (slice m.Qec_ast.mcheck_anc per i) (fold (Add (cbase, Lit (i * per)))) end) products;
  let rv = local_binder c "rv_s" (hbase :: cbase :: m.Qec_ast.mout.Qec_ast.lo :: c.t
                                  :: List.map (fun f -> f.Qec_ast.patch) all) in
  let t_entry = c.t in
  (* An upper bound on each product's cat helpers per round: its cat reads its sites and the surgery
     ancilla, `cat_chunk_width` per member. *)
  let bounds = List.map (fun tgt ->
    let w = List.length (List.concat_map (factor_logical_sites c) (representative_target c tgt)) + 1 in
    max 0 ((w + cat_chunk_width - 1) / cat_chunk_width - 1)) products in
  let stride = List.fold_left ( + ) 0 bounds in
  let hbase = if stride = 0 then Lit 0 else fresh_pa c (Lit (rounds * stride)) in
  let hbits = if stride = 0 then Lit 0 else (fresh_bits c (Lit (rounds * stride))).rbase in
  let hoffs = List.rev (snd (List.fold_left (fun (o, acc) b -> (o + b, o :: acc)) (0, []) bounds)) in
  let parts = Fun.protect ~finally:(fun () -> batch_mode := false; batch_rv := None; batch_helpers := None)
      (fun () ->
    batch_mode := true; batch_rv := Some rv;
    map_ordered (fun (i, tgt) ->
      c.t <- Lit 0;
      batch_helpers := Some (hbase, hbits, Lit stride, Lit (List.nth hoffs i));
      let mi = { m with Qec_ast.manc = slice m.Qec_ast.manc 1 i;
                        mcheck_anc = slice m.Qec_ast.mcheck_anc per i;
                        mout = slice m.Qec_ast.mout per i } in
      captured_round := None;
      ignore (merge_circuit ~resources:mi c (representative_target c tgt));
      match !captured_round with
      | Some p -> p
      | None -> refuse "joint measurement: a product round was not captured")
      (List.mapi (fun i x -> (i, x)) products)) in
  c.t <- t_entry;
  let outs = { rreg = CRec; rbase = m.Qec_ast.mout.Qec_ast.lo;
               rlen = fold (Sub (m.Qec_ast.mout.Qec_ast.hi, m.Qec_ast.mout.Qec_ast.lo)) } in
  c.last_out <- Some outs; c.last_seam <- Some outs;
  c.last_tgt <- Some all; c.last_name <- Some m.Qec_ast.mname;
  batch_sas := List.map (fun p -> p.rp_sa) parts;
  c.last_sa <- Some (List.hd !batch_sas);
  let sel = List.sort_uniq compare (List.concat_map (fun p -> p.rp_sel) parts) in
  let sel_service = if sel = [] then []
    else [ Op (mk PauliFrameUpdate ~at:(tick c (frame_hold_ns c.m)) ~reads:sel) ] in
  let key (st : site) = (reg_pretty st.sreg, fold st.sidx, st.shi) in
  let route_sites = List.fold_left (fun acc st ->
      let st = { st with sidx = fold st.sidx; spauli = None } in
      if List.exists (fun seen -> key seen = key st) acc then acc else acc @ [ st ]) []
    (List.concat_map (fun f -> List.map fst (factor_logical_sites c f)) (representative_target c all)
     @ !batch_sas
     @ List.init t (fun i -> site_block RSurg (fold (Add (cbase, Lit (i * per)))) (Lit per))) in
  let route = [ Op (mk Route ~at:(tick c c.m.route_latency_ns) ~sites:route_sites) ] in
  let offs = List.rev (snd (List.fold_left (fun (prev, acc) p -> match prev with
      | None -> (Some (Lit 0, p), Lit 0 :: acc)
      | Some (off, q) ->
          let o = fold (Add (off, Sub (q.rp_lend, p.rp_lstart))) in (Some (o, p), o :: acc)) (None, []) parts)) in
  let t0 = c.t in
  let cells = Option.map (fun f -> f ()) round_cells in
  let bodies = List.map2 (fun p off -> shift_clock (fold (Add (t0, off))) p.rp_body) parts offs in
  let joint_end = List.fold_left2 (fun acc p off -> clock_max acc (fold (Add (off, p.rp_period)))) (Lit 0) parts offs in
  let last_p = List.nth parts (t - 1) and last_off = List.nth offs (t - 1) in
  let last_ladder = fold (Add (last_off, last_p.rp_lend)) in
  let own, round_end = match cells with
    | None -> [], joint_end
    | Some (cell, span) ->
        [ cell (Var rv) (fold (Add (t0, last_ladder))) ], clock_max joint_end (fold (Add (last_ladder, span))) in
  let loop = ForRange (rv, Lit 0, Lit rounds, round_end, seq_all (bodies @ own)) in
  c.t <- fold (Add (t0, Mul (Lit rounds, round_end)));
  let rounds_span = fold (Mul (Lit rounds, round_end)) in
  last_merge := Some (rounds_span, outs);
  note_stream_producer outs (Rounds (rounds_span,
    Some (fold (Add (Mul (Lit rounds, Lit (block_checks (code_for c) (representative_target c all))), outs.rlen)))));
  seq_all (sel_service @ route @ [ loop ])

let disjoint_constant_reads (bands : rec_band list) =
  let intervals = List.filter_map (fun band ->
    match fold band.rbase, fold band.rlen with
    | Lit base, Lit count when base >= 0 && count > 0 && base <= max_int - count ->
      Some (creg_pretty band.rreg,band.rreg,base,base+count)
    | _ -> None) bands in
  if List.length intervals <> List.length bands then false else
  let sorted = List.sort compare intervals in
  let rec check = function
    | [] | [_] -> true
    | (reg,tag,_,finish)::((next,next_tag,start,_)::_ as rest) ->
      (reg <> next || (tag = next_tag && finish <= start)) && check rest in
  check sorted

let fixed_guard_read_groups bands = match bands with
  | [] | [_] -> [bands]
  | _ when disjoint_constant_reads bands -> [bands]
  | _ -> List.map (fun band -> [band]) bands

let frame_circuit (c : ctx2) (reads : rec_band list) (tgt : Qec_ast.ltarget) : prog =
  seq_all (map_ordered (fun f ->
    seq_all (map_ordered (fun (enabled, f) ->
      let duration = frame_hold_ns c.m in
      let body = Op (mk PauliFrameUpdate ~at:(tick c duration)
        ~reads ~sites:(List.map fst (factor_logical_sites c f))) in
      match fold enabled with
      | Lit 1 -> body
      | _ -> ForRange (wrapper_binder c "rv_frame_logical" [enabled] body,
          Lit 0, enabled, Lit duration, body))
      (factor_variants (code_for c f.Qec_ast.lfam) f))) tgt)

(* Additional flag records are private system storage. Keep the QEC check-record addresses
   intact and require their next authored decoder to consume the flags in the same job. *)
let contracted_addressed (c : ctx2) rounds site profile =
  if not(Extraction_contract.valid profile) || profile.code<>c.code then
    refuse "addressed extraction contract does not bind the declared signed code";
  let checks=Code.check_count c.code in
  if profile.ancillas_per_round<checks then
    refuse "addressed extraction contract cannot shrink the source workspace";
  let site=match site with Some site -> site
    | None -> refuse "contracted addressed extraction needs explicit source bands" in
  let plan=match Qec_extraction_targets.resolve ~data_family:c.data_family
      ~last_name:c.last_name ~last_parents:c.last_tgt (Some site) with
    | Ok plan -> plan | Error message -> refuse "%s" message in
  let slots,count=Qec_extraction_targets.slots plan in
  let required=fold(Mul(count,Mul(rounds,Lit checks))) in
  let exact label (band:Qec_ast.band) =
    if not(allocation_count_equal (port_width "contracted extraction" band) required) then
      refuse "contracted extraction %s must retain the source check-record width" label in
  exact "records" site.edst;
  let source_anc=match site.eanc with Some band -> exact "workspace" band;band
    | None -> refuse "contracted addressed extraction needs a source workspace band" in
  if fold rounds=Lit 0 then Skip else begin
    let n=match fold rounds with Lit n when n>=profile.minimum_rounds -> n
      | _ -> refuse "contracted addressed extraction needs literal rounds at least %d"
          profile.minimum_rounds in
    let hold=idle_hold_idx c.m rounds in
    (match fold hold with Lit ns when ns>=checked_mul n profile.minimum_round_ns -> ()
     | _ -> refuse "addressed extraction window is shorter than the selected contract");
    if c.m.reset_ns<=0 then refuse "addressed extraction needs a positive reset latency";
    let aw=fold(Mul(rounds,Lit profile.ancillas_per_round)) in
    let sw=fold(Mul(rounds,Lit checks)) in
    let fw=fold(Mul(rounds,Lit(profile.records_per_round-checks))) in
    let abase=fresh_pa c (fold(Mul(count,aw))) in
    bind_physical c source_anc abase;
    let flags=if fw=Lit 0 then None else Some(fresh_bits c (fold(Mul(count,fw)))) in
    let at=c.t in
    let period=fold(Add(Lit c.m.reset_ns,hold)) in
    let operand f = if f.Qec_ast.lfam="LogicalAncilla" then
      RAncPatch,logical_patch c f.patch else RData,factor_base c f in
    let body=seq_all(map_ordered (fun (f,first,prefix) ->
      let reg,base=operand f in
      let anc=fold(Add(abase,Mul(prefix,aw))) in
      let start=fold(Add(at,Mul(prefix,period))) in
      let records={rreg=CSyn;rbase=fold(Add(site.edst.lo,Mul(prefix,sw)));rlen=sw} in
      let extra=match flags with None -> [] | Some flags ->
        [{flags with rbase=fold(Add(flags.rbase,Mul(prefix,fw)));rlen=fw}] in
      let job=seq_all [
        Op(mk (RequestAncilla aw) ~at:start ~sites:[site_at RAnc anc]);
        Op(mk (IdleExtract(Lit 1,rounds)) ~at:(fold(Add(start,Lit c.m.reset_ns)))
          ~sites:[site_block reg base (Lit c.code.n);site_block RAnc anc aw]
          ~writes:(records::extra))] in
      match fold first with Lit 0 -> Skip | Lit 1 -> job
      | _ -> ForRange(wrapper_binder c "rv_addressed_present" [first;period] job,
          Lit 0,first,period,job)) slots) in
    c.t <- fold(Add(at,Mul(count,period)));
    c.pending_addressed <- Some(rounds,site.edst,Option.to_list flags);
    note_extract_producer (Some site) (Mul(count,period));
    Option.iter (fun f -> note_stream_producer f (Rounds (Mul(count,period), Some f.rlen))) flags;
    let excluded=List.map operand (Qec_extraction_targets.targets plan) in
    mk_seq body (idle_addressed c rounds excluded)
  end

let require_addressed_decoded (c:ctx2) =
  if c.pending_addressed<>None then
    refuse "contracted extraction must be followed by its matching decoder in the same scope"

(* Different parent codes have different check widths and extraction circuits.
   Keep the generated QEC's exact weighted record/workspace slices. *)
let extract_families (c:ctx2) rounds site =
  let family_span=ref (Lit 0) in
  let data_family=match site,c.families with
    | Some st,Some fs when List.exists(fun (f:Qec_families.family)->f.name=st.Qec_ast.eblk.fam) fs -> st.eblk.fam
    | _ -> c.data_family in
  let plan=match Qec_extraction_targets.resolve ~data_family ~last_name:c.last_name ~last_parents:c.last_tgt site with
    | Ok p->p | Error message->refuse "%s" message in
  let parents=Qec_extraction_targets.targets plan in
  let slots,checks=Qec_families.weighted_slots (code_for c) parents in
  let width=fold(Mul(rounds,checks)) in
  let cbase,abase=match site with
    | None -> refuse "mapped extraction requires explicit record and workspace bands"
    | Some st ->
        let exact label b = if not(allocation_count_equal (port_width label b) width) then
          refuse "mapped extraction %s must contain exactly %s entries" label (pp width) in
        exact "syndrome band" st.edst;
        let band=match st.eanc with Some b->b | None->refuse "mapped extraction requires workspace" in
        exact "workspace band" band;
        let base=fresh_pa c width in bind_physical c band base;
        st.edst.lo,base in
  let one (f,first,prefix,checks) =
    let code=code_for c f.Qec_ast.lfam in
    let reg,base=if f.lfam="LogicalAncilla" then RAncPatch,logical_patch c f.patch
      else RData,factor_base c f in
    let name=extraction_name c code reg in
    let span=match Hashtbl.find_opt g_span name with Some span->span
      | None->refuse "missing generated extraction helper %s" name in
    let slice=fold(Mul(rounds,prefix)) in
    let at=c.t in
    let binder=local_binder c "rv_family_round" [rounds;base;abase;cbase;slice;at] in
    let body=ForRange(binder,Lit 0,rounds,span,
      Call(name,[base;fold(Add(abase,Add(slice,Mul(Var binder,Lit checks))));
        fold(Add(cbase,Add(slice,Mul(Var binder,Lit checks))))],at)) in
    let duration=fold(Mul(rounds,span)) in
    c.t<-fold(Add(at,Mul(first,duration)));
    family_span:=Add(!family_span,Mul(first,duration));
    match fold first with Lit 0->Skip | Lit 1->body | _ ->
      ForRange(wrapper_binder c "rv_family_present" [first;duration] body,Lit 0,first,duration,body) in
  let body=seq_all(map_ordered one slots) in
  note_extract_producer site !family_span;
  let excluded=List.map(fun f->if f.Qec_ast.lfam="LogicalAncilla" then
    RAncPatch,logical_patch c f.patch else RData,factor_base c f) parents in
  let idle=idle_addressed c rounds excluded in
  mk_seq body idle

(* Scratch (FORMALRV_MERGED_ROUND=1): the extraction that follows a merge, as
   one round of every distinct parent, for the merge's round binder [rv] and a
   start time [at] inside that round.  Parents run their round together.  The
   records, helper and alias guards are exactly those of `extract_families` and
   the plain extraction arm; the round binder, the start time and the
   workspace layout change.  The workspace is round-major: round r of parent p
   uses [r*S + o_p, r*S + o_p + checks_p), with S the literal sum of every
   parent slot's checks, so all of one trip's requests lie inside one stride,
   which is what the VM's loop-private rule checks.  An aliased slot's range is
   simply unused.  Returns the cell, the longest parent round and the parents
   that idle maintenance excludes. *)
let extraction_cells (c:ctx2) rounds site =
  let round_major label (band : Qec_ast.band) (checks : int list) =
    let stride = List.fold_left ( + ) 0 checks in
    let base = fresh_pa c (fold (Mul (rounds, Lit stride))) in
    ignore (port_width label band);
    bind_physical c band base;
    let _, offsets = List.fold_left (fun (o, acc) k -> (o + k, acc @ [o])) (0, []) checks in
    (fun i rv -> fold (Add (base, Add (Mul (rv, Lit stride), Lit (List.nth offsets i))))) in
  let max_span spans = List.fold_left (fun acc s -> match fold acc, fold s with
    | Lit a, Lit b -> Lit (max a b)
    | _ -> refuse "merged round: a parent round span is not a literal") (Lit 0) spans in
  let guard stem first span call = match fold first with
    | Lit 0 -> Skip | Lit 1 -> call
    | _ -> ForRange (wrapper_binder c stem [first;span] call, Lit 0, first, span, call) in
  let excluded parents = List.map (fun f -> if f.Qec_ast.lfam="LogicalAncilla" then
    RAncPatch,logical_patch c f.Qec_ast.patch else RData,factor_base c f) parents in
  if c.families<>None then begin
    let data_family=match site,c.families with
      | Some st,Some fs when List.exists(fun (f:Qec_families.family)->f.name=st.Qec_ast.eblk.fam) fs -> st.eblk.fam
      | _ -> c.data_family in
    let plan=match Qec_extraction_targets.resolve ~data_family ~last_name:c.last_name ~last_parents:c.last_tgt site with
      | Ok p->p | Error message->refuse "%s" message in
    let parents=Qec_extraction_targets.targets plan in
    let slots,checks=Qec_families.weighted_slots (code_for c) parents in
    let width=fold(Mul(rounds,checks)) in
    let cbase,band=match site with
      | None -> refuse "mapped extraction requires explicit record and workspace bands"
      | Some st ->
          let exact label b = if not(allocation_count_equal (port_width label b) width) then
            refuse "mapped extraction %s must contain exactly %s entries" label (pp width) in
          exact "syndrome band" st.edst;
          let band=match st.eanc with Some b->b | None->refuse "mapped extraction requires workspace" in
          exact "workspace band" band;
          st.edst.lo,band in
    let workspace=round_major "mapped extraction workspace" band
      (List.map (fun (_,_,_,checks) -> checks) slots) in
    let cells=List.mapi (fun i (f,first,prefix,checks) ->
      let code=code_for c f.Qec_ast.lfam in
      let reg,base=if f.lfam="LogicalAncilla" then RAncPatch,logical_patch c f.patch
        else RData,factor_base c f in
      let name=extraction_name c code reg in
      let span=match Hashtbl.find_opt g_span name with Some span->span
        | None->refuse "missing generated extraction helper %s" name in
      let slice=fold(Mul(rounds,prefix)) in
      (fun rv at -> guard "rv_family_present" first span
        (Call(name,[base;workspace i rv;
          fold(Add(cbase,Add(slice,Mul(rv,Lit checks))))],at))),span) slots in
    (fun rv at -> seq_all (List.map (fun (cell,_) -> cell rv at) cells)),
    max_span (List.map snd cells), excluded parents
  end else begin
    let plan = match Qec_extraction_targets.resolve ~data_family:c.data_family
        ~last_name:c.last_name ~last_parents:c.last_tgt site with
      | Ok plan -> plan | Error message -> refuse "%s" message in
    let parents = Qec_extraction_targets.targets plan in
    let cbase = match site with Some st -> st.Qec_ast.edst.Qec_ast.lo | None -> Lit 0 in
    let per_round = Code.check_count c.code in
    let slots, parent_count = Qec_extraction_targets.slots plan in
    let required=fold(Mul(parent_count,Mul(rounds,Lit per_round))) in
    (match site with
     | Some st ->
         let exact label (band : Qec_ast.band) =
           if not(allocation_count_equal (port_width "extraction" band) required) then
             refuse "extraction %s must name exactly %s entries for the distinct parents and rounds"
               label (pp required) in
         exact "syndrome band" st.edst;
         Option.iter (exact "workspace band") st.eanc
     | None -> ());
    let workspace = match site with
      | Some { Qec_ast.eanc = Some b; _ } ->
          round_major "extraction workspace" b (List.map (fun _ -> per_round) slots)
      | _ ->
          let base = fresh_pa c (fold (Mul (rounds, Lit (per_round * List.length slots)))) in
          (fun i rv -> fold (Add (base, Add (Mul (rv, Lit (per_round * List.length slots)),
            Lit (i * per_round))))) in
    let cells = List.mapi (fun i ((f : Qec_ast.lfactor), first, prefix) ->
      let gname, dbase = if String.equal f.Qec_ast.lfam "LogicalAncilla"
        then (lanc_extraction_gadget_name, logical_patch c f.Qec_ast.patch)
        else (extraction_gadget_name, factor_base c f) in
      let span = match Hashtbl.find_opt g_span gname with
        | Some span -> span
        | None -> (if String.equal gname lanc_extraction_gadget_name then
            extraction_gadget ~dreg:RAncPatch ~name:lanc_extraction_gadget_name ~m:c.m
              ?routing_bandwidth:c.routing_bandwidth c.code
          else extraction_gadget ~dreg:RData ~name:extraction_gadget_name ~m:c.m
              ?routing_bandwidth:c.routing_bandwidth c.code).gspan in
      let slice = fold (Mul (rounds, Mul (prefix, Lit per_round))) in
      (fun rv at -> guard "rv_distinct_block" first span
        (Call (gname, [ dbase; workspace i rv;
            Add (Add (cbase, slice), Mul (rv, Lit per_round)) ], at))), span) slots in
    (fun rv at -> seq_all (List.map (fun (cell,_) -> cell rv at) cells)),
    max_span (List.map snd cells), excluded parents
  end

(* Scratch (FORMALRV_BACKGROUND=1): the longer of one data round and one logical-
   ancilla round, kept inside each merged round after the joint check. *)
let background_round_span (c : ctx2) : idx =
  let span name dreg = match Hashtbl.find_opt g_span name with
    | Some s -> s
    | None -> (extraction_gadget ~dreg ~name ~m:c.m ?routing_bandwidth:c.routing_bandwidth c.code).gspan in
  Qec_ast.max_idx (span extraction_gadget_name RData) (span lanc_extraction_gadget_name RAncPatch)

(* Scratch (FORMALRV_BACKGROUND=1): the QEC service of one maintained block, from
   the code and the machine: its measure qubits (one per check), one gate per
   measure qubit in the densest layer, one outcome per check within one readout
   (the VM's integer rate), one reset per check within one reset window, and
   one streaming decoder. *)
let maintenance_declaration (code : Code.block) (m : machine) (round : idx) : string =
  let checks = Code.check_count code in
  let rate ns = (1000 + ns - 1) / ns in
  Printf.sprintf "spec maintenance:\n  resource { block_qubits: %d total, measure_qubits: %d total, gates: %d total, decoders: 1 total, classical_data_bandwidth: %d bits/us, ancilla_bandwidth: %d qubits/us, round: %s ns }"
    code.Code.n checks checks (checks * rate m.measure_ns) (checks * rate m.reset_ns) (pp (fold round))

(* Scratch (FORMALRV_MERGE_IDLE=1, with FORMALRV_MERGED_ROUND=1): one round of
   EVERY live block, parents included, for the merge's round binder [rv] and a
   start time [at] inside the round.  Every patch then runs its round in every
   round of the merge, as in the paper's model, instead of idle blocks running
   27 rounds of their own after it.
   - Blocks: the data families' patches, the maintained logical-ancilla blocks
     (with their live flags) and the maintained ranges (without their retired
     blocks), exactly the blocks `idle_addressed` maintains, with no parent
     excluded.  A parent's round is part of this.
   - Workspace: round-major, one literal-free stride S per round (the sum of
     every group's count x checks), so one trip's requests fit in one stride.
   - Records: per block and contiguous over the rounds, so each block's decode
     reads one band; the merge's own syndrome decode is then replaced by these.
   Returns the cell, the longest round span, and the decodes to emit when the
   rounds end.  None when a group needs an inline or contracted round. *)
let all_block_cells (c:ctx2) rounds =
  if c.maintenance_contract <> None || c.inherited_blocks || !group_idle <> None then None else
  try
    let rounds = fold rounds in
    let span_of name code reg =
      match Hashtbl.find_opt g_span name with
      | Some span -> span
      | None when c.families = None ->
          (extraction_gadget ~dreg:reg ~name ~m:c.m ?routing_bandwidth:c.routing_bandwidth code).gspan
      | None -> raise Exit in
    (* (count, checks, gadget, span, block base of member b, live flag of member b) *)
    let data = match c.families with
      | None -> [ (c.data_patches, c.code, Lit 0) ]
      | Some fs -> List.map (fun (f:Qec_families.family) -> (f.count, f.code, f.base)) (Qec_families.data fs) in
    (* The rounds write R2-owned records (`fresh_bits` below), so the calls use the maintenance aliases:
       a loop around the merge relocates an alias's record base with the trip (`syn_pos`), and export
       restores the helper's name.  A canonical helper name is R1's convention, whose record band R1
       has already placed per trip; under it these rounds stayed at the first trip's records. *)
    let groups =
      List.map (fun (count, code, base) ->
        let name = extraction_name c code RData in
        (fold count, Code.check_count code, name, span_of name code RData,
         (fun b -> fold (Add (base, Mul (b, Lit code.Code.n)))), (fun _ -> Lit 1))) data
      @ List.map (fun (base, live) ->
          let name = extraction_name c c.code RAncPatch in
          (Lit 1, Code.check_count c.code, name, span_of name c.code RAncPatch,
           (fun _ -> base), (fun _ -> fold live))) c.maintained_blocks
      @ List.map (fun (base, count, retired) ->
          let name = extraction_name c c.code RAncPatch in
          let block b = fold (Add (base, Mul (b, Lit c.code.Code.n))) in
          (fold count, Code.check_count c.code, name, span_of name c.code RAncPatch, block,
           (fun b -> List.fold_left (fun live other ->
              fold (Mul (live, Sub (Lit 1, Qec_ast.idx_equal (block b) other)))) (Lit 1) retired)))
          c.maintained_ranges in
    let groups = List.filter (fun (count, checks, _, _, _, _) -> count <> Lit 0 && checks > 0) groups in
    if groups = [] then raise Exit;
    let stride = fold (List.fold_left (fun acc (count, checks, _, _, _, _) ->
      Add (acc, Mul (count, Lit checks))) (Lit 0) groups) in
    let workspace = fresh_pa c (fold (Mul (rounds, stride))) in
    let _, placed = List.fold_left (fun (offset, acc) (count, checks, name, span, block, live) ->
      let records = fresh_bits c (fold (Mul (count, Mul (rounds, Lit checks)))) in
      (fold (Add (offset, Mul (count, Lit checks))),
       acc @ [ (offset, count, checks, name, span, block, live, records) ])) (Lit 0, []) groups in
    let span = List.fold_left (fun acc (_, _, _, _, s, _, _, _) -> match fold acc, fold s with
      | Lit a, Lit b -> Lit (max a b) | _ -> raise Exit) (Lit 0) placed in
    let member stem count live span body_of =
      let b = local_binder c stem [ count; span ] in
      let body = body_of (Var b) in
      let body = match fold (live (Var b)) with
        | Lit 1 -> body
        | l -> ForRange (wrapper_binder c (stem ^ "_live") [ l; span ] body, Lit 0, l, span, body) in
      ForRange (b, Lit 0, count, Lit 0, body) in
    let cell rv at = seq_all (List.map (fun (offset, count, checks, name, span, block, live, records) ->
      member "rv_all_block" count live span (fun b ->
        Call (name,
          [ block b;
            fold (Add (workspace, Add (Mul (rv, stride), Add (offset, Mul (b, Lit checks)))));
            fold (Add (records.rbase, Add (Mul (b, Mul (rounds, Lit checks)), Mul (rv, Lit checks)))) ],
          at))) placed) in
    let decodes () =
      (* Streamed input: every block ran its round in each round of the merge just built. *)
      let span = Option.map fst !last_merge in
      note_merge_parents_decoded ();
      let start = c.t and longest = ref (Lit 0) in
      let body = seq_all (List.map (fun (_, count, checks, _, _, _, live, records) ->
        c.t <- start;
        let first = ref (Lit 0) in
        let job = member "rv_all_decode" count live (Lit c.m.decoder_latency_ns) (fun b ->
          c.t <- start;
          let band = { records with rbase = fold (Add (records.rbase, Mul (b, Mul (rounds, Lit checks))));
                                    rlen = fold (Mul (rounds, Lit checks)) } in
          let stream = Option.bind span (fun window -> stream_input_of ~window ~bits:band.rlen) in
          stream_log "all-block" stream "no merge span";
          let op, duration = coupled_decode ?stream c rounds (Service_ports.records [ band ]) in
          first := duration;
          Op op) in
        longest := clock_max !longest !first;
        job) placed) in
      c.t <- fold (Add (start, !longest));
      body in
    Some (cell, span, decodes)
  with Exit -> None

(* Scratch (FORMALRV_MERGE_IDLE=1): the syndrome band of a merge whose parents
   were maintained by `all_block_cells`; its authored decode is replaced by the
   per-block decodes. *)
let replaced_decode : Qec_ast.band option ref = ref None

(* Emit a held-back merge unchanged, at the current clock. *)
let flush_merge (c : ctx2) : prog =
  match !pending_merge with
  | None -> (match !pending_batch with
      | None -> Skip
      | Some (tgts, m) -> pending_batch := None; batch_circuit c tgts m)
  | Some (tgt, m) -> pending_merge := None;
      let out = merge_circuit ~resources:m c (representative_target c tgt) in
      if flag "FORMALRV_REPRESENTATIVE_LOGICAL" then c.last_tgt <- Some tgt;
      out

(* Set while the peeled halves of an outermost program loop are lowered, so
   neither half nor any loop nested in it is peeled again. *)
let pending_alloc : Qec_ast.stmt option ref = ref None
let releasing_alloc = ref false

(* Scratch (FORMALRV_READ_GROUP=1): the open read window (start, span). *)
let read_window : (idx * idx) option ref = ref None

let close_read_window (c : ctx2) =
  match !read_window with
  | None -> ()
  | Some (start, span) -> read_window := None; c.t <- fold (Add (start, span))

let widen_read_window (c : ctx2) =
  match !read_window with
  | Some (start, span) ->
      (match fold start, fold c.t, fold span with
       | Lit s0, Lit t, Lit sp -> read_window := Some (start, Lit (max sp (t - s0)))
       | _ -> ())
  | None -> ()

(* Set while the peeled halves of an outermost program loop are lowered, so
   neither half nor any loop nested in it is peeled again. *)
let peel_block = ref false

(* The bounded period of the loop most recently lowered, read by the
   exclusive-branch rule right after it lowers each guard loop. *)
let last_trip_period : idx ref = ref (Lit 0)

let exclusive_else (a : Qec_ast.prog) (b : Qec_ast.prog) : (Qec_ast.prog * Qec_ast.prog option) option =
  let guard_kind v ch = Qec_ast.is_guard_binder v
    && v.[String.length Qec_ast.reserved_prefix] = ch in
  let head, rest = match b with
    | Qec_ast.Seq (x, y) -> x, Some y
    | x -> x, None in
  match a, head with
  | Qec_ast.ForRange (g, lo_g, hi_g, _), (Qec_ast.ForRange (e, lo_e, hi_e, _) as else_loop)
    when guard_kind g 'g' && guard_kind e 'e'
         && fold lo_g = Lit 0 && fold lo_e = Lit 0 ->
      (match fold hi_e with
       | Sub (Lit 1, _) as bracket when fold hi_g = fold (Sub (Lit 1, bracket)) ->
           Some (else_loop, rest)
       | _ -> None)
  | _ -> None

(* The logical blocks a `.qec` subprogram names in its merge targets, logical readouts and frames. *)

let rec prog_blocks (p : Qec_ast.prog) : (string * idx) list =
  let of_target t = List.map (fun (f : Qec_ast.lfactor) -> (f.Qec_ast.lfam, fold f.Qec_ast.patch)) t in
  match p with
  | Qec_ast.Skip -> []
  | Qec_ast.Seq (a, b) -> prog_blocks a @ prog_blocks b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> prog_blocks b
  | Qec_ast.Stmt (Qec_ast.MergeOp (t, _)) -> of_target t
  | Qec_ast.Stmt (Qec_ast.MergeBatch (ts, _)) -> of_target (List.concat ts)
  | Qec_ast.Stmt (Qec_ast.MeasLogical (f, _)) -> of_target [ f ]
  | _ -> []

(* Do two members of a concurrent group name a common logical block? *)
let pgroup_shares_blocks (b : Qec_ast.prog) : bool =
  let rec flat = function Qec_ast.Seq (x, y) -> flat x @ flat y | Qec_ast.Skip -> [] | x -> [ x ] in
  let sets = List.map (fun m -> List.sort_uniq compare (prog_blocks m)) (flat b) in
  let rec clash = function
    | [] -> false
    | s :: rest -> List.exists (fun s' -> List.exists (fun k -> List.mem k s') s) rest || clash rest in
  clash sets

(* Scratch (FORMALRV_PAR_SERIAL_SHARED=1): can two trips of a parallel loop over [v] name a common logical
   block?  Not when the body calls no gadget, measures no fan family, and every block it names is [v]'s image
   with a positive literal stride and mentions no name bound inside the body.  Otherwise running the trips at
   once needs a joint (high-rate) surgery on the shared blocks; under the flag the trips run one after
   another, which is the cost without that assumption. *)
let par_trips_disjoint (v : string) (b : Qec_ast.prog) : bool =
  let rec inner = function
    | Qec_ast.Seq (x, y) -> inner x @ inner y
    | Qec_ast.ForRange (w, _, _, x) -> w :: inner x
    | Qec_ast.Guard (_, x) -> inner x
    | _ -> [] in
  let rec opaque = function
    | Qec_ast.Seq (x, y) -> opaque x || opaque y
    | Qec_ast.ForRange (_, _, _, x) | Qec_ast.Guard (_, x) -> opaque x
    | Qec_ast.Call _ | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some { Qec_ast.mfan = Some _; _ })) -> true
    | _ -> false in
  let bound = inner b in
  not (opaque b) && List.for_all (fun (_, patch) ->
    Gexpr.mentions v patch && not (List.exists (fun w -> Gexpr.mentions w patch) bound)
    && (match fold (Sub (subst_idx [ v, Add (Var v, Lit 1) ] patch, patch)) with
        | Lit k -> k > 0 | _ -> false)) (prog_blocks b)

(* Scratch (FORMALRV_PORT_PITCH=1 with FORMALRV_BACKGROUND=1): call port timing.
   Set after [hold_of].  Given the context, the loop binder, the source body and
   the lowered body with its per-trip period, it returns a smaller literal pitch
   when every block two trips share is first used by the later trip after the
   earlier trip's last use of it. *)
let port_pitch_hook : (ctx2 -> string -> idx -> idx -> Qec_ast.prog -> prog -> int -> int option) ref =
  ref (fun _ _ _ _ _ _ _ -> None)

(* Scratch (FORMALRV_CALL_PREFIX=1 with FORMALRV_BACKGROUND=1): a call starts up to
   its callee's prefix earlier, the prefix being a lower bound on the time of the
   callee's first event a caller can see (a use of a block it is passed, a read
   of a caller record, a guarded region).  Everything before it (a factory
   request, preparing its own ancillas) touches only its private frame, so it may
   run under the caller's preceding work; its first visible event stays where it
   was.  It never starts before its scope: the gadget, the loop trip or the
   runtime guard it is in ([hoist_floor]).  Set after [hold_of]. *)
let prefix_hook : (machine -> int -> string -> int) ref = ref (fun _ _ _ -> 0)
let hoist_floor : idx ref = ref (Lit 0)
let self_prefix : (string, int) Hashtbl.t = Hashtbl.create 4
(* "1" hoists every call; "self" only a gadget's calls to itself (a recursion's
   inner calls: their prefix overlaps the caller's own tail, so hoisting them
   keeps no extra frame alive beside the caller). *)
let call_prefix_mode () =
  if not (Sys_ast.background_maintenance ()) then None
  else match Sys.getenv_opt "FORMALRV_CALL_PREFIX" with
    | Some ("1" | "self" as m) -> Some m
    | _ -> None
let call_prefix_enabled name =
  match call_prefix_mode () with
  | Some "1" -> true
  | Some _ -> name = !current_gadget
  | None -> false
let with_floor floor f =
  let saved = !hoist_floor in
  hoist_floor := floor;
  Fun.protect ~finally:(fun () -> hoist_floor := saved) f

(* Scratch (FORMALRV_RESET_READ=1): set while lowering a destructive data read
   that the next statement resets; the reset re-encodes the block, so the read's
   own re-encode is not emitted. *)
let suppress_reencode = ref false

let reset_follows (a : Qec_ast.prog) (b : Qec_ast.prog) =
  let rec head = function Qec_ast.Seq (x, _) -> head x | x -> x in
  match a, head b with
  | Qec_ast.Stmt (Qec_ast.MeasLogical (f, _)), Qec_ast.Stmt (Qec_ast.PrepState (_, Qec_ast.PLogical g)) ->
      String.equal f.Qec_ast.lfam g.Qec_ast.lfam && fold f.Qec_ast.patch = fold g.Qec_ast.patch
      && fold f.Qec_ast.logical = fold g.Qec_ast.logical
  | _ -> false

(* Scratch (FORMALRV_MERGE_GROUP=1 with FORMALRV_BACKGROUND=1): consecutive
   canonical merges on distinct blocks start together.  (start, end, parents):
   a merge whose parent blocks are all new to the group joins it; each merge's
   surgery-ancilla preamble (allocation and |+>, on fresh qubits) is placed at the
   group's start; any other statement, loop or call closes the group at its
   latest end.  Merges on distinct blocks commute; if two parents alias at run
   time the VM refuses the overlapping use of a qubit. *)
let merge_group : (idx * idx * string list) option ref = ref None
(* Set once a merge's preamble has been moved to the group start; its later
   preamble statements then follow it in order. *)
let group_preamble = ref false

let close_merge_group (c : ctx2) =
  match !merge_group with
  | None -> ()
  | Some (_, fin, _) -> merge_group := None; group_preamble := false; c.t <- Qec_ast.max_idx c.t fin

let merge_keys (tgt : Qec_ast.ltarget) =
  List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lfam ^ ":" ^ pp (fold f.Qec_ast.patch)) tgt

(* Scratch (FORMALRV_PARALLEL_TRIPS=1): a loop trip that is one call whose block
   arguments (formals the callee, or a callee it passes them to, uses as patch
   addresses) and per-trip bases all move with the loop index. *)
let independent_trips (v : string) (b : Qec_ast.prog) : bool =
  let rec single = function
    | Qec_ast.Call (nm, args) -> Some (nm, args)
    | Qec_ast.Seq (x, Qec_ast.Skip) | Qec_ast.Seq (Qec_ast.Skip, x) -> single x
    | _ -> None in
  match single b with
  | None -> false
  | Some (nm, args) ->
      match Hashtbl.find_opt source_records_of nm with
      | None -> false
      | Some g ->
          let formals = List.map Qec_blocks.formal_name g.Qec_ast.gformals in
          if List.length formals <> List.length args then false else
          let lookup n = Option.map (fun (g : Qec_ast.gadget) -> (g.Qec_ast.gformals, g.Qec_ast.gbody))
              (Hashtbl.find_opt source_records_of n) in
          let bases = [ Qec_ast.anc_base_formal; Qec_ast.lanc_base_formal; Qec_ast.syn_base_formal;
                        Qec_ast.rec_base_formal ] in
          let actual = List.combine formals args in
          let moves f = Qec_blocks.depends v (List.assoc f actual) in
          (* Every block address a trip reaches, and every per-trip base, moves with v. *)
          (* Trips touch pairwise disjoint data blocks (not merely blocks that move with v:
             blocks b - j and b - j + s move and still meet when s < n). *)
          let addresses = Qec_blocks.trips_disjoint ~lookup v nm args in
          let bases_move = List.for_all (fun f -> not (List.mem_assoc f actual) || moves f) bases in
          if flag "FORMALRV_PORT_PITCH_LOG" then
            Printf.eprintf "PARALLEL-CHECK %s:%s call %s addresses move %b, bases move %b\n%!"
              !current_gadget v nm addresses bases_move;
          addresses && bases_move

(* The factories one trip (a single call) may hold, from [factory_peak_tbl];
   an unknown callee counts as all of them. *)
let trip_factory_peak (m : machine) (b : Qec_ast.prog) : int =
  let rec single = function
    | Qec_ast.Call (nm, _) -> Some nm
    | Qec_ast.Seq (x, Qec_ast.Skip) | Qec_ast.Seq (Qec_ast.Skip, x) -> single x
    | _ -> None in
  match single b with
  | Some nm -> Option.value ~default:m.factories (Hashtbl.find_opt factory_peak_tbl nm)
  | None -> m.factories

(* A destructive readout, optionally followed by the decode of its band. *)
let readout_of (p : Qec_ast.prog) = match p with
  | Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)) -> Some (f, b, None)
  | Qec_ast.Seq (Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)),
                 Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, b2)) as d)) when b = b2 ->
      Some (f, b, Some d)
  | _ -> None

(* The leftmost and rightmost statements of a sequence, and what is left of it
   without them: adjacent statements sit in different `Seq` nodes however the
   sequence is nested. *)
let rec seq_head = function Qec_ast.Seq (x, _) -> seq_head x | x -> x
let rec seq_tail = function
  | Qec_ast.Seq (x, y) -> (match x with Qec_ast.Seq _ -> Qec_ast.mk_seq (seq_tail x) y | _ -> y)
  | _ -> Qec_ast.Skip
let rec seq_last = function Qec_ast.Seq (_, y) -> seq_last y | x -> x
let rec seq_init = function
  | Qec_ast.Seq (x, y) -> (match y with Qec_ast.Seq _ -> Qec_ast.mk_seq x (seq_init y) | _ -> x)
  | _ -> Qec_ast.Skip

(* Two adjacent statements `when s: <readout>` and `when ¬s: <readout>` (either
   order) of one block: the positive selector, the readout under it and the
   readout under its negation. *)
let readout_pair (a : Qec_ast.prog) (b : Qec_ast.prog) =
  let pair s x y =
    match readout_of x, readout_of y with
    | Some ((f, _, _) as rx), Some ((g, _, _) as ry)
      when String.equal f.Qec_ast.lfam g.Qec_ast.lfam && fold f.Qec_ast.patch = fold g.Qec_ast.patch ->
        Some (s, rx, ry)
    | _ -> None in
  match a, b with
  | Qec_ast.Guard ([ s ], x), Qec_ast.Guard ([ Qec_ast.SelNot s2 ], y)
    when s = s2 && not (Qec_ast.is_negated s) -> pair s x y
  | Qec_ast.Guard ([ Qec_ast.SelNot s2 ], y), Qec_ast.Guard ([ s ], x)
    when s = s2 && not (Qec_ast.is_negated s) -> pair s x y
  | _ -> None

(* A runtime if/else of two destructive readouts of one logical-ancilla block
   (owner-approved negated selectors, 2026-09-27): `when s: measure P[k] -> ba`
   and `when ¬s: measure Q[k] -> bb`.  The listing has no else, and the VM
   refuses consuming qubits inside a guard (its all-taken envelope), so the pair
   is ONE unconditional readout: every qubit of either representative's support
   is measured in Q's basis, after an H guarded by s when P <> Q (for P, Q in
   {X, Z}, H turns a Q-basis measurement into a P-basis one).  Each band gets
   its own support's outcomes; a qubit in both supports is read once for each.
   The band of the branch not taken holds outcomes nothing reads.  The
   block is retired as a destructive MeasLogical retires a port. *)
let lower_complementary_readout (c : ctx2) (s : Qec_ast.csel) (fa : Qec_ast.lfactor)
    (ba : Qec_ast.band) (fb : Qec_ast.lfactor) (bb : Qec_ast.band) : prog =
  if c.families <> None then refuse "mapped complementary readout is not implemented";
  if not (String.equal fa.Qec_ast.lfam "LogicalAncilla") then
    refuse "a complementary readout pair is lowered for logical-ancilla blocks only";
  if c.code.Code.k <> 1 || fold fa.Qec_ast.logical <> Lit 0 || fold fb.Qec_ast.logical <> Lit 0 then
    refuse "a complementary readout pair reads logical 0 of a k=1 code";
  let support (f : Qec_ast.lfactor) (b : Qec_ast.band) =
    let kind, basis = match f.Qec_ast.lkind with
      | Qppm_ast.Z -> Code.PZ, BZ
      | Qppm_ast.X -> Code.PX, BX
      | Qppm_ast.Y -> refuse "a Y logical has no transversal single-basis readout" in
    match Code.logical_row c.code kind 0 with
    | Some row when Code.uniform_kind row = Some kind && not row.Code.negative ->
        let supp = Code.support row in
        if not (allocation_count_equal (port_width "readout" b) (Lit (List.length supp))) then
          refuse "a transversal readout writes one record bit per support qubit (%d)" (List.length supp);
        supp, basis
    | _ -> refuse "a destructive transversal readout needs a positive uniform representative" in
  let sa, basis_a = support fa ba and sb, basis_b = support fb bb in
  let base = logical_patch c fa.Qec_ast.patch in
  let site q = { sreg = RSurg; sidx = fold (Add (base, Lit q)); shi = None; spauli = None } in
  let union = List.sort_uniq compare (sa @ sb) in
  let index l q =
    let rec go i = function [] -> None | x :: r -> if x = q then Some i else go (i + 1) r in
    go 0 l in
  let bit (b : Qec_ast.band) i = { rreg = CRec; rbase = fold (Add (b.Qec_ast.lo, Lit i)); rlen = Lit 1 } in
  let t0 = c.t in
  let turn =
    if basis_a = basis_b then Skip
    else begin
      let band = match sel_bands c [ s ] with
        | [ b ] -> b | _ -> refuse "a complementary readout reads one selector" in
      let h = seq_all (List.map (fun q -> Op (mk (Gate1q "H") ~at:t0 ~sites:[ site q ])) union) in
      c.t <- fold (Add (t0, Lit c.m.gate1q_ns));
      Guard ([ band ], h)
    end in
  let t1 = c.t in
  let t2 = fold (Add (t1, Lit c.m.measure_ns)) in
  (* A qubit in both supports is measured twice in the same basis: the second
     reading of a collapsed qubit repeats the first, and each band then holds its
     own raw outcome for its own decode (a record may not be copied before it is
     decoded, and one measurement writes one record). *)
  let ms = seq_all (List.concat_map (fun q ->
    match index sa q, index sb q with
    | Some i, Some j ->
        [ Op (mk (Measure basis_b) ~at:t1 ~sites:[ site q ] ~writes:[ bit ba i ]);
          Op (mk (Measure basis_b) ~at:t2 ~sites:[ site q ] ~writes:[ bit bb j ] ~consumes:[ site q ]) ]
    | Some i, None -> [ Op (mk (Measure basis_b) ~at:t1 ~sites:[ site q ] ~writes:[ bit ba i ] ~consumes:[ site q ]) ]
    | None, Some j -> [ Op (mk (Measure basis_b) ~at:t1 ~sites:[ site q ] ~writes:[ bit bb j ] ~consumes:[ site q ]) ]
    | None, None -> assert false) union) in
  let shared = List.exists (fun q -> index sa q <> None && index sb q <> None) union in
  c.t <- fold (Add ((if shared then t2 else t1), Lit c.m.measure_ns));
  note_stream_producer (source_band CRec ba) Readout;
  note_stream_producer (source_band CRec bb) Readout;
  c.live <- max 0 (c.live - 1);
  c.maintained_ranges <- List.map (fun (first,count,retired) ->
    first,count,base::retired) c.maintained_ranges;
  c.maintained_blocks <- List.filter_map (fun (other, live) ->
    let live = fold (Mul (live, Sub (Lit 1, Qec_ast.idx_equal base other))) in
    if live = Lit 0 then None else Some (other, live)) c.maintained_blocks;
  seq_all [ turn; ms ]

(* ── synthesized rotations (FORMALRV_SYNTH_ROTATIONS=1; docs/design/DECLARED_TRIP_CLOCKS.md §3).
   A request of depth e calls the word walk for its sign and axis shape: a declared-step loop over
   the positions of `Rotation_synthesis.word e neg` whose body dispatches on each position's item
   code to the item gadget the .qppm pass added, in the word's exact order.  Listing tables carry
   the words (codes, starts, lengths), each position's item span and each depth's total span; a
   depth table covers depths below [synth_depths] (zero past the certified words, as the source's
   own per-depth inputs are), and a deeper request is refused by the table bounds.
   Every call reserves the frames of the longest word, so position j's item frames are constant
     strides of its call's frames and the depth occurs only in table reads (a table-only argument
     the VM lifts to one symbol). *)
let synth_depths = 65536
let synth_created : gadget list ref = ref []

(* The end of the item's own record bands (`c`, relative to its record base); literal, since an
   item is one rotation at fixed addresses. *)
let record_extent (g : gadget) : int =
  let crec (bands : rec_band list) = List.filter_map (fun (b : rec_band) ->
      if b.rreg = CRec then Some (fold (Add (b.rbase, b.rlen))) else None) bands in
  let rec ends = function
    | Skip | Call _ -> []
    | Op o -> crec (o.writes @ o.reads @ (match o.kind with ParityRecord (_, _, _, bd, _) -> bd | _ -> []))
    | Seq (a, b) -> ends a @ ends b
    | Guard (bs, b) | GuardNot (bs, b) -> crec bs @ ends b
    | Case (_, arms) -> List.concat_map (fun (_, b) -> ends b) arms
    | ForRange (v, lo, hi, _, b) -> List.map (fun e -> match Gexpr.bound_over ~v ~lo ~hi e with
        | Some x -> x | None -> refuse "synthesized rotation item `%s`: record end `%s` has no bound" g.gname (pp e)) (ends b) in
  List.fold_left (fun a e -> match fold e with
    | Lit k -> max a k
    | e -> refuse "synthesized rotation item `%s`: record end `%s` is not literal" g.gname (pp e)) 0 (ends g.gbody)

let body_mentions (name : string) (body : prog) : bool =
  let found = ref false in
  ignore (map_indices (fun e -> if mentions name e then found := true; e) body);
  !found

let synth_rotation (neg : bool) (kinds : Qppm_ast.pkind list) : string =
  let shape = Rotation_synthesis.shape kinds in
  let name = Rotation_synthesis.rotation_name neg shape in
  if not (Hashtbl.mem lowered_gadgets name) then begin
    let item code =
      let n = Rotation_synthesis.item_name shape code in
      match Hashtbl.find_opt lowered_gadgets n with
      | Some g -> g
      | None -> refuse "synthesized rotation `%s`: item gadget `%s` was not lowered before the first request" name n in
    let wires = List.mapi (fun k _ -> Printf.sprintf "w%d" k) kinds in
    (* A width or span may test whether two wires are one patch (a bracket such as [w0 <> w1]):
       it is closed by its bound over every wire position, accepted only when that bound does
       not grow with the range of positions (the same literal at two range sizes). *)
    let lit what e =
      let e = fold (subst_idx [ Qec_ast.data_base_formal, Lit 0; Qec_ast.anc_base_formal, Lit 0;
                                Qec_ast.lanc_base_formal, Lit 0 ] e) in
      let close range = List.fold_left (fun e w -> match Gexpr.bound_over ~v:w ~lo:(Lit 0) ~hi:(Lit range) e with
          | Some b -> fold b | None -> e) e wires in
      match fold e, close (1 lsl 30), close (1 lsl 40) with
      | Lit k, _, _ -> k
      | _, Lit a, Lit b when a = b -> a
      | e, _, _ -> refuse "synthesized rotation `%s`: %s `%s` grows with its wires' positions" name what (pp e) in
    let codes = Rotation_synthesis.codes neg in
    let items = List.map (fun code -> code, item code) codes in
    List.iter (fun (_, (g : gadget)) ->
        List.iter (fun base -> if body_mentions base g.gbody then
            refuse "synthesized rotation item `%s` addresses its `%s` frame, which the word walk does not place" g.gname base)
          [ Qec_ast.anc_base_formal; Qec_ast.lanc_base_formal ]) items;
    let widest f = List.fold_left (fun a (_, g) -> max a (f g)) 0 items in
    let span (g : gadget) = lit ("span of " ^ g.gname) g.gspan in
    let p = widest (fun g -> lit "physical-ancilla width" (Option.value ~default:(Lit 0) (Hashtbl.find_opt pa_width g.gname)))
    and s = widest (fun g -> lit "bit width" (Option.value ~default:(Lit 0) (Hashtbl.find_opt syn_width g.gname)))
    and r = widest record_extent in
    let words = Array.init (Rotation_synthesis.max_depth + 1) (fun e -> Rotation_synthesis.word e neg) in
    let longest = Array.fold_left (fun a w -> max a (Array.length w)) 1 words in
    let starts = Array.make (Rotation_synthesis.max_depth + 1) 0 in
    Array.iteri (fun e _ -> if e > 0 then starts.(e) <- starts.(e - 1) + Array.length words.(e - 1)) words;
    let flat = Array.concat (Array.to_list words) in
    let span_of code = span (List.assoc code items) in
    let pad a = Array.append a (Array.make longest 0) in
    let depth f = Array.init synth_depths (fun e -> if e <= Rotation_synthesis.max_depth then f e else 0) in
    let table what = "synth" ^ what ^ (if neg then "n" else "p") ^ shape in
    let t_code = table "Code" and t_span = table "Span" and t_start = table "Start"
    and t_len = table "Len" and t_dur = table "Dur" in
    Sys_ast.register_table t_code (pad flat);
    Sys_ast.register_table t_span (pad (Array.map span_of flat));
    Sys_ast.register_table t_start (depth (fun e -> starts.(e)));
    Sys_ast.register_table t_len (depth (fun e -> Array.length words.(e)));
    Sys_ast.register_table t_dur (depth (fun e -> Array.fold_left (fun a code -> a + span_of code) 0 words.(e)));
    let j = "rv_word" in
    let pos = Add (Arr (t_start, Var "e"), Var j) in
    (* Call bases are relative to this gadget's frames (the exporter adds them); the records sit
       above every position's bits, in the same reserved region. *)
    let args (g : gadget) = List.map (fun f ->
        if f = Qec_ast.data_base_formal || f = Qec_ast.anc_base_formal || f = Qec_ast.lanc_base_formal then Lit 0
        else if f = Qec_ast.syn_base_formal then Mul (Var j, Lit s)
        else if f = Qec_ast.rec_base_formal then
          Add (Var Qec_ast.syn_base_formal, Add (Lit (longest * s), Mul (Var j, Lit r)))
        else if f = pa_base_formal then Mul (Var j, Lit p)
        else if List.mem f wires then Var f
        else refuse "synthesized rotation item `%s`: unexpected formal `%s`" g.gname f) g.gformals in
    let arms = List.map (fun (code, (g : gadget)) -> code, Call (g.gname, args g, Lit 0)) items in
    let body = ForRange (j, Lit 0, Arr (t_len, Var "e"), Arr (t_span, pos), Case (Arr (t_code, pos), arms)) in
    let gformals = [ "e" ] @ wires @ [ Qec_ast.syn_base_formal; pa_base_formal ] in
    let callees = Hashtbl.fold (fun _ g acc -> g :: acc) lowered_gadgets [] in
    let g = { gname = name; gformals; gspan = Arr (t_dur, Var "e"); gbody = body;
              gtotals = Sys_ast.totals_env callees body } in
    Hashtbl.replace lowered_gadgets name g;
    Hashtbl.replace g_span name g.gspan;
    Hashtbl.replace pa_width name (Lit (longest * p));
    Hashtbl.replace syn_width name (Lit (longest * (s + r)));
    Hashtbl.replace syn_pos name (List.length wires + 1);
    Hashtbl.replace formals_of name gformals;
    synth_created := g :: !synth_created
  end;
  name

let rec lower (c : ctx2) (p : Qec_ast.prog) : prog =
  let p = Qec_ast.expand_negated_frames p in
  mark_peepholes p;
  reserve_record_ends c (explicit_record_ends p);
  let result=lower_reserved c p in
  close_merge_group c;
  close_read_window c;
  let result=mk_seq result (flush_merge c) in
  let result=mk_seq result (flush_alloc c) in
  decode_window := None;
  require_addressed_decoded c;
  result

(* Scratch (FORMALRV_MERGED_ROUND / FORMALRV_MERGE_DECODE): a held-back merge
   is emitted before any node other than its own extraction, and a decode
   window closes at any node other than a decode.  A block that ends with a
   held-back merge is refused: its extraction is outside the block. *)
and lower_reserved (c : ctx2) (p : Qec_ast.prog) : prog =
  (* Not inside a self-recursive gadget: grouped merges there defeat the VM's
     summary reuse over the recursion (measured on the GE2021 lookup).  Scratch
     FORMALRV_MERGE_GROUP_RECURSIVE=1 lifts this; groups still open only on a
     literal clock, so no symbolic maximum enters the recursion. *)
  let grouped = flag "FORMALRV_MERGE_GROUP" && Sys_ast.background_maintenance ()
    && (c.recursive_owner = None || flag "FORMALRV_MERGE_GROUP_RECURSIVE") in
  (if grouped then match p with
   | Qec_ast.Skip | Qec_ast.Seq _ -> ()
   | Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys, _) | Qec_ast.PrepPlus _) ->
       (match !merge_group with
        | Some (start, _, _) when not !group_preamble -> c.t <- start; group_preamble := true
        | _ -> ())
   (* A merge over a family is not grouped: its keys would name only its fixed
      factors, not every member's block. *)
   | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some { Qec_ast.mfan = Some _; _ })) -> close_merge_group c
   | Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some _)) ->
       group_preamble := false;
       let keys = merge_keys tgt in
       (match !merge_group with
        | Some (start, fin, ps) when List.for_all (fun k -> not (List.mem k ps)) keys ->
            merge_group := Some (start, fin, ps @ keys)
        | Some (_, fin, _) ->
            close_merge_group c;
            (match fold c.t with Lit _ -> merge_group := Some (c.t, c.t, keys) | _ -> ())
        | None ->
            (* Only a literal clock opens a group: a symbolic maximum inside a
               recursive body compounds level by level. *)
            (match fold c.t with Lit _ -> merge_group := Some (c.t, c.t, keys) | _ -> ()))
   | Qec_ast.Stmt (Qec_ast.Extract _ | Qec_ast.Decode _ | Qec_ast.Split _) -> ()
   | _ -> close_merge_group c);
  let result = lower_reserved_grouped c p in
  (if grouped then match !merge_group with
   | Some (start, fin, ps) ->
       (match fold fin, fold c.t with
        | Lit a, Lit b -> merge_group := Some (start, Lit (max a b), ps)
        | _ -> close_merge_group c)
   | None -> ());
  result

and lower_reserved_grouped (c : ctx2) (p : Qec_ast.prog) : prog =
  (match p with
   | Qec_ast.Skip | Qec_ast.Seq _
   | Qec_ast.Stmt (Qec_ast.MeasLogical _ | Qec_ast.Decode _) -> ()
   | _ -> close_read_window c);
  let pre = match p with
    | Qec_ast.Skip | Qec_ast.Seq _ -> Skip
    | Qec_ast.Stmt (Qec_ast.Extract _) when c.addressed_contract = None -> Skip
    | _ -> flush_merge c in
  let pre = match p with
    | Qec_ast.Skip | Qec_ast.Seq _ | Qec_ast.Stmt (Qec_ast.Magic _) -> pre
    | _ -> mk_seq pre (flush_alloc c) in
  (match p with
   | Qec_ast.Skip | Qec_ast.Seq _ | Qec_ast.Stmt (Qec_ast.Decode _) -> ()
   | _ -> decode_window := None; replaced_decode := None);
  let body = lower_reserved_inner c p in
  (match p with
   | Qec_ast.Skip | Qec_ast.Seq _ | Qec_ast.Stmt _ -> ()
   | _ -> if !pending_merge <> None || !pending_batch <> None then
       refuse "merged round: a block ends with a merge whose extraction is outside it");
  mk_seq pre body

and lower_reserved_inner (c : ctx2) (p : Qec_ast.prog) : prog =
  (match p with Qec_ast.ForRange _ | Qec_ast.Guard _ | Qec_ast.Call _ ->
    require_addressed_decoded c | _ -> ());
  match p with
  | Qec_ast.Skip -> Skip
  (* Scratch (FORMALRV_EXCLUSIVE_BRANCHES=1): the two guard loops R1.6 writes for
     `if p then x else y` run exactly one trip between them when their brackets
     are complementary, hi_g = 1 - hi_e with hi_e = 1 - (...) in {0, 1}.  They are
     placed as before (the else branch starts after [p]*P_g, which is 0 whenever
     it runs), but the clock advances by the binder-free max(P_g, P_e), which
     covers either branch, instead of [p]*P_g + [not p]*P_e, whose term-by-term
     bound in an enclosing loop charges both branches to every trip. *)
  | Qec_ast.Seq (a, b) when readout_pair (seq_last a) (seq_head b) <> None ->
      let s, (fa, ba, da), (fb, bb, db) = Option.get (readout_pair (seq_last a) (seq_head b)) in
      let before = lower_reserved c (seq_init a) in
      (* Placed as a destructive readout statement is: pending merges and
         allocations first, and in the current read group (FORMALRV_READ_GROUP). *)
      let pre = mk_seq (flush_merge c) (flush_alloc c) in
      decode_window := None; replaced_decode := None;
      let reads =
        if not (flag "FORMALRV_READ_GROUP") then lower_complementary_readout c s fa ba fb bb
        else begin
          (match !read_window with
           | Some (start, _) -> c.t <- start
           | None -> (match fold c.t with Lit _ -> read_window := Some (c.t, Lit 0) | _ -> ()));
          let p = lower_complementary_readout c s fa ba fb bb in
          widen_read_window c; p
        end in
      (* The two bands are outcomes of one readout: both decodes start when it ends. *)
      let read_end = c.t in
      let decodes, ends = List.split (List.map (fun d ->
        c.t <- read_end;
        let p = lower_reserved c (Qec_ast.Stmt d) in
        (p, c.t)) (List.filter_map Fun.id [ da; db ])) in
      (* The latest end.  A symbolic maximum is a sum (Qec_ast.max_idx), so equal
         ends (the usual case: equal widths) are taken once, and the readout's own
         end, which precedes both, is not a term. *)
      c.t <- (match List.sort_uniq compare (List.map fold ends) with
        | [] -> read_end
        | e :: rest -> List.fold_left Qec_ast.max_idx e rest);
      let after = lower_reserved c (seq_tail b) in
      seq_all ([ before; pre; reads ] @ decodes @ [ after ])
  | Qec_ast.Seq (a, b) when flag "FORMALRV_EXCLUSIVE_BRANCHES" && exclusive_else a b <> None
      && (match c.recursive_owner with
          | Some (name, _) -> not (List.mem name (Qec_ast.call_names p))
          | None -> true) ->
      let e, rest = Option.get (exclusive_else a b) in
      let t0 = c.t in
      let pa = lower_reserved c a in
      let period_g = !last_trip_period in
      let pe = lower_reserved c e in
      let period_e = !last_trip_period in
      (* Scratch FORMALRV_EXACT_BRANCHES=1: when neither bracket mentions a loop binder in scope (e.g. the
         recursion depth `d` of a recursive gadget), the sequential lowering above already charged the
         exact [p]*P_g + [not p]*P_e; keep it.  The binder-free max is needed only where an enclosing loop
         would bound the two brackets term by term. *)
      let rec idx_vars = function
        | Var v -> [ v ] | Lit _ -> []
        | Add (x, y) | Sub (x, y) | Mul (x, y) | Pow (x, y) | Div (x, y) | Mod (x, y) -> idx_vars x @ idx_vars y
        | Arr (_, x) | TableMax (_, x) -> idx_vars x
        | IfLt (w, x, y, z) -> idx_vars w @ idx_vars x @ idx_vars y @ idx_vars z
        | RecBand (x, y, z) -> idx_vars x @ idx_vars y @ idx_vars z
        | Sum (_, x, y) -> idx_vars x @ idx_vars y in
      let brackets = match a, e with
        | Qec_ast.ForRange (_, _, hg, _), Qec_ast.ForRange (_, _, he, _) -> idx_vars hg @ idx_vars he
        | _ -> [ "?" ] in
      let loop_free = flag "FORMALRV_EXACT_BRANCHES"
        && not (List.exists (fun v -> v = "?" || List.mem v c.scalar_scope) brackets) in
      if not loop_free then
        c.t <- fold (Add (t0, Add (period_g, Sub (period_e, period_g))));
      let pr = match rest with None -> Skip | Some r -> lower_reserved c r in
      mk_seq pa (mk_seq pe pr)
  | Qec_ast.Seq (a, b) when flag "FORMALRV_RESET_READ" && reset_follows a b ->
      suppress_reencode := true;
      let pa = Fun.protect ~finally:(fun () -> suppress_reencode := false)
        (fun () -> lower_reserved c a) in
      let pb = lower_reserved c b in
      mk_seq pa pb
  | Qec_ast.Seq (a, b) ->
      let pa = lower_reserved c a in
      let pb = lower_reserved c b in
      mk_seq pa pb
  (* Scratch (FORMALRV_PEEL_LAST=1): the program unit's outermost calling loops
     are lowered as trips [lo, lo') and [lo', hi), lo' = lo + ((hi - 1) - lo), so
     a width term that only the last trip incurs is not charged to every trip. *)
  | Qec_ast.ForRange (v, _, _, b) when v = "rv_pmember" -> lower_reserved c b
  | Qec_ast.ForRange (v, _, _, b) when v = "rv_pgroup" && pgroup_shares_blocks b ->
      (* Scratch: members that name a common logical block cannot run at the same time; without a declared
         joint-surgery service they run one after another (the honest cost).  See
         docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B. *)
      let rec flat = function Qec_ast.Seq (x, y) -> flat x @ flat y | Qec_ast.Skip -> [] | x -> [ x ] in
      seq_all (map_ordered (fun m -> lower_reserved c m) (flat b))
  | Qec_ast.ForRange (v, _, _, b) when v = "rv_pgroup" ->
      let rec flat = function Qec_ast.Seq (x, y) -> flat x @ flat y | Qec_ast.Skip -> [] | x -> [ x ] in
      (* Members run concurrently: each is lowered on its own relative clock from t0, and the group
         lasts the exact maximum of their durations, max(a, b) = a + (b - a) under monus (max_idx's
         symbolic fallback is the sum, which compounds through nested groups). *)
      let t0 = c.t in
      let dmax = ref (Lit 0) in
      let outer = !group_idle in
      let acc = ref ([], None) in
      group_idle := Some acc;
      let parts = Fun.protect ~finally:(fun () -> group_idle := outer) (fun () -> List.map (fun m ->
        c.t <- t0;
        incr guard_depth;                  (* no preparation prefetch inside a concurrent group *)
        let body, d = Fun.protect ~finally:(fun () -> decr guard_depth)
          (fun () -> relative_clock c (fun () -> lower_reserved c m)) in
        dmax := (match fold !dmax, fold d with
          | Lit x, Lit y -> Lit (max x y)
          | x, y when x = y -> x
          | x, y -> fold (Add (x, Sub (y, x))));
        body) (flat b)) in
      c.t <- fold (Add (t0, !dmax));
      let idle = match !acc with
        | excluded, Some rounds -> idle_addressed c rounds excluded
        | _, None -> Skip in
      seq_all (parts @ [ idle ])
  | Qec_ast.ForRange (v, lo, hi, b) when flag "FORMALRV_PEEL_LAST"
      && !current_gadget = "program" && not !peel_block && Qec_ast.call_names b <> [] ->
      let split = fold (Add (lo, Sub (Sub (hi, Lit 1), lo))) in
      peel_block := true;
      let halves = Fun.protect ~finally:(fun () -> peel_block := false) (fun () ->
        let first = lower_reserved c (Qec_ast.ForRange (v, lo, split, b)) in
        let last = lower_reserved c (Qec_ast.ForRange (v, split, hi, b)) in
        mk_seq first last) in
      halves
  (* R2.10 — structure survives a second time.  Loops stay loops and calls
     stay calls at this layer too, so the listing's printed size is still
     independent of every parameter. *)
  (* Each trip gets its own physical ancillas — R1's loop rule, one layer down.
     The body is lowered in a fresh sub-context at cursor zero, giving its
     per-trip width W; it is then shifted by `base + (v - lo)*W`, and the
     caller's cursor advances by `(hi - lo)*W`.

     Without this every trip named the same qubits: `finalCxCascade/i=0` and
       `i=1` both reached a[4776].  A loop is where an SSA violation is cheapest
       to introduce and hardest to see, because the text is identical either
       way — only the trip index distinguishes them. *)
  | Qec_ast.ForRange (v, lo, hi, b) ->
      (* Lower on a local clock, then translate operation times to the caller.
         Recovering the period with [sub.t - t0] duplicates the entire inherited
         clock under nested and sequential loops. Keeping the duration directly
         also makes its independence from the caller's clock explicit. *)
      let t0 = c.t in
      (* Fresh resources are rebased per iteration. Borrowed maintenance targets
         retain their enclosing addresses through private, capture-free markers.
         Explicit port operations still require a body-local allocation: moving
         or consuming a borrowed port needs a separate ownership rule.
         Likewise, an inherited seam selector
         or split cannot be rebound to this loop's private frame: only a merge
         opened in the body establishes those capabilities. Data blocks remain
         available, and explicit SelBits keep their authored addresses. *)
      let blocks,ranges,borrowed,fixed,restore=borrow_maintenance c v b in
      let sub = { c with scalar_scope = borrowed @ v :: c.scalar_scope;
          pa_next = Lit 0; mr_next = Lit 0; record_floor = Lit 0;
          record_reserved = []; record_floor_applied = false; t = c.t; live = 0;
          trip_local_records = flag "FORMALRV_TRIP_RECORDS";
          maintained_blocks = blocks;
          maintained_ranges = ranges;
          inherited_blocks = c.inherited_blocks
        ; patch_bases = []; allocation_extents = []; last_out = None; last_seam = None;
          last_sa = None; last_tgt = None; last_name = None } in
      (* Scratch (FORMALRV_TRIP_RECORDS=1): the caller's record floor already clears every explicit record
         of every trip (`explicit_record_ends` bounds them over the binder), and the body's invented bits
         are placed from that cleared base.  Re-flooring the sub-context at the body's own explicit ends,
         which move with the binder, would put each trip's invented bits above its explicit records and
         make the per-trip pitch the widest trip's, a function of the trip count.  So the body's explicit
         ends never raise the sub-context's floor (`trip_local_records`, set with the sub-context above). *)
      let is_par = String.length v > 5 && String.sub v (String.length v - 5) 5 = "__par" in
      let saved_trips = !par_trips in
      if is_par then par_trips := Some (fold (Sub (hi, lo)));
      let body, trip_period =
        Fun.protect ~finally:(fun () -> par_trips := saved_trips)
          (fun () -> with_floor (Lit 0) (fun () -> relative_clock sub (fun () -> lower sub b))) in
      if fixed sub.pa_next || fixed sub.mr_next then
        refuse "borrowed maintenance address escaped into a loop-local allocation width";
      (* The rule is sound only for a width that does not mention the binder.
         `base + (v - lo)*W` lays out disjoint slots iff no trip is wider than
         the pitch; and `(hi - lo)*W` with `v` inside `W` puts a name into the
         caller's cursor that nothing binds there.  Both happened at once in
         Shor's `qftInv` (see the `PpmRot` arm), and the corpus has two more:
         80_CainXu `for s < lg` with `(n/2^s - 1)*5904` per trip (shrinking —
         trips overlapped) and 70_Gidney/GE2021 `for i < k` with
         `378 + (2^i - 1)*2952` (growing — `i` escaped into every later header).
         The pitch is the widest trip's: `Gexpr.bound_over` closes a monotone
         width at the dominating endpoint, binder-free, so every trip fits its
         slot.  It over-declares — a BOUND, the accepted direction.  A width with
         no known direction is refused by name rather than laid out wrong. *)
      let bound what width =
        (match Sys.getenv_opt "FORMALRV_BOUND_DUMP" with
         | Some key when key = !current_gadget ^ ":" ^ v && what = "trip-period" ->
             let path = Option.value ~default:"bound_dump.txt" (Sys.getenv_opt "FORMALRV_BOUND_DUMP_FILE") in
             let oc = open_out path in
             Printf.fprintf oc "lo %s
hi %s
width %s
" (Gexpr.pp lo) (Gexpr.pp hi) (Gexpr.pp width);
             close_out oc
         | _ -> ());
        let bound_started = Sys.time () in
        let result =
          if what = "trip-period" && flag "FORMALRV_CASE_BOUND" then begin
            let plain = Gexpr.bound_over ~v ~lo ~hi width in
            let started = Sys.time () in
            Gexpr.case_summands_split := 0; Gexpr.case_summands_plain := 0;
            let case = Gexpr.case_bound ~v ~lo ~hi width in
            (* Accepted by tree size: a later pass that walks the expression as a
               tree must not pay for the sharing a monus maximum relies on. *)
            let size e = snd (Gexpr.dag_stats e) in
            let chosen, verdict = match case, plain with
              | Some b, Some o when size b <= 64 * size o + 4096 -> Some b, "case"
              | Some _, Some _ -> plain, "plain(size)"
              | Some b, None when size b <= 4 * size width + 256 -> Some b, "case(no plain)"
              | _ -> plain, "plain" in
            if flag "FORMALRV_BOUND_LOG" then
              Printf.eprintf "CASEBOUND %s:%s split=%d kept=%d width=%d plain=%d case=%d cpu=%.3f -> %s
%!"
                !current_gadget v !Gexpr.case_summands_split !Gexpr.case_summands_plain (size width)
                (match plain with Some o -> size o | None -> -1)
                (match case with Some b -> size b | None -> -1)
                (Sys.time () -. started) verdict;
            chosen
          end else Gexpr.bound_over ~v ~lo ~hi width in
        if flag "FORMALRV_BOUND_LOG" && Sys.time () -. bound_started > 1.0 then
          Printf.eprintf "BOUNDTIME %s %s v=%s cpu=%.3f
%!" !current_gadget what v (Sys.time () -. bound_started);
        match result with
        | Some b -> b
        | None ->
            refuse
              "loop `for %s < %s`: per-trip %s width `%s` varies with the binder and                no endpoint of the range is known to bound the others; the loop rule                lays trips at `base + (%s - lo)*W` and will not guess a pitch"
              v (pp hi) what (pp width) v
      in
      let w = bound "physical-ancilla" (restore sub.pa_next) in
      let off = Sub (Var v, lo) in
      let body = shift_pa_regs ~fixed [RAnc;RSurg;RAncPatch]
        (fold (Add (c.pa_next, Mul (off, w)))) body in
      let body = if borrowed=[] then body else Sys_ast.map_indices restore body in
      (* And the same rule for the bits R2 invented.  Without it a call inside
         a loop had every trip's seam land on the first trip's — 11,070 bits of
         one artifact written twice, and no count could see it. *)
      let cw = bound "invented-bit" (restore sub.mr_next) in
      (* [!!!] **and the period is bounded too — time had no binder rule.** [2026-09-04]

         `trip_period` is the sub-clock's advance over the one body this rule
           lowers, and that body is lowered with `v` free.  So a period could
           mention the loop's own binder, and it did: `PauliCond.sysprog` line 9
           declares `for 0 <= i < n every cst/2^i%2*25 ns` — an expression
           evaluated where `i` is not bound, in a listing whose only parameters
           are `n, cst`.  Strict evaluation has no `i`; defaulting it to zero
           gives period 0 while iteration 1 executes a 25 ns frame update.  Both
           the loop's own stride and every `at` after it are then wrong, and
           `c.t <- t0 + (hi-lo)*trip_period` multiplied the free name straight
           into the caller's clock.
         Space already had this rule — `bound` above — and time now uses the
           same one: the pitch is the longest trip, binder-free, which is a sound
           affine schedule (every trip fits its slot) and the direction a span is
           allowed to err in.  A period no endpoint dominates is REFUSED by
           name, exactly as a width is. *)
      let local_finish = fold(Add(t0,restore trip_period)) in
      (* FORMALRV_DECLARED_STEPS=1 (docs/design/DECLARED_TRIP_CLOCKS.md): a serial trip period
         that moves with the binder is declared exactly, as the loop's step; the clock after the
         loop is the sum of the steps.  Anything the VM cannot sum keeps the widest trip's pitch. *)
      let exact_period = restore trip_period in
      let stepped = Sys_ast.declared_steps () && mentions v exact_period && not is_par
        && not (Qec_ast.is_guard_binder v) && summable_step v exact_period in
      let trip_period = if stepped then exact_period else bound "trip-period" exact_period in
      (* Placing a nonempty invented loop frame is an allocation too: its base
         must clear all explicit records in the caller, including later trips.
         A zero-width extraction-only loop leaves the cursor unchanged. *)
      if fold cw <> Lit 0 then apply_record_floor c;
      let body = shift_seam_at seam_argpos (fold (Add (c.mr_next, Mul (off, cw)))) body in
      (* A guard loop's `hi` is an Iverson bracket, not a trip count.  R1.6
         lowers `if p then x else y` as `for rv_g < [p]` / `for rv_e < [¬p]`, and
         `[p]` is written over the enclosing scope — `2^w`, `j`, the caller's
         `bits`.  Advancing the cursor by `[p] * W` put those names into every
         later band of the unit and into its `ancilla:` header; the grounded walk
         then stopped at "parameter `j` has no witness value".  A branch runs at
         most once, so ONE width is the bound, and it is a width in the unit's own
         scope.  (The bracket still bounds the loop itself, so a false guard still
         runs zero trips — only the reservation is unconditional.) *)
      (* Public QEC input can choose any binder name. Only a checked singleton
         extent may use the guard's unconditional one-slot reservation. *)
      let extent = Loop_reservation.admit
        ~guard_candidate:(Qec_ast.is_guard_binder v) ~lo ~hi in
      let recursive_guard = match c.recursive_owner with
        | Some(name,rank) -> List.mem name (Qec_ast.call_names b) &&
            fold lo=Lit 0 && fold(subst_idx[rank,Lit 0] hi)=Lit 0
        | None -> false in
      (* A skipped recursive branch has no child frame. Unconditional guard
         reservation would make W(0) depend on W(0), so no finite base exists.
         The actual nonnegative trip count reserves one disjoint frame for every
         executed trip; enclosing loops still bound any varying pitch. *)
      let trips = if recursive_guard then Loop_reservation.actual extent
        else Loop_reservation.reserved extent in
      c.mr_next <- fold (Add (c.mr_next, Mul (trips, cw)));
      c.pa_next <- fold (Add (c.pa_next, Mul (trips, w)));
      (* [!!!] the clock advances by `trips * period`, not by one trip.  This read
         `c.t <- sub.t`, and `sub` is seeded at `t0` and lowers the body once, so a
         four-trip loop advanced the caller's clock by a quarter of its duration and
         every statement after it was stamped that much too early.  The two cursors
         beside it — `mr_next` and `pa_next` — have always been advanced by
         `trips * width`; this is the same rule for the third one, and it could not
         be written while `t` was an `int` because `Sub (hi, lo)` is symbolic.

         **The trip count for time is `hi - lo` even for a guard binder, and that
         is not the `trips` ABOVE.**  R1.6 lowers `if p then x else y` as
         `for rv_g < [p]` / `for rv_e < [not p]`, and the two cursors deliberately
         reserve ONE trip's width unconditionally (see the note above: a bracket in a
         width puts enclosing-scope names into every later band).  Space may be
         over-reserved; TIME may not — a branch that does not run takes no time, and
         charging it one trip would make the schedule claim a duration the machine
         never spends.  `[p]` is 0 or 1, so `[p] * period` is exact in both cases. *)
      (* Scratch (FORMALRV_PARALLEL_TRIPS=1 with FORMALRV_BACKGROUND=1): a loop
         whose trip is one call in which every block argument and every per-trip
         base (ancilla, logical ancilla, syndrome, record) moves with the loop
         index runs its trips together: all at once when the callee holds no
         factory, else at most `factories / (the callee's factory peak)` at a time
         (a pitch of width / that).  The VM checks that no qubit is used by two
         trips at the same time. *)
      let independent = Sys_ast.background_maintenance () && not (Qec_ast.is_guard_binder v)
        && flag "FORMALRV_PARALLEL_TRIPS" && independent_trips v b in
      let par_peak = if independent then trip_factory_peak c.m b else 0 in
      if independent && flag "FORMALRV_PORT_PITCH_LOG" then
        Printf.eprintf "PARALLEL %s:%s independent trips, trip factory peak %d of %d
%!"
          !current_gadget v par_peak c.m.factories;
      (* A `__par` loop (the source's parallel loop) runs its trips at once; under
         FORMALRV_PAR_SERIAL_SHARED only when no two trips can name a common block. *)
      let par_loop = is_par
        && not (flag "FORMALRV_PAR_SERIAL_SHARED" && not (par_trips_disjoint v b)) in
      if flag "FORMALRV_PAR_SERIAL_SHARED" && is_par then
        Printf.eprintf "PAR_SERIAL_SHARED %s: %s
%!" v
          (if par_loop then "trips disjoint, parallel" else "trips may share a block, serial");
      let parallel = (independent && par_peak = 0) || par_loop in
      (* Trips that run together have no step: they keep the widest trip's width. *)
      let stepped, trip_period = if stepped && parallel
        then false, bound "trip-period" exact_period else stepped, trip_period in
      let par_pitch = if par_loop || not independent || par_peak = 0 then None else
        match fold trip_period with
        | Lit w when w > 0 ->
            let k = c.m.factories / par_peak in
            if k >= 2 then Some ((w + k - 1) / k) else None
        | _ -> None in
      let present = fold (Sub (Lit 1, Sub (Lit 1, Loop_reservation.actual extent))) in
      (* Scratch (FORMALRV_PORT_PITCH=1 with FORMALRV_BACKGROUND=1): a loop whose
         trip is one call, or one exclusive if/else pair of calls, starts trip k+1
         as soon as every block it shares with an earlier trip is free of that
         trip's uses (see [port_pitch]).  The last trip still runs its full width. *)
      let pitch =
        if par_pitch <> None then par_pitch else
        if parallel || Qec_ast.is_guard_binder v || not (flag "FORMALRV_PORT_PITCH")
           || not (Sys_ast.background_maintenance ()) then None
        else match fold trip_period with
          | Lit width when width > 0 -> !port_pitch_hook c v lo hi b body width
          | _ -> None in
      (match pitch with
       | Some p ->
           c.t <- fold (Add (t0, Add (Mul (Sub (Loop_reservation.actual extent, Lit 1), Lit p),
             Mul (present, trip_period))))
       | None when stepped -> c.t <- fold (Add (t0, step_sum v lo hi trip_period))
       | None ->
           c.t <- fold (Add (t0, Mul ((if parallel then present else Loop_reservation.actual extent), trip_period))));
      last_trip_period := trip_period;
      c.live <- sub.live;
      let period = if parallel then Lit 0 else match pitch with Some p -> Lit p | None -> trip_period in
      let loop = note_loop_end (ForRange (v, lo, hi, period, body)) local_finish in
      if stepped then note_loop_start loop t0 else loop
  (* The guard is a scope at this layer too.                    [2026-09-04]
     Its body is lowered exactly as it would be unguarded — same cursors, same
     clock, same declarations — and the record bands the guard reads wrap it.
     Time and space are charged unconditionally, which is the same ruling the
       `.qec` `totals` walk makes: a schedule must reserve the slot whether or
       not the outcome asks for the instructions, or a listing whose guard fires
       has nowhere to run. *)
  | Qec_ast.Guard (sel, b) ->
      (* Resolve the entry-state seam before lowering a body that may measure
         another seam. OCaml constructor argument order must not choose it. *)
      let reads = sel_bands c sel in
      (* A guard reads its selector even when its body is skipped. A targetless
         frame operation is the existing classical-only service: it preserves
         quantum data, requires decoded input and reserves the authored frame
         latency and classical bandwidth before the body can start. *)
      (* A statically empty parity group stays in the predicate (it is false),
         but names no transferred record. Do not emit an invalid empty read band. *)
      let control_reads = List.filter (fun band -> fold band.rlen <> Lit 0) reads in
      let at = tick c (frame_hold_ns c.m) in
      let fixed, dynamic = List.partition (fun band ->
        match fold band.rlen with Lit _ -> true | _ -> false) control_reads in
      let fixed_services = List.map (fun reads -> Op (mk PauliFrameUpdate ~at ~reads))
        (fixed_guard_read_groups fixed) in
      let select = match dynamic with
        | [] -> seq_all fixed_services
        | _ ->
          (* Each symbolic group may become empty. Keep its parity in the guard,
             but transfer its records only when present. These services share the
             same interval; the scheduler/admission charges their aggregate rates.
             The fixed (possibly empty) service retains the selector clock fence. *)
          seq_all (fixed_services @ List.map (fun band ->
            let op = Op (mk PauliFrameUpdate ~at ~reads:[band]) in
            let present = fold (Sub (Lit 1,Sub (Lit 1,band.rlen))) in
            ForRange (wrapper_binder c "rv_guard_read_present" [present] op,
              Lit 0,present,Lit 0,op)) dynamic) in
      let entry_blocks = c.maintained_blocks and entry_patches = c.patch_bases in
      let entry_ranges = c.maintained_ranges in
      let entry_extents = c.allocation_extents in
      let entry_out = c.last_out and entry_seam = c.last_seam in
      let entry_sa = c.last_sa and entry_target = c.last_tgt in
      let entry_name = c.last_name in
      incr guard_depth;
      let body = Fun.protect ~finally:(fun () -> decr guard_depth)
        (fun () -> with_floor c.t (fun () -> lower_reserved c b)) in
      require_addressed_decoded c;
      (* A branch-local allocation is not an unconditional output. Keep only
         identical entry/exit capabilities; using a conditional port afterwards
         requires an explicit ownership join that this IR does not yet carry. *)
      c.maintained_blocks <- List.filter (fun block ->
        List.mem block c.maintained_blocks) entry_blocks;
      c.maintained_ranges <- List.filter (fun range ->
        List.mem range c.maintained_ranges) entry_ranges;
      c.patch_bases <- List.filter (fun (key,base) ->
        List.assoc_opt key c.patch_bases = Some base &&
        (not (List.exists (fun (b,_) -> b=base) entry_blocks) ||
         List.exists (fun (b,_) -> b=base) c.maintained_blocks) &&
        (not (List.exists (fun (b,_,_) -> b=base) entry_ranges) ||
         List.exists (fun (b,_,_) -> b=base) c.maintained_ranges)) entry_patches;
      c.allocation_extents <- List.filter (fun (key,(base,count)) ->
        List.assoc_opt key c.patch_bases = Some base &&
        List.assoc_opt key c.allocation_extents = Some(base,count)) entry_extents;
      c.live <- List.length c.maintained_blocks;
      if c.last_out <> entry_out then c.last_out <- None;
      if c.last_seam <> entry_seam then c.last_seam <- None;
      if c.last_sa <> entry_sa then c.last_sa <- None;
      if c.last_tgt <> entry_target then c.last_tgt <- None;
      if c.last_name <> entry_name then c.last_name <- None;
      if c.last_out = None || c.last_sa = None then begin
        c.last_tgt <- None; c.last_name <- None
      end;
      Seq (select, Guard (reads, body))
  (* The call carries a fresh physical-ancilla base, and the caller advances by
     the callee's own physical width.  Without it two call sites of one gadget
     name the same physical qubits. *)
  | Qec_ast.Call (nm, args) ->
      let cenv = source_call_env nm args in
      let w =
        fold (subst_idx cenv (try Hashtbl.find pa_width nm with Not_found -> Lit 0))
      in
      let b = fresh_pa c w in
      (* AND a fresh classical base.  R1 computed the `rv_synbase` argument
         from R1's own totals; R2's totals are larger (it adds the seam and idle
         bands), so the argument is replaced here with a base from the caller's
         own bit cursor, advanced by the callee's full width. *)
      (* It replaces R1's argument, and that is the POINT.  R1 computed the
         base from R1's totals; R2's gadget is wider (it added the seam and idle
         bands), so R1's spacing no longer separates two call sites.  The
         per-trip structure R1 encoded is not lost — the loop rule above
         re-applies it to this fresh base, which is why the two changes are one
         change. *)
      (* ...and the matching argument is dropped here, by position. *)
      (* BOTH register arguments come off - a gadget now declares two, the data
         blocks and the encoded ancillas, and neither is an index. *)
      let args = List.map snd cenv in
      let args =
        match Hashtbl.find_opt syn_pos nm with
        | None -> args
        | Some i ->
            let sw =
              fold (subst_idx cenv (try Hashtbl.find syn_width nm with Not_found -> Lit 0))
            in
            let sb = (fresh_bits c sw).rbase in
            List.mapi (fun j a -> if j = i then sb else a) args
      in
      (* [!!!] **the call advances the clock by the callee's span.**  This was
         `tick c 0`.  See `g_span` for what that cost.
         A callee with no span is refused, not charged zero.  Two shapes reach
         here: a forward reference (a gadget declared later) and self-recursion
         (`unaryQROMSegCoh` in GE2021 and CainXu2026, which calls itself
         twice per level).  Neither can be priced by one left-to-right pass, and a
         recursive span is not a number at all - it is a recurrence, `S(d) = A +
         2*S(d-1)`, whose closed form this pass does not compute.  Emitting 0 would
         put a schedule in the artifact that claims the QROM tree takes no time. *)
      let sp =
        match Hashtbl.find_opt g_span nm with
        | Some sp -> fold (subst_idx cenv sp)
        | None ->
            refuse
              "call to `%s`: its span is not known at this point, so the caller's clock                cannot be advanced by it.  Either `%s` is declared AFTER this call site,                or it is SELF-RECURSIVE - a recursive span is a recurrence, not a number,                and this pass does not solve one.  Refusing rather than charging the call                zero, which would schedule the callee's whole body at one instant."
              nm nm
      in
      if call_prefix_enabled nm then begin
        let f = match Hashtbl.find_opt self_prefix nm with
          | Some f -> f
          | None -> !prefix_hook c.m c.code.Code.n nm in
        if f > 0 then c.t <- fold (Add (!hoist_floor, Sub (Sub (c.t, Lit f), !hoist_floor)))
      end;
      Call (nm, args @ [ b ], tick_idx c sp)
  (* Scratch (FORMALRV_PLUS_PREFETCH=1): `alloc LogicalAncilla B; prepare |+> (or |Y+>) -> B` names a fresh
     block (the .qec is SSA for ancilla blocks) whose preparation reads no data and no record, so it may run
     before it is needed: both statements are lowered on a relative clock (as `relative_clock`) and placed to
     end at the current time, max(0, t - duration), instead of starting there; the clock after them is
     max(t, duration).  Nothing moves inside a runtime guard or a parallel trip.  The pair is found by
     `mark_peepholes`; the preparation's own leaf is then skipped. *)
  | Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical, _) as al)
      when flag "FORMALRV_PLUS_PREFETCH" && !guard_depth = 0 && !par_trips = None
           && phys_find prefetch_pair p <> None ->
      let prep_node = Option.get (phys_find prefetch_pair p) in
      let start = c.t in
      c.t <- Lit 0;
      (* Sequenced by `let`: OCaml evaluates the two arguments of `mk_seq` right to left. *)
      let alloc_body = lower_stmt_reserved c al in
      let prep_body = lower_prep_leaf c prep_node in
      prefetch_done := Some prep_node;
      let dur = c.t in
      let start' = fold (Sub (start, dur)) in
      c.t <- fold (Add (start', dur));
      shift_clock start' (mk_seq alloc_body prep_body)
  | Qec_ast.Stmt _ when (match !prefetch_done with Some q -> q == p | None -> false) ->
      prefetch_done := None;
      Skip
  | Qec_ast.Stmt (Qec_ast.PrepState _) -> lower_prep_leaf c p
  | Qec_ast.Stmt s -> lower_stmt_reserved c s

(* Scratch (FORMALRV_PLUS_FOLD_ROUNDS=1): a transversal |+> marked by `mark_peepholes` skips its own
   initialisation rounds (see `plus_fold`). *)
and lower_prep_leaf (c : ctx2) (p : Qec_ast.prog) : prog =
  match p with
  | Qec_ast.Stmt s when phys_find fold_mark p <> None ->
      plus_fold := true;
      Fun.protect ~finally:(fun () -> plus_fold := false) (fun () -> lower_stmt_reserved c s)
  | Qec_ast.Stmt s -> lower_stmt_reserved c s
  | _ -> refuse "preparation: statement expected"

and lower_stmt (c : ctx2) (s : Qec_ast.stmt) : prog =
  reserve_record_ends c (stmt_record_ends s);
  lower_stmt_reserved c s

and lower_stmt_reserved (c : ctx2) (s : Qec_ast.stmt) : prog =
  let name = match s with
    | Qec_ast.Alloc _ -> "alloc" | Qec_ast.PrepState _ -> "prepare"
    | Qec_ast.MergeOp _ -> "merge" | Qec_ast.Extract _ -> "extract"
    | Qec_ast.Decode _ -> "decode" | _ -> "other" in
  Compile_profile.stage ("R2 statement " ^ name) (fun () ->
    if not (flag "FORMALRV_READ_GROUP") then lower_stmt_unprofiled c s else
    match s with
    | Qec_ast.MeasLogical _ ->
        (match !read_window with
         | Some (start, _) -> c.t <- start
         | None -> (match fold c.t with Lit _ -> read_window := Some (c.t, Lit 0) | _ -> ()));
        let p = lower_stmt_unprofiled c s in
        widen_read_window c; p
    | Qec_ast.Decode _ when !read_window <> None ->
        let p = lower_stmt_unprofiled c s in
        widen_read_window c; p
    | _ -> lower_stmt_unprofiled c s)

and flush_alloc (c : ctx2) : prog =
  match !pending_alloc with
  | None -> Skip
  | Some st ->
      pending_alloc := None;
      releasing_alloc := true;
      Fun.protect ~finally:(fun () -> releasing_alloc := false)
        (fun () -> lower_stmt_unprofiled c st)

and lower_stmt_unprofiled (c : ctx2) (s : Qec_ast.stmt) : prog =
  (match c.pending_addressed,s with
   | None,_ -> ()
   | Some(r,band,_),Qec_ast.Decode(d,Some(Qec_ast.CSyn,b))
       when allocation_count_equal r d && band=b -> ()
   | Some _,_ -> refuse "contracted extraction requires its matching syndrome decoder next");
  match s with
  | Qec_ast.Surgery _ | Qec_ast.ExtractSurgery _ | Qec_ast.SplitSurgery _ ->
      refuse "legacy R2 does not lower high-rate surgery (`surgery` / `extract surgery` / `split .. -> c`)"
  | Qec_ast.CatMeasure _ ->
      refuse "legacy R2 does not lower cat-state measurements (`catmeasure`); use the staged compiler"
  | Qec_ast.CliffordFrame _ ->
      refuse "legacy R2 does not lower run-time Clifford frames (`frame clifford`); use the staged compiler"
  | Qec_ast.Transversal _ | Qec_ast.TransversalFan _ ->
      refuse "legacy R2 does not lower transversal gates (`transversal`); use the staged compiler"
  | Qec_ast.Alloc (Qec_ast.ALogicalOf code, _) | Qec_ast.PrepState (_, Qec_ast.PFreshOf (code, _)) ->
      refuse "legacy R2 does not lower blocks of `LogicalAncilla@%s`; use the staged compiler" code
  (* The extraction of an open merge over a family extracts every parent, the
     fixed factors and each member, from one origin. *)
  | Qec_ast.Extract (_, site) when !open_fan <> None && Sys_ast.background_maintenance () ->
      (* The cat-tree joint check touches parent data only during its short ladder;
         the parents' own rounds fit in its spread and unspread phases, so the
         merged round is the joint check itself. *)
      let ws = fan_workspace site in
      bind_physical c ws (fresh_pa c (fold (port_width "fan extraction workspace" ws)));
      Skip
  | Qec_ast.Extract (rounds, site) when !open_fan <> None ->
      let fam = Option.get !open_fan in
      let fixed = match c.last_tgt with
        | Some t -> t | None -> refuse "a family extraction has no open merge" in
      let ws = fan_workspace site in
      let syn = match site with
        | Some st -> st.Qec_ast.edst | None -> refuse "a family extraction names its syndrome band" in
      let per_round = Code.check_count c.code in
      let slice = fold (Mul (rounds, Lit per_round)) in
      let wbase =
        let actual = fold (port_width "fan extraction workspace" ws) in
        let base = fresh_pa c actual in
        bind_physical c ws base;
        base in
      let span nm = match Hashtbl.find_opt g_span nm with
        | Some span -> span
        | None ->
            let g = if String.equal nm lanc_extraction_gadget_name then
                extraction_gadget ~dreg:RAncPatch ~name:lanc_extraction_gadget_name ~m:c.m
                  ?routing_bandwidth:c.routing_bandwidth c.code
              else extraction_gadget ~dreg:RData ~name:extraction_gadget_name ~m:c.m
                  ?routing_bandwidth:c.routing_bandwidth c.code in
            g.gspan in
      let span_max = match fold (span extraction_gadget_name), fold (span lanc_extraction_gadget_name) with
        | Lit a, Lit b -> Lit (max a b)
        | _ -> refuse "fan-out extraction span is not a literal" in
      let concurrent = flag "FORMALRV_CONCURRENT_EXTRACT" in
      let at = c.t in
      let parent gname dbase k =
        let rv = local_binder c "rv_fan_r" [ rounds; dbase; k; wbase; at ] in
        let start = if concurrent then at else fold (Add (at, Mul (k, Mul (rounds, span_max)))) in
        ForRange (rv, Lit 0, rounds, span gname,
          Call (gname,
            [ dbase
            ; fold (Add (Add (wbase, Mul (k, slice)), Mul (Var rv, Lit per_round)))
            ; fold (Add (Add (syn.Qec_ast.lo, Mul (k, slice)), Mul (Var rv, Lit per_round))) ],
            start)) in
      let operand (f : Qec_ast.lfactor) =
        if String.equal f.Qec_ast.lfam "LogicalAncilla"
        then (lanc_extraction_gadget_name, logical_patch c f.Qec_ast.patch)
        else (extraction_gadget_name, factor_base c f) in
      let fixed_part = seq_all (List.mapi (fun k f ->
        let gname, dbase = operand f in parent gname dbase (Lit k)) fixed) in
      let fresh, member, mask = fan_member c fam "rv_fan_parent" in
      let sel = local_binder c "rv_fan_parent_sel" [ mask; Var fresh ] in
      let k = fold (Add (Lit (List.length fixed), Sub (Var fresh, fam.Qec_ast.flo))) in
      let gname, dbase = operand member in
      let family_part = ForRange (fresh, fam.Qec_ast.flo, fam.Qec_ast.fhi,
        (if concurrent then Lit 0 else fold (Mul (rounds, span_max))),
        ForRange (sel, Lit 0, mask, Lit 0, parent gname dbase k)) in
      let parents = fold (Add (Lit (List.length fixed), Sub (fam.Qec_ast.fhi, fam.Qec_ast.flo))) in
      c.t <- fold (Add (at, Mul ((if concurrent then Lit 1 else parents), Mul (rounds, span_max))));
      let excluded = List.map (fun f ->
        if f.Qec_ast.lfam = "LogicalAncilla" then RAncPatch, logical_patch c f.Qec_ast.patch
        else RData, factor_base c f) fixed in
      mk_seq (seq_all [ fixed_part; family_part ]) (idle_addressed c rounds excluded)
  | Qec_ast.Extract(rounds,site) when Option.is_some c.addressed_contract ->
      contracted_addressed c rounds site (Option.get c.addressed_contract)
  (* R2.1 — it resets what it names (B4b).  Its predecessor `requestAncilla`
     cost one cycle, was emitted by nothing and enforced nothing. *)
  | Qec_ast.Alloc (Qec_ast.ALogical, _) when flag "FORMALRV_MAGIC_PREFETCH" && not !releasing_alloc ->
      let pre = flush_alloc c in
      pending_alloc := Some s;
      pre
  | Qec_ast.Alloc (areg, b) ->
      let w = port_width "allocation" b in
      (match areg with Qec_ast.ALogical | Qec_ast.ALogicalOf _ -> c.live <- c.live + 1 | Qec_ast.APhys -> ());
      (* A patch is a range of the one `ancilla` REGISTER.  It used to be its own
         register with its own index space, taken straight from the `.qec` band base:
         `ancilla_patch[6]`.  With one spelling there can be only one index space, so
         the patch is allocated from the SAME cursor as every physical ancilla and the
         correspondence is recorded - `request_ancilla count=5 ancilla[b]` now means
         qubits `b .. b+4`, and no syndrome ancilla can be handed those indices. *)
      (* **The two registers have two units, and this arm applied one.**
                                                                 [2026-09-04]

         `qec_ast.ml`'s `areg` says it outright: `ALogical` is "`LogicalAncilla` — an
         encoded ancilla BLOCK", `APhys` is "`ancilla` — physical routing / syndrome
         space".  A LogicalAncilla band is therefore in tiles and a tile is
         `code.n` physical qubits; an `ancilla` band is already in physical qubits.

         Both were multiplied by `code.n`.  `primer.qec` declares
           `alloc LogicalAncilla[0,1)` (one block) beside `alloc ancilla[0,8)`
           (an eight-qubit surgery corridor); the listing turned the first into 9
           qubits — right — and the second into **72**, requested them, and
           released them with no gate ever touching them, while the seam went off
           and allocated its own workspace.  In `probe` alone the 18 declared
           corridor qubits became 162 virtual identities.  A unit error inflates
           the VM demand a schedule is checked against, and can reject a machine
           that in fact fits.

         Safe to shrink: `patch_base` under `pkey APhys` is WRITTEN here and read
           by nobody — every lookup in this file passes `Qec_ast.ALogical` — so no
           address of the form `base + q` is ever formed against a corridor, and
           narrowing it cannot under-request anything the listing addresses.  Every
           downstream width is cursor-derived, so the headers follow by themselves. *)
      let n =
        match areg with
        | Qec_ast.ALogical | Qec_ast.ALogicalOf _ -> fold (Mul (w, Lit c.code.Code.n))
        | Qec_ast.APhys -> fold w
      in
      let base = fresh_pa c n in
      (match areg, fold w with
       | Qec_ast.ALogical, Lit count when count >= 0 ->
           c.maintained_blocks <- c.maintained_blocks @ List.init count (fun j ->
             fold (Add (base, Lit (j * c.code.Code.n))), Lit 1)
       | Qec_ast.ALogical, _ ->
           c.maintained_ranges <- c.maintained_ranges @ [base,fold w,[]]
       | (Qec_ast.APhys | Qec_ast.ALogicalOf _), _ -> ());
      bind_allocation c areg b base;
      (* A multi-block state (CCZ) binds each constituent logical block. *)
      (match areg, fold w with
       | Qec_ast.ALogical, Lit count ->
           for j = 1 to count - 1 do
             bind_allocation c areg
               {lo=fold(Add(b.Qec_ast.lo,Lit j));hi=b.Qec_ast.hi}
               (fold (Add (base, Lit (j * c.code.Code.n))))
           done
       | _ -> ());
      (* The request NAMES every qubit it claims — `ancilla[base : base + n - 1]`. *)
      let site = site_block RAncPatch base n in
      (* Scratch (FORMALRV_BACKGROUND=1): a logical block is a maintained patch; its
         site carries a tag that the listing prints as `patch` (see op_line). *)
      let patch = Sys_ast.background_maintenance () && areg = Qec_ast.ALogical in
      let site = if patch then { site with spauli = Some PaZ } else site in
      (* EXPLICIT `let`s: `mk_seq a b` evaluates its arguments right to left, so
         writing them inline stamped the `alloc` BEFORE the `request` that must
         precede it.  Same class as the route/CZ inversion in merge_circuit. *)
      let at = c.t in
      let present = fold (Sub (Lit 1, Sub (Lit 1, n))) in
      if present=Lit 0 then Skip else
      let limit=match c.ancilla_bandwidth with
        | None -> None
        | Some bandwidth -> (match Ancilla_prepare.capacity
            ~qubits_per_us:bandwidth ~latency_ns:c.m.reset_ns with
            | Ok limit -> Some limit | Error message -> refuse "%s" message) in
      (match limit,n with
       | Some limit, count when (match count with Lit k -> k>limit | _ -> true) ->
           if patch then refuse "a maintained patch allocation exceeds one reset window of ancilla bandwidth";
           let batches=Ancilla_prepare.jobs count limit in
           c.t <- fold(Add(at,Mul(batches,Lit c.m.reset_ns)));
           Ancilla_prepare.make ~count ~base ~at ~limit ~latency_ns:c.m.reset_ns
             ~binder:(local_binder c "rv_prepare_batch" [base;count;at])
       | _ ->
           c.t <- fold (Add (at, Mul (present, Lit c.m.reset_ns)));
           let request = Op (mk (RequestAncilla n) ~at ~sites:[site]) in
           match present with
           | Lit 1 -> request
           | _ -> ForRange (local_binder c "rv_alloc_present" [base;n;at],
               Lit 0, present, Lit c.m.reset_ns, request))
  | Qec_ast.PrepPlus b ->
      let base = declared_anc_base c b in
      let count = fold (port_width "preparation" b) in
      let t0 = c.t in
      let binder = local_binder c "rv_plus" [base;count;t0] in
      let site = { sreg = RSurg; sidx = Add (base, Var binder); shi = None; spauli = None } in
      let h = Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ site ]) in
      c.t <- fold (Add (t0, Mul (count, Lit c.m.gate1q_ns)));
      ForRange (binder, Lit 0, count, Lit c.m.gate1q_ns, h)
  (* Prepare the declared CSS logical Y+ exactly by a Clifford encoder, then
     extract/decode the block's checks. Single-site SH followed by projection
     is not a generic encoded-state preparation. *)
  | Qec_ast.PrepState (Qec_ast.PSYPlus, Qec_ast.PFresh b) ->
      let base = declared_allocation_base c Qec_ast.ALogical b in
      if fold (port_width "logical measurement" b) <> Lit 1 then
        refuse "prepare |Y+> requires exactly one declared encoded block";
      let rounds = Code.rounds c.code in
      let base = fold base in
      let at q = { sreg = RAncPatch; sidx = add_normalized base (Lit q); shi = None; spauli = None } in
      (* Scratch: the encoder, its ASAP layers and their verification are pure functions of
         the code, so they are computed once per code (was ~30-70 s per `prepare` on LP24). *)
      let gates, verified_layers = match Hashtbl.find_opt y_plus_cache (y_plus_key c.code) with
        | Some entry -> entry
        | None ->
            let gates = try Css_prep.y_plus c.code with Invalid_argument e -> refuse "%s" e in
            let entry = (gates, lazy (
              let layers = Css_prep.asap_layers c.code gates in
              (match Css_prep.verify_y_plus c.code (List.concat layers) with
               | Ok () -> () | Error e -> refuse "layered |Y+> encoder failed validation: %s" e);
              layers)) in
            Hashtbl.replace y_plus_cache (y_plus_key c.code) entry; entry in
      if flag "FORMALRV_SHARED_ENCODER" && Hashtbl.mem g_span y_plus_encoder_name then
        fst (relative_clock c (fun () ->
          let span = Hashtbl.find g_span y_plus_encoder_name in
          let call = Call (y_plus_encoder_name, [ base; Lit 0; Lit 0 ], tick_idx c span) in
          seq_all [ call; maintain_block c RAncPatch base (Lit rounds) ]))
      else
      fst (relative_clock c (fun () ->
      (* FORMALRV_LOCAL_ENCODER=1: the encoder acts inside one block, so, as for
         local checks, its CNOTs take no route; its re-verified ASAP layers each
         run at one instant on disjoint qubits. *)
      let encoder = if flag "FORMALRV_LOCAL_ENCODER" then begin
        let layers = Lazy.force verified_layers in
        List.concat (map_ordered (fun layer ->
          let t0 = c.t in
          let two = List.exists (function Css_prep.Cnot _ -> true | _ -> false) layer in
          let ops = List.map (function
            | Css_prep.H q -> Op (mk (Gate1q "H") ~at:t0 ~sites:[ at q ])
            | Css_prep.S q -> Op (mk (Gate1q "S") ~at:t0 ~sites:[ at q ])
            | Css_prep.Sdg q -> Op (mk (Gate1q "Sdg") ~at:t0 ~sites:[ at q ])
            | Css_prep.X q -> Op (mk (Gate1q "X") ~at:t0 ~sites:[ at q ])
            | Css_prep.Cnot (q, r) -> Op (mk (Gate2q "CNOT") ~at:t0 ~sites:[ at q; at r ])) layer in
          c.t <- fold (Add (t0, Lit (if two then max c.m.gate1q_ns c.m.gate2q_ns else c.m.gate1q_ns)));
          ops) layers)
      end else map_ordered (function
        | Css_prep.H q -> Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.S q -> Op (mk (Gate1q "S") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.Sdg q -> Op (mk (Gate1q "Sdg") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.X q -> Op (mk (Gate1q "X") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.Cnot (q, r) ->
            let sites = [ at q; at r ] in
            (* The encoder's controlled gates need the same completed, named
               routing service as extraction and merge gates. *)
            seq_all (routed_ladder c ["CNOT",sites])) gates in
      let grow = maintain_block c RAncPatch base (Lit rounds) in
      seq_all (encoder @ [grow])))
  (* Encoded |0> on a freshly allocated CSS block: its physical qubits start in
     |0>, so every positive Z-type check and logical Z read +1; `rounds` rounds
     of the block's checks project the X-type checks. *)
  | Qec_ast.PrepState (Qec_ast.PSZero, Qec_ast.PFresh b) ->
      let base = declared_allocation_base c Qec_ast.ALogical b in
      if fold (port_width "logical measurement" b) <> Lit 1 then
        refuse "prepare |0> requires exactly one declared encoded block";
      let z_rows = List.filter (fun h -> Code.uniform_kind h = Some Code.PZ) c.code.Code.stabs in
      if not (Code.is_css c.code) || List.exists (fun (h : Code.oper) -> h.negative) z_rows then
        refuse "|0> on fresh qubits needs a CSS code with positive Z-type checks";
      (match c.code.Code.log_z with
       | op :: _ when Code.uniform_kind op = Some Code.PZ && not op.Code.negative -> ()
       | _ -> refuse "|0> on fresh qubits needs a positive Z-type logical Z0 representative");
      let base = fold base in
      fst (relative_clock c (fun () -> maintain_block c RAncPatch base (Lit (Code.rounds c.code))))
  (* Encoded |+> on a freshly allocated CSS block: one transversal H layer on
     its |0> qubits, then `rounds` rounds of the block's checks.  Every
     positive X-type check and logical X reads +1 after the layer; the rounds
     project the Z-type checks.  FORMALRV_PLUS_NO_ROUNDS=1 omits the rounds and
     leaves that projection to the consuming surgery (sensitivity runs only). *)
  | Qec_ast.PrepState (Qec_ast.PSPlus, Qec_ast.PFresh b) ->
      let base = declared_allocation_base c Qec_ast.ALogical b in
      if fold (port_width "logical measurement" b) <> Lit 1 then
        refuse "prepare |+> requires exactly one declared encoded block";
      let x_rows = List.filter (fun h -> Code.uniform_kind h = Some Code.PX) c.code.Code.stabs in
      if not (Code.is_css c.code) || List.exists (fun (h : Code.oper) -> h.negative) x_rows then
        refuse "transversal |+> needs a CSS code with positive X-type checks";
      (match c.code.Code.log_x with
       | op :: _ when Code.uniform_kind op = Some Code.PX && not op.Code.negative -> ()
       | _ -> refuse "transversal |+> needs a positive X-type logical X0 representative");
      let base = fold base in
      let rounds = if flag "FORMALRV_PLUS_NO_ROUNDS" || !plus_fold then 0 else Code.rounds c.code in
      fst (relative_clock c (fun () ->
        let t0 = c.t in
        let binder = local_binder c "rv_lplus" [base;t0] in
        let site = { sreg = RAncPatch; sidx = Add (base, Var binder); shi = None; spauli = None } in
        let h = Op (mk (Gate1q "H") ~at:t0 ~sites:[ site ]) in
        c.t <- fold (Add (t0, Lit c.m.gate1q_ns));
        let layer = ForRange (binder, Lit 0, Lit c.code.Code.n, Lit 0, h) in
        let grow = maintain_block c RAncPatch base (Lit rounds) in
        seq_all [ layer; grow ]))
  (* [!] no `.qec` release arm.  `release_ancilla` is a system-layer instruction only
     (owner, 2026-09-04) — the `.qec` has no such statement, and R2 derives the release
     from the magic injection it is already lowering.  See the `Magic` arm. *)
  (* R2.2 — it was `Skip`, so `peak_qubits` never came down.  A patch that is
     retired must say so at the system layer: the OS reclaims its cells, and a
     listing whose allocations are never matched reports a monotone qubit demand
     that no schedule can ever satisfy. *)
  (* No `free_patch`.  All qubits are VIRTUAL and SSA: nothing is returned to a
     pool, so retiring one is not an operation the machine performs.  The
     liveness count still moves, because the idle-extraction pass needs it. *)
  (* R2.3 — B4a: a route precedes the joint operation it licenses. *)
  | Qec_ast.Request _ ->
      refuse "legacy QEC region request has no physical operand binding; use explicit canonical surgery resources"
  (* The canonical merge uses exactly the prepared ancilla and check bands
     named in its descriptor; singleton products use the same instrument. *)
  (* A merge over a parametric family: one joint check over the fixed factors
     and every member (merged rounds and route-once do not apply to it). *)
  | Qec_ast.MergeOp (_, Some { Qec_ast.mfan = Some _; _ }) when c.families <> None ->
      refuse "a merge over a parametric family is not lowered for mapped families"
  | Qec_ast.MergeOp (tgt, Some ({ Qec_ast.mfan = Some fam; _ } as m)) ->
      let merge = merge_circuit ~resources:m ~fan:fam c tgt in
      open_fan := Some fam;
      merge
  | Qec_ast.MergeOp (tgt, Some m) when flag "FORMALRV_MERGED_ROUND" ->
      pending_merge := Some (tgt, m);
      Skip
  | Qec_ast.MergeOp (tgt, Some m) ->
      let out = merge_circuit ~resources:m c (representative_target c tgt) in
      if flag "FORMALRV_REPRESENTATIVE_LOGICAL" then c.last_tgt <- Some tgt;
      out
  | Qec_ast.MergeOp (_, None) ->
      refuse "merge requires an explicit canonical-product descriptor and declared ancilla/check bands"

  (* R2.11 — the corridor spans the union of both branches' patches, since the
     outcome is unknown when the request is issued.  Over-approximates space and
     never under-approximates it. *)
  (* The corridor spans the union of both branches' patches, since the outcome is
     unknown when the seam is opened.  Over-approximates, never under. *)
  | Qec_ast.CondMerge _ ->
      refuse "legacy condmerge has no explicit resource descriptor; use a guarded canonical surgery block"
  | Qec_ast.MergeBatch (tgts, Some m) when flag "FORMALRV_MERGED_ROUND" ->
      pending_batch := Some (tgts, m);
      Skip
  | Qec_ast.MergeBatch (tgts, Some m) -> batch_circuit c tgts m
  | Qec_ast.MergeBatch (_, None) ->
      refuse "legacy mergebatch has no explicit measurement, extraction or ancilla descriptor; use individually described canonical surgery blocks"
  (* Extract each distinct addressed parent block's checks. The explicit
     `using ancilla[...]` band contains one fresh check qubit per round/check;
     prefix sums compact symbolic block aliases without duplicating the code. *)
  (* Scratch (FORMALRV_MERGED_ROUND=1): the held-back merge and this, its own
     extraction, as one loop of merged-region rounds; idle blocks are then
     maintained as before. *)
  | Qec_ast.Extract (rounds, site) when !pending_batch <> None ->
      let tgts, m = Option.get !pending_batch in
      pending_batch := None;
      (match (if flag "FORMALRV_MERGE_IDLE" then all_block_cells c rounds else None) with
      | Some (cell, span, decodes) ->
          let merge = batch_circuit ~round_cells:(fun () -> (cell, span)) c tgts m in
          let rounds_end = c.t in
          replaced_decode := Option.map (fun (st : Qec_ast.extract_site) -> st.Qec_ast.edst) site;
          let decode, decode_span = relative_clock c decodes in
          decode_window := Some (rounds_end, decode_span);
          mk_seq merge decode
      | None ->
          let excluded = ref [] in
          let merge = batch_circuit c tgts m ~round_cells:(fun () ->
            let cell, span, parents = extraction_cells c rounds site in
            excluded := parents;
            (cell, span)) in
          let rounds_end = c.t in
          Option.iter (fun (span, _) -> note_extract_producer site span; note_merge_parents_decoded ()) !last_merge;
          let idle, idle_span = relative_clock c (fun () -> idle_addressed c rounds !excluded) in
          if flag "FORMALRV_MERGE_DECODE" then decode_window := Some (rounds_end, idle_span);
          mk_seq merge idle)
  | Qec_ast.Extract (rounds, site) when !pending_merge <> None ->
      let tgt, m = Option.get !pending_merge in
      pending_merge := None;
      if fold rounds <> Lit (Qec_families.rounds (code_for c) tgt) then
        let merge = merge_circuit ~resources:m c (representative_target c tgt) in
        if flag "FORMALRV_REPRESENTATIVE_LOGICAL" then c.last_tgt <- Some tgt;
        mk_seq merge (lower_stmt_unprofiled c s)
      else if Sys_ast.background_maintenance () then begin
        (* The parents' own round follows the joint check inside each merged
           round; the background service performs it, so only its time stays. *)
        let merge = merge_circuit ~resources:m c tgt
          ~round_cells:(fun () -> ((fun _ _ -> Skip), background_round_span c)) in
        decode_window := Some (c.t, Lit 0);
        merge
      end
      else (match (if flag "FORMALRV_MERGE_IDLE" then all_block_cells c rounds else None) with
      | Some (cell, span, decodes) ->
          (* Every block, parents included, runs its round in every round of the
             merge; the per-block decodes start when the rounds end and replace
             the merge's authored syndrome decode. *)
          let merge = merge_circuit ~resources:m c (representative_target c tgt)
              ~pipeline:(flag "FORMALRV_PIPELINE_IDLE")
              ~round_cells:(fun () -> (cell, span)) in
          if flag "FORMALRV_REPRESENTATIVE_LOGICAL" then c.last_tgt <- Some tgt;
          let rounds_end = c.t in
          replaced_decode := Option.map (fun (st : Qec_ast.extract_site) -> st.Qec_ast.edst) site;
          let decode, decode_span = relative_clock c decodes in
          decode_window := Some (rounds_end, decode_span);
          mk_seq merge decode
      | None -> begin
        let excluded = ref [] in
        let merge = merge_circuit ~resources:m c (representative_target c tgt) ~round_cells:(fun () ->
          let cell, span, parents = extraction_cells c rounds site in
          excluded := parents;
          (cell, span)) in
        if flag "FORMALRV_REPRESENTATIVE_LOGICAL" then c.last_tgt <- Some tgt;
        let rounds_end = c.t in
        Option.iter (fun (span, _) -> note_extract_producer site span; note_merge_parents_decoded ()) !last_merge;
        let idle, idle_span = relative_clock c (fun () -> idle_addressed c rounds !excluded) in
        if flag "FORMALRV_MERGE_DECODE" then decode_window := Some (rounds_end, idle_span);
        mk_seq merge idle
      end)
  | Qec_ast.Extract (rounds, site) when c.families<>None -> extract_families c rounds site
  | Qec_ast.Extract (rounds, site) ->
      let plan = match Qec_extraction_targets.resolve ~data_family:c.data_family
          ~last_name:c.last_name ~last_parents:c.last_tgt site with
        | Ok plan -> plan | Error message -> refuse "%s" message in
      let parents = Qec_extraction_targets.targets plan in
      let cbase = match site with Some st -> st.Qec_ast.edst.Qec_ast.lo | None -> Lit 0 in
      let per_round = Code.check_count c.code in
      let slots, parent_count = Qec_extraction_targets.slots plan in
      let required=fold(Mul(parent_count,Mul(rounds,Lit per_round))) in
      (match site with
       | Some st ->
           let exact label (band : Qec_ast.band) =
             if not(allocation_count_equal (port_width "extraction" band) required) then
               refuse "extraction %s must name exactly %s entries for the distinct parents and rounds"
                 label (pp required) in
           exact "syndrome band" st.edst;
           Option.iter (exact "workspace band") st.eanc
       | None -> ());
      (* One extraction per operand, against that operand's own register.  The
         open merge's factor list says where each block actually is; `p * n` from a
         single data base is right only when every operand is a data block. *)
      let declared_abase = match site with
        | Some st -> Option.map (fun (b : Qec_ast.band) ->
            (* `extract ... using ancilla[...]` declares this workspace. Its
               individual qubits are requested by the extraction gadget. *)
            let actual = fold (port_width "extraction workspace" b) in
            let base = fresh_pa c actual in
            bind_physical c b base;
            base) st.Qec_ast.eanc
        | None -> None in
      let operand (f : Qec_ast.lfactor) =
        if String.equal f.Qec_ast.lfam "LogicalAncilla" then
          let base = logical_patch c f.Qec_ast.patch in
          (lanc_extraction_gadget_name, base)
        else (extraction_gadget_name, factor_base c f) in
      (* [!] the extract loop's period is the callee's own `gspan`.  One trip is
         exactly one `call surfaceRound(...)`, and `extraction_gadget` is a pure
         function of the code - so the span is recomputable here and needs no
         table threaded out of the gadget fold (which runs later anyway). *)
      (* `~m:c.m`, not the default.  This recomputes the extraction gadget to read
         its span, and it did so WITHOUT the machine - so on any machine whose
         latencies differ from `default_machine` the loop's declared period was a
         span for a DIFFERENT machine than the gadget the loop calls.  The two are
         the same object; they must be built from the same latencies. *)
      let ext_span (nm : string) : idx =
        match Hashtbl.find_opt g_span nm with
        | Some span -> span
        | None -> let g =
          if String.equal nm lanc_extraction_gadget_name then
            extraction_gadget ~dreg:RAncPatch ~name:lanc_extraction_gadget_name ~m:c.m
              ?routing_bandwidth:c.routing_bandwidth c.code
          else extraction_gadget ~dreg:RData ~name:extraction_gadget_name ~m:c.m
            ?routing_bandwidth:c.routing_bandwidth c.code
        in
          g.gspan
      in
      (* [!!!] the extraction loop is placed at the clock, and it advances it.  This
         loop is constructed here rather than through the `Qec_ast.ForRange` arm, so
         it inherited neither that arm's placement nor its advance: every extraction
         in the corpus was emitted with its call at `@0 ns` - an absolute time, in a
         body whose other statements are absolute - and left the caller's clock
         exactly where it found it.
         Distinct sites alone do not license concurrency: they still share the
         machine's gate, decoder and bandwidth capacities. The baseline schedule
         serializes distinct parents. A later verified scheduler may overlap them
         after checking all machine capacities. *)
      let at = c.t in
      let ext_span_max : idx =
        let cand =
          [ ext_span extraction_gadget_name; ext_span lanc_extraction_gadget_name ]
        in
        List.fold_left
          (fun acc x ->
            match (fold acc, fold x) with
            | Lit a, Lit b -> Lit (max a b)
            | _ ->
                refuse
                  "extraction gadget span `%s` is not a literal, so the two register                    variants cannot be compared and the extraction's duration is unknown"
                  (pp x))
          (Lit 0) cand
      in
      let one (gname, dbase) first prefix =
        let slice = fold (Mul (rounds, Mul (prefix, Lit per_round))) in
        let abase = match declared_abase with
          | Some b -> fold (Add (b, slice))
          | None -> fresh_pa c (fold (Mul (rounds, Lit per_round))) in
        let rv = local_binder c "rv_r" [rounds;dbase;abase;cbase;slice;at;prefix] in
        let body = ForRange
          ( rv, Lit 0, rounds, ext_span gname
          , Call (gname,
              [ dbase
              ; Add (abase, Mul (Var rv, Lit per_round))
              ; Add (Add (cbase, slice), Mul (Var rv, Lit per_round)) ],
              fold (if flag "FORMALRV_CONCURRENT_EXTRACT" then at
                else Add (at, Mul (prefix, Mul (rounds, ext_span_max)))))) in
        match fold first with
        | Lit 0 -> Skip
        | Lit 1 -> body
        | _ -> ForRange (wrapper_binder c "rv_distinct_block" [first;rounds] body, Lit 0, first,
                  Mul (rounds, ext_span gname), body)
      in
      let extracted = seq_all (map_ordered
        (fun (f, first, prefix) -> one (operand f) first prefix) slots) in
      (* With FORMALRV_CONCURRENT_EXTRACT=1 every distinct parent's rounds start at
         [at]: parents are distinct blocks with disjoint check and record slices,
         and the VM still charges their combined gate/decoder/bandwidth demand. *)
      c.t <- fold (Add (at, Mul ((if flag "FORMALRV_CONCURRENT_EXTRACT"
          then fold (Sub (Lit 1, Sub (Lit 1, parent_count))) else parent_count),
        Mul (rounds, ext_span_max))));
      note_extract_producer site (Mul ((if flag "FORMALRV_CONCURRENT_EXTRACT"
          then fold (Sub (Lit 1, Sub (Lit 1, parent_count))) else parent_count),
        Mul (rounds, ext_span_max)));
      (* Aliased factors name only one maintained parent. Excluding the source's
         syntactic operand count would silently omit idle maintenance on another
         live block. Use the very same distinct-parent count as the extraction. *)
      let excluded = List.map (fun f ->
            if f.Qec_ast.lfam = "LogicalAncilla" then
              RAncPatch, logical_patch c f.Qec_ast.patch
            else RData, factor_base c f) parents in
      if flag "FORMALRV_CONCURRENT_EXTRACT" && flag "FORMALRV_CONCURRENT_IDLE" then begin
        (* Idle blocks exclude every parent, so their maintenance runs alongside
           the parents' extraction from the same origin. *)
        let after = c.t in
        c.t <- at;
        let idle = idle_addressed c rounds excluded in
        c.t <- fold (Add (after, Sub (c.t, after)));
        mk_seq extracted idle
      end else
      mk_seq extracted (idle_addressed c rounds excluded)
  (* R2.5 — B3b.  The seam closes and the parity fixup goes into the frame.
     The fixup is not optional and it is not a GATE: a lattice-surgery split
       leaves a Pauli correction determined by the seam's measured parity, and a
       listing that drops it is off by that Pauli on every subsequent operation. *)
  (* R2.b - A logical measurement is transversal.                   [owner 4b]

     `measure Z[Q[p][0]] -> c[b]` becomes a single-qubit measurement on EVERY
     data qubit of the logical representative's support, in the basis the Pauli
     kind names; the logical outcome is the XOR of those bits, corrected by the
     decoder (which is why a `decode` follows it in the source).

     The support and the basis both come from the declared code - log_z / log_x -
     so a user-supplied family measures its logicals, not the surface patch's.
     That is the whole content of "with respect to the Code type".

     A Y logical is refused, not measured in Z.  On a CSS code Y = X*Z up to
     phase and has no single-basis transversal reading; picking Z silently would
     return a different operator's outcome with no error anywhere. *)
  (* Scratch record parity: one classical instruction writing one record bit.
     The family band is renamed to a fresh binder; `reads` is its hull (bounds
     only) and `bits` the number of record bits actually read. *)
  | Qec_ast.ParityRec (v, n, mask, sels, dst) ->
      if sels = [] then refuse "a record parity needs at least one selector";
      let bands = List.map (fun sel -> match sel_bands c [ sel ] with
        | [ b ] -> b | _ -> refuse "each record-parity term reads exactly one selector family") sels in
      reserve_record_ends c [ dst.Qec_ast.hi ];
      let fresh = local_binder c "rv_parity"
        ([n; mask; c.t] @ List.concat_map (fun (b : rec_band) -> [b.rbase; b.rlen]) bands) in
      let rename e = fold (subst_idx [ v, Var fresh ] e) in
      let bands = List.map (fun (b : rec_band) -> { b with rbase = rename b.rbase; rlen = rename b.rlen }) bands in
      let mask = rename mask in
      let last = fold (Sub (n, Lit 1)) in
      (* One read hull and one width per conjunct; the op reads them all. *)
      let hull (band : rec_band) =
        let lo = match Gexpr.extremes ~v:fresh ~lo:(Lit 0) ~hi:n band.rbase with
          | Some (l, _) -> l | None -> fold (subst_idx [ fresh, Lit 0 ] band.rbase) in
        let hi = match Gexpr.extremes ~v:fresh ~lo:(Lit 0) ~hi:n (Add (band.rbase, band.rlen)) with
          | Some (_, h) -> h | None -> fold (subst_idx [ fresh, last ] (Add (band.rbase, band.rlen))) in
        { rreg = band.rreg; rbase = lo; rlen = fold (Sub (hi, lo)) } in
      let width (band : rec_band) = match Gexpr.extremes ~v:fresh ~lo:(Lit 0) ~hi:n band.rlen with
        | Some (_, w) -> w | None -> band.rlen in
      let bits = List.fold_left (fun acc b -> fold (Add (acc, Mul (n, width b)))) (Lit 0) bands in
      let writes = [ { rreg = CRec; rbase = dst.Qec_ast.lo; rlen = Lit 1 } ] in
      (* Scratch (FORMALRV_EXACT_PARITY): with a small literal term count, the
         bands each term reads (its mask not 0), merged where they meet, and
         their exact bit count.  The hull of a term family whose bounds go
         through truncated subtraction can span the whole frame. *)
      let exact = if not (flag "FORMALRV_EXACT_PARITY") then None else
        match fold_pr n with
        | Lit k when k >= 1 && k <= 64 -> (try
            let terms = List.concat (List.init k (fun i ->
              let at e = fold_pr (subst_idx [ fresh, Lit i ] e) in
              if at mask = Lit 0 then [] else
              (* Only subtraction-free bands: a linear form reads truncated
                 subtraction as subtraction, which is exact only when nothing
                 truncates; anything else keeps the hull. *)
              let rec sub_free = function
                | Sub _ -> false
                | Add (x, y) | Mul (x, y) -> sub_free x && sub_free y
                | Lit _ | Var _ -> true
                | _ -> false in
              List.filter_map (fun (b : rec_band) ->
                if not (sub_free (at b.rbase) && sub_free (at b.rlen)) then raise Exit;
                match port_linear (at b.rbase), at b.rlen with
                | _, Lit 0 -> None
                | Some (ts, c0), Lit w when w > 0 -> Some (b.rreg, ts, c0, c0 + w)
                | _ ->
                    if flag "FORMALRV_EXACT_PARITY_LOG" then
                      Printf.eprintf "EXACTPARITY %s: term %d band %s len %s is not linear\n%!"
                        !current_gadget i (pp (at b.rbase)) (pp (at b.rlen));
                    raise Exit) bands)) in
            let total = List.fold_left (fun a (_, _, lo, hi) -> a + hi - lo) 0 terms in
            let sorted = List.sort compare terms in
            let merged = List.fold_left (fun acc (r, ts, lo, hi) -> match acc with
              | (r2, ts2, lo2, hi2) :: rest when r2 = r && ts2 = ts && lo <= hi2 -> (r, ts, lo2, max hi hi2) :: rest
              | _ -> (r, ts, lo, hi) :: acc) [] sorted in
            let expr (ts, c0) = List.fold_left (fun e (v, a) -> fold (Add (e, Mul (Lit a, Var v)))) (Lit c0) ts in
            if terms = [] then None else
            Some (List.rev_map (fun (r, ts, lo, hi) -> { rreg = r; rbase = expr (ts, lo); rlen = Lit (hi - lo) }) merged,
                  Lit total)
          with Exit -> None)
        | _ -> None in
      let reads, bits = match exact with
        | Some (reads, bits) -> reads, bits
        | None -> List.map hull bands, bits in
      Op (mk (ParityRecord (fresh, n, mask, bands, bits)) ~at:(tick c (frame_hold_ns c.m))
            ~reads ~writes)
  (* A preparation on an existing logical qubit (owner-approved, 2026-09-27; a
     reset when it follows a destructive read): the +1 eigenstate of logical Z
     (|0>) or X (|+>) on a data block.  Every physical qubit is measured in that
     basis and a Pauli frame (X for Z, Z for X) reads its own outcome, leaving
     each qubit the +1 eigenstate of the letter; the block's own rounds of checks
     then re-encode it, as the destructive data readout does.  Data blocks of a
     k = 1 CSS code only. *)
  | Qec_ast.PrepState (_, Qec_ast.PLogical _) when c.families<>None ->
      refuse "mapped preparation of an existing logical qubit is not implemented"
  | Qec_ast.PrepState (state, Qec_ast.PLogical f) ->
      if c.code.Code.k <> 1 || fold f.Qec_ast.logical <> Lit 0 then
        refuse "preparing an existing logical qubit is supported only at logical 0 of a k=1 code";
      if String.equal f.Qec_ast.lfam "LogicalAncilla" then
        refuse "preparing an existing block addresses a data block; prepare a fresh logical ancilla instead";
      if not (Code.is_css c.code) then refuse "preparing an existing logical qubit needs a CSS code";
      let basis, axis = match state with
        | Qec_ast.PSZero -> BZ, PaX
        | Qec_ast.PSPlus -> BX, PaZ
        | Qec_ast.PSYPlus -> refuse "|Y+> on an existing block has no single-basis physical preparation; prepare a fresh logical ancilla" in
      let dbase = factor_base c f in
      let n = c.code.Code.n in
      let bits = fresh_bits ~reg:CScratch c (Lit n) in
      fst (relative_clock c (fun () ->
        let t0 = c.t in
        let binder = local_binder c "rv_reset" [dbase;t0] in
        let site = { sreg = RData; sidx = Add (dbase, Var binder); shi = None; spauli = None } in
        let bit = { bits with rbase = fold (Add (bits.rbase, Var binder)); rlen = Lit 1 } in
        let tf = fold (Add (t0, Lit c.m.measure_ns)) in
        let ms = Op (mk (Measure basis) ~at:t0 ~sites:[ site ] ~writes:[ bit ]) in
        let fr = Op (mk PauliFrameUpdate ~at:tf ~reads:[ bit ]
          ~sites:[ { site with spauli = Some axis } ]) in
        c.t <- fold (Add (tf, Lit (frame_hold_ns c.m)));
        let layer = ForRange (binder, Lit 0, Lit n, Lit 0, seq_all [ ms; fr ]) in
        let grow = maintain_block c RData dbase (Lit (Code.rounds c.code)) in
        seq_all [ layer; grow ]))
  | Qec_ast.MeasLogical _ when c.families<>None ->
      refuse "mapped destructive readout is not implemented; use nondestructive PPM lowering"
  (* Record parity: one classical instruction writing one record bit.  The
     family band is renamed to a fresh binder; `reads` is its hull (bounds only)
     and `bits` the number of record bits actually read. *)
  (* A source record store is a one-trip record parity: the cell receives the
     parity of the measured band. It overwrites the cell, so it reserves no
     record end and is exempt from record SSA. *)
  | Qec_ast.StoreSrc (r, i, sel) ->
      let band = match sel_bands c [ sel ] with
        | [ { rreg = CSrc _; _ } ] -> refuse "a source record store reads a measured band, not the source register"
        | [ b ] -> b | _ -> refuse "a source record store reads exactly one selector family" in
      let fresh = local_binder c "rv_parity" [band.rbase; band.rlen; i; c.t] in
      let writes = [ { rreg = CSrc r; rbase = i; rlen = Lit 1 } ] in
      Op (mk (ParityRecord (fresh, Lit 1, Lit 1, [ band ], band.rlen)) ~at:(tick c (frame_hold_ns c.m))
            ~reads:[ band ] ~writes)
  | Qec_ast.MeasLogical (f, bit) ->
      if (c.code.Code.k <> 1 && not (Sys.getenv_opt "FORMALRV_PORT_READ_ANY_K" = Some "1" && String.equal f.Qec_ast.lfam "LogicalAncilla"))
         || fold f.Qec_ast.logical <> Lit 0 then
        refuse "destructive MeasLogical is supported only at logical 0 of a k=1 code; use canonical-product surgery for nondestructive logical measurements";
      let row =
        match f.Qec_ast.lkind, Code.logical_row c.code (kind_of f.Qec_ast.lkind) 0 with
        | Qppm_ast.Y, _ ->
            refuse
              "a Y logical has no transversal single-basis measurement on a CSS                code (Y = X*Z up to phase).  Measuring it in Z would return a                different operator's outcome with no error anywhere."
        | _, Some r -> r
        | _, None -> refuse "code `%s` declares no representative for logical 0" c.code.Code.name
      in
      (* A transversal readout reads one letter per site and no sign.  A mixed
         or negative representative (a general code's) has no such reading; it
         is refused by name — canonical-product surgery measures it instead. *)
      let basis =
        match Code.uniform_kind row, row.Code.negative with
        | Some Code.PZ, false -> BZ
        | Some Code.PX, false -> BX
        | _ ->
            refuse
              "a destructive transversal readout needs a positive uniform X or Z \
               representative; code `%s` declares %s.  Use canonical-product surgery \
               for a nondestructive logical measurement of a general row."
              c.code.Code.name (Code.oper_pretty row)
      in
      let supp = Code.support row in
      (* The same family test as `merge_circuit`, and the same defect without it.
         `measure X ancilla[0]` - the source line that reads a port out after a
         T-teleport - mapped the ancilla patch through `data_base` and emitted
         `measure basis=X data[54]`, addressing VM-provided qubits in the program's
         own data register.  One rule over from the merge, identical cause. *)
      let anc_port =
        if String.equal f.Qec_ast.lfam "LogicalAncilla" then
          Some (logical_patch c f.Qec_ast.patch)
        else None
      in
      let dbase = factor_base c f in
      let transversal = flag "FORMALRV_TRANSVERSAL_READ" in
      let t0 = c.t in
      let ms =
        (* Ordered: these stamp times, so left-to-right must be forced.
           `List.mapi` gives no such guarantee. *)
        map_ordered
          (fun (i, q) ->
            let site =
              match anc_port with
              | Some b -> { sreg = RSurg; sidx = fold (Add (b, Lit q)); shi = None; spauli = None }
              | None -> { sreg = RData; sidx = Add (dbase, Lit q); shi = None; spauli = None }
            in
            Op
              (mk (Measure basis) ~at:(if transversal then t0 else tick c c.m.measure_ns) ~sites:[ site ]
                 ~writes:[ { rreg = CRec; rbase = Add (bit.Qec_ast.lo, Lit i); rlen = Lit 1 } ]
                 (* A data qubit read just before its block's reset stays live:
                    the reset measures and re-encodes it. *)
                 ~consumes:(if !suppress_reencode && anc_port = None then [] else [ site ])))
          (List.mapi (fun i q -> (i, q)) supp)
      in
      if transversal then c.t <- fold (Add (t0, Lit c.m.measure_ns));
      note_stream_producer (source_band CRec bit) Readout;
      (match anc_port with
       | None -> ()
       | Some base ->
           c.live <- max 0 (c.live - 1);
           c.maintained_ranges <- List.map (fun (first,count,retired) ->
             first,count,base::retired) c.maintained_ranges;
           c.maintained_blocks <- List.filter_map (fun (other, live) ->
             let live = fold (Mul (live, Sub (Lit 1, Qec_ast.idx_equal base other))) in
             if live = Lit 0 then None else Some (other, live)) c.maintained_blocks);
      (* **A data block is re-encoded after the read; an ancilla port is not.**
                                                                 [2026-09-04]

     The transversal read alone leaves no encoded state, and the source asks
       for one.  `primer.prog`'s `mz` measures a data qubit and conditionally
       X's it; its postcondition is `|0>` on a reusable data qubit, and `.qppm`
       and `.qec` both keep that.  The listing measured physical Z on the three
       qubits of the logical-Z representative, decoded their parity, and applied
       an X frame — and then stopped.  Individual physical measurements destroy
       the X stabilisers: an independent nine-qubit calculation from the DECLARED
       code's own projectors gives fidelity 1/4 with encoded `|0_L>` and
       `<X1X2> = 0` where the code requires `+1`.  A destructive readout is a
       correct terminal operation and it is not a reset.

     The repair is projection, and it is a function of the declared code.  The
       measured qubits are left in computational-basis states and the logical Z
       value is the parity this read just wrote — which the source's own
       conditional X already corrects to zero.  Running `rounds` rounds of THIS
       code's checks over the whole block re-projects it into the code space, and
       the decode makes the outcome usable.  Same machinery the `PrepState` arm
       uses for `|Y+>`; no factory, no new syntax.

     Only for a data block.  A `LogicalAncilla` port genuinely is consumed — it
       holds one injected state, the gadget reads it out, and nothing addresses it
       again — so re-encoding it would invent a resource nobody asked for.  2702
       of the corpus's logical reads are ports; 21 are data.
     `c.live` is left alone, deliberately.  It is register-BLIND (the `Alloc`
       arm increments it for a physical corridor too), so making it track this
       distinction is a separate question with its own answer; getting it wrong
       here would move `peak_qubits` and could refuse a listing against its
       declared machine.
     The re-encode's decode precedes the algorithm's own, because this arm ends
       before the source's `decode` statement is lowered.  Harmless — they read
       disjoint registers (`CSeam` here, `CRec` there) — but it is why the listing
       shows two decodes where the `.qec` shows one. *)
      let reenc =
        match anc_port with
        | Some _ -> []
        | None when !suppress_reencode -> []
        | None ->
            [maintain_block c RData dbase (Lit (Code.rounds c.code))]
      in
      seq_all (ms @ reenc)
  (* The canonical split measures Z on the added data ancilla. Since the two
     new checks multiply to P on the original data, no data Pauli correction is
     introduced. The source's conditional frame operations remain separate. *)
  | Qec_ast.Split site ->
      open_fan := None;
      (match Qec_split_binding.validate ~last_name:c.last_name
          ~last_parents:c.last_tgt site with
       | Ok () -> () | Error message -> refuse "%s" message);
      (match c.last_out with
       | None -> refuse "split requires an open merge in this allocation scope; an enclosing loop's seam cannot be relocated here"
       | Some outcome ->
           (* Direct lower/lower_stmt clients may not have seeded the file-wide
              cursor. The discarded result must never overwrite this merge's
              authored final parity pair, including in a loop sub-context. *)
           reserve_record_ends c [Add (outcome.rbase, outcome.rlen)];
           c.last_out <- None;
           c.last_tgt <- None;
           c.last_name <- None;
           (* Measure the +X-prepared surgery qubit in Z and discard it.
              The data operator P and its recorded parity remain unchanged. *)
           (match c.last_sa with
            | None -> refuse "split has an outcome but no live surgery ancilla; refusing to omit its measurement"
            | Some sa ->
                c.last_sa <- None;
                let sas = if !batch_sas <> [] then !batch_sas else [ sa ] in
                batch_sas := [];
                let at = tick c c.m.measure_ns in
                seq_all (map_ordered (fun sa ->
                  let scratch = fresh_bits ~reg:CScratch c (Lit 1) in
                  Op (mk (Measure BZ) ~at ~sites:[ sa ] ~writes:[ scratch ] ~consumes:[ sa ])) sas)))
  (* This legacy corridor delimiter carries no qubit identity. Routing occupies
     a timed window, so this delimiter has no physical operation. It is NOT an
     ancilla/factory release: release_at_last_use emits those explicitly with
     their bands after the final use. *)
  | Qec_ast.Release ->
      refuse "legacy QEC release has no named ownership boundary; system releases are derived from last use"
  (* Scratch (FORMALRV_MERGE_IDLE=1): the parents' records were decoded per
     block when the merge's rounds ended; this band was never written. *)
  | Qec_ast.Decode (_, Some (Qec_ast.CSyn, _)) when Sys_ast.background_maintenance () ->
      Skip
  | Qec_ast.Decode (_, Some (Qec_ast.CSyn, b)) when !replaced_decode = Some b ->
      replaced_decode := None;
      Skip
  (* R2.7 — B4c: it names the band its own extraction wrote. *)
  | Qec_ast.Decode (rounds, src) ->
      let flags=match c.pending_addressed with
        | None -> [] | Some(_,_,flags) -> flags in
      (* The register comes from the source — a logical measurement's decode
         reads `c`, a seam's reads `syndrome`. *)
      let ports =
        match src with
        | Some (rg, b) ->
            let r = match rg with Qec_ast.CSyn -> CSyn | Qec_ast.CRec -> CRec in
            (match Service_ports.record_range r ~lo:b.Qec_ast.lo ~hi:b.Qec_ast.hi with
             | Error message -> refuse "decode: %s" message
             | Ok ports -> Service_ports.append ports (Service_ports.records flags))
        | None -> refuse "decode requires an explicit input record port"
      in
      let reads=Service_ports.record_items ports in
      (* An empty authored batch has no records to decode. Preserve this fact
         symbolically: printing [lo,lo) as an inclusive singleton would invent
         a dependency, especially at a zero loop/round witness. *)
      let width = Service_ports.width ports in
      (* Scratch (FORMALRV_MERGE_DECODE=1): inside a decode window every decode
         starts when the merged rounds end; the clock moves to the latest of
         the window's floor and every decode's end. *)
      let window = !decode_window in
      (match window with Some (start, _) -> c.t <- start | None -> ());
      (* Explicit input transfer leaves the authored decode coupled. A legacy request
         that already fits retains its old latency; larger/symbolic inputs receive
         a parameterized transfer phase followed by the fixed compute latency. *)
      let stream, why = stream_input_for_reads reads in
      stream_log "authored" stream why;
      let decode, duration = coupled_decode ?stream c rounds ports in
      c.pending_addressed <- None;
      let present = fold (Sub (Lit 1, Sub (Lit 1, width))) in
      let at = c.t in
      c.t <- fold (Add (at, Mul (present, duration)));
      (match window with
       | Some (start, span) ->
           let span = clock_max span (fold (Mul (present, duration))) in
           c.t <- fold (Add (start, span));
           decode_window := Some (start, span)
       | None -> ());
      let decode = Op decode in
      (match width with
       | Lit 0 -> Skip
       | Lit n when n < 0 -> refuse "decoding has a reversed record band"
       | Lit _ -> decode
       | _ ->
           let inherited = rounds :: at :: List.concat_map
             (fun band -> [band.rbase;band.rlen]) reads in
           ForRange (local_binder c "rv_decode_present" inherited,
             Lit 0, present, duration, decode))
  (* Typed factory delivery: T occupies one declared code block; CCZ occupies
     three. The syscall prepares logical 0 of each output block in the requested
     joint state, with its resource assumptions supplied by the machine.
     Injection is implemented by the later PPM-derived merge/measurement/frame
     statements. This arm neither injects into data nor releases the output.
     A symbolic count remains a loop with one full output-block stride per draw. *)
  | Qec_ast.Magic (_, count, Some b)
      when (match !pending_alloc with
            | Some (Qec_ast.Alloc (Qec_ast.ALogical, b')) -> b' = b && fold count = Lit 1
            | _ -> false) ->
      let alloc = Option.get !pending_alloc in
      let lead = c.m.reset_ns + c.m.magic_state_latency_ns in
      (match fold c.t with
       | Lit need ->
           c.t <- Lit (max 0 (need - lead));
           let a = flush_alloc c in
           let m = lower_stmt_unprofiled c s in
           c.t <- Qec_ast.max_idx (Lit need) c.t;
           mk_seq a m
       | _ ->
           ignore alloc;
           let a = flush_alloc c in
           mk_seq a (lower_stmt_unprofiled c s))
  | Qec_ast.Magic (k, count, dst) ->
      let kind = match k with Qec_ast.MTState -> 0 | Qec_ast.MCczState -> 1
        | Qec_ast.MAutoCczState -> 2 in
      let per_state = match k with Qec_ast.MTState -> 1 | Qec_ast.MCczState -> 3
        | Qec_ast.MAutoCczState -> 9 in
      let output_qubits = checked_mul per_state c.code.Code.n in
      let tile = Lit output_qubits in
      let helper_base =
        match dst with
        | Some b ->
            let blocks=per_state in
            let required=fold(Mul(count,Lit blocks)) in
            if not(allocation_count_equal (port_width "magic destination" b) required) then
              refuse "magic destination must name exactly %s encoded blocks for the requested state count"
                (pp required);
            declared_allocation_base c Qec_ast.ALogical b
        | None ->
            refuse
              "a `magic` statement names no destination band, so there is no       logical patch to inject onto.  R1 emits `magic <k> -> ancilla[lo,hi)`       for every preparation; a `magic` without one is an artifact from       before the destination was threaded through, and injecting onto a       guessed patch is exactly the defect that change removed."
      in
      let one (base : idx) : prog =
        seq_ordered
          [ (fun () ->
              let contract = match k, !factory_ccz, c.factory with
                | Qec_ast.MCczState, Some contract, _ -> contract
                | Qec_ast.MAutoCczState, _, _ -> (match !factory_autoccz with
                    | Some contract -> contract
                    | None -> refuse "an AutoCCZ request needs `spec factory_autoccz` in the machine file")
                | _, _, Some contract -> contract
                | _, _, None -> refuse "request_magic requires an explicit spec factory workspace contract" in
              let ports=Service_ports.qubit_block RAncPatch ~base ~count:tile in
              let ports=match Factory_decl.admit_request ~ports
                  ~hold_ns:c.m.magic_state_latency_ns contract with
                | Ok ports -> ports | Error message -> refuse "%s" message in
              let wq = Lit (Factory_decl.workspace_qubits contract) in
              let wbase = fresh_pa c wq in
              (match magic_batch with
               | Some (p, l) ->
                   let k = match !par_trips with Some k -> k | None -> Lit 1 in
                   ignore (tick_idx c (fold (Div (Mul (Lit l, k), Lit p))))
               | None -> ());
              Op (mk (RequestMagic kind) ~at:(tick c c.m.magic_state_latency_ns)
                    ~work:(if wq = Lit 0 then [] else [ site_block RAncPatch wbase wq ])
                    ~sites:(Service_ports.qubit_items ports)))
          ]
      in
      (match fold count with
       | Lit 1 -> one helper_base
       | cnt ->
           let v = local_binder c "rv_m" [helper_base;cnt;c.t;c.pa_next] in
           let t0 = c.t in
           let pa0 = c.pa_next in
           let body, period = relative_clock c (fun () ->
             one (fold (Add (helper_base, Mul (Var v, tile))))) in
           let workspace_width = fold (Sub (c.pa_next, pa0)) in
           (* Each draw owns fresh virtual workspace identities. Only [work]
              shifts: the output already strides by the encoded state width. *)
           let body = match body with
             | Op o -> Op { o with work = List.map (fun w ->
                 let off = Mul (Var v, workspace_width) in
                 { w with sidx = fold (Add (w.sidx, off));
                   shi = Option.map (fun h -> fold (Add (h, off))) w.shi }) o.work }
             | _ -> assert false in
           c.pa_next <- fold (Add (pa0, Mul (cnt, workspace_width)));
           c.t <- fold (Add (t0, Mul (cnt, period)));
           ForRange (v, Lit 0, cnt, period, body))
  (* R2.9 — B6.  The frame arrives from the source.
     Before `QECStmt.frameUpd` existed these 2291 lines were manufactured by
       the emitter from data the `.qec` did not contain.  Now they are the image
       of the source's own frame statements. *)
  | Qec_ast.Frame tgt ->
      frame_circuit c [] tgt
  (* The rotation's resource is computed here, from the code.    [owner 6]
       magic  — the source's own count
       rounds — the declared distance, per injection
       bits   — magic x rounds x checkCount(code), the decoder load
     none of these is in the `.qppm`.  The source knows how many magic states
       its rotation needs; only this layer knows what one costs on THIS code. *)
  (* Destructured in the pattern: these are inline record fields, scoped to the
     constructor, so `r.Qec_ast.rrounds` does not resolve. *)
  (* The rotation is an opaque leaf, and its bits are declared, not placed.
     The source writes `with tSynth[k] magic states anc[0,A) c[0,C)` — bands in
     the rotation's own zero-based space, exactly as a callee declares its own.
     R1 keeps them verbatim and its `c:`/`ancilla:` totals do not count them; R2
     never drew the rotation's ancillas from `pa_next` either.  Its BITS were the
     one half it did place: `fresh_bits c (magic*rounds*cc)` took a band from the
     unit's syndrome cursor and a `decode_syndrome` read it.

     That placement was unsound twice, and un-groundable once.
       (1) Nothing WROTE the band — `ppm_rotate` carries no `writes`, so once the
           grounded walk reached a rotation every one of its decodes would have
           been read unwritten.  It never got that far, because
       (2) the width is a table read, `tSynth[k]`, that no witness in the corpus
           grounds; drawn from the shared cursor it poisoned every later band of
           the unit and the unit's `syndrome:` header with it, and
       (3) in the triangular `for 0 <= s < i` of every Shor `qftInv` the width
           `tSynth[i - s + 2]*24` mentions the binder, so the loop rule's uniform
           slots `base + s*W` were not even disjoint, and its advance `i*W`
           carried `s` (and then `i`) out of scope into the header —
           "parameter `s` has no witness value" on four of Shor's five walks.
     Σ_{s<i} tSynth[i-s+2] has no closed form in this index language, so there
     is no sound place for these bits in the caller's register.  The leaf now
     owns its decode: `bits=` on the op is the decoder load (owner 6 — the three
     numbers separately), the op's span covers injection AND decode, and the
     checker's NOTE says the count of rotations whose resource is declared and
     not placed.  Not a silent OK, not a weakened check: what was never
     checkable is now stated instead of mis-stated. *)
  (* **The rotation says which rotation it is.**                [2026-09-04]

     THE `_` in this pattern ate `rneg` AND `raxis`, and the instruction was
       built with no `~sites:` at all.  So `Shor`'s `qftInv` — whose `.qec`
       asks for `-pi/8 Z[base+s]`, `-pi/8 Z[base+i]` and `+pi/8 Z[base+s]Z[base+i]`
       — emitted three `ppm_rotate` lines identical but for their start time.  No
       interpreter can recover the unitary from that, and the loss does not depend
       on any convention about how the angle is normalised.  Same collapse in
       `DJ` and `CainXu2026`; 24 statements over 8 units.
     The sign is a FIELD; the operands are `sites`.  A `site` already carries its
       Pauli (`spauli`) and the listing already prints it for
       `pauli_frame_update` — so the axis needs no new syntax, only the same
       `factor_logical_sites` rule the seam uses, which spends each factor's own
       declared representative rather than the whole patch.
     The two declared synthesis spans are still not carried, and that is a
       deliberate limit rather than an oversight: they are identical across the
       three rotations of every group in the corpus, so they disambiguate nothing,
       and R2's own note ("PPM ROTATION RESOURCE IS DECLARED, NOT PLACED") already
       states that this layer does not place them.  Widening the opcode for them
       is a separate change with a separate argument. *)
  | Qec_ast.PpmRot _ when c.families<>None ->
      refuse "mapped opaque rotations need a code-specific synthesis contract; use explicit PPM gadgets"
  (* A synthesized rotation: a call of the word walk for its sign and axis shape, spanning its
     depth's word; its frames are fresh, as any call's. *)
  | Qec_ast.PpmRot r when Rotation_synthesis.enabled () ->
      if r.raxis = [] then Skip else begin
      List.iter (fun (f : Qec_ast.lfactor) ->
          if fold f.Qec_ast.logical <> Lit 0 then
            refuse "synthesized rotation about logical qubit %s of a block: its item gadgets act on logical 0"
              (pp f.Qec_ast.logical)) r.raxis;
      let name = synth_rotation r.rneg (List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind) r.raxis) in
      let sb = (fresh_bits c (Hashtbl.find syn_width name)).rbase in
      let b = fresh_pa c (Hashtbl.find pa_width name) in
      let span = fold (subst_idx [ "e", r.rexp ] (Hashtbl.find g_span name)) in
      Call (name, [ r.rexp ] @ List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.patch) r.raxis @ [ sb; b ],
            tick_idx c span)
      end
  | Qec_ast.PpmRot { rmagic; _ } when flag "FORMALRV_ROTATION_AS_T" ->
      let contract = match c.factory with Some k -> k
        | None -> refuse "rotation as T states requires an explicit spec factory contract" in
      let n = c.code.Code.n in
      let one () =
        let base = fresh_pa c (Lit n) in
        let ports = Service_ports.qubit_block RAnc ~base ~count:(Lit n) in
        let ports = match Factory_decl.admit_request ~ports
            ~hold_ns:c.m.magic_state_latency_ns contract with
          | Ok ports -> ports | Error message -> refuse "%s" message in
        let wq = Lit (Factory_decl.workspace_qubits contract) in
        let wbase = fresh_pa c wq in
        Op (mk (RequestMagic 0) ~at:(tick c c.m.magic_state_latency_ns)
              ~work:(if wq = Lit 0 then [] else [ site_block RAnc wbase wq ])
              ~sites:(Service_ports.qubit_items ports)) in
      (match fold rmagic with
       | Lit 0 -> Skip
       | Lit 1 -> one ()
       | cnt ->
           let v = local_binder c "rv_rot" [cnt; c.t; c.pa_next] in
           let t0 = c.t and pa0 = c.pa_next in
           let body, period = relative_clock c one in
           let width = fold (Sub (c.pa_next, pa0)) in
           let shift (st : site) = let off = Mul (Var v, width) in
             { st with sidx = fold (Add (st.sidx, off));
               shi = Option.map (fun h -> fold (Add (h, off))) st.shi } in
           let body = match body with
             | Op o -> Op { o with sites = List.map shift o.sites; work = List.map shift o.work }
             | _ -> assert false in
           c.pa_next <- fold (Add (pa0, Mul (cnt, width)));
           c.t <- fold (Add (t0, Mul (cnt, period)));
           ForRange (v, Lit 0, cnt, period, body))
  | Qec_ast.PpmRot { rneg; raxis; rexp; rmagic; rrounds; _ } ->
      let rounds = rrounds in
      let bits = Mul (rmagic, Mul (rounds, Lit (Code.check_count c.code))) in
      let variants = rotation_variants c.code raxis in
      let duration = rotation_hold_ns c.m in
      let at = tick c duration in
      seq_all (List.map (fun (enabled, axis) ->
        let negative = List.fold_left (fun s f -> s <> factor_negative (code_for c f.Qec_ast.lfam) f) rneg axis in
        let operation = Op (mk
          (PpmRotate { pneg = negative; pexp = rexp; pmagic = rmagic
                     ; prounds = rounds; pbits = bits })
          ~sites:(List.map fst (List.concat_map (factor_logical_sites c) axis)) ~at) in
        match fold enabled with
        | Lit 1 -> operation
        | _ -> ForRange (wrapper_binder c "rv_rotation_case" [enabled] operation,
            Lit 0, enabled, Lit duration, operation)) variants)
  (* The guard is the whole point of a conditional frame, and it was discarded.

     `| CondFrame (_, tgt) ->` threw away the selector list.  The `.qec` says
     `frame on c[1] Z[LogicData[a][0]]` — apply this Pauli if outcome bit 1 came back 1 — and the
     listing said `pauli_frame_update data[…]`, reading no bit at all.

     An unconditional Pauli correction is not a conservative approximation.  It is wrong on
       exactly the half of the outcomes where the guard does not fire, and it is the correction
       that carries the outcome sign of a lattice-surgery split and of a T-teleport.  Three
       consecutive `.qec` statements on DJ — `frame on c[0] X[…]`, `frame on c[1] X[…]`,
       `frame Z[…]` — came out as three identical unconditional lines.
     R1 went to the trouble of preserving it.  `rules1.ml` R1.8 has a dedicated arm for a
       frame-only `when` body (*"803 of the corpus's 880 `when` bodies are frame-only, and every
       one of them used to erase here"*), and R1 counts what it cannot preserve as
       `cond_flattened`.  R2 then dropped what R1 had kept, and counted nothing.
     The instruction could always say it: `reads` is where a frame update names the bits it
       consumes, and the split fixup already uses it (`syndrome[…] -> pauli_frame_update`).  The
       selector is a `c` record index, so the band is `c[i]`, one bit. *)
  | Qec_ast.CondFrame (sel, tgt) ->
      let reads = sel_bands c sel in
      let positive = List.for_all (fun band -> match fold band.rlen with
        | Lit count -> count > 0 | _ -> false) reads in
      if positive && (List.length reads <= 1 || disjoint_constant_reads reads) then
        frame_circuit c reads tgt
      else
        (* Every listed read band must be nonempty, with no repeated key.
           Keep the original parity groups in an ordinary guard; its existing
           transfer lowering handles overlap and zero/symbolic payloads. *)
        lower_reserved c (Qec_ast.Guard (sel, Qec_ast.Stmt (Qec_ast.Frame tgt)))

let rec source_has_extract (p : Qec_ast.prog) : bool =
  match p with
  | Qec_ast.Skip | Qec_ast.Call _ -> false
  | Qec_ast.Stmt (Qec_ast.Extract _) -> true
  | Qec_ast.Stmt _ -> false
  | Qec_ast.Seq (a, b) -> source_has_extract a || source_has_extract b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> source_has_extract b

let file_has_extract (f : Qec_ast.qec_file) : bool =
  source_has_extract f.Qec_ast.body
  || List.exists (fun (g : Qec_ast.gadget) -> source_has_extract g.Qec_ast.gbody)
       f.Qec_ast.gadgets

(* Encoded-state preparation also extracts the declared checks. Without a
   shared helper, its distance-many rounds were copied into the caller, even
   when the caller supplied a contract for that very extraction implementation.
   Keep the explicit-extract predicate above for the source-specific audits. *)
let rec source_needs_extraction (p : Qec_ast.prog) : bool =
  match p with
  | Qec_ast.Stmt (Qec_ast.Extract _ | Qec_ast.PrepState _) -> true
  | Qec_ast.Seq (a, b) -> source_needs_extraction a || source_needs_extraction b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> source_needs_extraction b
  | Qec_ast.Skip | Qec_ast.Call _ | Qec_ast.Stmt _ -> false

let file_needs_extraction (f : Qec_ast.qec_file) : bool =
  source_needs_extraction f.Qec_ast.body
  || List.exists (fun (g : Qec_ast.gadget) -> source_needs_extraction g.Qec_ast.gbody)
       f.Qec_ast.gadgets


(* Release only after the final possible use. A last use inside a loop,
   guard, or call keeps the allocation live to the enclosing scope rather
   than inventing an earlier release time. This can overstate liveness. *)

(** Conservative interval liveness. Failure to prove two symbolic ranges
    disjoint is a possible use, never evidence that an allocation is dead.
    Calls may reach an encoded parent block through their arguments. *)
let band_use_test ?(private_extraction_frame = false) (base : site) (count : idx) : prog -> bool =
  let bound_hi = fold (Sub (Add (base.sidx, count), Lit 1)) in
  let normalized = IndexNodes.create 32 in
  let normalize x = match IndexNodes.find_opt normalized x with
    | Some result -> result
    | None -> let result = norm (fold x) in
      IndexNodes.add normalized x result; result in
  let positive = function Lit n -> n > 0 | _ -> false in
  let after a b =
    let a,b = cancel_equal_addends (fold a) (fold b) in
    match fold (Sub(a,b)) with
    | Lit n -> n > 0
    | _ -> positive (fold (Sub (normalize a, normalize b))) in
  let hit (x : site) =
    (* Only the built-in extraction template has distinct private RAnc and borrowed
       RAncPatch namespaces. The exporter gives them abase and dbase respectively;
       admitted calls must keep these footprints disjoint. Ordinary R2 bodies draw
       both tags from one physical cursor, so they must retain the alias check. *)
    if private_extraction_frame && base.sreg = RAnc && x.sreg = RAncPatch then false else
    if reg_pretty x.sreg <> reg_pretty base.sreg then false else
    let xhi = match x.shi with Some hi -> hi | None -> x.sidx in
    not (after x.sidx bound_hi || after base.sidx xhi) in
  let rec visit = function
    | Skip -> false
    | Call _ -> true
    | Op o -> List.exists hit (o.sites @ o.consumes @ o.work)
    | Seq (a, b) -> visit a || visit b
    | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> visit b
    | Case (_, arms) -> List.exists (fun (_, b) -> visit b) arms in
  visit

let mentions_band base count p = band_use_test base count p

let spine_of (p : prog) : prog list =
  let rec visit pending acc = match pending with
    | [] -> List.rev acc
    | Skip :: rest -> visit rest acc
    | Seq(a,b) :: rest -> visit (a :: b :: rest) acc
    | x :: rest -> visit rest (x :: acc)
  in
  visit [p] []

let unspine (l : prog list) : prog =
  match List.rev l with
  | [] -> Skip
  | last :: rest -> List.fold_left (fun tail x -> Seq(x,tail)) last rest

let hold_of (m : machine) (k : opkind) : int =
  match k with
  (* A release is free.  It is a declaration of when an ancilla's life ends, not an
     operation the machine performs; absent the instruction the qubit would be released
     silently anyway.  It must therefore move no clock and change nothing but the live
     count.  It was priced at `gate1q_ns` and that cost, not the release itself, is what
     serialised the demo schedules. *)
  | ReleaseAncilla _ -> 0
  | Gate1q _ -> m.gate1q_ns
  | PauliFrameUpdate | PauliFrameTable -> frame_hold_ns m
  | ParityRecord _ -> frame_hold_ns m
  | Gate2q _ -> m.gate2q_ns
  | Measure _ -> m.measure_ns
  | RequestAncilla _ -> m.reset_ns
  | Route -> m.route_latency_ns
  | DecodeSyndrome _ -> m.decoder_latency_ns
  | DecodeSyndromeInput (_, input) ->
      (match fold input with
       | Lit n when n > 0 && n <= max_int - m.decoder_latency_ns -> n + m.decoder_latency_ns
       | _ -> refuse "decoder input interval must be evaluated before concrete scheduling")
  | DecodeSyndromeStreamed _ -> refuse "a streamed decode is the staged compiler's (stream-decodes); R2 does not schedule one"
  | RequestMagic _ -> m.magic_state_latency_ns
  | PpmRotate _ -> rotation_hold_ns m
  | Premise _ -> refuse "a premise is the staged compiler's (docs/design/PREMISE_LAYER.md); R2 does not schedule one"
  | IdleExtract _ -> checked_add (checked_add (checked_mul 4 m.gate2q_ns) m.measure_ns) m.reset_ns

(* [hold_of] is nominal, like Lean opHoldNs. Endpoints and clocks must
   instead use this evaluated/symbolic window, like Lean opHoldNsAt. *)
let hold_idx (m : machine) (k : opkind) : idx =
  match k with
  | DecodeSyndromeInput (_, input) -> fold (Add (input, Lit m.decoder_latency_ns))
  | IdleExtract (_, rounds) -> idle_hold_idx m rounds
  | _ -> Lit (hold_of m k)

let op_end (m : machine) (o : op) : idx = fold (Add (o.at, hold_idx m o.kind))

(* Scratch (FORMALRV_PORT_PITCH): call port timing.

   A block key is a register and a linear form (sorted variable coefficients and
   a constant rounded down to a multiple of the block size n).  Truncated
   subtraction is read as subtraction: operand addresses never truncate. *)

let port_block n (t, c) = t, c - (((c mod n) + n) mod n)

let port_merge_lin (t, c) (u, d) = port_merge t u, c + d
let port_linear_var v = [ v, 1 ], 0

(* Substitute linear actuals for formals in a linear form; other names stay. *)
let port_subst actual (t, c) =
  List.fold_left (fun acc (v, k) -> match acc with
    | None -> None
    | Some (u, d) ->
        let add (w, e) = let w, e = port_scale k (w, e) in Some (port_merge u w, d + e) in
        match List.assoc_opt v actual with
        | Some (Some l) -> add l
        | Some None -> None
        | None -> add ([ v, 1 ], 0)) (Some ([], c)) t

let port_cache : (string, ((string * ((string * int) list * int)) * int * int) list option) Hashtbl.t =
  Hashtbl.create 16

(* Record entries of a port table (FORMALRV_SPACELIKE): the register names
   "rec:w:<width>" (a band written) and "rec:r:<width>" (a band read that the
   gadget did not write before), keyed by the band's linear start, with the first
   and last time of the accesses.  "rec:w:*" and "rec:r:*" stand for a band with
   no linear extent: it meets every band. *)
let rec_reg write width = Printf.sprintf "rec:%s:%s" (if write then "w" else "r")
    (match width with Some w -> string_of_int w | None -> "*")
let rec_of_reg reg =
  match String.split_on_char ':' reg with
  | [ "rec"; k; w ] -> Some (k = "w", (if w = "*" then None else Some (int_of_string w)))
  | _ -> None

(* Why the last port analysis gave up (printed under FORMALRV_PORT_PITCH_LOG). *)
let port_reason = ref ""
let port_fail fmt = Printf.ksprintf (fun s -> port_reason := s; raise Exit) fmt

(* First use and end of last use of every block a gadget touches, relative to its
   start.  Only gadgets whose loops, times and addresses are literal once enclosing
   literal binders are substituted; anything else is unknown (None). *)
let rec gadget_ports (m : machine) (n : int) (name : string) =
  match Hashtbl.find_opt port_cache name with
  | Some r -> r
  | None ->
      Hashtbl.replace port_cache name None;
      let r = match Hashtbl.find_opt lowered_gadgets name with
        | None -> None
        | Some g -> (try Some (ports_of_body ~formals:g.gformals m n g.gbody) with Exit ->
            port_reason := name ^ ": " ^ !port_reason; None) in
      Hashtbl.replace port_cache name r; r

and ports_of_body ?(formals = []) m n body =
  let uses = Hashtbl.create 16 and budget = ref 2_000_000 in
  (* Records (FORMALRV_SPACELIKE): every band written, and every band read that
     this body did not write before (a read of the caller's or another trip's
     bits), with its first and last access (see [rec_reg]).  Bands are written bit
     by bit, so "written before" is kept per bit.  Record operands and a call's
     record base are frame-local here (export adds the frame's `rv_recbase`), so
     the table's keys add that formal. *)
  let written = Hashtbl.create 64 and rec_uses = Hashtbl.create 64 in
  let rec_interval env (b : rec_band) = match port_linear (subst_idx env b.rbase), fold (subst_idx env b.rlen) with
    | Some (terms, c), Lit w -> Some (terms, c, c + w)
    | _ -> None in
  let note_rec write iv f l =
    let key = (write, iv) in
    let f0, l0 = Option.value ~default:(f, l) (Hashtbl.find_opt rec_uses key) in
    Hashtbl.replace rec_uses key (min f f0, max l l0) in
  let internal (terms, lo, hi) = hi - lo <= 100_000 &&
    List.for_all (fun i -> Hashtbl.mem written (terms, i)) (List.init (hi - lo) (fun i -> lo + i)) in
  let mark (terms, lo, hi) = if hi - lo <= 100_000 then
    for i = lo to hi - 1 do Hashtbl.replace written (terms, i) () done in
  (* Ancilla operands are frame-local offsets (the printer adds the call's
     `rv_pabase`), so an ancilla key with no symbolic term is this frame's own. *)
  let note ((reg, (terms, _)) as key) f l =
    if not (reg = "ancilla" && terms = []) then begin
      let f0, l0 = Option.value ~default:(f, l) (Hashtbl.find_opt uses key) in
      Hashtbl.replace uses key (min f f0, max l l0) end in
  let lit env e = match fold (subst_idx env e) with
    | Lit k -> k | _ -> port_fail "`%s` is not literal" (pp e) in
  let rec walk env shift p =
    decr budget;
    if !budget < 0 then port_fail "more than 2,000,000 nodes";
    match p with
    | Skip -> ()
    | Seq (a, b) -> walk env shift a; walk env shift b
    | Guard (_, b) | GuardNot (_, b) -> walk env shift b
    | Case _ -> port_fail "a case dispatch has no literal port table"
    | ForRange (v, lo, hi, per, b) ->
        let lo = lit env lo and hi = lit env hi and per = lit env per in
        for i = lo to hi - 1 do walk ((v, Lit i) :: env) (shift + (i - lo) * per) b done
    | Op o ->
        let t = shift + lit env o.at in
        let d = lit env (hold_idx m o.kind) in
        List.iter (fun (b : rec_band) -> if b.rreg = CRec then
          match rec_interval env b with
          | Some iv when internal iv -> ()
          | Some iv -> note_rec false (Some iv) t (t + d)
          | None -> note_rec false None t (t + d)) o.reads;
        List.iter (fun (b : rec_band) -> if b.rreg = CRec then
          match rec_interval env b with
          | Some iv -> mark iv; note_rec true (Some iv) t (t + d)
          | None -> note_rec true None t (t + d)) o.writes;
        List.iter (fun s ->
          let key e = match port_linear (subst_idx env e) with
            | Some l -> port_block n l
            | None -> port_fail "operand address `%s` is not linear" (pp e) in
          let reg = reg_pretty s.sreg in
          let (t0, c0) as k0 = key s.sidx in
          match s.shi with
          | None -> note (reg, k0) t (t + d)
          | Some h ->
              (* A range notes every block from its first to its last qubit. *)
              let t1, c1 = key h in
              if t1 <> t0 || c1 < c0 then port_fail "range `%s` has no linear extent" (pp h);
              let rec each c = if c <= c1 then (note (reg, (t0, c)) t (t + d); each (c + n)) in
              each c0) (o.sites @ o.consumes)
    | Call (name, args, at) ->
        let t = shift + lit env at in
        (match Hashtbl.find_opt lowered_gadgets name, gadget_ports m n name with
         | Some g, Some ports when List.length g.gformals = List.length args ->
             let actual = List.map2 (fun f a -> f, port_linear (subst_idx env a)) g.gformals args in
             (* The callee's reads first: a band it reads and writes itself was
                not written by it before the read. *)
             let recs = List.filter_map (fun ((reg, key), f, l) -> match rec_of_reg reg with
               | Some (write, width) ->
                   let iv = match width, port_subst actual key with
                     | Some w, Some (terms, c) -> Some (terms, c, c + w)
                     | _ -> None in
                   Some (write, iv, t + f, t + l)
               | None -> None) ports in
             List.iter (fun (write, iv, f, l) -> if not write then match iv with
               | Some iv when internal iv -> ()
               | _ -> note_rec false iv f l) recs;
             List.iter (fun (write, iv, f, l) -> if write then begin
               Option.iter mark iv; note_rec true iv f l end) recs;
             List.iter (fun ((reg, key), f, l) ->
               if rec_of_reg reg = None then match port_subst actual key with
               | Some key -> note (reg, port_block n key) (t + f) (t + l)
               | None -> port_fail "call to `%s` passes a nonlinear block" name) ports
         | _ -> port_fail "callee `%s` has no port table (%s)" name !port_reason) in
  walk [] 0 body;
  (* A large table is coalesced into runs of adjacent bands (wider windows). *)
  let rec_list = Hashtbl.fold (fun (write, iv) (f, l) acc -> (write, iv, f, l) :: acc) rec_uses [] in
  let rec_list = if List.length rec_list <= 50_000 then rec_list else begin
    let runs = Hashtbl.create 64 in
    List.iter (fun (write, iv, f, l) -> match iv with
      | Some (terms, lo, hi) ->
          let key = (write, terms) in
          Hashtbl.replace runs key ((lo, hi, f, l) :: Option.value ~default:[] (Hashtbl.find_opt runs key))
      | None -> ()) rec_list;
    List.filter (fun (_, iv, _, _) -> iv = None) rec_list @
    Hashtbl.fold (fun (write, terms) bands acc ->
      let sorted = List.sort compare bands in
      let flush acc (lo, hi, f, l) = (write, Some (terms, lo, hi), f, l) :: acc in
      let acc, last = List.fold_left (fun (acc, cur) (lo, hi, f, l) -> match cur with
        | Some (clo, chi, cf, cl) when lo <= chi -> acc, Some (clo, max chi hi, min cf f, max cl l)
        | Some c -> flush acc c, Some (lo, hi, f, l)
        | None -> acc, Some (lo, hi, f, l)) (acc, None) sorted in
      match last with Some c -> flush acc c | None -> acc) runs []
  end in
  let frame = if List.mem Qec_ast.rec_base_formal formals then [ Qec_ast.rec_base_formal, 1 ] else [] in
  List.map (fun (write, iv, f, l) -> match iv with
    | Some (terms, lo, hi) -> ((rec_reg write (Some (hi - lo)), (port_merge terms frame, lo)), f, l)
    | None -> ((rec_reg write None, ([], 0)), f, l)) rec_list
  @ Hashtbl.fold (fun key (f, l) acc -> (key, f, l) :: acc) uses []

(* Magic requests one run of a lowered gadget makes (loops with literal trip
   counts, calls included); None when a count is not literal. *)
let magic_cache : (string, int option) Hashtbl.t = Hashtbl.create 16
let rec magic_count (name : string) : int option =
  match Hashtbl.find_opt magic_cache name with
  | Some r -> r
  | None ->
      Hashtbl.replace magic_cache name None;
      let r = match Hashtbl.find_opt lowered_gadgets name with
        | None -> None
        | Some g ->
            let rec go = function
              | Skip -> Some 0
              | Op { kind = RequestMagic _; _ } -> Some 1
              | Op _ -> Some 0
              | Seq (a, b) -> (match go a, go b with Some x, Some y -> Some (x + y) | _ -> None)
              | Guard (_, b) | GuardNot (_, b) -> go b
              | Case (_, arms) -> List.fold_left (fun acc (_, b) -> match acc, go b with
                  | Some x, Some y -> Some (max x y) | _ -> None) (Some 0) arms
              | ForRange (_, lo, hi, _, b) ->
                  (match go b, fold (Sub (hi, lo)) with
                   | Some 0, _ -> Some 0
                   | Some x, Lit k -> Some (x * k)
                   | _ -> None)
              | Call (nm, _, _) -> magic_count nm in
            go g.gbody in
      Hashtbl.replace magic_cache name r; r

(* When one run of a lowered gadget holds a factory: the windows
   [start, start + magic latency) of its magic requests, calls included, on
   literal clocks; None otherwise. *)
let rec magic_windows (m : machine) (name : string) : (int * int) list option =
  match Hashtbl.find_opt lowered_gadgets name with
  | None -> None
  | Some g ->
      let acc = ref [] in
      let lit env e = match fold (subst_idx env e) with Lit k -> k | _ -> raise Exit in
      let rec go env shift = function
        | Skip -> ()
        | Seq (a, b) -> go env shift a; go env shift b
        | Guard (_, b) | GuardNot (_, b) -> go env shift b
        | Case _ -> raise Exit
        | ForRange (v, lo, hi, per, b) ->
            let lo = lit env lo and hi = lit env hi and per = lit env per in
            if hi - lo > 100_000 then raise Exit;
            for i = lo to hi - 1 do go ((v, Lit i) :: env) (shift + (i - lo) * per) b done
        | Op { kind = RequestMagic _; at; _ } ->
            let s = shift + lit env at in acc := (s, s + m.magic_state_latency_ns) :: !acc
        | Op _ -> ()
        | Call (nm, _, at) ->
            let s = shift + lit env at in
            (match magic_windows m nm with
             | Some ws -> List.iter (fun (a, b) -> acc := (s + a, s + b) :: !acc) ws
             | None -> raise Exit) in
      (try go [] 0 g.gbody; Some !acc with Exit -> None)

(* The most factories held at once by [overlap] trips of a trip holding
   [windows], one trip every [period], a trip counting only inside [0, width)
   (as the VM v43 superposes a loop's trips). *)
let superposed_factories windows width period =
  let overlap = if period <= 0 then max_int else (width + period - 1) / period in
  let taus = List.sort_uniq compare (0 :: List.map (fun (a, _) -> if period > 0 then ((a mod period) + period) mod period else a) windows) in
  List.fold_left (fun best tau ->
    let n = ref 0 and j = ref 0 in
    while !j < overlap && tau + !j * period < width do
      let x = tau + !j * period in
      List.iter (fun (a, b) -> if a <= x && x < b then incr n) windows;
      incr j
    done;
    max best !n) 0 taus

(* The pitch of a loop whose trip is one call, or one exclusive if/else pair of
   calls (both start at the trip's start whenever they run).  For windows A of a
   trip k and B of a trip k + j (j >= 1) on the same block, trip k + j may start
   B only after A ends: j * pitch >= end(A) - start(B).  Blocks of different
   symbolic shapes are taken as distinct; the VM checks that their whole-loop
   hulls are disjoint, and that overlapping trips keep their order on every
   shared qubit.  Blocks a callee addresses from its private base are private to
   the trip.

   A branch runs on every trip unless its bracket is R1.6's `[E = 0]` with
   E = v - lo or E = (hi - 1) - v exactly: then it runs on that one trip only, so
   it is never paired with itself and, as the first trip, never a later one (as
   the last, never an earlier one).  Returns a pitch only when it is below the
   trip width. *)
let port_pitch (c : ctx2) (v : string) (lo : idx) (hi : idx) (b : Qec_ast.prog) (lowered : prog)
    (width : int) =
  let rec single = function
    | Qec_ast.Call (nm, args) -> Some (nm, args)
    | Qec_ast.Seq (x, Qec_ast.Skip) | Qec_ast.Seq (Qec_ast.Skip, x) -> single x
    | _ -> None in
  let branch = function Qec_ast.ForRange (_, _, _, x) -> single x | _ -> None in
  (* The one trip of a then-branch whose complementary else bracket is
     1 - (1 - E); None when the branch may run on several trips. *)
  let only_trip hi_e =
    match fold hi_e, port_linear lo, port_linear hi with
    | Sub (Lit 1, Sub (Lit 1, e)), Some l, Some h ->
        (match port_linear e with
         | Some le when le = port_merge_lin (port_linear_var v) (port_scale (-1) l) -> Some l
         | Some le when le = port_merge_lin (port_merge_lin h ([], -1))
                               (port_scale (-1) (port_linear_var v)) ->
             Some (port_merge_lin h ([], -1))
         | _ -> None)
    | _ -> None in
  let calls = match single b with
    | Some (nm, args) -> Some [ nm, args, None ]
    | None -> (match b with
      | Qec_ast.Seq (a, e) -> (match exclusive_else a e with
          | Some ((Qec_ast.ForRange (_, _, hi_e, _) as el), None) ->
              (match branch a, branch el with
               | Some (n1, a1), Some (n2, a2) -> Some [ n1, a1, only_trip hi_e; n2, a2, None ]
               | _ -> None)
          | _ -> None)
      | _ -> None) in
  let rec only_calls = function
    | Skip | Call _ -> true
    | Seq (x, y) -> only_calls x && only_calls y
    | ForRange (g, _, _, _, x) -> Qec_ast.is_guard_binder g && only_calls x
    | Op _ | Guard _ | GuardNot _ | Case _ -> false in
  let log fmt = Printf.ksprintf (fun s -> if flag "FORMALRV_PORT_PITCH_LOG" then
    Printf.eprintf "PORTPITCH %s:%s width=%d %s\n%!" !current_gadget v width s) fmt in
  match calls with
  | None -> log "sequential: trip is not one call or one exclusive pair of calls"; None
  | Some _ when not (only_calls lowered) -> log "sequential: lowered trip has operations besides calls"; None
  | Some calls ->
  try
    let n = c.code.Code.n in
    let wins = List.concat_map (fun (index, (nm, args, trip)) ->
      let actual = List.map (fun (f, a) -> f, port_linear a) (source_call_env nm args) in
      match gadget_ports c.m n nm with
      | None -> port_fail "callee `%s` has no port table (%s)" nm !port_reason
      | Some ports -> List.filter_map (fun ((reg, key), f, l) ->
          if List.mem_assoc pa_base_formal (fst key) then None
          else match rec_of_reg reg, port_subst actual key with
            | Some _, Some key -> Some (index, trip, (reg, key), f, l)
            | Some _, None -> Some (index, trip, (rec_reg (fst (Option.get (rec_of_reg reg))) None, ([], 0)), f, l)
            | None, Some key -> Some (index, trip, (reg, port_block n key), f, l)
            | None, None -> port_fail "call to `%s` passes a nonlinear block" nm) ports)
      (List.mapi (fun i call -> i, call) calls) in
    let need = ref 0 and why = ref "" in
    let show (r, (t, c)) = Printf.sprintf "%s[%s%d]" r
      (String.concat "" (List.map (fun (v, k) -> Printf.sprintf "%d*%s + " k v) t)) c in
    let at key trip = match port_subst [ v, Some trip ] key with
      | Some key -> port_block n key | None -> port_fail "trip substitution failed" in
    let at_rec key trip = match port_subst [ v, Some trip ] key with
      | Some key -> key | None -> port_fail "trip substitution failed" in
    let coefficient (t, _) = Option.value ~default:0 (List.assoc_opt v t) in
    let shape (t, _) = List.remove_assoc v t in
    List.iter (fun (ia, trip_a, (ra, ka), _, la) -> List.iter (fun (ib, trip_b, (rb, kb), fb, _) ->
      let demand j = let gap = la - fb in
        if gap > 0 && (gap + j - 1) / j > !need then begin
          need := (gap + j - 1) / j;
          why := Printf.sprintf "%s ends %d, trip +%d uses %s from %d"
            (show (ra, ka)) la j (show (rb, kb)) fb end in
      (* Every j >= 1 with |d - s*j| < n, for the constant difference d and step s. *)
      let solve d s =
        if s = 0 then (if abs d < n then demand 1)
        else begin
          let lo, hi = if s > 0 then (d - n) / s - 1, (d + n) / s + 1
            else (d + n) / s - 1, (d - n) / s + 1 in
          for j = max 1 lo to hi do if abs (d - s * j) < n then demand j done
        end in
      if ra = rb && rec_of_reg ra = None then match trip_a, trip_b with
        | None, None ->
            if shape ka = shape kb then begin
              if coefficient ka <> coefficient kb then demand 1
              else solve (snd ka - snd kb) (coefficient kb)
            end
        | Some ta, None ->
            (* A on trip ta, B on trip ta + j: B(ta + j) = B(ta) + s*j. *)
            let a = at ka ta and b = at kb ta in
            if shape a = shape b then solve (snd a - snd b) (coefficient kb)
        | None, Some tb ->
            (* A on trip tb - j: A(tb - j) - B(tb) = (A(tb) - B(tb)) - s*j. *)
            let a = at ka tb and b = at kb tb in
            if shape a = shape b then solve (snd a - snd b) (coefficient ka)
        | Some ta, Some tb ->
            if ia <> ib then
              (match port_merge_lin tb (port_scale (-1) ta) with
               | [], j when j >= 1 ->
                   let a = at ka ta and b = at kb tb in
                   if shape a = shape b && abs (snd a - snd b) < n then demand j
               | [], _ -> ()
               | _ -> demand 1)) wins) wins;
    (* Records: for bands A of trip k and B of trip k + j (j >= 1) that share a
       bit, one of them a write, trip k + j may access B only after trip k's
       last access of A: j * pitch >= last(A) - first(B).  Only the least such j
       matters.  Writes are compared with writes as runs of adjacent bands. *)
    let recs = List.filter_map (fun (i, trip, (reg, key), f, l) -> match rec_of_reg reg with
      | Some (write, width) -> Some (i, trip, write, width, key, f, l)
      | None -> None) wins in
    let runs = let tbl = Hashtbl.create 16 in
      List.iter (fun (i, trip, write, width, (terms, lo), f, l) -> match write, width with
        | true, Some w ->
            let key = (i, trip, terms) in
            Hashtbl.replace tbl key ((lo, lo + w, f, l) :: Option.value ~default:[] (Hashtbl.find_opt tbl key))
        | _ -> ()) recs;
      Hashtbl.fold (fun (i, trip, terms) bands acc ->
        let flush acc (lo, hi, f, l) = (i, trip, true, Some (hi - lo), (terms, lo), f, l) :: acc in
        let acc, last = List.fold_left (fun (acc, cur) (lo, hi, f, l) -> match cur with
          | Some (clo, chi, cf, cl) when lo <= chi -> acc, Some (clo, max chi hi, min cf f, max cl l)
          | Some c -> flush acc c, Some (lo, hi, f, l)
          | None -> acc, Some (lo, hi, f, l)) (acc, None) (List.sort compare bands) in
        match last with Some c -> flush acc c | None -> acc) tbl [] in
    let reads = List.filter (fun (_, _, write, _, _, _, _) -> not write) recs
    and writes = List.filter (fun (_, _, write, _, _, _, _) -> write) recs
    and wild = List.filter (fun (_, _, write, width, _, _, _) -> write && width = None) recs in
    let floor_div a b = if a >= 0 then a / b else - ((- a + b - 1) / b) in
    (* The least j >= 1 with -wa < d - s*j < wb (the bands [d, d + wa) and
       [s*j, s*j + wb) meet). *)
    let least_j d s wa wb =
      if s = 0 then (if - wa < d && d < wb then Some 1 else None)
      else if s > 0 then
        let j = max 1 (floor_div (d - wb) s + 1) in if s * j < d + wa then Some j else None
      else
        let u = - s in
        let j = max 1 (floor_div (- wa - d) u + 1) in if u * j < wb - d then Some j else None in
    let rec_pair (ia, trip_a, _, wa, ka, _, la) (ib, trip_b, _, wb, kb, fb, _) =
      let demand j = let gap = la - fb in
        if gap > 0 && (gap + j - 1) / j > !need then begin
          need := (gap + j - 1) / j;
          why := Printf.sprintf "record %s ends %d, trip +%d uses record %s from %d"
            (show ("rec", ka)) la j (show ("rec", kb)) fb end in
      if la - fb > !need then
      match wa, wb with
      | None, _ | _, None -> demand 1
      | Some wa, Some wb ->
          let solve a b s = if shape a = shape b then
              Option.iter demand (least_j (snd a - snd b) s wa wb) in
          (match trip_a, trip_b with
           | None, None ->
               if shape ka = shape kb then begin
                 if coefficient ka <> coefficient kb then demand 1
                 else solve ka kb (coefficient kb)
               end
           | Some ta, None -> solve (at_rec ka ta) (at_rec kb ta) (coefficient kb)
           | None, Some tb -> solve (at_rec ka tb) (at_rec kb tb) (coefficient ka)
           | Some ta, Some tb ->
               if ia <> ib then
                 (match port_merge_lin tb (port_scale (-1) ta) with
                  | [], j when j >= 1 ->
                      let a = at_rec ka ta and b = at_rec kb tb in
                      if shape a = shape b && least_j (snd a - snd b) 0 wa wb <> None then demand j
                  | [], _ -> ()
                  | _ -> demand 1)) in
    let pairs xs ys = List.iter (fun a -> List.iter (fun b -> rec_pair a b) ys) xs in
    pairs writes reads;
    pairs reads writes;
    pairs runs runs;
    pairs wild writes;
    pairs writes wild;
    (* Factories: the VM reserves a loop's per-trip peak services on every
       overlapping trip, so at most budget / (the trip's magic requests) trips
       may overlap (one fewer with a single-trip branch): pitch >= width / that.  The budget is the
       machine's factories. *)
    let budget = c.m.factories in
    let magic = List.fold_left (fun acc (nm, _, _) -> match acc, magic_count nm with
      | Some a, Some b -> Some (max a b) | _ -> None) (Some 0) calls in
    (match magic with
     | None -> need := max !need width; why := "a callee's magic requests are not counted"
     | Some 0 -> ()
     | Some f ->
         (* A single-trip branch is a loop region of its own for the VM, and it
            overlaps the other region's trips: one trip more. *)
         let single = List.exists (fun (_, _, trip) -> trip <> None) calls in
         let k = max 1 (budget / f - (if single then 1 else 0)) in
         (* FORMALRV_PITCH_FACTORY_RESOLVED (VM v43): only the trips whose
            magic windows are open at once count; the single-trip branch holds
            up to f of the budget. *)
         let windows = if not (flag "FORMALRV_PITCH_FACTORY_RESOLVED") then None
           else List.fold_left (fun acc (nm, _, trip) -> match acc with
             | None -> None
             | Some ws -> if trip <> None then Some ws else
                 (match magic_windows c.m nm with Some w -> Some (w @ ws) | None -> None)) (Some []) calls in
         match windows with
         | Some ws when ws <> [] ->
             let limit = max 1 (budget - (if single then f else 0)) in
             let p = ref (max 1 !need) in
             while !p < width && superposed_factories ws width !p > limit do
               p := !p + max 1 (!p / 100)
             done;
             if !p > !need then begin
               need := !p;
               why := Printf.sprintf "factories: at most %d held at once (budget %d, time-resolved)" limit budget end
         | _ ->
         let floor_pitch = (width + k - 1) / k in
         if floor_pitch > !need then begin
           need := floor_pitch;
           why := Printf.sprintf "factories: at most %d overlapping trips (budget %d, %d per trip)" k budget f end);
    log "pitch=%d windows=%d (%s)" !need (List.length wins) !why;
    if flag "FORMALRV_PORT_PITCH_DUMP" then
      List.iter (fun (_, _, k, f, l) -> Printf.eprintf "PORTWIN %s:%s %s %d %d\n%!"
        !current_gadget v (show k) f l) wins;
    if !need < width then Some !need else None
  with Exit -> log "sequential: %s" !port_reason; None

let () = port_pitch_hook := port_pitch

(* Scratch (FORMALRV_LIST_SCHEDULE=1: every non-recursive gadget; log with
   FORMALRV_LIST_SCHEDULE_LOG=1):
   dependency-driven start times for the top-level statements ("units") of a
   gadget body, instead of the serial lowering clock.  Units keep their program
   order and their internal timing; each starts as early as

   - every qubit it uses is free: its first use of a qubit follows the last use
     of that qubit by every earlier unit (exact qubit intervals; operands of
     different symbolic shapes are distinct, as in port timing);
   - every record bit it reads is ready: after the write of every earlier unit
     that writes it, and, unless the unit reads it to decode it, after every
     earlier decode of it (a decode writes no record, so a reader of decoded
     bits is ordered after the decode here); a guard reads its bits when its
     body starts;
   - a call is taken as its callee's port table (qubit blocks, record bands, its
     written bands ready at the call's end); a unit whose uses are unknown is a
     barrier (after every earlier unit, before every later one);

   and never later than it started before.  A unit that reads record bits no
   earlier unit writes, or first touches qubits addressed through a formal (the
   caller's, or another trip's), is then moved as late as every later unit
   allows, so a loop of such gadgets waits for those bits and qubits as late as
   possible; an ancilla request is moved to just before the first later use of
   its qubits.  Records are single
   assignment, so write-after-read and write-after-write are not constraints.
   The VM checks the result (qubit use windows, record timing). *)
module Sched_map = Map.Make (Int)

let list_schedule_enabled (_ : string) = flag "FORMALRV_LIST_SCHEDULE"

(* Disjoint segments lo -> (hi, value): the largest value meeting [lo, hi). *)
let sched_query (m : (int * int) Sched_map.t) lo hi =
  let start = match Sched_map.find_last_opt (fun k -> k <= lo) m with Some (k, _) -> k | None -> lo in
  let rec go acc s = match s () with
    | Seq.Nil -> acc
    | Seq.Cons ((k, (h, v)), rest) -> if k >= hi then acc else go (if h > lo then max acc v else acc) rest in
  go min_int (Sched_map.to_seq_from start m)

(* Raise every point of [lo, hi) to at least v. *)
let sched_paint (m : (int * int) Sched_map.t) lo hi v =
  if hi <= lo then m else
  let start = match Sched_map.find_last_opt (fun k -> k <= lo) m with Some (k, _) -> k | None -> lo in
  let rec overlapping acc s = match s () with
    | Seq.Nil -> acc
    | Seq.Cons ((k, (h, x)), rest) ->
        if k >= hi then acc else overlapping (if h > lo then (k, h, x) :: acc else acc) rest in
  let olds = List.rev (overlapping [] (Sched_map.to_seq_from start m)) in
  let m = List.fold_left (fun m (k, _, _) -> Sched_map.remove k m) m olds in
  let m = List.fold_left (fun m (k, h, x) ->
    let m = if k < lo then Sched_map.add k (lo, x) m else m in
    let m = if h > hi then Sched_map.add hi (h, x) m else m in
    Sched_map.add (max k lo) (min h hi, max x v) m) m olds in
  let m, last = List.fold_left (fun (m, at) (k, h, _) ->
    let a = max k lo and b = min h hi in
    ((if a > at then Sched_map.add at (a, v) m else m), max at b)) (m, lo) olds in
  if last < hi then Sched_map.add last (hi, v) m else m

type sched_use =
  { su_kind : string   (* q: qubits; w: record write; r: read; rd: read by a decode; d: decoded *)
  ; su_key : string * (string * int) list
  ; su_lo : int; su_hi : int
  ; su_time : int      (* q: first use; w, d: completion; r, rd: read time *)
  ; su_last : int }    (* q: end of the last use; w: start of the write (a call's start) *)

(* A time moved by d (possibly negative); the result is a time, so never below 0. *)
let shift_time (d : int) (e : idx) : idx =
  if d >= 0 then fold (Add (e, Lit d))
  else match fold e with
    | Lit a -> Lit (a + d)
    | e -> fold (Sub (e, Lit (- d)))

let rec shift_prog (d : int) (p : prog) : prog = match p with
  | Skip -> Skip
  | Op o -> Op { o with at = shift_time d o.at }
  | Seq (a, b) -> Seq (shift_prog d a, shift_prog d b)
  | ForRange (v, lo, hi, per, b) -> ForRange (v, lo, hi, per, shift_prog d b)
  | Guard (c, b) -> Guard (c, shift_prog d b)
  | GuardNot (c, b) -> GuardNot (c, shift_prog d b)
  | Case (sel, arms) -> Case (sel, List.map (fun (k, b) -> k, shift_prog d b) arms)
  | Call (nm, args, at) -> Call (nm, args, shift_time d at)

(* The rescheduled body and its end, or None when a time is not literal. *)
let list_schedule (m : machine) (n : int) (body : prog) : (prog * int) option =
  let rec units = function
    | Seq (a, b) -> units a @ units b
    | Skip -> []
    | p -> [ p ] in
  let us = units body in
  let lit env e = match fold (subst_idx env e) with Lit k -> k | _ -> raise Exit in
  let linear env e = match port_linear (subst_idx env e) with Some l -> l | None -> raise Exit in
  let budget = ref 4_000_000 in
  (* One unit: its start and end, and its uses (None when unknown). *)
  let uses_of (u : prog) =
    let acc = ref [] and start = ref max_int and stop = ref 0 and known = ref true in
    let add x = acc := x :: !acc in
    let band_iv env (b : rec_band) = let terms, c = linear env b.rbase in terms, c, c + lit env b.rlen in
    let rec walk env shift p =
      decr budget; if !budget < 0 then raise Exit;
      match p with
      | Skip -> ()
      | Seq (a, b) -> walk env shift a; walk env shift b
      | Case _ -> raise Exit
      | ForRange (v, lo, hi, per, b) ->
          let lo = lit env lo and hi = lit env hi and per = lit env per in
          for i = lo to hi - 1 do walk ((v, Lit i) :: env) (shift + (i - lo) * per) b done
      | Guard (bands, b) | GuardNot (bands, b) ->
          let before = !acc in
          acc := [];
          walk env shift b;
          let inner = !acc in
          acc := inner @ before;
          let t = List.fold_left (fun t x -> match x.su_kind with
            | "q" | "r" | "rd" -> min t x.su_time | _ -> t) max_int inner in
          let t = if t = max_int then shift else t in
          (try List.iter (fun (b : rec_band) ->
            let terms, lo, hi = band_iv env b in
            add { su_kind = "r"; su_key = (creg_pretty b.rreg, terms); su_lo = lo; su_hi = hi;
                  su_time = t; su_last = t }) bands
           with Exit -> known := false)
      | Op o ->
          let t = shift + lit env o.at in
          let d = lit env (hold_idx m o.kind) in
          start := min !start t; stop := max !stop (t + d);
          (try
            let decode = match o.kind with DecodeSyndrome _ | DecodeSyndromeInput _ -> true | _ -> false in
            List.iter (fun (s : site) ->
              let terms, c0 = linear env s.sidx in
              let c1 = match s.shi with
                | None -> c0
                | Some h -> let t1, c1 = linear env h in if t1 <> terms then raise Exit; c1 in
              add { su_kind = "q"; su_key = (reg_pretty s.sreg, terms); su_lo = c0; su_hi = c1 + 1;
                    su_time = t; su_last = t + d }) (o.sites @ o.consumes @ o.work);
            List.iter (fun (b : rec_band) ->
              let terms, lo, hi = band_iv env b in
              let key = (creg_pretty b.rreg, terms) in
              add { su_kind = (if decode then "rd" else "r"); su_key = key; su_lo = lo; su_hi = hi;
                    su_time = t; su_last = t };
              if decode then add { su_kind = "d"; su_key = key; su_lo = lo; su_hi = hi;
                                   su_time = t + d; su_last = t + d }) o.reads;
            List.iter (fun (b : rec_band) ->
              let terms, lo, hi = band_iv env b in
              add { su_kind = "w"; su_key = (creg_pretty b.rreg, terms); su_lo = lo; su_hi = hi;
                    su_time = t + d; su_last = t }) o.writes
          with Exit -> known := false)
      | Call (name, args, at) ->
          let t = shift + lit env at in
          let span = match Hashtbl.find_opt lowered_gadgets name with
            | Some g -> lit env g.gspan | None -> raise Exit in
          start := min !start t; stop := max !stop (t + span);
          (try match Hashtbl.find_opt lowered_gadgets name, gadget_ports m n name with
           | Some g, Some ports when List.length g.gformals = List.length args ->
               let actual = List.map2 (fun f a -> f, port_linear (subst_idx env a)) g.gformals args in
               List.iter (fun ((reg, key), f, l) ->
                 match rec_of_reg reg, port_subst actual key with
                 | _, None | Some (_, None), _ -> raise Exit
                 | Some (write, Some w), Some (terms, c) ->
                     if write then add { su_kind = "w"; su_key = ("c", terms); su_lo = c; su_hi = c + w;
                                         su_time = t + span; su_last = t }
                     else add { su_kind = "r"; su_key = ("c", terms); su_lo = c; su_hi = c + w;
                                su_time = t + f; su_last = t + f }
                 | None, Some key ->
                     let terms, c = port_block n key in
                     add { su_kind = "q"; su_key = (reg, terms); su_lo = c; su_hi = c + n;
                           su_time = t + f; su_last = t + l }) ports
           | _ -> raise Exit
           with Exit -> known := false) in
    walk [] 0 u;
    let s = if !start = max_int then 0 else !start in
    (s, max s !stop, if !known then Some !acc else None) in
  match List.map uses_of us with
  | exception Exit -> None
  | infos ->
  let tables : (string * (string * (string * int) list), (int * int) Sched_map.t) Hashtbl.t = Hashtbl.create 64 in
  let table k key = Option.value ~default:Sched_map.empty (Hashtbl.find_opt tables (k, key)) in
  let floor = ref 0 and horizon = ref 0 and ext_reads = ref [] in
  let placed = List.map2 (fun u (s0, e0, uses) ->
    let reads_external = ref false in
    let s = match uses with
      | None -> max 0 (min s0 (max !floor !horizon))
      | Some uses ->
          let need = List.fold_left (fun need x ->
            let off = x.su_time - s0 in
            let q k = sched_query (table k x.su_key) x.su_lo x.su_hi in
            match x.su_kind with
            | "q" ->
                let busy = q "q" in
                if busy = min_int && snd x.su_key <> [] then reads_external := true;
                max need (busy - off)
            | "r" ->
                let w = q "w" in
                if w = min_int then reads_external := true;
                max need (max w (q "d") - off)
            | "rd" ->
                let w = q "w" in
                if w = min_int then reads_external := true;
                max need (w - off)
            | _ -> need) !floor uses in
          max 0 (min need s0) in
    ext_reads := !reads_external :: !ext_reads;
    let delta = s - s0 in
    (match uses with
     | None -> floor := e0 + delta
     | Some uses -> List.iter (fun x ->
         let paint k v = Hashtbl.replace tables (k, x.su_key) (sched_paint (table k x.su_key) x.su_lo x.su_hi v) in
         match x.su_kind with
         | "q" -> paint "q" (x.su_last + delta)
         | "w" -> paint "w" (x.su_time + delta)
         | "d" -> paint "d" (x.su_time + delta)
         | _ -> ()) uses);
    horizon := max !horizon (e0 + delta);
    (u, uses, delta, e0 + delta)) us infos in
  let arr = Array.of_list placed in
  (* Readers of external bits as late as possible, latest first. *)
  let ext = Array.of_list (List.rev !ext_reads) in
  let starts = Array.of_list (List.map (fun (s0, _, _) -> s0) infos) in
  let finish = Array.fold_left (fun a (_, _, _, e) -> max a e) 0 arr in
  for i = Array.length arr - 1 downto 0 do
    match arr.(i) with
    | (u, Some mine, delta, e) when ext.(i) ->
        let late = ref (finish - e) in
        for j = i + 1 to Array.length arr - 1 do
          match arr.(j) with
          | (_, None, dj, _) -> late := min !late (starts.(j) + dj - e)
          | (_, Some theirs, dj, _) ->
              List.iter (fun x -> List.iter (fun y ->
                if x.su_key = y.su_key && x.su_lo < y.su_hi && y.su_lo < x.su_hi then
                  match x.su_kind, y.su_kind with
                  | "q", "q" -> late := min !late (y.su_time + dj - (x.su_last + delta))
                  | "w", ("r" | "rd") | "d", "r" -> late := min !late (y.su_time + dj - (x.su_time + delta))
                  | _ -> ()) theirs) mine
        done;
        if !late > 0 then arr.(i) <- (u, Some mine, delta + !late, e + !late)
    | _ -> ()
  done;
  (* Requests just in time: before the first later use of their qubits. *)
  let dur_request = m.reset_ns in
  Array.iteri (fun i (u, uses, delta, e) -> match u, uses with
    | Op { kind = RequestAncilla _; _ }, Some mine ->
        let first = ref max_int in
        for j = i + 1 to Array.length arr - 1 do
          match arr.(j) with
          | (_, Some later, dj, _) -> List.iter (fun x -> if x.su_kind = "q" then
              List.iter (fun y -> if y.su_kind = "q" && y.su_key = x.su_key && y.su_lo < x.su_hi && x.su_lo < y.su_hi then
                first := min !first (x.su_time + dj)) mine) later
          | (_, None, _, _) -> first := min !first 0
        done;
        let s = (e - dur_request) in
        if !first < max_int && !first - dur_request > s then begin
          let move = !first - dur_request - s in
          arr.(i) <- (u, uses, delta + move, e + move) end
    | _ -> ()) arr;
  (* Scratch (FORMALRV_STREAM_DECODE): units move independently, so a streamed decode's window,
     derived at its emitting site from its rounds, may no longer reach back to the earliest write of
     the records it reads in this body.  Widen it to that write's start (never narrow it), so every
     record it reads is written inside [t - W, t].  A window reaching before the body's start while
     the earliest write is inside it is cut to that write.  Only streamed decodes carry a window:
     a readout's decode is a batch decode and is left alone. *)
  if Sys_ast.streamed_decodes () then
    Array.iteri (fun i (u, uses, delta, e) -> match u, uses with
      | Op ({ kind = DecodeSyndrome _; stream = Some s; _ } as o), Some mine ->
          (match fold s.swindow, fold o.at with
           | Lit w0, Lit a ->
               let t = a + delta in
               let earliest = ref max_int in
               for j = 0 to i - 1 do
                 match arr.(j) with
                 | (_, Some theirs, dj, _) ->
                     List.iter (fun x -> if x.su_kind = "rd" then
                       List.iter (fun y -> if y.su_kind = "w" && y.su_key = x.su_key
                           && y.su_lo < x.su_hi && x.su_lo < y.su_hi then
                         earliest := min !earliest (y.su_last + dj)) theirs) mine
                 | _ -> ()
               done;
               let set w' why =
                 if Sys.getenv_opt "FORMALRV_STREAM_WINDOW_LOG" = Some "1" then
                   Printf.eprintf "STREAMWIN %s list-schedule %s %d -> %d\n%!" !current_gadget why w0 w';
                 arr.(i) <- (Op { o with stream = Some { s with swindow = Lit w' } }, uses, delta, e) in
               if !earliest < max_int && t - !earliest > w0 then set (t - !earliest) "widened"
               else if !earliest < max_int && t < w0 then set (t - !earliest) "cut"
           | _ -> ())
      | _ -> ()) arr;
  let placed = Array.to_list arr in
  let stop = List.fold_left (fun a (_, _, _, e) -> max a e) 0 placed in
  let body = List.fold_right (fun (u, _, d, _) acc ->
    let u = if d = 0 then u else shift_prog d u in
    match acc with Skip -> u | _ -> Seq (u, acc)) placed Skip in
  Some (body, stop)

(* Scratch (FORMALRV_PARALLEL_TRIPS=1): a conservative number of factories one
   run of a lowered body may hold at once: magic requests and calls add up in
   sequence, exclusive guard branches take the larger, a loop's overlapping trips
   multiply (capped at the machine's factories, which port timing never exceeds). *)
let rec factory_peak_of_body (m : machine) (p : prog) : int =
  let cap x = min m.factories x in
  let span b =
    let lo = ref max_int and hi = ref 0 in
    let lit e = match fold e with Lit k -> k | _ -> raise Exit in
    let rec go = function
      | Skip -> ()
      | Seq (x, y) -> go x; go y
      | Guard (_, x) | GuardNot (_, x) -> go x
      | ForRange _ | Case _ -> raise Exit
      | Op o -> let a = lit o.at in lo := min !lo a; hi := max !hi (a + lit (hold_idx m o.kind))
      | Call (nm, _, at) ->
          let a = lit at in
          let sp = match Hashtbl.find_opt lowered_gadgets nm with Some g -> lit g.gspan | None -> raise Exit in
          lo := min !lo a; hi := max !hi (a + sp) in
    try go b; if !lo = max_int then Some 0 else Some (!hi - !lo) with Exit -> None in
  match p with
  | Skip -> 0
  | Op { kind = RequestMagic _; _ } -> 1
  | Op _ -> 0
  | Seq (ForRange (g, _, _, _, x), ForRange (e, _, _, _, y))
    when Qec_ast.is_guard_binder g && Qec_ast.is_guard_binder e ->
      max (factory_peak_of_body m x) (factory_peak_of_body m y)
  | Seq (a, b) -> cap (factory_peak_of_body m a + factory_peak_of_body m b)
  | Guard (_, b) | GuardNot (_, b) -> factory_peak_of_body m b
  | Case (_, arms) -> List.fold_left (fun a (_, b) -> max a (factory_peak_of_body m b)) 0 arms
  | Call (nm, _, _) -> Option.value ~default:m.factories (Hashtbl.find_opt factory_peak_tbl nm)
  | ForRange (v, lo, hi, per, b) ->
      let f = factory_peak_of_body m b in
      if f = 0 then 0
      else if Qec_ast.is_guard_binder v then f
      else
        let trips = match fold (Sub (hi, lo)) with Lit n -> Some n | _ -> None in
        (match fold per, trips with
         | _, Some 1 -> f
         | Lit 0, Some n -> cap (f * n)
         | Lit 0, None -> m.factories
         | Lit pe, _ ->
             (match span b with
              | Some w when pe >= w -> f
              | Some w -> cap (f * ((w + pe - 1) / pe))
              | None -> m.factories)
         | _ -> m.factories)

(* A lower bound of a nonnegative time expression; unknown parts count as 0. *)
let rec idx_lower (e : idx) : int = match e with
  | Lit n -> n
  | Add (a, b) -> idx_lower a + idx_lower b
  | Mul (a, b) -> idx_lower a * idx_lower b
  | _ -> 0

let prefix_cache : (string, int) Hashtbl.t = Hashtbl.create 16

(* The earliest time (lower bound) of an event of [body] visible to a caller:
   an operation on a data block or on an ancilla addressed through a formal, a
   read of a record band other than the call's own syndrome and seam bits, any
   operation inside a runtime guard, or a call's own first visible event.  A
   call to [self] counts at its start.  Every ancilla operand of a lowered
   gadget is an offset in its own frame, placed by the call's `rv_pabase`
   argument (a callee cannot address its caller's ancillas), so it is private. *)
let rec gadget_prefix (m : machine) (n : int) (name : string) : int =
  match Hashtbl.find_opt self_prefix name with
  | Some f -> f
  | None -> match Hashtbl.find_opt prefix_cache name with
    | Some f -> f
    | None -> match Hashtbl.find_opt lowered_gadgets name with
      | None -> 0
      | Some g ->
          Hashtbl.replace prefix_cache name 0;
          let f = prefix_of_body m n ~self:"" g.gbody in
          Hashtbl.replace prefix_cache name f;
          f

and prefix_of_body m n ~self body =
  let best = ref max_int in
  let consider t = if t < !best then best := t in
  let private_site s = reg_pretty s.sreg = "ancilla" in
  let private_read (b : rec_band) = match b.rreg with CSyn | CSeam -> true | _ -> false in
  let rec walk guarded p = match p with
    | Skip -> ()
    | Seq (a, b) -> walk guarded a; walk guarded b
    (* Trip 0 runs first; a loop that runs no trip only lowers the bound. *)
    | ForRange (_, _, _, _, b) -> walk guarded b
    | Guard (_, b) | GuardNot (_, b) -> walk true b
    | Case (_, arms) -> List.iter (fun (_, b) -> walk true b) arms
    | Op o ->
        if guarded || not (List.for_all private_site (o.sites @ o.consumes))
           || not (List.for_all private_read o.reads)
        then consider (idx_lower o.at)
    | Call (name, _, at) ->
        let t = idx_lower at in
        if guarded || name = self then consider t
        else consider (t + gadget_prefix m n name) in
  walk false body;
  if !best = max_int then 0 else !best

let () = prefix_hook := gadget_prefix

let unreleased : (string, unit) Hashtbl.t = Hashtbl.create 64

let rec has_release (p : prog) : bool =
  match p with
  | Op { kind = ReleaseAncilla _; _ } -> true
  | Op _ | Skip | Call _ -> false
  | Seq (a, b) -> has_release a || has_release b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> has_release b
  | Case (_, arms) -> List.exists (fun (_, b) -> has_release b) arms

(* Resolve emitted scalar call arguments. Physical ancilla bases cannot occur
   in a gadget span; the extra emitted base argument is deliberately ignored. *)
let emitted_call_span nm args =
  match Hashtbl.find_opt g_span nm with
  | None -> None
  | Some span -> Some (fold (subst_idx (call_env nm args) span))

let time_expr_size expression =
  let seen = IndexNodes.create 32 in
  (* This is a representation-size heuristic, never a resource quantity. Saturating
     avoids wrapping its comparison when a compact DAG denotes more than max_int nodes. *)
  let plus a b = if a > max_int-b then max_int else a+b in
  let rec size e = match IndexNodes.find_opt seen e with
    | Some n -> n
    | None ->
      let n = match e with
      | Lit _ | Var _ -> 1
      | Arr (_,i) | TableMax (_,i) -> plus 1 (size i)
      | Add(a,b) | Sub(a,b) | Mul(a,b) | Div(a,b) | Mod(a,b) | Pow(a,b) | Sum(_,a,b) ->
        plus 1 (plus (size a) (size b))
      | (IfLt _ | RecBand _) as e -> Gexpr.no_index_image e in
      IndexNodes.add seen e n; n in
  size expression

(* A serial clock extends an earlier clock by natural additions. Recognize that common case
   before rebuilding/normalizing both large trees to encode max as truncated subtraction. *)
let additive_clock_le a b =
  let seen = IndexPairs.create 32 in
  let budget = ref 512 in
  let rec check a b = match IndexPairs.find_opt seen (a,b) with
    | Some result -> result
    | None ->
      decr budget;
      if !budget < 0 then raise Exit;
      let result = equal_shared a b || match a,b with
        | Lit 0, _ -> true
        | Lit m, Lit n -> m <= n
        | Add(x,Lit m), Add(y,Lit n) when equal_shared x y -> m <= n
        | _, Add(x,Sub(y,z)) when equal_shared x z -> check a x || check a y
        | Add(x,y), Add(u,v) ->
            (check x u && check y v) || (check x v && check y u) ||
            check a u || check a v
        | Mul(x,y), Mul(u,v) ->
            (check x u && check y v) || (check x v && check y u)
        | Mul(enabled,time), _ when Loop_reservation.at_most_one enabled -> check time b
        | _, Add(x,y) -> check a x || check a y
        | _ -> false in
      IndexPairs.add seen (a,b) result; result in
  (* An optional simplification must keep the exact maximum on exhaustion. *)
  try check a b with Exit -> false

(* Exact additive decomposition, never cancellation through natural subtraction. *)
let clock_residual origin =
  let memo = IndexPairs.create 32 in
  let rec residual origin time = match IndexPairs.find_opt memo (origin,time) with
    | Some result -> result
    | None ->
      let result = if equal_shared time origin then Some (Lit 0) else
        match time, origin with
        | Lit t, Lit base when base <= t -> Some (Lit (t-base))
        | _, Lit 0 -> Some time
        | Add(a,b), Add(c,d) when equal_shared a c -> residual d b
        | Add(a,b), Add(c,d) when equal_shared a d -> residual c b
        | Add(a,b), Add(c,d) when equal_shared b c -> residual d a
        | Add(a,b), Add(c,d) when equal_shared b d -> residual c a
        | Add(a,b), _ ->
            (match residual origin a with
             | Some rest -> Some (add_normalized rest b)
             | None -> Option.map (add_normalized a) (residual origin b))
        | _ -> None in
      IndexPairs.add memo (origin,time) result;
      result in
  residual origin

(* For a proved 0/1 guard, max(t, guard*(t+duration)) = t+guard*duration.
   Keep a serial conditional clock as a sum instead of duplicating its entire
   prefix inside a maximum encoded with truncated subtraction. *)
let guarded_clock_max previous = function
  | Mul(enabled,finish) when Loop_reservation.at_most_one enabled ->
      Option.map (fun duration -> fold (Add(previous,Mul(enabled,duration))))
        (clock_residual previous finish)
  | _ -> None

let max_time_core a b =
  Compile_profile.snapshot "FORMALRV_CLOCK_MAX_SNAPSHOT" (a,b);
  let stage name f = if Sys.getenv_opt "FORMALRV_PROFILE_CLOCK"=Some "1"
    then Compile_profile.stage name f else f () in
  stage "clock maximum" (fun () ->
  let compact = stage "clock guarded prefix" (fun () -> match guarded_clock_max a b with
    | Some result -> Some result | None -> guarded_clock_max b a) in
  match compact with Some result -> result | None ->
  if stage "clock left dominated" (fun () -> additive_clock_le a b) then b
  else if stage "clock right dominated" (fun () -> additive_clock_le b a) then a else
  let a = stage "clock norm left" (fun () -> fold (norm (fold a)))
  and b = stage "clock norm right" (fun () -> fold (norm (fold b))) in
  let core a b =
    if equal_shared a b then a else
    match fold (Sub (b, a)), fold (Sub (a, b)) with
    | Lit 0, _ -> a
    | _, Lit 0 -> b
    | _ ->
        (* Both forms are exactly Nat.max, with truncated subtraction. Duplicate
           the smaller tree: copying the accumulated bound at every Seq node
           caused exponential growth across independent parameter guards. *)
        if time_expr_size a <= time_expr_size b then fold (Add (a, Sub (b, a)))
        else fold (Add (b, Sub (a, b))) in
  let rec terms acc = function
    | Add (a,b) -> terms (terms acc b) a
    | Lit 0 -> acc
    | e -> e :: acc in
  let rec remove x = function
    | [] -> None
    | y :: ys when equal_shared x y -> Some ys
    | y :: ys -> Option.map (fun rest -> y :: rest) (remove x ys) in
  let rec common shared left right = function
    | [] -> (shared,left,right)
    | x :: xs ->
        (match remove x right with
         | Some rest -> common (x::shared) left rest xs
         | None -> common shared (x::left) right xs) in
  let shared,left,right = stage "clock common terms" (fun () -> common [] [] (terms [] b) (terms [] a)) in
  let sum = List.fold_left (fun acc x -> fold (Add (acc,x))) (Lit 0) in
  (* max(c+a,c+b)=c+max(a,b). Only whole equal addends are removed;
     never cancel through a Nat subtraction or a guard multiplication. *)
  stage "clock rebuild" (fun () -> fold (Add (sum (List.rev shared), core (sum (List.rev left)) (sum right)))))

let max_time a b =
  (* Large release endpoints share their inherited schedule. Cache only this one
     maximum calculation; keeping the cache across the entire release pass is costly. *)
  if !fold_cache_enabled then max_time_core a b
  else if time_expr_size a > 1024 || time_expr_size b > 1024 then
    with_fold_cache (fun () -> max_time_core a b)
  else max_time_core a b

(* A loop whose trips start at its recorded start plus the sum of the steps before them.
   `Sys_ast.declared_step` classifies a period for the listing (`step` or `every`); it also
   calls a table-reading period a step, and the lowering records a start only for a period
   that moves with the binder (a guard's 0/1 loop, a parallel loop and a period bounded
   over its binder have none).  A period that does not mention the binder means the same
   under both readings (k equal steps sum to k times the step), so such a loop without a
   recorded start is closed like any other loop: trip k starts k periods after the first.
   A binder-dependent period without a recorded start still has no bound. *)
let stepped_loop loop = match loop with
  | ForRange (v, _, _, period, _) ->
      Sys_ast.declared_step v period && (mentions v period || known_loop_start loop <> None)
  | _ -> false

(* A completion bound for retained schedules, including an empty loop. A loop
   shifts its body by (iteration-lo)*period. Closing every body endpoint over
   the binder is conservative even when body timings vary with the iteration. *)
let rec completion_bound m call_span = function
  | Skip -> Some (Lit 0)
  | Op o -> Some (op_end m o)
  | Call (nm, args, at) -> Option.map (fun sp -> fold (Add (at, sp))) (call_span nm args)
  | Guard (_, b) | GuardNot (_, b) -> completion_bound m call_span b
  | Case (_, arms) -> List.fold_left (fun acc (_, b) ->
      match acc, completion_bound m call_span b with
      | Some a, Some e -> Some (max_time a e) | _ -> None) (Some (Lit 0)) arms
  (* Every trip fits its declared step, so everything in the loop has ended by its start plus
     the sum of the steps. *)
  | ForRange (v, lo, hi, period, _) as loop when stepped_loop loop ->
      if fold (Sub (hi, lo)) = Lit 0 then Some (Lit 0) else
      Option.map (fun start -> fold (Add (start, step_sum v lo hi period))) (known_loop_start loop)
  | Seq (a, b) ->
      (match completion_bound m call_span a, completion_bound m call_span b with
       | Some ea, Some eb -> Some (max_time ea eb)
       | _ -> None)
  | ForRange (v, lo, hi, period, b) ->
      let trips = fold (Sub (hi, lo)) in
      if trips = Lit 0 then Some (Lit 0) else
      match completion_bound m call_span b with
      | None -> None
      | Some last ->
          Option.map (fun last ->
            fold (Mul (lt_i (Lit 0) trips,
              Add (last, Mul (Sub (trips, Lit 1), period)))))
             (Gexpr.bound_over ~preserve_invariants:true ~v ~lo ~hi last)

(* Releases have zero duration but can have conservatively delayed timestamps.
   Their final horizon must still be included in the public call span. Inspect
   only release boundaries here; the lowering clock already bounds the original
   operations/calls, and recomputing their maxima duplicates large schedules. *)
let rec release_boundaries = function
    | Op {kind=ReleaseAncilla _;_} as op -> op
    | Skip | Op _ | Call _ -> Skip
    | Seq(a,b) -> (match release_boundaries a,release_boundaries b with
        | Skip,p | p,Skip -> p | a,b -> Seq(a,b))
    | Guard(selectors,body) -> (match release_boundaries body with
        | Skip -> Skip | body -> Guard(selectors,body))
    | GuardNot(selectors,body) -> (match release_boundaries body with
        | Skip -> Skip | body -> GuardNot(selectors,body))
    | ForRange(v,lo,hi,period,body) as loop -> (match release_boundaries body with
        | Skip -> Skip | body -> preserve_loop_start loop (ForRange(v,lo,hi,period,body)))
    | Case(sel,arms) -> (match List.filter (fun (_,b) -> match b with Skip -> false | _ -> true)
        (List.map (fun (k,b) -> k,release_boundaries b) arms) with
        | [] -> Skip | arms -> Case(sel,arms))

let release_completion_bound m body =
  completion_bound m (fun _ _ -> None) (release_boundaries body)

let include_release_completion m original body =
  Compile_profile.snapshot "FORMALRV_RELEASE_HORIZON_SNAPSHOT" (m,original,body);
  (* Release endpoints already share immutable clock prefixes. Identity-keyed folding
     avoids repeatedly comparing those large prefixes in the structural cache. Keep
     both caches local to this calculation; the rewrite rules and refusals are unchanged. *)
  with_physical_fold_cache (fun () ->
  with_normalization_cache (fun () ->
  with_fold_cache (fun () ->
  (* Seed the maximum with the already-known final clock. Most release endpoints
     are earlier, so there is no reason to first build their separate maximum.
     Flatten only the outer sequence; loop closing and guard handling still use
     the same completion analysis. This is just associativity of Nat.max. *)
  let maxima = IndexPairs.create 64 in
  let endpoints = FoldMemo.create 64 in
  let maximum a b = match IndexPairs.find_opt maxima (a,b) with
    | Some result -> result
    | None ->
        let result = max_time a b in
        IndexPairs.add maxima (a,b) result;
        result in
  List.fold_left (fun finish boundary ->
    match completion_bound m (fun _ _ -> None) boundary with
    | Some endpoint ->
        (* All allocations ending at one lexical boundary share its completion.
           Recomputing max with that same endpoint cannot change the answer.
           Structural equality also catches independently rebased copies. *)
        if FoldMemo.mem endpoints endpoint then finish else begin
          FoldMemo.replace endpoints endpoint ();
          maximum finish endpoint
        end
    | None -> refuse "cannot bound generated release completion in the gadget's scalar scope")
    original (List.rev (spine_of (release_boundaries body))))))

(* Factor the inherited origin before analyzing guarded endpoints. *)
let local_completion_bound m call_span p =
  (if Sys.getenv_opt "FORMALRV_RELEASE_SCOPE_SNAPSHOT" <> None then begin
    let rec calls = function
      | Call(name,args,_) -> [name,args,call_span name args]
      | Seq(a,b) -> calls a @ calls b
      | Guard(_,b) | GuardNot(_,b) | ForRange(_,_,_,_,b) -> calls b
      | Case(_,arms) -> List.concat_map (fun (_,b) -> calls b) arms
      | Skip | Op _ -> [] in
    Compile_profile.snapshot "FORMALRV_RELEASE_SCOPE_SNAPSHOT" (m,p,calls p)
  end);
  with_physical_fold_cache (fun () ->
  with_normalization_cache (fun () ->
  with_fold_cache (fun () ->
  (* A direct operation or call-return event anchors completion at this origin.
     Even an empty callee has its declared return horizon. Empty/guard-only
     scopes keep the ordinary zero-based completion convention. *)
  let anchor = List.find_map (function
    | Op op -> Some op.at | Call(_,_,at) -> Some at | _ -> None) (spine_of p) in
  (* A leading conditional block can begin before the first unconditional
     operation. Its first timestamp is a better common origin; the direct
     anchor still guarantees that adding it back cannot turn an empty scope
     into a nonzero completion. Capture and failed subtraction keep the
     original fallback below. *)
  let rec first_time = function
    | Op op -> Some op.at | Call(_,_,at) -> Some at | Skip -> None
    | Guard(_,b) | GuardNot(_,b) | ForRange(_,_,_,_,b) -> first_time b
    | Case(_,arms) -> List.find_map (fun (_,b) -> first_time b) arms
    | Seq(a,b) -> (match first_time a with Some _ as found -> found | None -> first_time b) in
  let origin = Option.bind anchor (fun _ -> first_time p) in
  match origin with
  | None | Some (Lit 0) -> completion_bound m call_span p
  | Some origin ->
    let residual = clock_residual origin in
    let pair ctor a b = match a,b with
      | Some a,Some b -> Some (ctor a b) | _ -> None in
    let rec rebase = function
      | Skip -> Some Skip
      | Op op -> Option.map (fun at -> Op {op with at}) (residual op.at)
      | Call(name,args,at) -> Option.map (fun at -> Call(name,args,at)) (residual at)
      | Seq(a,b) -> pair (fun a b -> Seq(a,b)) (rebase a) (rebase b)
      | Guard(reads,body) -> Option.map (fun body -> Guard(reads,body)) (rebase body)
      | GuardNot(reads,body) -> Option.map (fun body -> GuardNot(reads,body)) (rebase body)
      | ForRange _ as loop when stepped_loop loop -> None
      | ForRange(v,lo,hi,period,body) ->
        if mentions v origin then None else
        Option.map (fun body -> ForRange(v,lo,hi,period,body)) (rebase body)
      | Case _ -> None in
    match Compile_profile.stage "R2 release rebase" (fun () -> rebase p) with
    | None -> Compile_profile.stage "R2 release full completion" (fun () -> completion_bound m call_span p)
    | Some local -> Option.map (fun finish -> add_normalized origin finish)
        (Compile_profile.stage "R2 release local completion" (fun () -> completion_bound m call_span local)))))

(* Search the suffix in reverse: its first possible use is the last possible use
   in source order. Unknown aliases still count as uses. [first] is the allocation
   itself, so a suffix with no uses returns its allocation index. *)
let last_use_index ~first ~past_last mentions =
  let rec search j =
    if j <= first then first
    else if mentions j then j else search (j - 1)
  in
  search (past_last - 1)

(* The generated extraction frame has a flat primitive body and singleton
   private ancillas at one base plus literal offsets. Index its last uses once
   instead of rescanning every later check for every syndrome ancilla. Reject
   the fast path as soon as an alias/range/control node needs general analysis.
   Borrowed RAncPatch names are disjoint only in this private-frame ABI. *)
let private_point_uses instructions =
  let base = ref None and valid = ref true and uses = Hashtbl.create 64 in
  let coordinate s =
    if s.shi <> None then None else
    match fold s.sidx with
    | Lit offset -> Some (None,offset)
    | Var name -> Some (Some name,0)
    | Add(Var name,Lit offset) -> Some (Some name,offset)
    | _ -> None in
  Array.iteri (fun i -> function
    | Op op -> List.iter (fun s ->
        if s.sreg <> RAncPatch && reg_pretty s.sreg=reg_pretty RAnc then
          match coordinate s with
          | None -> valid:=false
          | Some(origin,offset) ->
              (match !base with None -> base:=Some origin
               | Some previous -> if previous<>origin then valid:=false);
              Hashtbl.replace uses offset i) (op.sites @ op.consumes @ op.work)
    | Skip -> ()
    | _ -> valid:=false) instructions;
  if not !valid then None else Some (fun s count ->
    if s.sreg<>RAnc || fold count<>Lit 1 then None else
    match coordinate s with
    | Some(origin,offset) when !base=Some origin -> Hashtbl.find_opt uses offset
    | _ -> None)

(* Recognize a zero-or-one allocation by its structure, never by a reserved spelling.
   Its body must not depend on the private loop binder; a genuine repeated allocation
   remains inside its lexical frame and is released there. *)
let allocation_presence program = match Ancilla_prepare.allocation program with
  | Some region -> Some region
  | None -> match program with
  | ForRange (binder,Lit 0,present,_,Op
      {kind=RequestAncilla count;sites=[site];at;reads=[];writes=[];work=[];consumes=[]})
      when allocation_count_equal present (Sub(Lit 1,Sub(Lit 1,count))) &&
        not(List.exists (mention_test binder)
          (count :: at :: site.sidx :: Option.to_list site.shi)) ->
      Some(present,count,site)
  | _ -> None

let release_at_last_use ?scope_end ?recursive_owner ?(scalar_scope=[]) ?(call_span = emitted_call_span)
    ?(private_extraction_frame = false)
    (m : machine) (p : prog) : prog =
  let clock = memoized_fold () in
  let end_of op = add_normalized (clock op.at) (clock (hold_idx m op.kind)) in
  let rec release ?scope_end scope p =
  (* Most allocations end at a primitive instruction. Compute a whole-scope bound
     only when a last use in a call/loop/guard actually requires that fallback. *)
  let finish = lazy (match scope_end with Some t -> Some t
    | None -> Compile_profile.stage "R2 release scope bound"
          (fun () -> local_completion_bound m call_span p)) in
  let xs =
    List.rev_map
      (fun x ->
        match x with
        | ForRange _ when Option.is_some (allocation_presence x) -> x
        | ForRange (v, lo, hi, per, b) ->
            (* A singleton branch in a recursive gadget uses its parent's clock
               frame, with no iteration shift. Reusing that known upper end
               avoids reconstructing a maximum over the entire recursive body.
               Other loops retain their independently computed scope bound. *)
            let child_end=match known_loop_end x with
              | Some finish->Some finish
              | None->match recursive_owner,scope_end with
              | Some _,Some finish when fold lo=Lit 0 &&
                  Loop_reservation.at_most_one(fold hi) && not(mentions v finish) ->
                    Some finish
              | _ -> None in
            preserve_loop_start x (ForRange (v, lo, hi, per,
              release ?scope_end:child_end (v :: scope) b))
        (* **This PASS did not enter a guarded block**, so every `request_ancilla`
           inside one was never released.  `mentions` and `has_release` beside it
           both recurse into `Guard`; only this one fell through `| y -> y` — an
           omission from the day the constructor landed.  Measured: Grover has
           28 guarded merges whose `count=45` corridors were requested and never
           returned, so `peak_qubits` could only ever rise. *)
        | Guard (sel, b) -> Guard (sel,
            release ?scope_end:(if recursive_owner=None then None else scope_end) scope b)
        | Case (sel, arms) -> Case (sel, List.map (fun (k, b) -> k, release scope b) arms)
        | y -> y)
      (spine_of p) |> List.rev
  in
  (* Children are completed before opening this cache. Share normalized addresses
     among allocations in this lexical frame, without retaining a whole gadget tree. *)
  with_fold_cache (fun () ->
  let arr = Array.of_list xs in
  let n = Array.length arr in
  let indexed_uses = if private_extraction_frame then private_point_uses arr else None in
  (* Per-position lists preserve the old reverse-allocation order for releases
     sharing an insertion point, without rescanning all releases for every node. *)
  let inserts = Array.make n [] in
  let place_return i cnt b wrap = Compile_profile.stage "R2 release allocation" (fun () ->
    let mentions = band_use_test ~private_extraction_frame b cnt in
    let last = Compile_profile.stage "R2 release search" (fun () ->
      match Option.bind indexed_uses (fun lookup -> lookup b cnt) with
      | Some last -> max i last
      | None -> last_use_index ~first:i ~past_last:n (fun j -> mentions arr.(j))) in
    let insert at index =
      inserts.(index) <- wrap (Op (mk (ReleaseAncilla cnt) ~at ~sites:[b])) :: inserts.(index) in
    Compile_profile.stage "R2 release endpoint" (fun () -> match arr.(last) with
    | Op op when Sys_ast.background_maintenance () ->
        (* Scratch (FORMALRV_BACKGROUND=1): listing order is not time order once
           merged rounds start the ancilla's own check early, so the return waits
           for the latest end among all primitive uses, not the last-listed one. *)
        (* Only ends whose difference folds to a literal are compared; an
           incomparable pair keeps the last-listed end, as before. *)
        let later a b =
          let a', b' = cancel_equal_addends (fold a) (fold b) in
          match fold a', fold b' with
          | Lit x, Lit y -> if x > y then a else b
          | _ -> b in
        let latest = ref (end_of op) in
        for j = i to last - 1 do
          match arr.(j) with
          | Op o when mentions arr.(j) -> latest := later (end_of o) !latest
          | _ -> ()
        done;
        insert !latest last
    | Op op -> insert (end_of op) last
    | _ ->
        (match Lazy.force finish with
         | Some t -> insert t (n-1)
         | None -> Hashtbl.replace unreleased (site_pretty b) ()))) in
  Array.iteri
    (fun i x ->
      match x with
      (* A workspace is an allocation too.  A `request_magic` opens `work` for the whole
         distillation and nothing names those qubits again, so its last use is this
         instruction and the release lands at `at + magic_state_latency_ns` — the factory is
         busy for exactly as long as it takes to produce the state. *)
      | Op ({ kind = RequestMagic _; work; _ } as o) ->
          let t = end_of o in
          List.iter (fun w ->
            let cnt = match w.shi with
              | Some h -> fold (Sub (Add (h, Lit 1), w.sidx))
              | None -> Lit 1 in
            inserts.(i) <- Op (mk (ReleaseAncilla cnt) ~at:t ~sites:[w]) :: inserts.(i)) work
      | Op { kind = RequestAncilla cnt; sites = [ b ]; _ } ->
          place_return i cnt b (fun release -> release)
      | ForRange _ -> (match allocation_presence x with
        | None -> ()
        | Some (present,cnt,b) ->
          (* The allocation's lexical guard does not end its lifetime. Its
             matching conditional return follows the final enclosing use. *)
          place_return i cnt b (fun release ->
            let at = match release with Op op -> op.at | _ -> assert false in
            let binder = fresh_binder scope "rv_release_present"
              (present :: cnt :: at :: b.sidx :: Option.to_list b.shi) in
            ForRange (binder, Lit 0, present, Lit 0, release)))
      | _ -> ())
    arr;
  let result = ref [] in
  Array.iteri (fun i x -> result := List.rev_append (x :: inserts.(i)) !result) arr;
  let result=unspine (List.rev !result) in
  result)
  in with_physical_fold_cache(fun () -> with_normalization_cache(fun () ->
    release ?scope_end scalar_scope p))

(* ── §5.  The entry point. ───────────────────────────────────────────────── *)

(* A gadget's declared totals must include what its calls consume.

   It was `totals_of body` - `totals_env []`, an EMPTY gadget table - so every
   `Call` arm found no callee and contributed zero.  The program header, built
   with `totals_env gadgets body`, composed them properly.  So two headers in one
   file meant different things: a gadget that calls nothing declared its true
   cost, and a gadget that calls something declared only the part outside the
   call.  Measured on primer: `gadget probe` declared `anc: 42` and consumed
   195; `c: 9` against 267 bits actually written.

   The owner's words are "total number of ... used in this gadget", and running a
   gadget runs its callees.  `check_declared` grounds the body, expands the calls
   and counts distinct integers, so the two computations are independent and the
   disagreement was visible the moment the check existed. *)
(* ── §4b.  The span of a self-recursive gadget.  ─────────────────────────

   A `.qec` gadget may call ITSELF.  `unaryQROMSegCoh` does, twice per level, in
   both GE2021 and CainXu2026 (and in Lookup / LookupLegacy, which share the
   gadget) — it is the address-decode tree of a unary QROM.  Its span is therefore
   not a number that one left-to-right pass can read off a table: it is a
   recurrence.  Lowering the body with the self-call priced at a fresh symbol `X`
   gives

       T(X)  =  G  +  k * X

   and the span is the fixed point of `S(dv) = T(S(dv - 1))` with `S(0) = 0`, i.e.

       S(dv) = A * (K^dv - 1) / (K - 1)        K >= 2
       S(dv) = A * dv                          K  = 1

   `G` AND `k` carry the guard.  R1.6 lowers the recursion's base case as a
   guard loop `for rv_g0 < [dv >= 1]`, so what comes back is `G = [dv>=1]*A` and
   `k = [dv>=1]*K`, not `A` and `K`.  Substituting a concrete `dv >= 1` collapses
   the bracket to 1 and recovers both. These samples only propose coefficients.
   A symbolic recursive-cost variable must additionally admit a structural affine
   decomposition, with no residual positive-depth dependence and no base-case recursion.

   Every step is checked against the lowering, not assumed:
     - `X` must occur structurally affinely after simplifying the positive-depth guard
     - the resulting level cost and branching factor must be depth-free
     - the branching factor must be a literal and depth-free
     - the base case may have cost B, but must have recursive coefficient zero
   and `Div` is exact here: `K^dv - 1` is divisible by `K - 1` for every `K`, so
   the floor division in `idx` loses nothing. *)

(** **Bound away a table read.**

    A QROM's leaf cost depends on the table, so its span is not a function of
    the parameters alone.  `unaryQROMSegCoh`'s base case costs
    `W*(T[tOff + base]/2^(W - 1 - j)%2 * 282725)` — the leaf emits work only where a
    table bit is set, and each of the `2^d` leaves reads a DIFFERENT entry.  No
    closed form over `idx` can express that: there is no summation operator, and a
    single expression instantiated once at the top-level call cannot vary per leaf.

    So the span becomes a **bound**, which is what the layer already asks for.
    `QParamSpecSys.gadgetSpanOK` compares `makespan(body) <= span` — `<=`, not `=`,
    and its docstring says slack is "safe in the direction that over-charges".  A
    table bit is at most 1, so `e % m <= m - 1` bounds every such term, and the
    result is the schedule in which EVERY table entry is set: the worst case.

    An `Arr` that is not under a `Mod` is refused, not guessed.  A bare table
    entry has no known maximum and inventing one would put a number in the artifact
    that nothing justifies. *)
let rec has_arr : idx -> bool = function
  | Arr _ | TableMax _ -> true
  | Lit _ | Var _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      has_arr a || has_arr b
  | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e

let rec bound_arr ~(who : string) (e : idx) : idx =
  match e with
  | Mod (a, Lit m) when has_arr a && m >= 1 -> Lit (m - 1)
  | TableMax (nm, bound) -> TableMax (nm, bound)
  | Arr (nm, _) ->
      refuse
        "gadget `%s`: its cost depends on the table entry `%s[...]` outside any          `%% m`, so it has no known maximum and its span cannot be bounded."
        who nm
  | Lit _ | Var _ -> e
  | Add (a, b) -> Add (bound_arr ~who a, bound_arr ~who b)
  (* Subtraction reverses the right operand's order. Replacing it by an upper
     bound can underestimate the whole cost; zero is its safe natural lower bound. *)
  | Sub (a, b) -> Sub (bound_arr ~who a, if has_arr b then Lit 0 else b)
  | Mul (a, b) -> Mul (bound_arr ~who a, bound_arr ~who b)
  | Pow (_, b) when has_arr b ->
      refuse "gadget `%s`: table-dependent exponent has no established monotone cost bound" who
  | Pow (a, b) -> Pow (bound_arr ~who a, b)
  | Div (a, b) ->
      if has_arr b then bound_arr ~who a else Div (bound_arr ~who a, b)
  | Mod (a, b) ->
      if has_arr a || has_arr b then bound_arr ~who a else Mod(a,b)
  | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e

(** The formal a self-call decrements, as a position in the formal list.
    EVERY self-call must decrement the SAME formal by ONE.  Two different
      decrementing positions are two different recursions and this solver refuses
      rather than picking one. *)
let rec self_call_args (self : string) (p : Qec_ast.prog) : idx list list =
  match p with
  | Qec_ast.Skip | Qec_ast.Stmt _ -> []
  | Qec_ast.Seq (a, b) -> self_call_args self a @ self_call_args self b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> self_call_args self b
  | Qec_ast.Call (nm, args) ->
      if String.equal nm self then [ args ] else []

let is_self_recursive (g : Qec_ast.gadget) : bool =
  self_call_args g.Qec_ast.gname g.Qec_ast.gbody <> []

(** The single formal every self-call decrements by one.  `None` if there is not
    exactly one such position, agreed by every self-call. *)
let depth_formal (g : Qec_ast.gadget) : string option =
  let fname = function Qec_ast.FIdx v -> Some v | Qec_ast.FFam _ -> None in
  let formals = List.filter_map fname g.Qec_ast.gformals in
  let calls = self_call_args g.Qec_ast.gname g.Qec_ast.gbody in
  (* The argument list includes the register formals, which `formals` does not,
     so positions are compared against the full formal list. *)
  let allf = List.map (function Qec_ast.FIdx v -> v | Qec_ast.FFam (_, _, v) -> v)
               g.Qec_ast.gformals in
  let dec_positions (args : idx list) : int list =
    List.filteri (fun _ _ -> true) args
    |> List.mapi (fun i a ->
           match (fold a, List.nth_opt allf i) with
           | Sub (Var v, Lit 1), Some fv when String.equal v fv -> Some i
           | _ -> None)
    |> List.filter_map (fun x -> x)
  in
  match calls with
  | [] -> None
  | first :: rest ->
      let p0 = dec_positions first in
      if List.exists (fun a -> dec_positions a <> p0) rest then None
      else (match p0 with
            | [ i ] -> (match List.nth_opt allf i with
                        | Some v when List.mem v formals -> Some v
                        | _ -> None)
            | _ -> None)

(** The closed form, with a structural check of the proposed recurrence.
    [span_at x] must lower the gadget's body with the self-call priced at [x] and
    return the resulting clock. *)
(* Exact simplification under depth > 0. A residual depth occurrence is refused;
   agreement at depths 1 and 2 is not evidence about depth 3 or any later depth. *)
let rec positive_lower depth = function
  | Lit n -> n
  | Var v when v = depth -> 1
  | Add(a,b) -> checked_add (positive_lower depth a) (positive_lower depth b)
  | Mul(a,b) -> checked_mul (positive_lower depth a) (positive_lower depth b)
  | _ -> 0

let positive_depth ?(memo=IndexNodes.create 256) depth expression =
  let rec go expression = match IndexNodes.find_opt memo expression with
    | Some result -> result
    | None -> let result = step expression in
        IndexNodes.add memo expression result; result
  and step expression = match expression with
  | Sub (Lit 1, Var v) when v = depth -> Lit 0
  | Lit _ | Var _ -> expression
  | Add (a,b) -> fold (Add(go a,go b))
  | Sub (a,b) ->
      let a,b = go a,go b in
      (match a with
       | Lit n when n <= positive_lower depth b -> Lit 0
       | _ -> fold (Sub(a,b)))
  | Mul (a,b) -> fold (Mul(go a,go b))
  | Pow (a,b) -> fold (Pow(go a,go b))
  | Div (a,b) -> fold (Div(go a,go b))
  | Mod (a,b) -> fold (Mod(go a,go b))
  | Arr (name,i) -> Arr(name,go i)
  | TableMax (name,i) -> TableMax(name,go i)
  | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e
  in with_physical_fold_cache(fun () -> with_fold_cache(fun () -> go expression))

(* Structural affine decomposition: no finite samples establish linearity.
   Truncated subtraction involving the recursive cost is deliberately unsupported. *)
let affine_cost ?(memo=IndexNodes.create 256) variable expression =
  let occurs = mention_test variable in
  let rec go e = match IndexNodes.find_opt memo e with
    | Some result -> result
    | None -> let result = step e in IndexNodes.add memo e result; result
  and step e =
    if not (occurs e) then Some(e,Lit 0) else
    match e with
    | Var v when v = variable -> Some(Lit 0,Lit 1)
    | Add(a,b) ->
        (match go a,go b with
         | Some(a,k),Some(b,l) -> Some(fold(Add(a,b)),fold(Add(k,l)))
         | _ -> None)
    | Mul(a,b) when not (occurs a) ->
        Option.map (fun (b,k) -> fold(Mul(a,b)),fold(Mul(a,k))) (go b)
    | Mul(a,b) when not (occurs b) ->
        Option.map (fun (a,k) -> fold(Mul(a,b)),fold(Mul(k,b))) (go a)
    | _ -> None
  in go expression

(* An upper bound independent of changing recursive arguments. Natural monus
   and division are antitone in their right operand; only zero is used as a
   replacement lower bound. Bare changing values have no finite bound. This
   also covers address-dependent 0/1 selectors and table bits without assuming
   that every recursive node reads the same address. *)
let bound_dynamic ?(memo=IndexNodes.create 256) ~who ~unstable =
  let tests=List.map mention_test unstable in
  let array_memo=IndexNodes.create 256 in
  let rec array e=match IndexNodes.find_opt array_memo e with
    | Some found->found
    | None->let found=match e with
        | Arr _|TableMax _->true | Lit _|Var _->false
        | Add(a,b)|Sub(a,b)|Mul(a,b)|Div(a,b)|Mod(a,b)|Pow(a,b)->array a || array b
        | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e in
      IndexNodes.add array_memo e found;found in
  let dynamic e = array e || List.exists (fun occurs -> occurs e) tests in
  let rec go e = match IndexNodes.find_opt memo e with
    | Some result -> result
    | None -> let result=fold(step e) in IndexNodes.add memo e result; result
  and step e = if not(dynamic e) then e else match e with
    | Lit _ -> e
    | Var v -> refuse "gadget `%s`: recursive cost has no uniform bound for changing parameter `%s`" who v
    | Arr(name,_) | TableMax(name,_) ->
        refuse "gadget `%s`: recursive cost has an unbounded changing table read `%s`" who name
    | Add(a,b) -> Add(go a,go b)
    | Mul(a,b) -> Mul(go a,go b)
    | Sub(a,b) -> Sub(go a,if dynamic b then Lit 0 else b)
    | Div(a,b) -> if dynamic b then go a else Div(go a,b)
    | Mod(_,Lit modulus) when modulus>0 -> Lit(modulus-1)
    | Mod(a,_) -> go a
    | Pow(_,b) when dynamic b ->
        refuse "gadget `%s`: recursive cost has an unbounded changing exponent" who
    | Pow(a,b) -> Pow(go a,b)
    | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e
  in go

(* Unlike the exact affine decomposition above, this may overcharge a maximum
   or a truncated difference. Coefficients remain literal nonnegative counts.
   No multiplication of two child-cost-dependent terms is accepted. *)
let affine_envelope variable expression =
  let occurs=mention_test variable in
  let memo=IndexNodes.create 256 in
  let maximum a b=fold(Add(a,Sub(b,a))) in
  let rec go e = match IndexNodes.find_opt memo e with
    | Some result -> result
    | None -> let result=step e in IndexNodes.add memo e result; result
  and pair a b f = match go a,go b with
    | Some(a,k),Some(b,l) -> Some(f a k b l) | _ -> None
  and step e = if not(occurs e) then Some(e,0) else match e with
    | Var v when v=variable -> Some(Lit 0,1)
    | Add(a,Sub(b,c)) when equal_shared a c ->
        pair a b (fun a k b l -> maximum a b,max k l)
    | Add(a,b) -> pair a b (fun a k b l -> fold(Add(a,b)),checked_add k l)
    | Sub(a,b) -> Option.map(fun(a,k) ->
        let lower_coefficient=match affine_cost variable b with
          | Some(_,coefficient) -> (match fold coefficient with Lit n->n | _->0)
          | None -> 0 in
        a,max 0(k-lower_coefficient)) (go a)
    | Mul(Lit n,b) | Mul(b,Lit n) ->
        Option.map(fun(a,k)->fold(Mul(Lit n,a)),checked_mul n k) (go b)
    | _ -> None
  in go expression

(* A pointwise upper bound that is monotone in one natural rank. Other
   parameters stay fixed across the recursive edge. Dropping a varying
   subtrahend/denominator is conservative; powers use a base of at least one. *)
let monotone_rank_bound rank expression =
  let occurs=mention_test rank and memo=IndexNodes.create 128 in
  let rec go e=match IndexNodes.find_opt memo e with
    | Some bound->bound
    | None->let bound=fold(step e) in IndexNodes.add memo e bound;bound
  and step e=if not(occurs e) then e else match e with
    | Var _|Lit _ -> e
    | Add(a,b)->Add(go a,go b)
    | Mul(a,b)->Mul(go a,go b)
    | Sub(a,b)->Sub(go a,if occurs b then Lit 0 else b)
    | Div(a,b)->if occurs b then go a else Div(go a,b)
    | Mod(a,_) -> go a
    | Pow(a,b)->let a=go a in Pow(Add(a,Sub(Lit 1,a)),go b)
    | Arr _|TableMax _->refuse "recursive rank bound requires table-independent costs"
    | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e
  in go expression

let solve_bounded_self_spans ?(avoid=[]) ?(allow_rank=false) ~gname ~dv ~unstable spans_at =
  with_physical_fold_cache(fun () -> with_normalization_cache(fun () -> with_fold_cache(fun () ->
  let rec fresh n = let variable="rv_recursive_bound"^string_of_int n in
    if List.mem variable (dv::unstable @ avoid) then fresh(n+1) else variable in
  let variable=fresh 0 in
  let symbolics=spans_at(Var variable) in
  let positive_memo=IndexNodes.create 256 and bound_memo=IndexNodes.create 256
  and affine_memo=IndexNodes.create 256 and seen=FoldMemo.create 256
  and base_memo=IndexNodes.create 256 in
  let unstable=if allow_rank then List.filter((<>)dv) unstable else dv::unstable in
  let bound=bound_dynamic ~memo:bound_memo ~who:gname ~unstable in
  let coefficients symbolic =
  let base=Compile_profile.stage "R2 recursive endpoint base" (fun()->fold(subst_idx ~memo:base_memo [dv,Lit 0] symbolic)) in
  if mention_test variable base then
    refuse "gadget `%s`: recursive base case still depends on child cost" gname;
  let positive=Compile_profile.stage "R2 recursive endpoint positive" (fun()->positive_depth ~memo:positive_memo dv symbolic) in
  let bounded=Compile_profile.stage "R2 recursive endpoint bound" (fun()->bound positive) in
  let a,k=Compile_profile.stage "R2 recursive endpoint affine" (fun()->match affine_cost ~memo:affine_memo variable bounded with
    | Some(a,k) -> (match fold(norm k) with Lit k -> a,k | _ ->
        refuse "gadget `%s`: recursive branching bound is not a literal" gname)
    | None -> (match affine_envelope variable bounded with
        | Some pair -> pair
        | None -> refuse "gadget `%s`: recursive span has no structural affine upper bound" gname)) in
  a,k,bound base in
  (* max_i(A_i+K_i*X) <= max_i(A_i)+max_i(K_i)*X. Work on each
     endpoint separately: a giant maximum of inherited clocks obscures the
     affine structure and duplicates the same schedule many times. *)
  let a,k,b=List.fold_left(fun ((a,k,b) as previous) symbolic ->
    if FoldMemo.mem seen symbolic then previous else begin
      FoldMemo.replace seen symbolic ();
      let next,coefficient,base=coefficients symbolic in
      Compile_profile.stage "R2 recursive endpoint maximum" (fun()->
        max_time a next,max k coefficient,max_time b base)
    end) (Lit 0,0,Lit 0) symbolics in
  let positive_flag=fold(Sub(Lit 1,Sub(Lit 1,Var dv))) in
  let zero_flag=fold(Sub(Lit 1,Var dv)) in
  let result=if allow_rank && mention_test dv a then begin
    (* Every node at rank r<=d costs at most F(d). There are at most
       1+K+...+K^d nodes. Monotonicity also covers the deliberately padded
       child frames emitted at rank d-1, not merely an ideal unpadded tree. *)
    let f=fold(Add(monotone_rank_bound dv a,b)) in
    let nodes=match k with
      | 0->Lit 1 | 1->Add(Var dv,Lit 1)
      | k when k>=2->Div(Sub(Pow(Lit k,Add(Var dv,Lit 1)),Lit 1),Lit(k-1))
      | _->refuse "gadget `%s`: negative recursive branching bound" gname in
    Mul(f,nodes)
  end else match k with
    | 0 -> Add(Mul(positive_flag,a),Mul(zero_flag,b))
    | 1 -> Add(Mul(a,Var dv),b)
    | k when k>=2 -> Add(Div(Mul(a,Sub(Pow(Lit k,Var dv),Lit 1)),Lit(k-1)),
                         Mul(Pow(Lit k,Var dv),b))
    | _ -> refuse "gadget `%s`: negative recursive branching bound" gname in
  fold result)))

let solve_bounded_self_span ?avoid ?allow_rank ~gname ~dv ~unstable span_at =
  solve_bounded_self_spans ?avoid ?allow_rank ~gname ~dv ~unstable
    (fun x->[span_at x])

let recursive_release_endpoints body =
  let unique expressions =
    let seen=FoldMemo.create 64 in
    List.filter(fun expression -> if FoldMemo.mem seen expression then false else
      (FoldMemo.replace seen expression ();true)) expressions in
  let rec collect = function
    | Op {kind=ReleaseAncilla _;at;_}->[at]
    | Skip|Op _|Call _->[]
    | Seq(a,b)->collect a @ collect b
    | Guard(_,body) | GuardNot(_,body)->collect body
    | Case(_,arms)->List.concat_map (fun (_,b) -> collect b) arms
    | ForRange(v,lo,hi,period,_) as loop when stepped_loop loop ->
        if fold(Sub(hi,lo))=Lit 0 then [] else (match known_loop_start loop with
          | Some start -> [fold (Add (start, step_sum v lo hi period))]
          | None -> refuse "recursive release endpoint: step loop `%s` has no recorded start" v)
    | ForRange(v,lo,hi,period,body)->
        let trips=fold(Sub(hi,lo)) in
        if trips=Lit 0 then [] else List.map(fun endpoint ->
          match Gexpr.bound_over ~preserve_invariants:true ~v ~lo ~hi endpoint with
          | None->refuse "recursive release endpoint has no closed bound for loop `%s`" v
          | Some last->fold(Mul(lt_i (Lit 0) trips,
              Add(last,Mul(Sub(trips,Lit 1),period))))) (unique(collect body))
  in collect body

let changing_self_parameters (g:Qec_ast.gadget) =
  let formals=List.map(function Qec_ast.FIdx v|Qec_ast.FFam(_,_,v)->v) g.gformals in
  let calls=self_call_args g.gname g.gbody in
  List.iter(fun args -> if List.length args<>List.length formals then
    refuse "gadget `%s`: recursive call has wrong arity" g.gname) calls;
  List.filteri(fun i formal -> List.exists(fun args ->
    not(equal_shared (fold(List.nth args i)) (Var formal))) calls) formals

let rec recursive_bound_binders = function
  | Qec_ast.Skip | Qec_ast.Stmt _ | Qec_ast.Call _ -> []
  | Qec_ast.Seq(a,b) -> recursive_bound_binders a @ recursive_bound_binders b
  | Qec_ast.Guard(_,body) -> recursive_bound_binders body
  | Qec_ast.ForRange(v,_,_,body) -> v::recursive_bound_binders body

let solve_self_span ~(gname : string) ~(dv : string) (span_at : idx -> idx) : idx =
  let subst_d k e = fold (subst_idx [ (dv, Lit k) ] e) in
  let t0 = fold (span_at (Lit 0)) and t1 = fold (span_at (Lit 1))
  and t2 = fold (span_at (Lit 2)) in
  (* linearity in X, checked at the concrete depths the closed form is read at *)
  (* Symbolically too, not only at literals.  The SPAN of every corpus gadget
     grounds to a numeral, so requiring three `Lit`s cost nothing while this
     solver was span-only.  A width does not — `unaryQROMSegCoh`'s physical
     ancilla total carries `W` — and `| _ -> false` then refused a recurrence that
     is perfectly linear.  The second differences are compared as expressions,
     which is the same test where both happen to be numerals. *)
  let lin_ok =
    List.for_all
      (fun d ->
        match (subst_d d t0, subst_d d t1, subst_d d t2) with
        | Lit a, Lit b, Lit c -> b - a = c - b
        | a, b, c ->
            pp (norm (fold (Sub (b, a)))) = pp (norm (fold (Sub (c, b)))))
      [ 1; 2 ]
  in
  if not lin_ok then
    refuse
      "gadget `%s` is self-recursive and its span is not LINEAR in the recursive        call's cost, so `S(%s) = A + K*S(%s-1)` is not the recurrence it satisfies.        Refusing rather than emitting a span that is wrong at every depth."
      gname dv dv;
  let a1 = subst_d 1 t0 and a2 = subst_d 2 t0 in
  let k1 = fold (Sub (subst_d 1 t1, subst_d 1 t0))
  and k2 = fold (Sub (subst_d 2 t1, subst_d 2 t0)) in
  let rec fresh suffix =
    let name = "rv_recursive_cost" ^ string_of_int suffix in
    if name = dv || List.exists (mention_test name) [t0;t1;t2] then fresh (suffix+1)
    else name in
  let variable = fresh 0 in
  let symbolic = fold (span_at (Var variable)) in
  let positive = positive_depth dv symbolic in
  let same a b = equal_shared (norm (fold a)) (norm (fold b)) in
  (match affine_cost variable positive, affine_cost variable (subst_d 0 symbolic) with
   | Some(a,k),Some(b,z) when not (mention_test dv positive) &&
       same a a1 && same k k1 && same b (subst_d 0 t0) && same z (Lit 0) -> ()
   | _ -> refuse
       "gadget `%s`: recursive cost lacks a structural affine identity for every positive depth and a nonrecursive base case; finite depth probes are insufficient"
       gname);
  (* The base case is `S(0)`, and it need not be zero.  R1.6 lowers the two arms
     of the recursion as complementary guard loops — `for rv_g0 < [dv >= 1]` and
     `for rv_e0 < [dv = 0]` — so probing at `dv = 0` runs the leaf arm alone and
     probing at `dv = 1` runs the RECURSIVE arm alone.  `t0|dv=0` is therefore
     exactly `B` and `t0|dv=1` exactly `A`, with no algebra needed to separate them.
     Bounded, because a QROM leaf's cost depends on the table. *)
  let b0 = bound_arr ~who:gname (subst_d 0 t0) in
  if pp a1 <> pp a2 then
    refuse
      "gadget `%s`: the cost of ONE level depends on the depth `%s` (`%s` at 1,        `%s` at 2).  The closed form assumes a level costs the same at every depth."
      gname dv (pp a1) (pp a2);
  ignore b0;
  if pp k1 <> pp k2 then
    refuse
      "gadget `%s`: the number of recursive calls per level depends on the depth        `%s` (`%s` at 1, `%s` at 2)."
      gname dv (pp k1) (pp k2);
  (* `S(dv) = A*(K^dv - 1)/(K - 1)  +  K^dv * B`.
     The first term is the internal nodes of the recursion tree, the second its
     `K^dv` leaves.  Check: `S(0) = B`; `S(1) = A + K*B`; `S(2) = A(1+K) + K^2*B`. *)
  let a1 = bound_arr ~who:gname a1 in
  match k1 with
  | Lit 0 -> fold (Add (a1, b0))
  | Lit 1 -> fold (Add (Mul (a1, Var dv), b0))
  | Lit kk when kk >= 2 ->
      (* (K-1) | (K^dv - 1) for every K, so the floor division is exact. *)
      fold
        (Add
           ( Div (Mul (a1, Sub (Pow (Lit kk, Var dv), Lit 1)), Lit (kk - 1))
           , Mul (Pow (Lit kk, Var dv), b0) ))
  | _ ->
      refuse
        "gadget `%s`: the branching factor of its recursion is `%s`, not a literal,          so the closed form of `S(%s)` cannot be written."
        gname (pp k1) dv

(** The authored machine, rendered as the `machine { … }` block the language already
    defines.  Key order and spelling are `renderMachine`'s (`FormalRV/QParamSpecSys/Core/Spec/ResourceLine.lean`), so a
    listing this compiler writes is readable by the checker written for hand-authored ones.

    Only what the source declared is emitted.  A field the author did not declare is
      omitted, not defaulted: `#sys_resource` then refuses the listing for not declaring its
      atomic timing parameters, which is the correct outcome for a machine whose value nobody
      has sourced.  Filling the gap from `default_machine` would put a number in the artifact
      that no paper and no author stands behind -- the exact substitution this layer exists to
      prevent. *)
let machine_block (kvs : (string * int) list) : string list =
  if kvs = [] then []
  else
    let ren =
      [ ("qubits", "qubits"); ("decoders", "decoders"); ("factories", "factories")
      ; ("bandwidth", "bandwidth"); ("routes", "routes")
      ; ("classical_data_bandwidth", "classical_data_bandwidth")
      ; ("qubit_routing_bandwidth", "qubit_routing_bandwidth")
      ; ("ancilla_bandwidth", "ancilla_bandwidth")
      ; ("max_parallel_gates", "max_parallel_gates")
      ; ("decoder_bandwidth", "decoder_bandwidth")
      ; ("gate1q", "gate1q_ns"); ("gate2q", "gate2q_ns"); ("measure", "measure_ns")
      ; ("request_ancilla", "reset_ns"); ("transit", "route_latency_ns")
      ; ("react", "decoder_latency_ns"); ("request_magic", "magic_state_latency_ns")
      ; ("pauli_frame_update", "pauli_frame_update_ns")
      ; ("classical_memory", "classical_memory")
      ; ("decoder_window_rounds", "decoder_window_rounds") ]
    in
    let fields =
      List.filter_map
        (fun (src, out) ->
          match List.assoc_opt src kvs with
          | Some v -> Some (Printf.sprintf "%s: %d %s" out v (Machine_decl.unit_for out))
          | None -> None)
        ren
    in
    if fields = [] then []
    else
      [ "# THE MACHINE THIS LISTING IS COMPILED FOR.  Declared by the SOURCE (its `machine`"
      ; "# declaration), with explicit units normalized to ns; demand is checked against it."
      ; "machine { " ^ String.concat ", " fields ^ " }" ]

(** The authored obligation block, carried and not computed.

    [!!!] there is no rendering here and there must not be.  `machine_block` above
      maps the source's `key=value` spelling onto the artifact's `key: value` one
      through a rename table; that is shipped, and a table is a thing that can
      drift.  This carries the author's own line, so the source text and the
      artifact text are the same text and there is nothing to drift.

    And nothing is derived.  `Spec.lean`'s `renderSpecOf` can print the bounds a
      listing computes, and printing those into the artifact would make
      `#sys_resource` compare the schedule against itself — `x = x` wearing a
      proof's clothes.  The obligations must come from a human, which is why the
      only input here is the line the human wrote.

    No block unless the source declares one.  `#sys_resource` then refuses the
      listing for stating no obligation, which is the correct outcome for a
      listing nobody has made a claim about. *)
let spec_block (sline : string option) : string list =
  match sline with
  | None -> []
  | Some l ->
      [ "# THE OBLIGATIONS THIS LISTING CLAIMS.  Declared by the SOURCE (its `spec { … }`"
      ; "# line) and carried here VERBATIM — never computed, or the check would be circular."
      ; String.trim l ]

let compile ~m ?factory ?maintenance_contract ?extraction_contract ?(outline_preparations=false)
    ?on_unproved_family_extent
    ?(mkvs = []) ?(sline = None) ?(contracts = []) (code : Code.block)
    (f : Qec_ast.qec_file) : sys_file =
  (* Frames conditioned on a negated selector are XORs of positive ones. *)
  let f = Qec_ast.expand_negated_frames_file f in
  List.iter(fun g ->
    if Sys_ast.extraction_role g.Qec_ast.gname<>None ||
       Sys_ast.has_prefix "rv_maintenance_" g.gname then
      refuse "gadget %s shadows a compiler extraction helper" g.gname) f.gadgets;
  let families=if Qec_families.is_multi f then
    Some(try Qec_families.admit f with Qec_families.Invalid message->refuse "%s" message)
    else None in
  if families<>None && not(List.mem code f.codes) then refuse "supplied code differs from the QEC declarations";
  let code=match families with None->code | Some fs ->
    (match List.find_opt(fun (x:Qec_families.family)->x.name="LogicalAncilla") fs with
      | Some x->x.code | None->code) in
  if families<>None && (maintenance_contract<>None || extraction_contract<>None || outline_preparations) then
    refuse "mapped families currently require explicit extraction circuits without preparation outlining";
  let code_of_family=Option.map Qec_families.code families in
  validate_machine_declaration m mkvs;
  (match maintenance_contract,extraction_contract with
   | Some a,Some b when a<>b -> refuse "extraction and maintenance contracts must agree"
   | _ -> ());
  Option.iter (fun profile ->
    if not(Extraction_contract.valid profile) || profile.code<>code then
      refuse "extraction contract does not bind the declared signed code") extraction_contract;
  Option.iter (fun profile ->
    if not(Extraction_contract.valid profile) || profile.code<>code then
      refuse "maintenance contract does not bind the declared signed code") maintenance_contract;
  List.iter (fun (g : Qec_ast.gadget) ->
    if canonical_extraction_call g.gname <> g.gname then
      refuse "gadget `%s` collides with a compiler-owned maintenance frame" g.gname)
    f.Qec_ast.gadgets;
  if families=None && f.Qec_ast.codes <> [code] then
    refuse "R2 requires exactly the code declaration supplied by its QEC input; an external or different stabilizer/logical specification cannot replace it";
  let wf = Compile_profile.stage "R2 code definition check" (fun () -> Code.check_wf code) in
  if not wf.Code.wf_ok then
    refuse "declared stabilizer code is not well formed: %s" (String.concat "; " wf.Code.wf_notes);
  (match Qec_scalar_scope.validate f with
   | Ok () -> ()
   | Error message -> refuse "%s" message);
  (match Qec_call_arguments.validate_families ?code_for_family:(Option.map (fun resolve name -> (resolve name).Code.name) code_of_family) ?on_unproved_extent:on_unproved_family_extent ~code:code.Code.name f with
   | Ok () -> ()
   | Error message -> refuse "%s" message);
  (match (if families=None then Qec_operand_families.validate f else Ok ()) with
   | Ok () -> ()
   | Error message -> refuse "%s" message);
  (match Qec_surgery_preparation.validate f with
   | Ok () -> ()
   | Error message -> refuse "%s" message);
  (match Qec_surgery_completion.validate ?code_of_family ~code f with
   | Ok () -> () | Error message -> refuse "%s" message);
  (match Qec_rotation_resources.validate ~code f with
   | Ok () -> () | Error message -> refuse "%s" message);
  Hashtbl.reset pa_width;
  synth_created := [];
  Hashtbl.reset Sys_ast.listing_tables;
  solved_widths := [];
  Hashtbl.reset g_span;
  Hashtbl.reset unreleased;
  Hashtbl.reset syn_width;
  Hashtbl.reset syn_pos;
  Hashtbl.reset formals_of;
  Hashtbl.reset source_formals_of;
  Hashtbl.reset factory_peak_tbl;
  Hashtbl.reset source_records_of;
  (* Filled BEFORE any lowering: a gadget may call one declared after it. *)
  List.iter
    (fun (g : Qec_ast.gadget) ->
      Hashtbl.replace source_formals_of g.Qec_ast.gname g.Qec_ast.gformals;
      Hashtbl.replace source_records_of g.Qec_ast.gname g;
      Option.iter (Hashtbl.replace syn_pos g.Qec_ast.gname)
        (Qec_call_arguments.scalar_position g.Qec_ast.gformals Qec_ast.syn_base_formal);
      Hashtbl.replace formals_of g.Qec_ast.gname
        (List.filter_map
           (function Qec_ast.FIdx v -> Some v | Qec_ast.FFam _ -> None)
           g.Qec_ast.gformals))
    f.Qec_ast.gadgets;
  (match Qec_global_capacity.validate f with
   | Ok () -> () | Error message -> refuse "%s" message);
  let root_family,data_blocks = match families with
    | Some fs -> (List.hd(Qec_families.data fs)).name,Some(Qec_families.blocks fs)
    | None -> (match Qec_data_capacity.admit f with
        | Ok capacity -> Qec_data_capacity.family capacity,Qec_data_capacity.blocks capacity
        | Error message -> refuse "%s" message) in
  let dp=Option.value data_blocks ~default:(Lit 0) in
  let data_family_of fallback formals = match (if families<>None then Ok fallback else
    Qec_operand_families.data_name fallback formals) with
    | Ok name -> name | Error message -> refuse "%s" message in
  let decoder_bandwidth = List.assoc_opt "classical_data_bandwidth" mkvs in
  let ancilla_bandwidth = List.assoc_opt "ancilla_bandwidth" mkvs in
  let routing_bandwidth = List.assoc_opt "qubit_routing_bandwidth" mkvs in
  let c = ctx2_of ?families ~m ?factory ?maintenance_contract ?extraction_contract ?decoder_bandwidth ?ancilla_bandwidth ?routing_bandwidth ~data_family:root_family
    ~share_extraction:true ~scalar_scope:f.params code in
  c.data_patches <- dp;
  (* SEED the program body's bit cursor too.  Each GADGET's cursor is seeded above
     that gadget's R1 total so an invented band cannot land inside a declared one -
     and the PROGRAM body was left at zero, so a top-level seam's syndrome collided
     with the extraction that followed it.  `tinject.qppm`, which injects twice at
     the top level with no gadget at all, is the shape that exposes it: 96 bits
     written twice.  Every artifact in the corpus wraps its surgery in a gadget,
     which is why the corpus never showed it. *)
  c.mr_next <- f.Qec_ast.ftotals.Qec_ast.t_bits |> fold |> collect_sum;
  let helper_codes=match families with
    | None -> [extraction_gadget_name,code,RData;lanc_extraction_gadget_name,code,RAncPatch]
    | Some fs ->
        let data_codes=Qec_families.data fs |> List.map(fun (f:Qec_families.family)->f.code)
          |> List.sort_uniq (fun a b->compare a.Code.name b.Code.name) in
        List.map(fun code->extraction_name c code RData,code,RData) data_codes @
          [extraction_name c code RAncPatch,code,RAncPatch] in
  let gadgets =
    (* The extraction gadget is emitted once, from the DECLARED code — and only
       when the source actually extracts, explicitly or during encoded-state
       preparation. Emitting it unconditionally put 24
       two-qubit gates into a listing whose source has no `extract` at all
       (Pauli), which is a code block declared for nothing AND makes B8a's
       `gate2q > 0` guard pass for the wrong reason. *)
    (* Two gadgets, one per register a code block can live in. *)
    let built =
      ref
        (if file_needs_extraction f then
           List.map(fun(name,code,dreg)->extraction_gadget ~dreg ~name ~m ?routing_bandwidth code) helper_codes
         else [])
    in
    (* EXPLICIT `let`, because `a @ b` evaluates right to left in OCaml.  Written as
       `!built @ List.map (... built := !built @ [g] ...) gs` the map runs first, so
       `!built` is read AFTER every gadget has already been appended to it - and the
       file was emitted with `jointZZ` declared TWICE.  The same evaluation-order trap
       that once stamped a route after the gates it authorises; the same fix. *)
    (* The extraction gadgets are callees too, and their spans must be in the
       table before any body is lowered - the program body calls them directly. *)
    (* The extraction gadgets get the release pass too.  They are built by
       `extraction_gadget` rather than by the gadget fold, so they inherit none of its
       post-passes — the same bypass that left the extraction LOOP unplaced and unclocked
       until the clock repair.  `surfaceRound` allocates one ancilla per check and measures
       it, so without this its ancillas were the only ones in the corpus never released.
       A release is an instantaneous lifetime boundary, so it adds no span. *)
    built :=
      List.map
        (fun (g : gadget) ->
          let b = release_at_last_use ~private_extraction_frame:true ~scope_end:g.gspan
            ~scalar_scope:(g.gformals @ f.params) m g.gbody in
          let released = { g with gbody = b } in
          let profiles = System_contracts.parse (String.concat "\n" contracts)
            |> List.filter (fun d -> d.System_contracts.name <> "program" &&
              List.for_all (fun key -> List.mem_assoc key d.System_contracts.fields)
                Resource_schedule.service_fields)
            |> List.map (fun d -> d.System_contracts.name,
              Array.of_list (List.map (fun key -> List.assoc key d.System_contracts.fields)
                Resource_schedule.service_fields)) in
          let _,helper_code,helper_reg=List.find(fun(name,_,_)->name=g.gname) helper_codes in
          Resource_schedule.optimize_extraction ~hold:(hold_of m) ~mkvs
            ~envelopes:(System_contracts.constant_envelopes contracts) ~profiles ~data_width:helper_code.Code.n
            ~ancilla_data:(helper_reg=RAncPatch) released)
        !built;
    if flag "FORMALRV_SHARED_ENCODER" && file_needs_extraction f then
      built := !built @ [ y_plus_encoder_gadget ~m code ];
    List.iter (fun (g : gadget) -> Hashtbl.replace g_span g.gname g.gspan) !built;
    if flag "FORMALRV_SHARED_ENCODER" then begin
      Hashtbl.replace formals_of y_plus_encoder_name [ "dbase"; "abase"; "cbase" ];
      Hashtbl.replace syn_pos y_plus_encoder_name 2 end;
    List.iter (fun (name,actual) -> match List.find_opt (fun g -> g.gname=actual) !built with
      | None -> ()
      | Some g ->
          Hashtbl.replace g_span name g.gspan;
          Hashtbl.replace formals_of name g.gformals;
          Hashtbl.replace syn_pos name 2)
      (List.map(fun(name,code,reg)->maintenance_name c code reg,name) helper_codes);
    let head = !built in
    let rest =
      List.map
         (fun (g : Qec_ast.gadget) ->
           let data_family = data_family_of root_family g.gformals in
           let scalar_scope = Qec_call_arguments.scalar_names g.gformals @ f.params in
           let recursive_owner=Option.map(fun rank->g.Qec_ast.gname,rank) (depth_formal g) in
           let c' = ctx2_of ?recursive_owner ?families ~m ?factory ?maintenance_contract ?extraction_contract ?decoder_bandwidth ?ancilla_bandwidth ?routing_bandwidth
             ~share_extraction:true ~data_family ~scalar_scope code in
           (* A gadget sees the same data-patch width as the program.  Its body
              runs on the caller's registers, so the qubits idling during its
              surgeries are the program's, not a set of its own. *)
           c'.data_patches <- dp;
           (* SEED the bit cursor above R1's own total for this gadget, so a
              band R2 invents can never land inside one R1 declared. *)
           c'.mr_next <- g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum;
           (* Lowered at zero, then shifted by `#pa` — R1's design, one layer
              down.  The body's physical ancilla indices are pure offsets, so the
              gadget is reusable at any base, and its width is what the call site
              advances by. *)
           (* A self-recursive gadget is priced before its body is lowered for
              real.  `solve_self_span` probes the body three times with the self-call
              charged at 0, 1 and 2, reads off `S(dv) = A + K*S(dv-1)` and returns the
              closed form.  Putting THAT into `g_span` is what makes the real lowering
              below terminate and be right at the same time: the `Call` arm substitutes
              the call's own arguments through it, and a self-call passes `dv - 1`, so
              the site is charged `S(dv - 1)` without anything here saying so. *)
           let self_span : idx option =
             if not (is_self_recursive g) then None
             else
               match depth_formal g with
               | None ->
                   refuse
                     "gadget `%s` is self-recursive but no single formal is                       decremented by one at every self-call, so there is no depth to                       solve the recurrence in."
                     g.Qec_ast.gname
               | Some dv ->
                   (* FORMALRV_CALL_PREFIX: the self-call's prefix, from one lowering
                      with the self-call charged 0 and not hoisted.  The region before
                      the first self-call is the same in every later lowering. *)
                   if call_prefix_mode () <> None then begin
                     Hashtbl.remove self_prefix g.Qec_ast.gname;
                     Hashtbl.replace self_prefix g.Qec_ast.gname 0;
                     Hashtbl.replace g_span g.Qec_ast.gname (Lit 0);
                     let c'' = ctx2_of ?recursive_owner ?families ~m ?factory ?maintenance_contract ?extraction_contract ?decoder_bandwidth ?ancilla_bandwidth ?routing_bandwidth ~data_family
                       ~share_extraction:true ~scalar_scope code in
                     c''.data_patches <- dp;
                     c''.mr_next <- g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum;
                     let body = Gexpr.with_physical_fold_cache(fun () ->
                       Gexpr.with_normalization_cache(fun () ->
                         Gexpr.with_fold_cache (fun () -> lower c'' g.Qec_ast.gbody))) in
                     let f = prefix_of_body m code.Code.n ~self:g.Qec_ast.gname body in
                     Hashtbl.replace self_prefix g.Qec_ast.gname f;
                     if flag "FORMALRV_CALL_PREFIX_LOG" then
                       Printf.eprintf "CALLPREFIX self %s %d\n%!" g.Qec_ast.gname f
                   end;
                   let spans_at (x : idx) : idx list =
                     Hashtbl.replace g_span g.Qec_ast.gname x;
                     let c'' = ctx2_of ?recursive_owner ?families ~m ?factory ?maintenance_contract ?extraction_contract ?decoder_bandwidth ?ancilla_bandwidth ?routing_bandwidth ~data_family
                       ~share_extraction:true ~scalar_scope code in
                     c''.data_patches <- dp;
                     c''.mr_next <- g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum;
                     Compile_profile.snapshot "FORMALRV_R2_PROBE_SNAPSHOT"
                       (c'',g.Qec_ast.gbody,pa_width,!solved_widths,g_span,syn_width,syn_pos,
                        formals_of,source_formals_of,source_records_of);
                     let body=Compile_profile.stage ("R2 recursive time probe " ^ g.Qec_ast.gname)
                       (fun () -> Gexpr.with_physical_fold_cache(fun () ->
                         Gexpr.with_normalization_cache(fun () ->
                           Gexpr.with_fold_cache (fun () -> lower c'' g.Qec_ast.gbody)))) in
                     let body=Compile_profile.stage ("R2 recursive release " ^ g.Qec_ast.gname)
                       (fun()->release_at_last_use ?recursive_owner ~scope_end:c''.t
                         ~scalar_scope:c''.scalar_scope m body) in
                     Compile_profile.snapshot "FORMALRV_RELEASE_HORIZON_SNAPSHOT" (m,c''.t,body);
                     c''.t::recursive_release_endpoints body
                   in
                   let avoid=recursive_bound_binders g.Qec_ast.gbody @ f.Qec_ast.params @ List.map(function
                     Qec_ast.FIdx v | Qec_ast.FFam(_,_,v) -> v) g.Qec_ast.gformals in
                   Some (Compile_profile.stage ("R2 recursive span solve " ^ g.Qec_ast.gname)
                     (fun()->solve_bounded_self_spans ~avoid ~gname:g.Qec_ast.gname ~dv
                       ~unstable:(changing_self_parameters g) spans_at))
           in
           (match self_span with
            | Some s -> Hashtbl.replace g_span g.Qec_ast.gname s
            | None -> ());
           (* **And the same recurrence for the two widths.**       [2026-09-04]

              The span was solved and the widths were not.  `pa_width` and
                `syn_width` are written AFTER the body is lowered, so while the body
                was being lowered a self-call read them through
                `with Not_found -> Lit 0` — the same zero-width stub defect R1 had,
                one layer down.  Every physical ancilla the parent allocated after a
                recursive call therefore started where the call began, and the child
                took exactly those indices: `ancilla[7533] ALLOCATED TWICE` on the
                lookup witness, parent against child.
              `solve_self_span` is already the right solver — it probes the body
                at 0, 1 and 2, checks linearity, separates the per-level cost `A`
                from the base case `B` (the two arms are complementary guard loops,
                so `dv = 0` runs the leaf alone), reads the arity `K` and returns
                `A*(K^dv - 1)/(K - 1) + K^dv * B`.  It is not span-specific: it takes
                any "lower the body with the self-call priced at x" probe. *)
           (match (self_span, depth_formal g) with
            | Some _, Some dv ->
                let width_at (tbl : (string, idx) Hashtbl.t) (read : ctx2 -> idx)
                    (x : idx) : idx =
                  Hashtbl.replace tbl g.Qec_ast.gname x;
                  let c'' = ctx2_of ?recursive_owner ?families ~m ?factory ?maintenance_contract ?extraction_contract ?decoder_bandwidth ?ancilla_bandwidth ?routing_bandwidth ~data_family
                    ~share_extraction:true ~scalar_scope code in
                  c''.data_patches <- dp;
                  c''.mr_next <- g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum;
                  Compile_profile.snapshot "FORMALRV_R2_PROBE_SNAPSHOT"
                    (c'',g.Qec_ast.gbody,pa_width,!solved_widths,g_span,syn_width,syn_pos,
                     formals_of,source_formals_of,source_records_of);
                  ignore (Compile_profile.stage ("R2 recursive width probe " ^ g.Qec_ast.gname)
                    (fun () -> Gexpr.with_physical_fold_cache(fun () ->
                      Gexpr.with_normalization_cache(fun () ->
                        Gexpr.with_fold_cache (fun () -> lower c'' g.Qec_ast.gbody)))));
                  read c''
                in
                (* The child frame must include all descendants. Measuring one
                   level with a zero-width child is not an upper bound: later
                   parent allocations can alias the child's private identities.
                   An unsupported recurrence must therefore refuse compilation. *)
                let solve resource tbl read =
                  let avoid=recursive_bound_binders g.Qec_ast.gbody @ f.Qec_ast.params @
                    List.map(function Qec_ast.FIdx v|Qec_ast.FFam(_,_,v)->v) g.Qec_ast.gformals in
                  try solve_bounded_self_span ~avoid ~allow_rank:true ~gname:g.Qec_ast.gname ~dv
                    ~unstable:(changing_self_parameters g) (width_at tbl read)
                  with Refuse2 reason ->
                    refuse "gadget `%s`: cannot establish recursive %s SSA frame; %s"
                      g.Qec_ast.gname resource reason
                in
                let pw = solve "physical-ancilla" pa_width (fun x -> x.pa_next) in
                Hashtbl.replace pa_width g.Qec_ast.gname pw;
                let sw =
                  solve "classical-record" syn_width (fun x -> x.mr_next)
                in
                Hashtbl.replace pa_width g.Qec_ast.gname pw;
                Hashtbl.replace syn_width g.Qec_ast.gname sw;
                solved_widths := (g.Qec_ast.gname, (true, true)) :: !solved_widths
            | _ -> ());
           current_gadget := g.Qec_ast.gname;
           stream_producers := []; last_merge := None;
           let body = Compile_profile.stage ("R2 lower " ^ g.Qec_ast.gname)
             (fun () -> Gexpr.with_physical_fold_cache(fun () ->
               Gexpr.with_normalization_cache(fun () ->
                 Gexpr.with_fold_cache (fun () -> lower c' g.Qec_ast.gbody)))) in
           (* Scratch (FORMALRV_LIST_SCHEDULE): dependency-driven unit start times. *)
           let body, clock_end =
             if self_span <> None || not (list_schedule_enabled g.Qec_ast.gname) then body, c'.t
             else match list_schedule m c'.code.Code.n body with
               | Some (scheduled, stop) ->
                   if flag "FORMALRV_LIST_SCHEDULE_LOG" then
                     Printf.eprintf "LISTSCHED %s: end %s -> %d\n%!" g.Qec_ast.gname (pp (fold c'.t)) stop;
                   scheduled, Lit stop
               | None ->
                   if flag "FORMALRV_LIST_SCHEDULE_LOG" then
                     Printf.eprintf "LISTSCHED %s: kept (a time is not literal)\n%!" g.Qec_ast.gname;
                   body, c'.t in
           (* Release every ancilla at the end of its life — see §4c. *)
           let body = Compile_profile.stage ("R2 release " ^ g.Qec_ast.gname)
             (fun () -> release_at_last_use ?recursive_owner ~scope_end:clock_end ~scalar_scope:c'.scalar_scope m body) in
           (* A release adds no duration, but its conservative last-use bound may
              exceed the lowering clock. Expose that horizon to every caller.
              Recursive closed-form span reconciliation remains a separate check. *)
           let span = match self_span with
             | Some s -> s
             | None -> Compile_profile.stage ("R2 release horizon " ^ g.Qec_ast.gname)
                 (fun () -> include_release_completion m clock_end body) in
           (* The solved form wins for a recursive gadget, exactly as it does for
              the span two lines down: `c'.pa_next` is `local + K*W(dv-1)`, which is
              `W(dv)`, but only up to whatever shape `fold` left it in — and the
              closed form is the one a reader can check against the recurrence. *)
           if not (fst (solved_of g.Qec_ast.gname)) then
             Hashtbl.replace pa_width g.Qec_ast.gname (summary (fold c'.pa_next));
           (* And its span, so a later gadget's call site can charge for it.
              FOR a recursive gadget the closed form wins, not `c'.t`.  The two are
              equal — `c'.t` is `G + K*S(dv-1)`, which is `S(dv)` — but only up to
              whatever shape `fold` leaves them in, and the closed form is the one a
              reader can check against the recurrence. *)
           Hashtbl.replace g_span g.Qec_ast.gname
              (if self_span=None then summary (fold span) else span);
           (* The full classical width — R1's declaration plus everything R2 put
              above it — and the position of the formal the caller passes it in. *)
           if not (snd (solved_of g.Qec_ast.gname)) then
             Hashtbl.replace syn_width g.Qec_ast.gname (summary (fold c'.mr_next));
           Option.iter (Hashtbl.replace syn_pos g.Qec_ast.gname)
             (Qec_call_arguments.scalar_position g.Qec_ast.gformals Qec_ast.syn_base_formal);
           (* Gadget-local, as at the .qec layer: physical ancillas are
              `ancilla[0..w)` inside the body and the base is a call argument. *)
           { gtotals = bounds_of c' g.Qec_ast.gtotals.Qec_ast.t_bits
           ; gname = g.Qec_ast.gname
           (* The register formal does not descend.  A `.qec` gadget declares
              `Surface[N] Q` because that layer addresses logical patches by family; the
              `.sysprog` addresses physical qubits as `data[i]` and has no notion of a
              register formal at all.  Carrying it down gave every checker a formal it then
              tried to evaluate as an index - `Q` is unbound, the walk aborted on the
              exception, and three checks silently collapsed to a fraction of their sites
              (176 ancilla allocations became 64) while still printing OK. *)
           ; gformals =
               List.filter_map
                 (function Qec_ast.FIdx v -> Some v | Qec_ast.FFam _ -> None)
                 g.Qec_ast.gformals
               @ [ pa_base_formal ]
           ; gspan = span
           ; gbody = body }
           |> fun g' -> Hashtbl.replace lowered_gadgets g'.gname g';
                Hashtbl.replace factory_peak_tbl g'.gname (factory_peak_of_body m g'.gbody);
                built := !built @ [ g' ]; g')
         f.Qec_ast.gadgets
    in
    head @ rest
  in
  current_gadget := "program";
  stream_producers := []; last_merge := None;
  let bdy = Compile_profile.stage "R2 lower program"
    (fun () -> Gexpr.with_physical_fold_cache(fun () ->
      Gexpr.with_normalization_cache(fun () ->
        Gexpr.with_fold_cache (fun () -> lower c f.Qec_ast.body)))) in
  let bdy = Compile_profile.stage "R2 release program"
    (fun () -> release_at_last_use ~scope_end:c.t ~scalar_scope:c.scalar_scope m bdy) in
  let totals = bounds_of c (match f.Qec_ast.prog_c with Some e -> e | None -> Lit 0) in
  (* An explicitly empty data register is different from a library with no width declaration. *)
  let totals = match families with Some fs -> {totals with t_data=Qec_families.physical_width fs}
    | None -> match data_blocks with
    | Some width -> { totals with t_data = fold (Mul (width, Lit code.Code.n)) }
    | None -> totals in
  { (* [!] derived from the code and the MACHINE this compile was given, never transcribed.
       `react` is nanoseconds: the header once said `10` (a cycle count) while the machine
       said `decoder_latency_ns: 10000`, and every listing was refused until the constant
       moved to the unit its own comment already quoted. *)
    (* [!!!] every number on these three lines is now either the source's or a
       declared default - not one of them is a literal typed here.  `cycle` and
       `factories` were literals, so a listing said "1 factory, 1 us cycle"
       whatever machine it had been compiled for, and the two numbers a resource
       reviewer looks at first were the two the compiler had made up. *)
    mblock = machine_block mkvs
  ; sblock = spec_block sline @ contracts @ (match factory with
      | Some f -> [Factory_decl.declaration f]
      | None -> []) @ (match !factory_ccz with
      | Some f -> [Factory_decl.declaration_named "factory_ccz" f]
      | None -> []) @ (match !factory_autoccz with
      | Some f -> [Factory_decl.declaration_named "factory_autoccz" f]
      | None -> []) @ (if Sys_ast.background_maintenance () then [maintenance_declaration code c.m (background_round_span c)] else [])
  ; mhdr = machine_header code.Code.d c.m
  ; params = f.Qec_ast.params
  ; witness = f.Qec_ast.witness
  ; gadgets = List.map (fun g -> {g with gbody=erase_maintenance_calls g.gbody}) (gadgets @ List.rev !synth_created)
  ; body = erase_maintenance_calls bdy
  ; ftotals = totals }
  |> (fun file ->
        if not outline_preparations then System_contracts.validate_names file contracts;
        (try Compile_profile.stage "R2 input schedule scope" (fun () -> Sys_scope.validate file)
         with Sys_scope.Invalid message -> refuse "%s" message);
        file)
  |> Resource_schedule.optimize ~hold:(hold_of m) ~mkvs ~factory
       ~envelopes:(System_contracts.constant_envelopes contracts)
  |> (fun file ->
        if not outline_preparations then file else
        Compile_profile.stage "R2 returning preparation outlining" (fun () ->
          if maintenance_contract<>None || extraction_contract<>None then
            refuse "preparation outlining currently requires explicit extraction circuits";
          if not (List.exists (fun declaration ->
              declaration.System_contracts.name=Preparation_outline.name)
              (System_contracts.parse (String.concat "\n" contracts))) then
            refuse "preparation outlining requires an authored prepareYReturn contract";
          let local=ctx2_of ?families ~m ?decoder_bandwidth ?ancilla_bandwidth ?routing_bandwidth
            ~share_extraction:true code in
          let block : Qec_ast.band = {lo=Lit 0;hi=Lit 1} in
          let body=lower local (Qec_ast.seq_all [
            Qec_ast.Stmt(Qec_ast.Alloc(Qec_ast.ALogical,block));
            Qec_ast.Stmt(Qec_ast.PrepState(Qec_ast.PSYPlus,Qec_ast.PFresh block))]) in
          (* The encoded block is a ready return port. Its requests stay in the
             helper; its eventual release remains in the matched caller suffix.
             Maintenance ancillas are already released by the extraction helper. *)
          let template={gname=Preparation_outline.name;gformals=[];gspan=local.t;
            gtotals={ (bounds_of local (Lit 0)) with t_data=Lit 0 };
            gbody=erase_maintenance_calls body} in
          fst (Preparation_outline.apply ~shift_clock ~template file)))
  |> (fun file ->
        if outline_preparations then System_contracts.validate_names file contracts;
        (try Sys_scope.validate file with Sys_scope.Invalid message -> refuse "%s" message);
        file)

(* ── §6.  B8a — the anti-vacuity guard.

   `gate2q > 0` whenever the source contains an extract.  The give-away that a
   listing was never lowered is `gate2q: 0`, which every previously shipped
   listing said.  This makes it a check rather than an observation. ────────── *)

type guard_report = { g_ok : bool; g_notes : string list }

(** **Is the distilled state actually injected?**  Returns the magic destinations that no
    later statement of the same unit consumes.                       [owner, 2026-09-04]

    Owner: *"please check and see whether after the magic state is produced in that block of
    ancilla, you have also explicitly compiled the circuit to inject that logical T into data
    logical qubit … Without this the circuit is totally wrong."*

    The guard that was supposed to answer this had died without saying so.  It read
      `cnt.magic > 0 && cnt.injects = 0`, and `injects` counted `inject_state` instructions — an
      opcode deleted on 2026-09-04.  Nothing has incremented that field since, so the guard was
      true on every listing that draws a state: it fired on 14 of 29 and meant nothing.  A red
      light that cannot go green is exactly as uninformative as a green one that cannot go red.

    What is actually checkable, and it is checkable at the `.qec` layer.  Injection is a
      lattice-surgery seam: the port must appear as a FACTOR of a later merge, split or logical
      measurement.  R2 emits no magic-specific circuit and should not — the seam is lowered from
      the `.qec` statements the PPM emitter already wrote (`ppmc.ml`, `inject_t_rot`) — so the
      honest question is whether those statements are there, and that is a syntactic property of
      the source.
    Per unit, not per FILE.  A merge in another gadget does not consume this gadget's port, and
      accepting one would make the check pass on a file that draws a state in a gadget which never
      touches it.
    A frame update is not a consumer.  It reads an outcome; it does not measure the port out. *)
let magic_uninjected (p : Qec_ast.prog) : string list =
  let drawn : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let used : (string, unit) Hashtbl.t = Hashtbl.create 32 in
  let lanc = Qec_ast.areg_pretty Qec_ast.ALogical in
  let see (t : Qec_ast.ltarget) =
    List.iter
      (fun (f : Qec_ast.lfactor) ->
        if String.equal f.Qec_ast.lfam lanc then
          Hashtbl.replace used (pp (fold f.Qec_ast.patch)) ())
      t
  in
  let rec go (q : Qec_ast.prog) : unit =
    match q with
    | Qec_ast.Skip | Qec_ast.Call _ -> ()
    | Qec_ast.Seq (a, b) -> go a; go b
    | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> go b
    | Qec_ast.Stmt st -> (
        match st with
        | Qec_ast.Magic (_, _, Some b) ->
            Hashtbl.replace drawn (pp (fold b.Qec_ast.lo)) ()
        | Qec_ast.MergeOp (t, _) -> see t
        | Qec_ast.CondMerge (_, a, b) -> see a; see b
        | Qec_ast.MergeBatch (ts, _) -> List.iter see ts
        | Qec_ast.Split (Some sp) -> see sp.Qec_ast.yields
        | Qec_ast.MeasLogical (f, _) | Qec_ast.PrepState (_, Qec_ast.PLogical f) -> see [ f ]
        | _ -> ())
  in
  go p;
  Hashtbl.fold (fun k () acc -> if Hashtbl.mem used k then acc else k :: acc) drawn []

let check_guards ?(y_unfreed = 0) (src : Qec_ast.qec_file) (out : sys_file) :
    guard_report =
  let cnt = count_file out in
  let notes = ref [] and ok = ref true in
  if file_has_extract src then
    notes :=
      "EXTRACTION FAULT-TOLERANCE BOUNDARY: the emitted check circuits use bare syndrome ancillas. Their ideal Pauli readout and explicit resource counts do not certify fault tolerance: the Steane extraction has indistinguishable single-fault syndromes with different logical errors. Repeating rounds alone does not repair this. A fault-tolerant resource claim needs an applicable extraction protocol contract and its additional workspace."
      :: !notes;
  let rec deferred = function
    | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) when not m.Qec_ast.mcommuting -> 1
    | Qec_ast.Stmt (Qec_ast.PpmRot r) when not r.rcommuting -> 1
    | Qec_ast.Seq (a, b) -> deferred a + deferred b
    | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> deferred b
    | _ -> 0 in
  let obligations = deferred src.Qec_ast.body + List.fold_left
    (fun n (g : Qec_ast.gadget) -> n + deferred g.Qec_ast.gbody) 0 src.Qec_ast.gadgets in
  if obligations > 0 then begin
    ok := false;
    notes := Printf.sprintf
      "UNPROVED PARAMETRIC PRECONDITIONS: %d canonical merge or Pauli rotation site(s) require commuting_factors(P). Their symbolic mixed-axis wire indices must be distinct at each admissible call/loop instantiation; the descriptor or rotation annotation preserves this obligation and the compiler has not discharged it."
      obligations :: !notes
  end;
  if file_has_extract src && cnt.gate2q = 0 then (
    ok := false;
    notes :=
      "B8a VIOLATED: the source contains an `extract` and the listing has \
       gate2q = 0 — the give-away that lattice surgery and syndrome extraction \
       were NOT lowered to Clifford circuits."
      :: !notes);
  (* B0d: a listing with extraction but no decode has an orphan syndrome. *)
  if cnt.gate2q > 0 && cnt.decodes = 0 then (
    ok := false;
    notes := "B0d VIOLATED: checks are measured and nothing decodes them." :: !notes);
  (* Syscall completeness — owner: *"it's really easy to forget decoding
     System call!"*  Each of these was, at some point, exactly zero. *)
  (* The expected imbalance is the `|Y+>` policy, and it is subtracted by name.
     R1 deliberately does not free a `|Y+>` preparation: the state must stay live
     until the gadget consuming it measures it, and the artifact does not say
     when that is.  Freeing early would under-state peak tiles, the forbidden
     direction.  So `y_unfreed` allocations are expected to be outstanding — and
     anything beyond that is a real leak. *)
  if cnt.allocs > cnt.requests then (
    ok := false;
    notes :=
      Printf.sprintf
        "ANCILLA NOT REQUESTED: %d alloc_ancilla, only %d request_ancilla — the          program resets qubits it never asked the OS for."
        cnt.allocs cnt.requests
      :: !notes);
  (* No silent caps.  A LIBRARY declares no `program[q: ...]` header, so the
     width of the register its gadgets run on is not in the file and the idle
     pass cannot cover it.  That is a real limit on the listing's decoder
     accounting and it is reported — a listing with extractions and zero idle
     extractions otherwise reads as "nothing was idling", which is a much
     stronger claim than "I could not tell". *)
  let data_width_missing = match Qec_data_capacity.admit src with
    | Ok capacity -> Qec_data_capacity.blocks capacity = None | Error _ -> true in
  if file_has_extract src && data_width_missing then
    notes :=
      "IDLE COVERAGE INCOMPLETE: this library has no declared data-register width.        A library declares no `program[q: ...]`, so the data-register width its        gadgets operate on is unstated and the idle pass can only see ancilla        patches.  The decoder load below is a LOWER BOUND."
      :: !notes;
  (* Counted from the source, not from the emitted measurements: an
     extraction's X-checks are also `Measure 1` on an ancilla that writes a band,
     so counting those conflated syndrome with outcome. *)
  (* Every decode names its data.                                  [owner 4]
     A `decode_syndrome rounds=r` with no band tells the decoder how long to run
     and not what to run on.  Made a hard failure so it cannot come back. *)
  let bare_decodes =
    let rec go = function
      | Skip | Call _ -> 0
      | Op { kind = (DecodeSyndrome _ | DecodeSyndromeInput _); reads = []; _ } -> 1
      | Op _ -> 0
      | Seq (a, b) -> go a + go b
      | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> go b
      | Case (_, arms) -> List.fold_left (fun n (_, b) -> n + go b) 0 arms
    in
    go out.body + List.fold_left (fun n (g : gadget) -> n + go g.gbody) 0 out.gadgets
  in
  if bare_decodes > 0 then (
    ok := false;
    notes :=
      Printf.sprintf
        "DECODE WITHOUT DATA: %d `decode_syndrome` instruction(s) name no classical band — the decoder is told how long to run and not what to run on."
        bare_decodes
      :: !notes);
  (* Said, not hidden.  The rotation's decoder bits are its own (see the
     `PpmRot` arm): a reader summing `syndrome:` headers to size a decoder must
     add the `bits=` of every `ppm_rotate`, and the SSA walks below never see
     those bits because no register holds them. *)
  if cnt.rots > 0 then
    notes :=
      Printf.sprintf
        "PPM ROTATION RESOURCE IS DECLARED, NOT PLACED: %d ppm_rotate op(s).  Each names its own magic=, rounds= and bits= (the decoder load, magic x rounds x checks).  The magic count is a TABLE READ (`tSynth[k]`) no witness in this corpus grounds, and inside a triangular loop it varies per trip, so those bits have no sound place in the unit's syndrome register: the op decodes them itself, no `syndrome:` header counts them, and the SSA walks do not see them.  Every unit's `syndrome:` bound is the register EXCLUDING rotation synthesis."
        cnt.rots
      :: !notes;
  (* Canonical split measures only the auxiliary qubit. It introduces no
     data Pauli byproduct; an unused measurement outcome needs no frame. *)
  (* The replacement for the dead `injects` counter — see `magic_uninjected`. *)
  (let orphans =
     List.concat_map
       (fun (unit_name, body) ->
         List.map (fun k -> (unit_name, k)) (magic_uninjected body))
       (("program", src.Qec_ast.body)
        :: List.map
             (fun (g : Qec_ast.gadget) -> ("gadget " ^ g.Qec_ast.gname, g.Qec_ast.gbody))
             src.Qec_ast.gadgets)
   in
   if orphans <> [] then (
     ok := false;
     notes :=
       Printf.sprintf
         "MAGIC NOT INJECTED: %d distilled state(s) are drawn onto a logical ancilla that no later merge, split or logical measurement of the same unit consumes — the factory is paid for and the state is never used.  First: %s draws onto LogicalAncilla[%s]."
         (List.length orphans)
         (fst (List.hd orphans)) (snd (List.hd orphans))
       :: !notes));
  { g_ok = !ok; g_notes = List.rev !notes }
