(* ────────────────────────────────────────────────────────────────────────────
   ★★ RULE TABLE R2 :  .qec  →  .sysprog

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

   ## ★ OWNER'S DECISION (D-b), AND WHY IT MAKES R2.6 AND R2.* DIFFERENT THINGS

     .qec      extraction appears ONLY at a lattice-surgery seam
     .sysprog  PLUS parallel extraction + decoding for EVERY IDLE logical qubit

   R2.6 lowers an extraction the SOURCE asked for.  R2.* inserts the ones the
   source could not express: at the `.qec` layer there is no parallelism, so an
   idle extraction there would be an unschedulable claim about everything
   happening at once.  Here it is one instruction with a start time.

   ## ⚠ (D-a): NO FAULT-TOLERANCE CLAIM IS MADE HERE

   The CNOT order within a check is the USER'S — read off the declared code's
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

(* ── §1.  The machine — latencies are the USER'S, supplied with the code. ─── *)

type machine =
  { gate1q_ns : int
  ; gate2q_ns : int
  ; measure_ns : int
  ; reset_ns : int
  ; route_latency_ns : int
  ; decoder_latency_ns : int
  ; magic_state_latency_ns : int
  ; factories : int
  (* [!!] `pauli_frame_update` HAS NO DECLARED FIELD ANYWHERE - not in the four
     languages, not in `FormalRV/System/Machine.lean`.  `mhdr` filled the slot
     with `gate1q_ns`, i.e. it ALIASED it, and every shipped listing carries that
     alias.  `None` KEEPS the alias, so the corpus is unchanged; a source that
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

(** THE AUTHORED MACHINE, FIELD BY FIELD. The production driver first calls
    [Machine_decl.require_complete], so every machine input is explicit. This
    helper also permits partial overrides of [default_machine] for internal tests;
    those overrides are not accepted as standalone production machine inputs.

    [!] `d` IS NOT A FIELD.  It comes from the `code` declaration and always has
      (`mhdr` reads `code.Code.d`); declaring it twice is exactly the drift
      `FormalRV/System/Machine.lean:403` `ge2021_distance_matches_code` exists to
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
      (* [!] ONE DECODER CONSTANT, TWO HEADER SLOTS.  `# schedule react=` and
         `# holds decode_syndrome=` are BOTH printed from `decoder_latency_ns`,
         and always have been.  So declaring both is allowed only when they
         AGREE: otherwise the listing would print one of the two numbers in both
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
      (* ★ THE SUPPLY KEYS ARE NOT TIMING.  They reach the `machine { … }` block
         verbatim (see [machine_block]); nothing in the R2 clock reads them, so they are
         skipped here rather than refused. *)
      | "qubits" | "decoders" | "bandwidth" | "routes" | "max_parallel_gates"
      | "classical_data_bandwidth" | "qubit_routing_bandwidth" | "ancilla_bandwidth"
      | "classical_memory" | "decoder_window_rounds" -> m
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
  (* [!!!] THE CLOCK IS AN `idx`, NOT AN `int`, AND THAT IS WHAT MAKES THE SERIAL
     SCHEDULE TRUE OF A PARAMETRIC PROGRAM.  `pa_next` and `mr_next` have been
     symbolic all along and are advanced by `trips * width`; `t` was the one cursor
     left as a machine integer, and it is therefore the one that was wrong.  An
     `int` cannot hold `(hi - lo) * period`, so a loop could only advance the clock
     by ONE trip, and it cannot hold a callee's symbolic span, so a CALL advanced it
     by NOTHING AT ALL.  MEASURED before this change: 0 of 146 / 165 / 642 call sites
     in 01_primer / 10_DJ / 70_Gidney2025 advanced the clock, and the top of
     70_Gidney2025.sysprog scheduled `gApproxModexp` (the whole modular
     exponentiation), `mzDescending`, `gGradientPrep` and BOTH `gQftMeasure` calls at
     one instant, @141225 ns.  `fresh_pa`'s own docstring says what that broke: "a
     CONFORMING serial time - every instruction starts after its predecessor
     finishes". *)
  ; mutable t : idx              (* the serial clock, ns — see §2 *)
  ; scalar_scope : string list   (* source names visible at generated loop boundaries *)
  ; recursive_owner : (string * string) option (* self name and decreasing rank *)
  ; mutable live : int           (* live logical patches — B0a *)
  ; mutable maintained_blocks : (idx * idx) list (* physical base, 0/1 live predicate *)
  ; mutable maintained_ranges : (idx * idx * idx list) list (* base, count, retired blocks *)
  ; inherited_blocks : bool
  (* ★★ THE PHYSICAL ANCILLA CURSOR — SSA, NO REUSE.
     Owner: ancillas follow SSA style.  So every ancilla the listing touches gets
     a FRESH index and none is ever reallocated: this layer emits UNLIMITED
     VIRTUAL ANCILLAS, exactly as `QEC/Parametric/Lower.lean` does for magic
     patches ("unlimited virtual ancillas, so no reuse and no scheduling
     constraint"), and mapping them onto a finite pool is a later allocation
     pass with its own liveness analysis.
     ⚠ I had this wrong: I argued a measured ancilla may be reused because the
       measurement destroys its state.  That is true of the HARDWARE and false of
       this IR — reuse here bakes an allocation decision into the program text
       and makes "the ancillas are disjoint" unstatable. *)
  ; mutable pa_next : idx
  ; mutable patch_bases : (string * idx) list
  (* Allocation extent is a capability, not merely a live physical base. *)
  ; mutable allocation_extents : (string * (idx * idx)) list
  (* ★★ THE PROGRAM'S OWN DATA PATCHES — the `q:` width from the `.qec` header.
     ⚠⚠ WITHOUT THIS THE IDLE PASS COVERED NOTHING THAT MATTERS.  `live` counts
       `.qec` `alloc`/`free`, which are ANCILLA patches; a program's DATA qubits
       are never `alloc`ed — they are declared in `program[q: n + 2, ...]` and
       are live for the whole program.  So "extraction and decoding for every
       IDLE logical qubit" (owner, D-b) was being applied to the one set of
       qubits it was NOT about.  This is symbolic (`n + 2`), so the idle count
       stays parametric. *)
  ; mutable data_patches : idx
  (* THE MERGE READOUT CURSOR.
     THE JOINT MEASUREMENT RECORDED NO OUTCOME AT ALL.  merge_circuit measured k
     ancillas and wrote no band, so the eigenvalue of the operator the whole seam
     exists to measure went nowhere - the program performed the measurement and
     discarded the answer.  Every count stayed right.
     These bits are COMPILER-INVENTED: QECStmt.mergeOp declares no destination
     band, so unlike a syndrome (whose band R1 allocates and the SSA checker
     verifies) there is nothing in the .qec to derive them from.  Reported by
     check_guards, not hidden. *)
  ; mutable mr_next : idx
  ; mutable record_floor : idx  (* explicit shared records reserved before fresh_bits *)
  ; mutable record_reserved : idx list
  ; mutable record_floor_applied : bool
  (* ★ THE LAST MERGE'S OUTCOME BIT — what the split's frame fixup is
     CONDITIONED ON.  ⚠ `None` between merges: a split with no open merge has no
     parity to correct for, and emitting an unconditional frame update there
     applies a Pauli nobody measured. *)
  ; mutable last_out : rec_band option
  (* ★ THE SURGERY ANCILLA OF THE OPEN MERGE — the new DATA qubit the merged code
     gained.  The split must MEASURE IT OUT to return to the operand codes; it is
     not freed like a scratch qubit, it is measured, and its result joins the
     frame fixup. *)
  (** ★★ THE LAST MERGE'S PARITY, WHICH OUTLIVES THE SPLIT.       [owner, 2026-09-04]

      ⚠ `last_out` IS CONSUMED BY THE SPLIT — it has to be, so a second split with no merge emits
        nothing.  But the parity is CLASSICAL DATA that was measured during the rounds, and it does
        not stop existing when the seam is cut: the `.qppm` writes `measure Z .. X .. -> m[0]`, then
        the split, then `when m[0]: frame ...`.  Clearing the only record of those bits made every
        such guard unresolvable, which is why `frame on seam` refused on the first artifact.
      ★ SET WHERE `last_out` IS SET, CLEARED BY NOTHING — the next merge overwrites it, which is
        the same last-writer rule R1 uses for the source slots. *)
  ; mutable last_seam : rec_band option
  ; mutable last_sa : site option
  (* ★ THE OPEN MERGE'S FACTORS.  `extract <merged>[0][0]` names the merged block and
     R2 used to expand it into `eblocks` CONSECUTIVE DATA patches - which is right
     only when every operand is a data block.  A T-teleport merges a data patch with
     a PORT, and the port lives in the `ancilla` register at an unrelated base, so it
     was silently skipped and never extracted. *)
  ; mutable last_tgt : Qec_ast.ltarget option
  ; mutable last_name : string option }

(** ★★ THE DECLARED BOUND IS THE CURSOR, NOT A WALK OF THE BODY.

    The first version computed each bound by walking the body and taking a symbolic
    max.  `max_idx` has no order to appeal to on two symbolic expressions, so its
    fallback is their SUM — fine over three bands, and over the fifty data sites of
    one extraction round it produced

        gadget surfaceRound[data: dbase + 2 + (dbase + 3) + (dbase + 2) + ... ]

    a 900-character bound that is arithmetically valid, useless to a reader, and —
    because loop binders were accumulated with everything else — not even
    well-scoped.

    ★ THE COMPILER ALREADY KNOWS THE ANSWER.  Every virtual resource comes from a
      MONOTONE CURSOR, so the cursor's final value IS the bound, exactly and
      parametrically: `pa_next` is one past the last ancilla index handed out,
      `mr_next` one past the last syndrome bit.  Data is not a cursor because data is
      not handed out — it is the program's own register, and its bound is the width
      the header declares times the code's block size.

    ⚠ THIS IS WHAT MAKES THE CHECK MEAN SOMETHING.  A bound derived from the same
      walk that produced the accesses cannot be violated by them.  A bound taken from
      the allocator is a claim the emitter commits to for structural reasons, and
      `check_declared` then tests every access against it. *)
(* ★ THE AMBIENT DATA WIDTH A LIBRARY DOES NOT STATE, AS A RESERVED NAME.

   ⚠⚠ IT WAS SPELLED `dim`, WHICH SOURCE MAY WRITE — AND TWO ARTIFACTS DO.
     `80_CainXu2026.qppm:2798` and `60_GE2021.qppm:1326` both open with
     `program[q: dim, c: dim+recSlots]`, so their data-patch count IS the symbol
     `dim`, and every `idle_extract patches=dim` and `data: dim*9` header in their
     listings is the ARTIFACT's parameter.  The compiler was writing the SAME
     symbol to mean "a width this file never stated", and no reader of a `.sysprog`
     — or of a `WALK ABORTED ... parameter `dim` has no witness value` — could tell
     the two apart.  Worse, an artifact that DID witness `dim` would have grounded
     the compiler's sentinel at its own number and turned "unstated" into a claim.
   ★ The compiler already owns a namespace for exactly this: `Qec_ast.reserved_prefix`
     is refused in source by `Qppm_parse` (:174-187), so `rv_datawidth` cannot
     collide with any parameter of any artifact, now or later. *)
let ambient_data_width : idx = Var (Qec_ast.reserved_prefix ^ "datawidth")

let bounds_of (c : ctx2) (cbits : idx) : Sys_ast.totals =
  { (* NO SILENT CAPS.  A LIBRARY declares no `program[q: ...]`, so the width of the
       data register its gadgets run on is not in the file and this bound cannot be
       computed.  Emitting `data: 0` for a body that addresses `data[18]` is a FALSE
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
    record_reserved = []; record_floor_applied = false;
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

(** Take [w] fresh physical ancilla indices.  ★ The cursor only moves forward,
    so no index is ever handed out twice. *)
(** Physical-ancilla width per gadget, filled in as gadgets are lowered.

    ⚠⚠ `idx`, NOT `int`, AND THAT WAS THE BUG.  A gadget containing a loop with
      parametric bounds has a SYMBOLIC width — `(hi - lo) * W` — and storing it
      as an int meant `match fold w with Lit k -> k | _ -> 0`: every such gadget
      was recorded as width ZERO, so the caller's cursor never advanced past it
      and the next call started at the same base.  A silent 0 for "I could not
      compute this" is the failure mode this whole project keeps paying for. *)
let pa_width : (string, idx) Hashtbl.t = Hashtbl.create 32

(** Which self-recursive gadgets got a SOLVED closed form for each width, so the
    post-lowering write does not clobber it — and so a gadget whose recurrence did
    not fit is measured the ordinary way instead of refused. *)
let solved_widths : (string * (bool * bool)) list ref = ref []

let solved_of (nm : string) : bool * bool =
  match List.assoc_opt nm !solved_widths with Some x -> x | None -> (false, false)

(** ★★★ **THE CALLEE'S SPAN — how long a `call` OCCUPIES THE CALLER'S CLOCK.**

    ⚠⚠ ITS ABSENCE IS WHY A CALL COST NOTHING.  `Qec_ast.Call` lowered to
    `tick c 0`, and the comment above `tick` said so in as many words: "the
    remaining `tick c 0` sites are a CALL (whose duration is the callee's span, a
    separate gap)".  The gap is this table.  Without it the caller's next statement
    was stamped at the instant the call STARTED, so a listing whose work lives in
    gadgets was scheduled as if every gadget were instantaneous: the top of
    70_Gidney2025.sysprog placed `gApproxModexp`, `mzDescending`, `gGradientPrep`
    and both `gQftMeasure` calls at @141225 ns - the whole of Shor at one instant.

    ⚠ FILLED IN DECLARATION ORDER, WHICH IS SOUND ONLY FOR A DAG.  A `.qec` gadget
    may name a callee declared LATER (`formals_of` is pre-filled for exactly that),
    and a SELF-recursive gadget can never be filled before its own body is lowered.
    Both cases are REFUSED at the call site rather than defaulted to zero - see the
    `Qec_ast.Call` arm.  `pa_width`'s own docstring is the reason: "A silent 0 for
    'I could not compute this' is the failure mode this whole project keeps paying
    for", and a silent 0 HERE does not merely mis-size a register, it deletes the
    callee's entire duration from the schedule. *)
let g_span : (string, idx) Hashtbl.t = Hashtbl.create 32

(** ★★ THE CLASSICAL TWIN OF `pa_width`, AND ITS ABSENCE WAS A COLLISION.

    A gadget's classical bits are gadget-local, exactly like its ancillas, and
    the call site supplies the base — that is what the `rv_synbase` formal is
    for.  But R2 INVENTS bits of its own (a seam's syndrome, an idle pass's
    syndrome) from `mr_next`, which started at gadget-local ZERO and therefore
    landed ON TOP of the band R1 had already allocated for the same gadget:
    `jointZZ` decoded `syndrome[0:6]` for its seam and `syndrome[0:48]` for its
    extraction, six bits inside forty-eight.  Worse, the call site advanced
    `rv_synbase` by R1's total alone, so the second call site's invented bits
    landed on the first's.

    ⚠ TWO THINGS HAD TO CHANGE TOGETHER — seeding `mr_next` above R1's total
      fixes the overlap WITHIN a gadget and does nothing about the overlap
      BETWEEN call sites, and vice versa.  Fixing either alone still ships a
      listing whose decoder reads bits two measurements wrote. *)
let syn_width : (string, idx) Hashtbl.t = Hashtbl.create 32

(** Which formal of a gadget carries its classical base, BY NAME.  Looked up
    rather than assumed positional: `surfaceRound` predates the convention. *)
let syn_pos : (string, int) Hashtbl.t = Hashtbl.create 32

(** Where a `.qec` ancilla band actually landed in the ONE `ancilla` register.

    The `.qec` names a patch by its band base in TILE units (`alloc ancilla[6,7)`);
    the listing names qubits.  Since both are now the same register, R2 allocates the
    patch from its own cursor and remembers the correspondence, so a later
    `magic |T> -> ancilla[6,7)` injects onto the patch that `alloc` actually created
    rather than onto qubit 6. *)
let find_patch (c : ctx2) key = List.assoc_opt key c.patch_bases
let bind_patch (c : ctx2) key base = c.patch_bases <- (key, base) :: c.patch_bases

(** ⚠⚠ THE KEY CARRIES THE REGISTER.  Two ancilla registers both index from zero, so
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
  | _ -> refuse "%s band [%s,%s) has no bounded allocation in this unit"
      (Qec_ast.areg_pretty reg) (pp b.lo) (pp b.hi)

(** Map a same-base physical sub-band only within its original allocation. *)
let declared_anc_base c band = declared_allocation_base c Qec_ast.APhys band

(* Generated binders must not capture source parameters, inherited addresses or clocks.
   Checking expressions also protects direct lowering clients that have no whole-file scope. *)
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

(** ⚠⚠ A STORED WIDTH IS WRITTEN IN THE CALLEE'S NAMESPACE, AND USING IT VERBATIM
    LEAKS THAT NAMESPACE INTO THE CALLER.

    `syn_width` and `pa_width` hold `fold c'.mr_next` / `fold c'.pa_next` for a body
    lowered with its FORMALS FREE.  A gadget whose width is `159*i + 3` (because its
    own loop runs `i` times) then advanced the CALLER's cursor by an expression
    naming `i` — a variable bound nowhere at the call site, or, worse, bound to
    something else entirely.

    Measured on 30_MeasAdder: the program header came out as `c: i*159 + …` and the
    grounded checkers aborted with "parameter `i` has no witness value", collecting
    nothing and reporting `0 bits written` as a pass.

    ★ So the width is INSTANTIATED: formals substituted by the call's actual
      arguments, exactly as the body's own indices are.
    ★ The substitution itself is `Gexpr.subst_idx` — the ONE copy.  R1's call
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

(** ⚠ `surfaceRound` PREDATES THE `rv_` CONVENTION and carries its classical base
    third, as `cbase`.  It is registered by hand rather than discovered, exactly
    as `shift_pa_regs` special-cases its ancilla base. *)
let () = Hashtbl.replace syn_pos "surfaceRound" 2

let seam_argpos (nm : string) : int option =
  Hashtbl.find_opt syn_pos nm

(** ★ R2-CREATED CLASSICAL BITS.  The seam's own syndrome, the idle pass's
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
    | Qec_ast.SelBits (_, b, _) -> Some b.Qec_ast.hi
    | Qec_ast.SelSeam -> None) sels

let stmt_record_ends : Qec_ast.stmt -> idx list = function
  | Qec_ast.MergeOp (_, Some m) -> [m.Qec_ast.mout.Qec_ast.hi]
  | Qec_ast.Extract (_, Some s) -> [s.Qec_ast.edst.Qec_ast.hi]
  | Qec_ast.MeasLogical (_, b) | Qec_ast.Decode (_, Some (_, b)) -> [b.Qec_ast.hi]
  | Qec_ast.CondFrame (sels, _) | Qec_ast.CondMerge (sels, _, _) -> selector_record_ends sels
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

(* Lowering first constructs a serial dependency baseline. At the end of compile,
   Resource_schedule searches for parallel schedules under the declared machine's capacities.
   Its result still requires canonical resource admission and quantum correctness evidence. *)
(** ⚠⚠ EVALUATION ORDER IS UNSPECIFIED IN OCaml, AND `tick` MUTATES A CLOCK.

    `List.map` / `List.init` / `a :: f x` / `xs @ ys` give NO left-to-right
    guarantee, so building ops with `~at:(tick c dur)` inside them stamped times
    in whatever order the compiler chose.  Measured on the emitted merge: a
    `route` at @2225 licensing CZ gates stamped @2075..@2175 — the corridor
    granted AFTER the gates it authorises.  That breaks B4a ("the route PRECEDES
    the joint operation it licenses") in the artifact while every count stays
    right, so nothing else would have caught it.

    ★ `map_ordered` forces left-to-right by threading through an explicit
      accumulator.  Use it for ANY list whose elements call `tick`. *)
let map_ordered (f : 'a -> 'b) (xs : 'a list) : 'b list =
  List.rev (List.fold_left (fun acc x -> f x :: acc) [] xs)

(** Sequence THUNKS left-to-right.  ★ Use this for any block whose statements
    stamp times: a list literal `[ a; b; c ]`, a cons `a :: b` and `a @ b` are
    ALL right-to-left in OCaml, so the only reliable way to order side effects is
    to make them explicit. *)
let seq_ordered (fs : (unit -> prog) list) : prog =
  Sys_ast.seq_all (map_ordered (fun f -> f ()) fs)

(** Left-to-right `List.init`. *)
let init_ordered (n : int) (f : int -> 'a) : 'a list =
  map_ordered f (List.init n (fun i -> i))

(* [!!!] A ZERO `dur` IS THE CHEAT THE LAYER BELOW FORBIDS.  `System/Compile.lean`s
   `opHold` records it: a zero-duration occupancy "overlaps nothing, so a prover could
   hide every conflict by declaring it", which is why `VM.Occ.OK` requires `0 < dur`.
   R2 ticked THREE `PauliFrameUpdate` sites at 0 while `opHoldNs` charges each
   `frameUpdateNs`, so every gadget span came out SHORT by its trailing frame updates.
   Measured, and only visible once a listing declared a machine to check against:
   `01_primer.sysprog UNDER-DECLARES a gadget span - probe: declares 131150, body needs
   131175` - exactly one `gate1q_ns`.  [!] The remaining `tick c 0` sites are a CALL
   (whose duration is the callee's span, a separate gap) and `InjectState` (whose
   latency is charged on the `request_magic` before it). *)
let tick (c : ctx2) (dur : int) : idx =
  let at = c.t in
  c.t <- fold (Add (c.t, Lit dur));
  at

(** ★★★ ADVANCE THE CLOCK BY A SYMBOLIC DURATION and return the start instant.
    ⚠ ITS ONLY TWO CALLERS ARE A LOOP AND A CALL, which are exactly the two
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

(* ── §2.  ★★ R2.6 — SYNDROME EXTRACTION AS A CLIFFORD CIRCUIT.        [B1] ──

   One round, one check `h`:

     alloc_ancilla [a]                        -- reset to |0>
     H [a]                          (X-check only)
     route [a, d_i ...]                       -- bring the support together
     CNOT [a, d_i]  or  CNOT [d_i, a]         -- the ladder
     measure basis=1/0 [a] -> s[...]  consumes [a]

   ★ B1a: THE LADDER'S SUPPORT IS THE CHECK'S SUPPORT, read off the declared
     code — `h.support` — not from a constant.  A user-supplied qLDPC block with
     weight-6 checks emits six CNOTs here with no change to this function.

   ★ THE CONTROL DIRECTION IS THE CHECK'S TYPE, and it is not a convention:
     - X-check: ancilla in |+> (the H), ancilla is the CONTROL, measure in X.
     - Z-check: ancilla in |0>,        data    is the CONTROL, measure in Z.
     Reversing either makes the round measure the wrong operator, silently. *)

(* ★★ THE EXTRACTION CIRCUIT IS PARAMETRIC IN THE REGISTER IT MAINTAINS.  [owner] ──

   Owner: *"the new problem you should face is lower `LogicalAncilla[0,1)` to actual
   ancilla!!"*

   ⚠⚠ AND THE ANSWER IS NOT ONLY "REQUEST ITS QUBITS".  A logical ancilla is a CODE
     BLOCK: while it is live it must be error-corrected like any other, or it is an
     encoded qubit maintained by nothing.  The listing requested the port's nine
     physical qubits and injected a |T> onto them, and then ran syndrome extraction
     on `data[0..8]` and `data[9..17]` ONLY - the two data patches.  `surfaceRound`
     addresses `data[dbase + i]`, so there was no circuit that could maintain a block
     living in the `ancilla` register at all.

   ★ So the round takes the register as a parameter and TWO extraction gadgets are
     emitted: `surfaceRound` over `data`, `surfaceRoundLogicalAncilla` over `ancilla`.
     They are the same circuit over the same declared checks; only the register the
     CNOT ladder reaches differs. *)
let check_round ?(dreg = RData) ?(creg = CSyn) (c : ctx2) (dbase : idx) (abase : idx) (cbase : idx)
    (j : int) (h : Code.oper) : prog =
  let a = { sreg = RAnc; sidx = Add (abase, Lit j); shi = None; spauli = None } in
  let d i = { sreg = dreg; sidx = Add (dbase, Lit i); shi = None; spauli = None } in
  (* ★ THREE SCHEDULES, ONE PER ROW SHAPE.  A uniform X row: |+>, ancilla-controlled
     CNOT ladder, read X.  A uniform Z row: |0>, data-controlled CNOT ladder, read Z
     — the two CSS circuits the corpus was emitted with, byte for byte.  Any other
     row — mixed letters, or a Y — is the general stabiliser measurement: |+>, an
     ancilla-controlled ladder of CNOT/CY/CZ chosen PER SITE by the row's letter,
     read X.
     ⚠ A NEGATIVE ROW is the same circuit with the ancilla prepared in the OPPOSITE
     eigenstate (`Z` after the `H`, using the general ladder for signed Z rows). Then the Heisenberg
       pullback of the readout IS the signed row, so a syndrome bit of 0 means "in
       the codespace" for every row alike; `test/stabilizer_extraction.ml` checks
       exactly that equation, sign included. *)
  let kind = Code.uniform_kind h in
  let is_x = kind = Some Code.PX in
  (* Signed Z rows use the same H/Z/controlled-P pattern as mixed rows. This
     preserves their signed observable while keeping the emitted preparation
     inside the common independently verified check-instrument grammar. *)
  let general = h.Code.negative || not (kind = Some Code.PX || kind = Some Code.PZ) in
  let read_x = is_x || general in
  (* ★ REQUEST, THEN RESET.  The request is the claim on the OS's pool; the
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
  (* B4a: the route PRECEDES the joint operation it licenses. *)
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
  let ladder = if List.length sites <= route_limit c then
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
         (* B1c: the ancilla is CONSUMED — measured, so it must be reset before
            the next round rather than read across rounds. *)
         ~consumes:[ a ])
  in
  (* ★ THE CHECK'S OWN CORRIDOR IS RELEASED WHEN ITS ANCILLA IS MEASURED.
     ⚠ Omitting this leaked exactly `checkCount` routes per extraction — 8 on the
       d=3 patch — and the syscall guard caught it as `73 taken, 65 released`.
       A corridor inside a gadget is as real as one around a merge. *)
  seq_all ((req :: hgate) @ sign @ ladder @ [ meas ])

(** One full round of the declared code's checks.  ★ `check_count` comes from
    the DECLARATION, so this is `d^2 - 1` for the rotated surface patch and
    whatever the user declared for anything else. *)
let surface_round ?(dreg = RData) ?(creg = CSyn) (c : ctx2) (dbase : idx) (abase : idx) (cbase : idx)
    : prog =
  seq_all
    (List.mapi (fun j h -> check_round ~dreg ~creg c dbase abase cbase j h) c.code.Code.stabs)

(** The gadget that maintains a block of the `data` register. *)
let extraction_gadget_name = "surfaceRound"

(** ...and of the `ancilla` register — a LOGICAL ancilla, an encoded block. *)
let lanc_extraction_gadget_name = "surfaceRoundLogicalAncilla"

(** The extraction gadget, emitted ONCE and CALLED at every site.        [B5a]
    ⚠ Flat, `01_primer` is of order 10^5 lines.  This is what keeps it readable
      AND what makes the listing's size independent of the parameters. *)
let extraction_gadget ?(dreg = RData) ?(name = "surfaceRound") ?(m = default_machine) ?routing_bandwidth
    (code : Code.block) : gadget =
  let c = ctx2_of ~m ?routing_bandwidth code in
  (* ★ LOCAL ANCILLA AND SYNDROME INDICES: `ancilla[0..7]`, `syndrome[0..7]`.
     `dbase` STAYS a formal because a data index genuinely depends on WHICH
     patch — it is a global physical address, not a gadget-local slot. *)
  (* ★★★ `Lit 0`, NOT `Var "abase"` — A GADGET'S ANCILLAS START AT 0.  [owner, 2026-09-04]

     Owner: *"The ancilla index doesn't follow our convention: Always start from 0!!
     … the ancilla should start from 0."*

     This is the same rule the gadget's SYNDROME bits and CLASSICAL bits already
     follow (`cbase` is a formal here and the body passes `Lit 0` for it): a unit
     addresses its own virtual resource from zero and the CALL SITE supplies the
     base.  Ancillas were the one register that did not, so `surfaceRound` opened
     with `request_ancilla count=1 ancilla[abase]` while every other gadget in every
     listing opened at `ancilla[0]`.

     ⚠⚠ THE OBJECTION THIS REPLACES WAS REAL AND IS ANSWERED, NOT DROPPED.  Naming
       the formal made every site absolute so that no consumer had to tell a
       FRAME-LOCAL ancilla from a CALLER-OWNED one — which mattered because the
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
     ★ `Ssa_check.call_anc_offsets` is the ONE place that reads the split, and the
       three walks share it rather than repeating a name test. *)
  let body = surface_round ~dreg c (Var "dbase") (Lit 0) (Lit 0) in
  (* One patch's worth of data, `checkCount` ancillas, `checkCount` syndrome bits. *)
  c.data_patches <- Lit 1;
  { gname = name
  ; gformals = [ "dbase"; "abase"; "cbase" ]
  ; gspan = c.t
  ; gbody = body
  ; gtotals =
      (* ⚠ THE BOUNDS DEPEND ON WHICH REGISTER THE BLOCK LIVES IN.  For the ancilla
         variant the maintained block is ITSELF in `ancilla`, at the symbolic base
         `dbase`, so the ancilla bound covers both the block and this round's
         syndrome ancillas - and `dbase` is a FORMAL, so the honest bound is the
         ambient width `rv_datawidth`, which the bound check skips rather than pretends to
         verify.  Declaring `ancilla: 8` there was a false claim: the body reaches
         `ancilla[dbase + 8]`. *)
      (* ★ THE DATA VARIANT CAN STATE ITS ANCILLA BOUND AGAIN, AND IT IS A NUMBER.
         The body is gadget-local from zero, so it reaches `ancilla[checkCount - 1]`
         and nothing further; `rv_datawidth` there was the sentinel for "a width this
         file does not state", which `check_declared` SKIPS rather than verifies.  A
         literal is a bound the checker actually tests.
         ⚠ THE ANCILLA VARIANT STILL CANNOT.  Its maintained block lives in `ancilla`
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

(* ── §3.  ★ R2.* — THE IDLE-EXTRACTION INSERTION PASS.              [B0*] ──

   Owner (D-b): at the system level we ALSO add parallel syndrome extraction and
   decoding for every idle logical qubit.

   B0a  liveness = allocs minus frees, tracked through loops and calls
   B0b  every live patch, every round, is extracted AND decoded
   B0c  a patch inside a surgery is extracted by the SURGERY, not additionally
   B0d  decoder load = surgery extraction + idle extraction

   ⚠ EXACTLY WHAT 20_Grover GOT WRONG: ~76 live patches, `peak_decoders: 1`. ── *)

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
    | ForRange (v,lo,hi,period,body) ->
        ForRange (v,lo,hi,period,shift body) in
    preserve_loop_end ~map:at p result in
  shift program

(* Build a local schedule at zero and translate its endpoints once. Recovering a duration by
   subtracting a large inherited symbolic clock duplicates that clock under Nat subtraction;
   nested conditional maintenance then grows exponentially although the local work is fixed. *)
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

(* Keep a coupled decode intact and charge transfer of every check/flag record. *)
let coupled_decode_shape (c : ctx2) rounds (ports : Service_ports.bits Service_ports.t) =
  let width=Service_ports.width ports in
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
let coupled_decode (c : ctx2) rounds ports =
  let kind,duration=coupled_decode_shape c rounds ports in
  mk kind ~at:c.t ~reads:(Service_ports.record_items ports),duration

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
  let decode,duration=coupled_decode c rounds ports in
  ignore(tick_idx c duration);
  (* The normal last-use pass inserts the physical return after extraction. *)
  seq_all [allocate;extract;Op decode]

let maintain_block (c : ctx2) dreg base rounds : prog =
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
      let decode_job rounds records =
        if sized_input then coupled_decode c rounds (Service_ports.records [records])
        else mk (DecodeSyndrome rounds) ~at:c.t ~reads:[records],Lit c.m.decoder_latency_ns in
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
          let decode, duration = decode_job size records in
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
            let decode = Op (mk (DecodeSyndrome rounds) ~at:c.t ~reads:[bits]) in
            c.t <- fold (Add (c.t, Mul (present, Lit c.m.decoder_latency_ns)));
            (match present with Lit 1 -> decode
             | _ -> ForRange (decoder_binder, Lit 0, present,
                      Lit c.m.decoder_latency_ns, decode))
        | Some limit, Lit count when count <= limit ->
            let decode, duration = decode_job rounds bits in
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

let idle_addressed (c : ctx2) rounds excluded : prog =
  if c.inherited_blocks then
    refuse "idle maintenance needs an enclosing encoded ancilla whose allocation frame cannot be relocated into this loop";
  let uncovered reg base = List.fold_left (fun enabled (rg, other) ->
    if reg_pretty reg <> reg_pretty rg then enabled
    else fold (Mul (enabled, Sub (Lit 1, Qec_ast.idx_equal base other))))
    (Lit 1) excluded in
  let conditional c enabled make =
    match fold enabled with
    | Lit 0 -> Skip
    | enabled ->
        let at = c.t in
        let body, span = Compile_profile.stage "R2 idle local clock" (fun () ->
          relative_clock c make) in
        c.t <- Compile_profile.stage "R2 idle clock advance" (fun () ->
          fold (Add (at, Mul (enabled, span))));
        match enabled with Lit 1 -> body
          | _ -> ForRange (wrapper_binder c "rv_maint_present" [enabled;span] body,
              Lit 0, enabled, span, body) in
  (* Fixed slots keep the loop pitch independent of its binder. The subsequent
     resource scheduler can compact/overlap concrete independent operations. *)
  let data_family base count code = with_code c code (fun () ->
    Compile_profile.stage "R2 idle data" (fun () -> match fold count with
    | Lit 0 -> Skip
    | count ->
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
        c.t <- fold (Add (at, Mul (trips, period)));
        ForRange (binder, first, last, period, body))) in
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
    c.t <- fold (Add (at, Mul (count, period)));
    ForRange (binder, Lit 0, count, period, body)) c.maintained_ranges) in
  seq_all (data :: ancilla @ ranges)

(* Kept for callers requesting maintenance of the whole known scope. A count
   of excluded blocks cannot identify which stabilizers must be extracted. *)
let idle_block c rounds excluded =
  if fold excluded <> Lit 0 then
    refuse "idle maintenance exclusions must name addressed blocks, not a count";
  idle_addressed c rounds []

(* ── §4.  ★★ THE WALK. ───────────────────────────────────────────────────── *)

(** A `.qec` logical factor's physical data base: patch `p` of a `k=1` family
    starts at physical data qubit `p * n`.  ★ THE NAIVE MAP AGAIN (owner's rule
    2), one level down: logical patch → physical block. *)
let data_base (c : ctx2) (patch : idx) : idx = Mul (patch, Lit c.code.Code.n)

(** ★★ A LOGICAL PATCH, AS THE DATA QUBITS IT IS.                    [owner, names]

    Owner: *"all data qubits share the same name `data`"* - and `patch[a]` was a
    register of its own, spelled differently, indexed differently (patch `a` versus
    qubit `a`), and naming the same physical objects.  Exactly the `ancilla_patch`
    defect one register over: two names for one thing, and two index spaces that a
    reader has to keep apart by hand.

    ★ THE RESOLUTION IS THE SAME ONE.  A patch is a RANGE of `data`: patch `a` is
      `data[a*n .. a*n + n - 1]`.  `data_base` was already computing exactly that
      mapping for every merge and every readout; the frame updates and routes were
      the only sites that kept the patch index raw. *)
(* ⚠ FAMILY-AWARE, LIKE `merge_circuit` AND THE LOGICAL READOUT.  A `frame` or a
   `split` can name an ANCILLA-family factor - the port patch of a T-teleport is one -
   and mapping its index through `data_base` puts VM-provided qubits into the
   program's data register.  Third site with the same cause; the test is centralised
   here so there is not a fourth. *)
(** The physical qubits of one logical factor's patch.

    ⚠ [ax] IS THE FACTOR'S PAULI AND IT IS NOT OPTIONAL DECORATION.  A `route` over a merge's
      operands is axis-free — a corridor has no operator — but a FRAME UPDATE is a Pauli product
      and its axis lives per factor (`Z[LogicData[0][0]] X[LogicData[1][0]]`).  Passing `~ax:true`
      is what makes the product readable in the listing; see `paxis`. *)
let patch_sites ?(ax : (Code.pauli -> Code.pauli) option) (c : ctx2)
    (f : Qec_ast.lfactor) : site list =
  (* ⚠ [ax] IS A TRANSFORM, NOT A FLAG.  It was introduced because a FRAME statement
     carries the Pauli it applies (`fun k -> k`) while the SPLIT FIXUP carried the
     CONJUGATE — and the split fixup is gone (see the `Split` arm: this gadget's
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
    The returned row is UNSIGNED; the caller folds `k` into a sign or refuses. *)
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

(** THE SIGNED ROW a logical factor names on its block: the declared X or Z
    representative as written — sign and per-site letters — or, for Y, the
    Hermitian product `Ȳ = i X̄ Z̄` folded into one signed row.  ★ This is the
    ONE place the seam ladder, the transversal readout and the parametric
    rotation read a factor's physical operator from, so they cannot disagree.
    ⚠ `i X̄ Z̄` with an imaginary phase is not an observable; it is refused, not
      emitted with a dropped phase (an even X̄/Z̄ overlap on uniform rows). *)
let factor_row (code : Code.block) (f : Qec_ast.lfactor) : Code.oper =
  let j = match fold f.Qec_ast.logical with
    | Lit j when j >= 0 && j < code.Code.k -> j
    | Lit j -> refuse "logical index %d is outside code `%s` (k=%d)" j code.Code.name code.Code.k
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

(** The two-qubit gate that applies `P` to the target CONTROLLED on the syndrome
    ancilla.  ⚠ THIS IS THE HALF THAT DECIDES WHICH OBSERVABLE IS MEASURED. *)
let ctrl_gate_of : Code.pauli -> string = function
  | Code.PX -> "CNOT"
  | Code.PZ -> "CZ"
  | Code.PY -> "CY"

(** ★ A6c ON THE OPERATOR THE SEAM ACTUALLY MEASURES.  A logical representative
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

(** ★★ **THE PHYSICAL SITES ONE LOGICAL FACTOR ACTS ON, WITH THEIR AXES.**

    ONE RULE, ONE PLACE: the seam ladder and the parametric rotation must agree
    about what `Z[LogicData[a][0]]` means physically, or the two instructions
    describe different operators on the same declared factor.  Each factor
    contributes its OWN declared representative and its OWN Pauli kind (a `Y`
    contributes both halves), and every site carries its axis in `spauli`.
    ⚠ NOT `patch_sites`, which spreads one Pauli over ALL `code.n` qubits of the
      patch — that is the very thing the merge stopped doing. *)
let factor_logical_sites (c : ctx2) (f : Qec_ast.lfactor) : (site * Code.pauli) list =
  let is_anc = String.equal f.Qec_ast.lfam "LogicalAncilla" in
  (* Each site carries ITS OWN letter from the signed row (`factor_row`); the
     row's sign is read separately by `factor_negative`. *)
  let sites = (factor_row (code_for c f.Qec_ast.lfam) f).Code.sites in
  if is_anc then
    (* ⚠⚠⚠ THE BARE KEY NEVER HIT.  `patch_base` is keyed by `pkey` — register
       AND base — since the two ancilla registers were told apart; a bare
       `pp (fold patch)` MISSES ON EVERY LOOKUP and falls back to the raw
       patch index as a physical address. *)
    let base = logical_patch c f.Qec_ast.patch in
    (* ⚠⚠ `RSurg`, NOT `RAnc`: a PORT PATCH holds its state across the whole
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

let require_band_count label (b : Qec_ast.band) count =
  if not(allocation_count_equal (port_width label b) (Lit count)) then
    refuse "%s must declare exactly %d entries, got [%s,%s)"
      label count (pp b.lo) (pp b.hi)

let merge_circuit ?resources (c : ctx2) (tgt : Qec_ast.ltarget) : prog =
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
  let rv = local_binder c "rv_s"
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
      match fold enabled with
      | Lit 1 -> body
      | _ -> ForRange (wrapper_binder c "rv_logical_case" [enabled;duration] body,
          Lit 0, enabled, duration, body))
      (factor_variants (code_for c f.Qec_ast.lfam) f)) in
  let measure_check j connection =
    let sy = { sreg = RSurg; sidx = fold (Add (checks_base, offset j)); shi = None; spauli = None } in
    let rq = match resources with
      | None -> [ Op (mk (RequestAncilla (Lit 1)) ~at:(tick c c.m.reset_ns) ~sites:[ sy ]) ]
      | Some _ -> [] in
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
    let reroute = List.length route_sites > route_limit c in
    let routes = if reroute then [] else
      [Op (mk Route ~at:(tick c c.m.route_latency_ns) ~sites:route_sites)] in
    let ladder = if connection then map_ordered (factor_ladder ~reroute sy) tgt else [] in
    let bare = if reroute then routed_ladder c ["CNOT", [sy;sa]]
      else [controlled sy (sa, Code.PX)] in
    let ms = Op (mk (Measure BX) ~at:(tick c c.m.measure_ns) ~sites:[ sy ]
                   ~writes:[ seam_bit j ] ~consumes:[ sy ]) in
    seq_all (rq @ [ h ] @ routes @ ladder @ bare @ [ ms ]) in
  let t0 = c.t in
  let body, period = relative_clock c (fun () ->
    let ca = measure_check 0 true in
    let cb = measure_check 1 false in
    seq_all [ca;cb]) in
  let loop = ForRange (rv, Lit 0, Lit rounds, period, body) in
  c.t <- fold (Add (t0, Mul (Lit rounds, period)));
  let dec = match resources with
    | Some _ -> []  (* R1 emits the decode against this same declared band. *)
    | None -> [ Op (mk (DecodeSyndrome (Lit rounds))
        ~at:(tick c c.m.decoder_latency_ns) ~reads:[ seam_band ]) ] in
  seq_all (prep @ [ loop ] @ dec)

(** ★★ THE RECORD BANDS A `.qec` SELECTOR LIST NAMES.  Shared by the conditional
    frame and the guarded block, because they mean the same thing: `SelBits`
    names a band R1 declared, whose XOR-parity IS the outcome; `SelSeam` names
    the OPEN MERGE's parity, and only this layer knows those bits (`last_seam`
    is the final round's PAIR, the same two bits the decoder sees).
    ⚠ A `SelSeam` with no open merge is a source defect and is REFUSED rather
      than pointed at `c[0]`, which is what the whole register mix-up was. *)

let sel_bands (c : ctx2) (sel : Qec_ast.csel list) : rec_band list =
  List.map
    (function
      | Qec_ast.SelBits (rg, b, _) ->
          { rreg = (match rg with Qec_ast.CSyn -> CSyn | Qec_ast.CRec -> CRec)
          ; rbase = b.Qec_ast.lo
          ; rlen = fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) }
      | Qec_ast.SelSeam -> (
          match c.last_seam with
          | Some ob -> ob
          | None ->
              refuse
                "a guard names a merge's parity (`seam`) and no merge has been emitted in                  this unit: the outcome it reads was never measured"))
    sel

(* Combine constant selector bands only when their physical record identities are
   provably disjoint. Unknown bases are not assumed disjoint. Aliased internal tags
   can undergo different later relocation, so do not combine them even when their
   current intervals are separate. Sorting avoids expanding payloads or doing a
   quadratic pairwise scan. *)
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
    let excluded=List.map operand (Qec_extraction_targets.targets plan) in
    mk_seq body (idle_addressed c rounds excluded)
  end

let require_addressed_decoded (c:ctx2) =
  if c.pending_addressed<>None then
    refuse "contracted extraction must be followed by its matching decoder in the same scope"

(* Different parent codes have different check widths and extraction circuits.
   Keep the generated QEC's exact weighted record/workspace slices. *)
let extract_families (c:ctx2) rounds site =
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
    match fold first with Lit 0->Skip | Lit 1->body | _ ->
      ForRange(wrapper_binder c "rv_family_present" [first;duration] body,Lit 0,first,duration,body) in
  let body=seq_all(map_ordered one slots) in
  let excluded=List.map(fun f->if f.Qec_ast.lfam="LogicalAncilla" then
    RAncPatch,logical_patch c f.patch else RData,factor_base c f) parents in
  let idle=idle_addressed c rounds excluded in
  mk_seq body idle

let rec lower (c : ctx2) (p : Qec_ast.prog) : prog =
  reserve_record_ends c (explicit_record_ends p);
  let result=lower_reserved c p in
  require_addressed_decoded c;
  result

and lower_reserved (c : ctx2) (p : Qec_ast.prog) : prog =
  (match p with Qec_ast.ForRange _ | Qec_ast.Guard _ | Qec_ast.Call _ ->
    require_addressed_decoded c | _ -> ());
  match p with
  | Qec_ast.Skip -> Skip
  | Qec_ast.Seq (a, b) ->
      let pa = lower_reserved c a in
      let pb = lower_reserved c b in
      mk_seq pa pb
  (* R2.10 — ★ STRUCTURE SURVIVES A SECOND TIME.  Loops stay loops and calls
     stay calls at this layer too, so the listing's printed size is still
     independent of every parameter. *)
  (* ★★ EACH TRIP GETS ITS OWN PHYSICAL ANCILLAS — R1's loop rule, one layer down.
     The body is lowered in a FRESH sub-context at cursor ZERO, giving its
     per-trip width W; it is then shifted by `base + (v - lo)*W`, and the
     caller's cursor advances by `(hi - lo)*W`.

     ⚠ WITHOUT THIS EVERY TRIP NAMED THE SAME QUBITS: `finalCxCascade/i=0` and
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
          maintained_blocks = blocks;
          maintained_ranges = ranges;
          inherited_blocks = c.inherited_blocks
        ; patch_bases = []; allocation_extents = []; last_out = None; last_seam = None;
          last_sa = None; last_tgt = None; last_name = None } in
      let body, trip_period = relative_clock sub (fun () -> lower sub b) in
      if fixed sub.pa_next || fixed sub.mr_next then
        refuse "borrowed maintenance address escaped into a loop-local allocation width";
      (* ⚠⚠ THE RULE IS SOUND ONLY FOR A WIDTH THAT DOES NOT MENTION THE BINDER.
         `base + (v - lo)*W` lays out DISJOINT slots iff no trip is wider than
         the pitch; and `(hi - lo)*W` with `v` inside `W` puts a name into the
         caller's cursor that nothing binds there.  Both happened at once in
         50_Shor's `qftInv` (see the `PpmRot` arm), and the corpus has two more:
         80_CainXu `for s < lg` with `(n/2^s - 1)*5904` per trip (SHRINKING —
         trips overlapped) and 70_Gidney/60_GE2021 `for i < k` with
         `378 + (2^i - 1)*2952` (growing — `i` escaped into every later header).
         ★ THE PITCH IS THE WIDEST TRIP'S: `Gexpr.bound_over` closes a monotone
         width at the dominating endpoint, binder-free, so every trip fits its
         slot.  It over-declares — a BOUND, the accepted direction.  A width with
         no known direction is REFUSED BY NAME rather than laid out wrong. *)
      let bound what width =
        match Gexpr.bound_over ~v ~lo ~hi width with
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
      (* ★ AND THE SAME RULE FOR THE BITS R2 INVENTED.  Without it a call inside
         a loop had every trip's seam land on the first trip's — 11,070 bits of
         one artifact written twice, and no count could see it. *)
      let cw = bound "invented-bit" (restore sub.mr_next) in
      (* [!!!] **AND THE PERIOD IS BOUNDED TOO — TIME HAD NO BINDER RULE.** [2026-09-04]

         ⚠⚠⚠ `trip_period` IS THE SUB-CLOCK'S ADVANCE OVER THE ONE BODY THIS RULE
           LOWERS, AND THAT BODY IS LOWERED WITH `v` FREE.  So a period could
           mention the loop's own binder, and it did: `93_PauliCond.sysprog` line 9
           declares `for 0 <= i < n every cst/2^i%2*25 ns` — an expression
           evaluated where `i` is not bound, in a listing whose only parameters
           are `n, cst`.  Strict evaluation has no `i`; defaulting it to zero
           gives period 0 while iteration 1 executes a 25 ns frame update.  Both
           the loop's own stride and every `at` after it are then wrong, and
           `c.t <- t0 + (hi-lo)*trip_period` multiplied the free name straight
           into the caller's clock.
         ★ SPACE ALREADY HAD THIS RULE — `bound` above — and time now uses the
           same one: the pitch is the LONGEST trip, binder-free, which is a sound
           affine schedule (every trip fits its slot) and the direction a span is
           allowed to err in.  ⚠ A period no endpoint dominates is REFUSED by
           name, exactly as a width is. *)
      let local_finish = fold(Add(t0,restore trip_period)) in
      let trip_period = bound "trip-period" (restore trip_period) in
      (* Placing a nonempty invented loop frame is an allocation too: its base
         must clear all explicit records in the caller, including later trips.
         A zero-width extraction-only loop leaves the cursor unchanged. *)
      if fold cw <> Lit 0 then apply_record_floor c;
      let body = shift_seam_at seam_argpos (fold (Add (c.mr_next, Mul (off, cw)))) body in
      (* ⚠⚠ A GUARD LOOP'S `hi` IS AN IVERSON BRACKET, NOT A TRIP COUNT.  R1.6
         lowers `if p then x else y` as `for rv_g < [p]` / `for rv_e < [¬p]`, and
         `[p]` is written over the ENCLOSING scope — `2^w`, `j`, the caller's
         `bits`.  Advancing the cursor by `[p] * W` put those names into every
         later band of the unit and into its `ancilla:` header; the grounded walk
         then stopped at "parameter `j` has no witness value".  A branch runs at
         most once, so ONE width is the bound, and it is a width in the unit's own
         scope.  (The bracket still bounds the loop itself, so a false guard still
         runs zero trips — only the RESERVATION is unconditional.) *)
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
      (* [!!!] THE CLOCK ADVANCES BY `trips * period`, NOT BY ONE TRIP.  This read
         `c.t <- sub.t`, and `sub` is seeded at `t0` and lowers the body ONCE, so a
         four-trip loop advanced the caller's clock by a quarter of its duration and
         every statement after it was stamped that much too early.  The two cursors
         beside it — `mr_next` and `pa_next` — have always been advanced by
         `trips * width`; this is the same rule for the third one, and it could not
         be written while `t` was an `int` because `Sub (hi, lo)` is symbolic.

         ⚠⚠ **THE TRIP COUNT FOR TIME IS `hi - lo` EVEN FOR A GUARD BINDER, AND THAT
         IS NOT THE `trips` ABOVE.**  R1.6 lowers `if p then x else y` as
         `for rv_g < [p]` / `for rv_e < [not p]`, and the two cursors deliberately
         reserve ONE trip's width unconditionally (see the note above: a bracket in a
         width puts enclosing-scope names into every later band).  SPACE may be
         over-reserved; TIME may not — a branch that does not run takes NO time, and
         charging it one trip would make the schedule claim a duration the machine
         never spends.  `[p]` is 0 or 1, so `[p] * period` is exact in both cases. *)
      c.t <- fold (Add (t0, Mul (Loop_reservation.actual extent, trip_period)));
      c.live <- sub.live;
      note_loop_end (ForRange (v, lo, hi, trip_period, body))
        local_finish
  (* ★★★ THE GUARD IS A SCOPE AT THIS LAYER TOO.                    [2026-09-04]
     Its body is lowered exactly as it would be unguarded — same cursors, same
     clock, same declarations — and the record bands the guard reads wrap it.
     ⚠ TIME AND SPACE ARE CHARGED UNCONDITIONALLY, which is the same ruling the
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
      let body = lower_reserved c b in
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
  (* ★ THE CALL CARRIES A FRESH PHYSICAL-ANCILLA BASE, and the caller advances by
     the callee's own physical width.  Without it two call sites of one gadget
     name the same physical qubits. *)
  | Qec_ast.Call (nm, args) ->
      let cenv = source_call_env nm args in
      let w =
        fold (subst_idx cenv (try Hashtbl.find pa_width nm with Not_found -> Lit 0))
      in
      let b = fresh_pa c w in
      (* ★ AND A FRESH CLASSICAL BASE.  R1 computed the `rv_synbase` argument
         from R1's own totals; R2's totals are larger (it adds the seam and idle
         bands), so the argument is REPLACED here with a base from the caller's
         own bit cursor, advanced by the callee's FULL width. *)
      (* ⚠⚠ IT REPLACES R1's ARGUMENT, AND THAT IS THE POINT.  R1 computed the
         base from R1's totals; R2's gadget is WIDER (it added the seam and idle
         bands), so R1's spacing no longer separates two call sites.  The
         per-trip structure R1 encoded is not lost — the loop rule above
         re-applies it to this fresh base, which is why the two changes are one
         change. *)
      (* ...and the matching argument is dropped here, BY POSITION. *)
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
      (* [!!!] **THE CALL ADVANCES THE CLOCK BY THE CALLEE'S SPAN.**  This was
         `tick c 0`.  See `g_span` for what that cost.
         ⚠ A CALLEE WITH NO SPAN IS REFUSED, NOT CHARGED ZERO.  Two shapes reach
         here: a FORWARD reference (a gadget declared later) and SELF-RECURSION
         (`unaryQROMSegCoh` in 60_GE2021 and 80_CainXu2026, which calls itself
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
      Call (nm, args @ [ b ], tick_idx c sp)
  | Qec_ast.Stmt s -> lower_stmt_reserved c s

and lower_stmt (c : ctx2) (s : Qec_ast.stmt) : prog =
  reserve_record_ends c (stmt_record_ends s);
  lower_stmt_reserved c s

and lower_stmt_reserved (c : ctx2) (s : Qec_ast.stmt) : prog =
  let name = match s with
    | Qec_ast.Alloc _ -> "alloc" | Qec_ast.PrepState _ -> "prepare"
    | Qec_ast.MergeOp _ -> "merge" | Qec_ast.Extract _ -> "extract"
    | Qec_ast.Decode _ -> "decode" | _ -> "other" in
  Compile_profile.stage ("R2 statement " ^ name) (fun () -> lower_stmt_unprofiled c s)

and lower_stmt_unprofiled (c : ctx2) (s : Qec_ast.stmt) : prog =
  (match c.pending_addressed,s with
   | None,_ -> ()
   | Some(r,band,_),Qec_ast.Decode(d,Some(Qec_ast.CSyn,b))
       when allocation_count_equal r d && band=b -> ()
   | Some _,_ -> refuse "contracted extraction requires its matching syndrome decoder next");
  match s with
  | Qec_ast.Extract(rounds,site) when Option.is_some c.addressed_contract ->
      contracted_addressed c rounds site (Option.get c.addressed_contract)
  (* R2.1 — ★ IT RESETS WHAT IT NAMES (B4b).  Its predecessor `requestAncilla`
     cost one cycle, was emitted by nothing and enforced nothing. *)
  | Qec_ast.Alloc (areg, b) ->
      let w = port_width "allocation" b in
      (match areg with Qec_ast.ALogical -> c.live <- c.live + 1 | Qec_ast.APhys -> ());
      (* A PATCH IS A RANGE OF THE ONE `ancilla` REGISTER.  It used to be its own
         register with its own index space, taken straight from the `.qec` band base:
         `ancilla_patch[6]`.  With one spelling there can be only one index space, so
         the patch is allocated from the SAME cursor as every physical ancilla and the
         correspondence is recorded - `request_ancilla count=5 ancilla[b]` now means
         qubits `b .. b+4`, and no syndrome ancilla can be handed those indices. *)
      (* ★★★ **THE TWO REGISTERS HAVE TWO UNITS, AND THIS ARM APPLIED ONE.**
                                                                 [2026-09-04]

         `qec_ast.ml`'s `areg` says it outright: `ALogical` is "`LogicalAncilla` — an
         encoded ancilla BLOCK", `APhys` is "`ancilla` — physical routing / syndrome
         space".  A LogicalAncilla band is therefore in TILES and a tile is
         `code.n` physical qubits; an `ancilla` band is ALREADY in physical qubits.

         ⚠⚠⚠ BOTH WERE MULTIPLIED BY `code.n`.  `01_primer.qec` declares
           `alloc LogicalAncilla[0,1)` (one block) beside `alloc ancilla[0,8)`
           (an eight-qubit surgery corridor); the listing turned the first into 9
           qubits — right — and the second into **72**, requested them, and
           released them with no gate ever touching them, while the seam went off
           and allocated its own workspace.  In `probe` alone the 18 declared
           corridor qubits became 162 virtual identities.  A unit error inflates
           the VM demand a schedule is checked against, and can reject a machine
           that in fact fits.

         ★ SAFE TO SHRINK: `patch_base` under `pkey APhys` is WRITTEN here and read
           by nobody — every lookup in this file passes `Qec_ast.ALogical` — so no
           address of the form `base + q` is ever formed against a corridor, and
           narrowing it cannot under-request anything the listing addresses.  Every
           downstream width is cursor-derived, so the headers follow by themselves. *)
      let n =
        match areg with
        | Qec_ast.ALogical -> fold (Mul (w, Lit c.code.Code.n))
        | Qec_ast.APhys -> fold w
      in
      let base = fresh_pa c n in
      (match areg, fold w with
       | Qec_ast.ALogical, Lit count when count >= 0 ->
           c.maintained_blocks <- c.maintained_blocks @ List.init count (fun j ->
             fold (Add (base, Lit (j * c.code.Code.n))), Lit 1)
       | Qec_ast.ALogical, _ ->
           c.maintained_ranges <- c.maintained_ranges @ [base,fold w,[]]
       | Qec_ast.APhys, _ -> ());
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
      (* ★ THE REQUEST NAMES EVERY QUBIT IT CLAIMS — `ancilla[base : base + n - 1]`. *)
      let site = site_block RAncPatch base n in
      (* EXPLICIT `let`s: `mk_seq a b` evaluates its arguments RIGHT TO LEFT, so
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
  | Qec_ast.PrepState (Qec_ast.PSYPlus, b) ->
      let base = declared_allocation_base c Qec_ast.ALogical b in
      if fold (port_width "logical measurement" b) <> Lit 1 then
        refuse "prepare |Y+> requires exactly one declared encoded block";
      let rounds = Code.rounds c.code in
      let base = fold base in
      let at q = { sreg = RAncPatch; sidx = add_normalized base (Lit q); shi = None; spauli = None } in
      let gates = try Css_prep.y_plus c.code with Invalid_argument e -> refuse "%s" e in
      fst (relative_clock c (fun () ->
      let encoder = map_ordered (function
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
  (* [!] NO `.qec` RELEASE ARM.  `release_ancilla` is a SYSTEM-LAYER instruction only
     (owner, 2026-09-04) — the `.qec` has no such statement, and R2 DERIVES the release
     from the magic injection it is already lowering.  See the `Magic` arm. *)
  (* R2.2 — ⚠ IT WAS `Skip`, SO `peak_qubits` NEVER CAME DOWN.  A patch that is
     retired must SAY so at the system layer: the OS reclaims its cells, and a
     listing whose allocations are never matched reports a monotone qubit demand
     that no schedule can ever satisfy. *)
  (* NO `free_patch`.  All qubits are VIRTUAL and SSA: nothing is returned to a
     pool, so retiring one is not an operation the machine performs.  The
     liveness count still moves, because the IDLE-EXTRACTION pass needs it. *)
  (* R2.3 — B4a: a route precedes the joint operation it licenses. *)
  | Qec_ast.Request _ ->
      refuse "legacy QEC region request has no physical operand binding; use explicit canonical surgery resources"
  (* The canonical merge uses exactly the prepared ancilla and check bands
     named in its descriptor; singleton products use the same instrument. *)
  | Qec_ast.MergeOp (tgt, Some m) ->
      merge_circuit ~resources:m c tgt
  | Qec_ast.MergeOp (_, None) ->
      refuse "merge requires an explicit canonical-product descriptor and declared ancilla/check bands"

  (* R2.11 — the corridor spans the UNION of both branches' patches, since the
     outcome is unknown when the request is issued.  Over-approximates space and
     never under-approximates it. *)
  (* The corridor spans the UNION of both branches' patches, since the outcome is
     unknown when the seam is opened.  Over-approximates, never under. *)
  | Qec_ast.CondMerge _ ->
      refuse "legacy condmerge has no explicit resource descriptor; use a guarded canonical surgery block"
  | Qec_ast.MergeBatch _ ->
      refuse "legacy mergebatch has no explicit measurement, extraction or ancilla descriptor; use individually described canonical surgery blocks"
  (* Extract each DISTINCT addressed parent block's checks. The explicit
     `using ancilla[...]` band contains one fresh check qubit per round/check;
     prefix sums compact symbolic block aliases without duplicating the code. *)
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
      (* ★ ONE EXTRACTION PER OPERAND, AGAINST THAT OPERAND'S OWN REGISTER.  The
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
      (* [!] THE EXTRACT LOOP'S PERIOD IS THE CALLEE'S OWN `gspan`.  One trip is
         exactly one `call surfaceRound(...)`, and `extraction_gadget` is a pure
         function of the code - so the span is recomputable HERE and needs no
         table threaded out of the gadget fold (which runs later anyway). *)
      (* ⚠ `~m:c.m`, NOT THE DEFAULT.  This recomputes the extraction gadget to read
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
      (* [!!!] THE EXTRACTION LOOP IS PLACED AT THE CLOCK, AND IT ADVANCES IT.  This
         loop is constructed HERE rather than through the `Qec_ast.ForRange` arm, so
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
              fold (Add (at, Mul (prefix, Mul (rounds, ext_span_max)))))) in
        match fold first with
        | Lit 0 -> Skip
        | Lit 1 -> body
        | _ -> ForRange (wrapper_binder c "rv_distinct_block" [first;rounds] body, Lit 0, first,
                  Mul (rounds, ext_span gname), body)
      in
      let extracted = seq_all (map_ordered
        (fun (f, first, prefix) -> one (operand f) first prefix) slots) in
      c.t <- fold (Add (at, Mul (parent_count, Mul (rounds, ext_span_max))));
      (* Aliased factors name only one maintained parent. Excluding the source's
         syntactic operand count would silently omit idle maintenance on another
         live block. Use the very same distinct-parent count as the extraction. *)
      let excluded = List.map (fun f ->
            if f.Qec_ast.lfam = "LogicalAncilla" then
              RAncPatch, logical_patch c f.Qec_ast.patch
            else RData, factor_base c f) parents in
      mk_seq extracted (idle_addressed c rounds excluded)
  (* R2.5 — ★ B3b.  The seam closes and the parity fixup goes INTO THE FRAME.
     ⚠ THE FIXUP IS NOT OPTIONAL AND IT IS NOT A GATE: a lattice-surgery split
       leaves a Pauli correction determined by the seam's measured parity, and a
       listing that drops it is off by that Pauli on every subsequent operation. *)
  (* R2.b - A LOGICAL MEASUREMENT IS TRANSVERSAL.                   [owner 4b]

     `measure Z[Q[p][0]] -> c[b]` becomes a single-qubit measurement on EVERY
     data qubit of the logical representative's support, in the basis the Pauli
     kind names; the logical outcome is the XOR of those bits, corrected by the
     decoder (which is why a `decode` follows it in the source).

     THE SUPPORT AND THE BASIS BOTH COME FROM THE DECLARED CODE - log_z / log_x -
     so a user-supplied family measures ITS logicals, not the surface patch's.
     That is the whole content of "with respect to the Code type".

     A Y LOGICAL IS REFUSED, NOT MEASURED IN Z.  On a CSS code Y = X*Z up to
     phase and has no single-basis transversal reading; picking Z silently would
     return a different operator's outcome with no error anywhere. *)
  | Qec_ast.MeasLogical _ when c.families<>None ->
      refuse "mapped destructive readout is not implemented; use nondestructive PPM lowering"
  | Qec_ast.MeasLogical (f, bit) ->
      if c.code.Code.k <> 1 || fold f.Qec_ast.logical <> Lit 0 then
        refuse "destructive MeasLogical is supported only at logical 0 of a k=1 code; use canonical-product surgery for nondestructive logical measurements";
      let row =
        match f.Qec_ast.lkind, Code.logical_row c.code (kind_of f.Qec_ast.lkind) 0 with
        | Qppm_ast.Y, _ ->
            refuse
              "a Y logical has no transversal single-basis measurement on a CSS                code (Y = X*Z up to phase).  Measuring it in Z would return a                different operator's outcome with no error anywhere."
        | _, Some r -> r
        | _, None -> refuse "code `%s` declares no representative for logical 0" c.code.Code.name
      in
      (* ★ A TRANSVERSAL READOUT READS ONE LETTER PER SITE AND NO SIGN.  A mixed
         or negative representative (a general code's) has no such reading; it
         is refused BY NAME — canonical-product surgery measures it instead. *)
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
      (* THE SAME FAMILY TEST AS `merge_circuit`, AND THE SAME DEFECT WITHOUT IT.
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
      let ms =
        (* ⚠ ORDERED: these stamp times, so left-to-right must be forced.
           `List.mapi` gives no such guarantee. *)
        map_ordered
          (fun (i, q) ->
            let site =
              match anc_port with
              | Some b -> { sreg = RSurg; sidx = fold (Add (b, Lit q)); shi = None; spauli = None }
              | None -> { sreg = RData; sidx = Add (dbase, Lit q); shi = None; spauli = None }
            in
            Op
              (mk (Measure basis) ~at:(tick c c.m.measure_ns) ~sites:[ site ]
                 ~writes:[ { rreg = CRec; rbase = Add (bit.Qec_ast.lo, Lit i); rlen = Lit 1 } ]
                 ~consumes:[ site ]))
          (List.mapi (fun i q -> (i, q)) supp)
      in
      (match anc_port with
       | None -> ()
       | Some base ->
           c.live <- max 0 (c.live - 1);
           c.maintained_ranges <- List.map (fun (first,count,retired) ->
             first,count,base::retired) c.maintained_ranges;
           c.maintained_blocks <- List.filter_map (fun (other, live) ->
             let live = fold (Mul (live, Sub (Lit 1, Qec_ast.idx_equal base other))) in
             if live = Lit 0 then None else Some (other, live)) c.maintained_blocks);
      (* ★★★ **A DATA BLOCK IS RE-ENCODED AFTER THE READ; AN ANCILLA PORT IS NOT.**
                                                                 [2026-09-04]

     ⚠⚠⚠ THE TRANSVERSAL READ ALONE LEAVES NO ENCODED STATE, AND THE SOURCE ASKS
       FOR ONE.  `01_primer.prog`'s `mz` measures a data qubit and conditionally
       X's it; its postcondition is `|0>` on a REUSABLE data qubit, and `.qppm`
       and `.qec` both keep that.  The listing measured physical Z on the three
       qubits of the logical-Z representative, decoded their parity, and applied
       an X frame — and then stopped.  Individual physical measurements destroy
       the X stabilisers: an independent nine-qubit calculation from the DECLARED
       code's own projectors gives fidelity 1/4 with encoded `|0_L>` and
       `<X1X2> = 0` where the code requires `+1`.  A destructive readout is a
       correct TERMINAL operation and it is not a reset.

     ★ THE REPAIR IS PROJECTION, AND IT IS A FUNCTION OF THE DECLARED CODE.  The
       measured qubits are left in computational-basis states and the logical Z
       value is the parity this read just wrote — which the source's own
       conditional X already corrects to zero.  Running `rounds` rounds of THIS
       code's checks over the whole block re-projects it into the code space, and
       the decode makes the outcome usable.  Same machinery the `PrepState` arm
       uses for `|Y+>`; no factory, no new syntax.

     ⚠ ONLY FOR A DATA BLOCK.  A `LogicalAncilla` port genuinely IS consumed — it
       holds one injected state, the gadget reads it out, and nothing addresses it
       again — so re-encoding it would invent a resource nobody asked for.  2702
       of the corpus's logical reads are ports; 21 are data.
     ⚠ `c.live` IS LEFT ALONE, deliberately.  It is register-BLIND (the `Alloc`
       arm increments it for a physical corridor too), so making it track this
       distinction is a separate question with its own answer; getting it wrong
       here would move `peak_qubits` and could refuse a listing against its
       declared machine.
     ⚠ THE RE-ENCODE'S DECODE PRECEDES THE ALGORITHM'S OWN, because this arm ends
       before the source's `decode` statement is lowered.  Harmless — they read
       disjoint registers (`CSeam` here, `CRec` there) — but it is why the listing
       shows two decodes where the `.qec` shows one. *)
      let reenc =
        match anc_port with
        | Some _ -> []
        | None ->
            [maintain_block c RData dbase (Lit (Code.rounds c.code))]
      in
      seq_all (ms @ reenc)
  (* The canonical split measures Z on the added data ancilla. Since the two
     new checks multiply to P on the original data, no data Pauli correction is
     introduced. The source's conditional frame operations remain separate. *)
  | Qec_ast.Split site ->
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
                let scratch = fresh_bits ~reg:CScratch c (Lit 1) in
                Op (mk (Measure BZ) ~at:(tick c c.m.measure_ns) ~sites:[ sa ]
                      ~writes:[ scratch ] ~consumes:[ sa ])))
  (* This legacy corridor delimiter carries no qubit identity. Routing occupies
     a timed window, so this delimiter has no physical operation. It is NOT an
     ancilla/factory release: release_at_last_use emits those explicitly with
     their bands after the final use. *)
  | Qec_ast.Release ->
      refuse "legacy QEC release has no named ownership boundary; system releases are derived from last use"
  (* R2.7 — B4c: it names the band ITS OWN extraction wrote. *)
  | Qec_ast.Decode (rounds, src) ->
      let flags=match c.pending_addressed with
        | None -> [] | Some(_,_,flags) -> flags in
      (* ★ THE REGISTER COMES FROM THE SOURCE — a logical measurement's decode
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
      (* Explicit input transfer leaves the authored decode coupled. A legacy request
         that already fits retains its old latency; larger/symbolic inputs receive
         a parameterized transfer phase followed by the fixed compute latency. *)
      let decode, duration = coupled_decode c rounds ports in
      c.pending_addressed <- None;
      let present = fold (Sub (Lit 1, Sub (Lit 1, width))) in
      let at = c.t in
      c.t <- fold (Add (at, Mul (present, duration)));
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
  | Qec_ast.Magic (k, count, dst) ->
      let kind = match k with Qec_ast.MTState -> 0 | Qec_ast.MCczState -> 1 in
      let output_qubits = checked_mul (if k = Qec_ast.MCczState then 3 else 1) c.code.Code.n in
      let tile = Lit output_qubits in
      let helper_base =
        match dst with
        | Some b ->
            let blocks=if k=Qec_ast.MCczState then 3 else 1 in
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
              let contract = match c.factory with
                | Some contract -> contract
                | None -> refuse "request_magic requires an explicit spec factory workspace contract" in
              let ports=Service_ports.qubit_block RAncPatch ~base ~count:tile in
              let ports=match Factory_decl.admit_request ~ports
                  ~hold_ns:c.m.magic_state_latency_ns contract with
                | Ok ports -> ports | Error message -> refuse "%s" message in
              let wq = Lit (Factory_decl.workspace_qubits contract) in
              let wbase = fresh_pa c wq in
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
  (* R2.9 — ★ B6.  THE FRAME ARRIVES FROM THE SOURCE.
     ⚠ Before `QECStmt.frameUpd` existed these 2291 lines were manufactured by
       the emitter from data the `.qec` did not contain.  Now they are the IMAGE
       of the source's own frame statements. *)
  | Qec_ast.Frame tgt ->
      frame_circuit c [] tgt
  (* ★★ THE ROTATION'S RESOURCE IS COMPUTED HERE, FROM THE CODE.    [owner 6]
       magic  — the source's own count
       rounds — the DECLARED DISTANCE, per injection
       bits   — magic x rounds x checkCount(code), the decoder load
     ⚠ NONE of these is in the `.qppm`.  The source knows how many magic states
       its rotation needs; only this layer knows what one costs on THIS code. *)
  (* ⚠ DESTRUCTURED IN THE PATTERN: these are INLINE record fields, scoped to the
     constructor, so `r.Qec_ast.rrounds` does not resolve. *)
  (* ★★ THE ROTATION IS AN OPAQUE LEAF, AND ITS BITS ARE DECLARED, NOT PLACED.
     The source writes `with tSynth[k] magic states anc[0,A) c[0,C)` — bands in
     the rotation's OWN zero-based space, exactly as a callee declares its own.
     R1 keeps them verbatim and its `c:`/`ancilla:` totals do not count them; R2
     never drew the rotation's ANCILLAS from `pa_next` either.  Its BITS were the
     one half it did place: `fresh_bits c (magic*rounds*cc)` took a band from the
     unit's syndrome cursor and a `decode_syndrome` read it.

     ⚠⚠ THAT PLACEMENT WAS UNSOUND TWICE, AND UN-GROUNDABLE ONCE.
       (1) Nothing WROTE the band — `ppm_rotate` carries no `writes`, so once the
           grounded walk reached a rotation every one of its decodes would have
           been READ UNWRITTEN.  It never got that far, because
       (2) the width is a TABLE READ, `tSynth[k]`, that no witness in the corpus
           grounds; drawn from the shared cursor it poisoned every later band of
           the unit and the unit's `syndrome:` header with it, and
       (3) in the triangular `for 0 <= s < i` of every Shor `qftInv` the width
           `tSynth[i - s + 2]*24` MENTIONS THE BINDER, so the loop rule's uniform
           slots `base + s*W` were not even disjoint, and its advance `i*W`
           carried `s` (and then `i`) out of scope into the header —
           "parameter `s` has no witness value" on four of 50_Shor's five walks.
     Σ_{s<i} tSynth[i-s+2] has no closed form in this index language, so there
     is NO sound place for these bits in the caller's register.  The leaf now
     owns its decode: `bits=` on the op is the decoder load (owner 6 — the three
     numbers separately), the op's span covers injection AND decode, and the
     checker's NOTE says the count of rotations whose resource is declared and
     not placed.  Not a silent OK, not a weakened check: what was never
     checkable is now stated instead of mis-stated. *)
  (* ★★★ **THE ROTATION SAYS WHICH ROTATION IT IS.**                [2026-09-04]

     ⚠⚠⚠ THE `_` IN THIS PATTERN ATE `rneg` AND `raxis`, and the instruction was
       built with no `~sites:` at all.  So `50_Shor`'s `qftInv` — whose `.qec`
       asks for `-pi/8 Z[base+s]`, `-pi/8 Z[base+i]` and `+pi/8 Z[base+s]Z[base+i]`
       — emitted three `ppm_rotate` lines identical but for their start time.  No
       interpreter can recover the unitary from that, and the loss does not depend
       on any convention about how the angle is normalised.  Same collapse in
       `10_DJ` and `80_CainXu2026`; 24 statements over 8 units.
     ★ THE SIGN IS A FIELD; THE OPERANDS ARE `sites`.  A `site` already carries its
       Pauli (`spauli`) and the listing already prints it for
       `pauli_frame_update` — so the axis needs no new syntax, only the same
       `factor_logical_sites` rule the seam uses, which spends each factor's OWN
       declared representative rather than the whole patch.
     ⚠ THE TWO DECLARED SYNTHESIS SPANS ARE STILL NOT CARRIED, and that is a
       deliberate limit rather than an oversight: they are identical across the
       three rotations of every group in the corpus, so they disambiguate nothing,
       and R2's own note ("PPM ROTATION RESOURCE IS DECLARED, NOT PLACED") already
       states that this layer does not place them.  Widening the opcode for them
       is a separate change with a separate argument. *)
  | Qec_ast.PpmRot _ when c.families<>None ->
      refuse "mapped opaque rotations need a code-specific synthesis contract; use explicit PPM gadgets"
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
  (* ★★★ THE GUARD IS THE WHOLE POINT OF A CONDITIONAL FRAME, AND IT WAS DISCARDED.

     `| CondFrame (_, tgt) ->` threw away the selector list.  The `.qec` says
     `frame on c[1] Z[LogicData[a][0]]` — apply this Pauli IF outcome bit 1 came back 1 — and the
     listing said `pauli_frame_update data[…]`, reading no bit at all.

     ⚠⚠ AN UNCONDITIONAL PAULI CORRECTION IS NOT A CONSERVATIVE APPROXIMATION.  It is wrong on
       exactly the half of the outcomes where the guard does not fire, and it is the correction
       that carries the outcome sign of a lattice-surgery split and of a T-teleport.  Three
       consecutive `.qec` statements on 10_DJ — `frame on c[0] X[…]`, `frame on c[1] X[…]`,
       `frame Z[…]` — came out as three IDENTICAL unconditional lines.
     ★ R1 WENT TO THE TROUBLE OF PRESERVING IT.  `rules1.ml` R1.8 has a dedicated arm for a
       frame-only `when` body (*"803 of the corpus's 880 `when` bodies are frame-only, and every
       one of them used to erase here"*), and R1 COUNTS what it cannot preserve as
       `cond_flattened`.  R2 then dropped what R1 had kept, and counted nothing.
     ★ THE INSTRUCTION COULD ALWAYS SAY IT: `reads` is where a frame update names the bits it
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
    | ForRange (_, _, _, _, b) | Guard (_, b) -> visit b in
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
  (* ★★★ A RELEASE IS FREE.  It is a declaration of when an ancilla's life ends, not an
     operation the machine performs; absent the instruction the qubit would be released
     silently anyway.  It must therefore move no clock and change nothing but the live
     count.  ⚠ It was priced at `gate1q_ns` and that cost, not the release itself, is what
     serialised the demo schedules. *)
  | ReleaseAncilla _ -> 0
  | Gate1q _ -> m.gate1q_ns
  | PauliFrameUpdate -> frame_hold_ns m
  | Gate2q _ -> m.gate2q_ns
  | Measure _ -> m.measure_ns
  | RequestAncilla _ -> m.reset_ns
  | Route -> m.route_latency_ns
  | DecodeSyndrome _ -> m.decoder_latency_ns
  | DecodeSyndromeInput (_, input) ->
      (match fold input with
       | Lit n when n > 0 && n <= max_int - m.decoder_latency_ns -> n + m.decoder_latency_ns
       | _ -> refuse "decoder input interval must be evaluated before concrete scheduling")
  | RequestMagic _ -> m.magic_state_latency_ns
  | PpmRotate _ -> rotation_hold_ns m
  | IdleExtract _ -> checked_add (checked_add (checked_mul 4 m.gate2q_ns) m.measure_ns) m.reset_ns

(* [hold_of] is nominal, like Lean opHoldNs. Endpoints and clocks must
   instead use this evaluated/symbolic window, like Lean opHoldNsAt. *)
let hold_idx (m : machine) (k : opkind) : idx =
  match k with
  | DecodeSyndromeInput (_, input) -> fold (Add (input, Lit m.decoder_latency_ns))
  | IdleExtract (_, rounds) -> idle_hold_idx m rounds
  | _ -> Lit (hold_of m k)

let op_end (m : machine) (o : op) : idx = fold (Add (o.at, hold_idx m o.kind))

let unreleased : (string, unit) Hashtbl.t = Hashtbl.create 64

let rec has_release (p : prog) : bool =
  match p with
  | Op { kind = ReleaseAncilla _; _ } -> true
  | Op _ | Skip | Call _ -> false
  | Seq (a, b) -> has_release a || has_release b
  | ForRange (_, _, _, _, b) | Guard (_, b) -> has_release b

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
      | Add(a,b) | Sub(a,b) | Mul(a,b) | Div(a,b) | Mod(a,b) | Pow(a,b) ->
        plus 1 (plus (size a) (size b))
      | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e in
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
  (* max(c+a,c+b)=c+max(a,b). Only whole equal ADDENDS are removed;
     never cancel through a Nat subtraction or a guard multiplication. *)
  stage "clock rebuild" (fun () -> fold (Add (sum (List.rev shared), core (sum (List.rev left)) (sum right)))))

let max_time a b =
  (* Large release endpoints share their inherited schedule. Cache only this one
     maximum calculation; keeping the cache across the entire release pass is costly. *)
  if !fold_cache_enabled then max_time_core a b
  else if time_expr_size a > 1024 || time_expr_size b > 1024 then
    with_fold_cache (fun () -> max_time_core a b)
  else max_time_core a b

(* A completion bound for retained schedules, including an empty loop. A loop
   shifts its body by (iteration-lo)*period. Closing every body endpoint over
   the binder is conservative even when body timings vary with the iteration. *)
let rec completion_bound m call_span = function
  | Skip -> Some (Lit 0)
  | Op o -> Some (op_end m o)
  | Call (nm, args, at) -> Option.map (fun sp -> fold (Add (at, sp))) (call_span nm args)
  | Guard (_, b) -> completion_bound m call_span b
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
    | ForRange(v,lo,hi,period,body) -> (match release_boundaries body with
        | Skip -> Skip | body -> ForRange(v,lo,hi,period,body))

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
      | Guard(_,b) | ForRange(_,_,_,_,b) -> calls b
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
    | Guard(_,b) | ForRange(_,_,_,_,b) -> first_time b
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
      | ForRange(v,lo,hi,period,body) ->
        if mentions v origin then None else
        Option.map (fun body -> ForRange(v,lo,hi,period,body)) (rebase body) in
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
            ForRange (v, lo, hi, per,
              release ?scope_end:child_end (v :: scope) b)
        (* ⚠⚠ **THIS PASS DID NOT ENTER A GUARDED BLOCK**, so every `request_ancilla`
           inside one was never released.  `mentions` and `has_release` beside it
           both recurse into `Guard`; only this one fell through `| y -> y` — an
           omission from the day the constructor landed.  Measured: 20_Grover has
           28 guarded merges whose `count=45` corridors were requested and never
           returned, so `peak_qubits` could only ever rise. *)
        | Guard (sel, b) -> Guard (sel,
            release ?scope_end:(if recursive_owner=None then None else scope_end) scope b)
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
    | Op op -> insert (end_of op) last
    | _ ->
        (match Lazy.force finish with
         | Some t -> insert t (n-1)
         | None -> Hashtbl.replace unreleased (site_pretty b) ()))) in
  Array.iteri
    (fun i x ->
      match x with
      (* ★ A WORKSPACE IS AN ALLOCATION TOO.  A `request_magic` opens `work` for the whole
         distillation and nothing names those qubits again, so its last use IS this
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

(* A GADGET'S DECLARED TOTALS MUST INCLUDE WHAT ITS CALLS CONSUME.

   It was `totals_of body` - `totals_env []`, an EMPTY gadget table - so every
   `Call` arm found no callee and contributed ZERO.  The program header, built
   with `totals_env gadgets body`, composed them properly.  So two headers in one
   file meant different things: a gadget that calls nothing declared its true
   cost, and a gadget that calls something declared only the part outside the
   call.  Measured on 01_primer: `gadget probe` declared `anc: 42` and consumed
   195; `c: 9` against 267 bits actually written.

   The owner's words are "total number of ... used in this gadget", and running a
   gadget runs its callees.  `check_declared` grounds the body, expands the calls
   and counts distinct integers, so the two computations are independent and the
   disagreement was visible the moment the check existed. *)
(* ── §4b.  ★★★ THE SPAN OF A SELF-RECURSIVE GADGET.  ─────────────────────────

   A `.qec` gadget may call ITSELF.  `unaryQROMSegCoh` does, twice per level, in
   both 60_GE2021 and 80_CainXu2026 (and in 40_Lookup / ex_Lookup, which share the
   gadget) — it is the address-decode tree of a unary QROM.  Its span is therefore
   not a number that one left-to-right pass can read off a table: it is a
   RECURRENCE.  Lowering the body with the self-call priced at a fresh symbol `X`
   gives

       T(X)  =  G  +  k * X

   and the span is the fixed point of `S(dv) = T(S(dv - 1))` with `S(0) = 0`, i.e.

       S(dv) = A * (K^dv - 1) / (K - 1)        K >= 2
       S(dv) = A * dv                          K  = 1

   ⚠⚠ `G` AND `k` CARRY THE GUARD.  R1.6 lowers the recursion's base case as a
   guard loop `for rv_g0 < [dv >= 1]`, so what comes back is `G = [dv>=1]*A` and
   `k = [dv>=1]*K`, not `A` and `K`.  Substituting a CONCRETE `dv >= 1` collapses
   the bracket to 1 and recovers both. These samples only propose coefficients.
   A symbolic recursive-cost variable must additionally admit a structural affine
   decomposition, with no residual positive-depth dependence and no base-case recursion.

   ★ EVERY STEP IS CHECKED AGAINST THE LOWERING, NOT ASSUMED:
     - `X` must occur structurally affinely after simplifying the positive-depth guard
     - the resulting level cost and branching factor must be depth-free
     - the branching factor must be a literal and depth-free
     - the base case may have cost B, but must have recursive coefficient zero
   and `Div` is exact here: `K^dv - 1` is divisible by `K - 1` for every `K`, so
   the floor division in `idx` loses nothing. *)

(** ★★★ **BOUND AWAY A TABLE READ.**

    ⚠⚠ A QROM's LEAF COST DEPENDS ON THE TABLE, so its span is not a function of
    the parameters alone.  `unaryQROMSegCoh`'s base case costs
    `W*(T[tOff + base]/2^(W - 1 - j)%2 * 282725)` — the leaf emits work only where a
    table BIT is set, and each of the `2^d` leaves reads a DIFFERENT entry.  No
    closed form over `idx` can express that: there is no summation operator, and a
    single expression instantiated once at the top-level call cannot vary per leaf.

    ★ SO THE SPAN BECOMES A **BOUND**, WHICH IS WHAT THE LAYER ALREADY ASKS FOR.
    `QParamSpecSys.gadgetSpanOK` compares `makespan(body) <= span` — `<=`, not `=`,
    and its docstring says slack is "safe in the direction that over-charges".  A
    table bit is at most 1, so `e % m <= m - 1` bounds every such term, and the
    result is the schedule in which EVERY table entry is set: the worst case.

    ⚠ AN `Arr` THAT IS NOT UNDER A `Mod` IS REFUSED, not guessed.  A bare table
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
    ⚠ EVERY self-call must decrement the SAME formal by ONE.  Two different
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
  (* ⚠ THE ARGUMENT LIST INCLUDES THE REGISTER FORMALS, which `formals` does not,
     so positions are compared against the FULL formal list. *)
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
    | Guard(_,body)->collect body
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
  (* ⚠ SYMBOLICALLY TOO, NOT ONLY AT LITERALS.  The SPAN of every corpus gadget
     grounds to a numeral, so requiring three `Lit`s cost nothing while this
     solver was span-only.  A WIDTH does not — `unaryQROMSegCoh`'s physical
     ancilla total carries `W` — and `| _ -> false` then refused a recurrence that
     is perfectly linear.  The second differences are compared as EXPRESSIONS,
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
  (* ★ THE BASE CASE IS `S(0)`, AND IT NEED NOT BE ZERO.  R1.6 lowers the two arms
     of the recursion as complementary guard loops — `for rv_g0 < [dv >= 1]` and
     `for rv_e0 < [dv = 0]` — so probing at `dv = 0` runs the LEAF arm alone and
     probing at `dv = 1` runs the RECURSIVE arm alone.  `t0|dv=0` is therefore
     exactly `B` and `t0|dv=1` exactly `A`, with no algebra needed to separate them.
     ⚠ BOUNDED, because a QROM leaf's cost depends on the table. *)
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
  (* ★ `S(dv) = A*(K^dv - 1)/(K - 1)  +  K^dv * B`.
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

(** ★★ THE AUTHORED MACHINE, RENDERED AS THE `machine { … }` BLOCK THE LANGUAGE ALREADY
    DEFINES.  Key order and spelling are `QParamSpecSys/Spec.lean:1244 renderMachine`'s, so a
    listing this compiler writes is readable by the checker written for hand-authored ones.

    ⚠⚠ ONLY WHAT THE SOURCE DECLARED IS EMITTED.  A field the author did not declare is
      OMITTED, not defaulted: `#sys_resource` then refuses the listing for not declaring its
      atomic timing parameters, which is the CORRECT outcome for a machine whose value nobody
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

(** ★★★ THE AUTHORED OBLIGATION BLOCK, CARRIED AND NOT COMPUTED.

    [!!!] THERE IS NO RENDERING HERE AND THERE MUST NOT BE.  `machine_block` above
      maps the source's `key=value` spelling onto the artifact's `key: value` one
      through a rename table; that is shipped, and a table is a thing that can
      drift.  This carries the AUTHOR'S OWN LINE, so the source text and the
      artifact text are the same text and there is nothing to drift.

    ⚠⚠ AND NOTHING IS DERIVED.  `Spec.lean`'s `renderSpecOf` can PRINT the bounds a
      listing computes, and printing those into the artifact would make
      `#sys_resource` compare the schedule against itself — `x = x` wearing a
      proof's clothes.  The obligations must come from a human, which is why the
      only input here is the line the human wrote.

    ⚠ NO BLOCK unless the source declares one.  `#sys_resource` then refuses the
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
  solved_widths := [];
  Hashtbl.reset g_span;
  Hashtbl.reset unreleased;
  Hashtbl.reset syn_width;
  Hashtbl.reset syn_pos;
  Hashtbl.reset formals_of;
  Hashtbl.reset source_formals_of;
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
  (* SEED THE PROGRAM BODY'S BIT CURSOR TOO.  Each GADGET's cursor is seeded above
     that gadget's R1 total so an invented band cannot land inside a declared one -
     and the PROGRAM body was left at zero, so a top-level seam's syndrome collided
     with the extraction that followed it.  `02_tinject.qppm`, which injects twice at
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
    (* ★ The extraction gadget is emitted ONCE, from the DECLARED code — and ONLY
       when the source actually extracts, explicitly or during encoded-state
       preparation. ⚠ Emitting it unconditionally put 24
       two-qubit gates into a listing whose source has no `extract` at all
       (90_Pauli), which is a code block declared for nothing AND makes B8a's
       `gate2q > 0` guard pass for the wrong reason. *)
    (* TWO GADGETS, ONE PER REGISTER A CODE BLOCK CAN LIVE IN. *)
    let built =
      ref
        (if file_needs_extraction f then
           List.map(fun(name,code,dreg)->extraction_gadget ~dreg ~name ~m ?routing_bandwidth code) helper_codes
         else [])
    in
    (* EXPLICIT `let`, BECAUSE `a @ b` EVALUATES RIGHT TO LEFT IN OCaml.  Written as
       `!built @ List.map (... built := !built @ [g] ...) gs` the map runs FIRST, so
       `!built` is read AFTER every gadget has already been appended to it - and the
       file was emitted with `jointZZ` declared TWICE.  The same evaluation-order trap
       that once stamped a route after the gates it authorises; the same fix. *)
    (* ★ THE EXTRACTION GADGETS ARE CALLEES TOO, and their spans must be in the
       table before ANY body is lowered - the program body calls them directly. *)
    (* ★ THE EXTRACTION GADGETS GET THE RELEASE PASS TOO.  They are built by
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
    List.iter (fun (g : gadget) -> Hashtbl.replace g_span g.gname g.gspan) !built;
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
           (* ⚠ A GADGET SEES THE SAME DATA-PATCH WIDTH AS THE PROGRAM.  Its body
              runs on the caller's registers, so the qubits idling during its
              surgeries are the program's, not a set of its own. *)
           c'.data_patches <- dp;
           (* ★ SEED THE BIT CURSOR ABOVE R1's OWN TOTAL for this gadget, so a
              band R2 invents can never land inside one R1 declared. *)
           c'.mr_next <- g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum;
           (* ★ LOWERED AT ZERO, THEN SHIFTED BY `#pa` — R1's design, one layer
              down.  The body's physical ancilla indices are pure offsets, so the
              gadget is reusable at any base, and its WIDTH is what the call site
              advances by. *)
           (* ★★★ A SELF-RECURSIVE GADGET IS PRICED BEFORE ITS BODY IS LOWERED FOR
              REAL.  `solve_self_span` probes the body three times with the self-call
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
           (* ★★★ **AND THE SAME RECURRENCE FOR THE TWO WIDTHS.**       [2026-09-04]

              ⚠⚠⚠ THE SPAN WAS SOLVED AND THE WIDTHS WERE NOT.  `pa_width` and
                `syn_width` are written AFTER the body is lowered, so while the body
                was being lowered a self-call read them through
                `with Not_found -> Lit 0` — the same zero-width stub defect R1 had,
                one layer down.  Every physical ancilla the parent allocated after a
                recursive call therefore started where the call began, and the child
                took exactly those indices: `ancilla[7533] ALLOCATED TWICE` on the
                lookup witness, parent against child.
              ★ `solve_self_span` IS ALREADY THE RIGHT SOLVER — it probes the body
                at 0, 1 and 2, checks LINEARITY, separates the per-level cost `A`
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
           let body = Compile_profile.stage ("R2 lower " ^ g.Qec_ast.gname)
             (fun () -> Gexpr.with_physical_fold_cache(fun () ->
               Gexpr.with_normalization_cache(fun () ->
                 Gexpr.with_fold_cache (fun () -> lower c' g.Qec_ast.gbody)))) in
           (* ★ RELEASE EVERY ANCILLA AT THE END OF ITS LIFE — see §4c. *)
           let body = Compile_profile.stage ("R2 release " ^ g.Qec_ast.gname)
             (fun () -> release_at_last_use ?recursive_owner ~scope_end:c'.t ~scalar_scope:c'.scalar_scope m body) in
           (* A release adds no duration, but its conservative last-use bound may
              exceed the lowering clock. Expose that horizon to every caller.
              Recursive closed-form span reconciliation remains a separate check. *)
           let span = match self_span with
             | Some s -> s
             | None -> Compile_profile.stage ("R2 release horizon " ^ g.Qec_ast.gname)
                 (fun () -> include_release_completion m c'.t body) in
           (* ⚠ THE SOLVED FORM WINS FOR A RECURSIVE GADGET, exactly as it does for
              the span two lines down: `c'.pa_next` is `local + K*W(dv-1)`, which IS
              `W(dv)`, but only up to whatever shape `fold` left it in — and the
              closed form is the one a reader can check against the recurrence. *)
           if not (fst (solved_of g.Qec_ast.gname)) then
             Hashtbl.replace pa_width g.Qec_ast.gname (fold c'.pa_next);
           (* ★ AND ITS SPAN, so a later gadget's call site can charge for it.
              ⚠ FOR A RECURSIVE GADGET THE CLOSED FORM WINS, not `c'.t`.  The two are
              equal — `c'.t` is `G + K*S(dv-1)`, which IS `S(dv)` — but only up to
              whatever shape `fold` leaves them in, and the closed form is the one a
              reader can check against the recurrence. *)
           Hashtbl.replace g_span g.Qec_ast.gname
              span;
           (* The FULL classical width — R1's declaration plus everything R2 put
              above it — and the position of the formal the caller passes it in. *)
           if not (snd (solved_of g.Qec_ast.gname)) then
             Hashtbl.replace syn_width g.Qec_ast.gname (fold c'.mr_next);
           Option.iter (Hashtbl.replace syn_pos g.Qec_ast.gname)
             (Qec_call_arguments.scalar_position g.Qec_ast.gformals Qec_ast.syn_base_formal);
           (* GADGET-LOCAL, as at the .qec layer: physical ancillas are
              `ancilla[0..w)` inside the body and the base is a call argument. *)
           { gtotals = bounds_of c' g.Qec_ast.gtotals.Qec_ast.t_bits
           ; gname = g.Qec_ast.gname
           (* THE REGISTER FORMAL DOES NOT DESCEND.  A `.qec` gadget declares
              `Surface[N] Q` because that layer addresses logical PATCHES by family; the
              `.sysprog` addresses physical qubits as `data[i]` and has no notion of a
              register formal at all.  Carrying it down gave every checker a formal it then
              tried to EVALUATE as an index - `Q` is unbound, the walk aborted on the
              exception, and three checks silently collapsed to a fraction of their sites
              (176 ancilla allocations became 64) while still printing OK. *)
           ; gformals =
               List.filter_map
                 (function Qec_ast.FIdx v -> Some v | Qec_ast.FFam _ -> None)
                 g.Qec_ast.gformals
               @ [ pa_base_formal ]
           ; gspan = span
           ; gbody = body }
           |> fun g' -> built := !built @ [ g' ]; g')
         f.Qec_ast.gadgets
    in
    head @ rest
  in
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
  { (* [!] DERIVED FROM THE CODE AND THE MACHINE THIS COMPILE WAS GIVEN, never transcribed.
       `react` is NANOSECONDS: the header once said `10` (a CYCLE count) while the machine
       said `decoder_latency_ns: 10000`, and every listing was refused until the constant
       moved to the unit its own comment already quoted. *)
    (* [!!!] EVERY NUMBER ON THESE THREE LINES IS NOW EITHER THE SOURCE'S OR A
       DECLARED DEFAULT - not one of them is a literal typed here.  `cycle` and
       `factories` WERE literals, so a listing said "1 factory, 1 us cycle"
       whatever machine it had been compiled for, and the two numbers a resource
       reviewer looks at first were the two the compiler had made up. *)
    mblock = machine_block mkvs
  ; sblock = spec_block sline @ contracts @ (match factory with
      | Some f -> [Factory_decl.declaration f]
      | None -> [])
  ; mhdr = machine_header code.Code.d c.m
  ; params = f.Qec_ast.params
  ; witness = f.Qec_ast.witness
  ; gadgets = List.map (fun g -> {g with gbody=erase_maintenance_calls g.gbody}) gadgets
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
            Qec_ast.Stmt(Qec_ast.PrepState(Qec_ast.PSYPlus,block))]) in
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

(* ── §6.  ★ B8a — THE ANTI-VACUITY GUARD.

   `gate2q > 0` whenever the source contains an extract.  THE GIVE-AWAY THAT A
   LISTING WAS NEVER LOWERED IS `gate2q: 0`, which every previously shipped
   listing said.  This makes it a check rather than an observation. ────────── *)

type guard_report = { g_ok : bool; g_notes : string list }

(** ★★★ **IS THE DISTILLED STATE ACTUALLY INJECTED?**  Returns the magic destinations that no
    later statement of the same unit consumes.                       [owner, 2026-09-04]

    Owner: *"please check and see whether after the magic state is produced in that block of
    ancilla, you have also explicitly compiled the circuit to inject that logical T into data
    logical qubit … Without this the circuit is totally wrong."*

    ⚠⚠⚠ THE GUARD THAT WAS SUPPOSED TO ANSWER THIS HAD DIED WITHOUT SAYING SO.  It read
      `cnt.magic > 0 && cnt.injects = 0`, and `injects` counted `inject_state` instructions — an
      opcode deleted on 2026-09-04.  Nothing has incremented that field since, so the guard was
      TRUE on every listing that draws a state: it fired on 14 of 29 and meant nothing.  A red
      light that cannot go green is exactly as uninformative as a green one that cannot go red.

    ★ WHAT IS ACTUALLY CHECKABLE, AND IT IS CHECKABLE AT THE `.qec` LAYER.  Injection is a
      lattice-surgery seam: the port must appear as a FACTOR of a later merge, split or logical
      measurement.  R2 emits no magic-specific circuit and should not — the seam is lowered from
      the `.qec` statements the PPM emitter already wrote (`ppmc.ml`, `inject_t_rot`) — so the
      honest question is whether those statements are THERE, and that is a syntactic property of
      the source.
    ⚠ PER UNIT, NOT PER FILE.  A merge in another gadget does not consume this gadget's port, and
      accepting one would make the check pass on a file that draws a state in a gadget which never
      touches it.
    ⚠ A FRAME UPDATE IS NOT A CONSUMER.  It reads an outcome; it does not measure the port out. *)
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
        | Qec_ast.MergeBatch ts -> List.iter see ts
        | Qec_ast.Split (Some sp) -> see sp.Qec_ast.yields
        | Qec_ast.MeasLogical (f, _) -> see [ f ]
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
  (* ★ SYSCALL COMPLETENESS — owner: *"it's really easy to forget decoding
     System call!"*  Each of these was, at some point, exactly zero. *)
  (* ⚠ THE EXPECTED IMBALANCE IS THE `|Y+>` POLICY, AND IT IS SUBTRACTED BY NAME.
     R1 deliberately does not free a `|Y+>` preparation: the state must stay live
     until the gadget consuming it measures it, and the artifact does not say
     when that is.  Freeing early would UNDER-state peak tiles, the forbidden
     direction.  So `y_unfreed` allocations are expected to be outstanding — and
     anything BEYOND that is a real leak. *)
  if cnt.allocs > cnt.requests then (
    ok := false;
    notes :=
      Printf.sprintf
        "ANCILLA NOT REQUESTED: %d alloc_ancilla, only %d request_ancilla — the          program resets qubits it never asked the OS for."
        cnt.allocs cnt.requests
      :: !notes);
  (* ★ NO SILENT CAPS.  A LIBRARY declares no `program[q: ...]` header, so the
     width of the register its gadgets run on is not in the file and the idle
     pass cannot cover it.  That is a real limit on the listing's decoder
     accounting and it is REPORTED — a listing with extractions and zero idle
     extractions otherwise reads as "nothing was idling", which is a much
     stronger claim than "I could not tell". *)
  let data_width_missing = match Qec_data_capacity.admit src with
    | Ok capacity -> Qec_data_capacity.blocks capacity = None | Error _ -> true in
  if file_has_extract src && data_width_missing then
    notes :=
      "IDLE COVERAGE INCOMPLETE: this library has no declared data-register width.        A library declares no `program[q: ...]`, so the data-register width its        gadgets operate on is unstated and the idle pass can only see ancilla        patches.  The decoder load below is a LOWER BOUND."
      :: !notes;
  (* ⚠ COUNTED FROM THE SOURCE, not from the emitted measurements: an
     extraction's X-checks are also `Measure 1` on an ancilla that writes a band,
     so counting those conflated syndrome with outcome. *)
  (* ★ EVERY DECODE NAMES ITS DATA.                                  [owner 4]
     A `decode_syndrome rounds=r` with no band tells the decoder how long to run
     and not what to run on.  Made a hard failure so it cannot come back. *)
  let bare_decodes =
    let rec go = function
      | Skip | Call _ -> 0
      | Op { kind = (DecodeSyndrome _ | DecodeSyndromeInput _); reads = []; _ } -> 1
      | Op _ -> 0
      | Seq (a, b) -> go a + go b
      | ForRange (_, _, _, _, b) | Guard (_, b) -> go b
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
  (* ★ SAID, NOT HIDDEN.  The rotation's decoder bits are its own (see the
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
  (* ★ THE REPLACEMENT FOR THE DEAD `injects` COUNTER — see `magic_uninjected`. *)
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
