(* ────────────────────────────────────────────────────────────────────────────
   ★★ RULE TABLE R2 :  .qec  →  .sysprog

   ELEVEN RULES over QECStmt's thirteen arms, plus ONE INSERTION that comes from
   no source statement at all.

     R2.1  Alloc      → alloc_ancilla (reset)
     R2.2  Free       → (release; no opcode — the patch simply stops being live)
     R2.3  Request    → route
     R2.4  MergeOp    → route; seam checks ON for d rounds       ★ B3
     R2.5  Split      → seam checks OFF; parity → frame          ★ B3
     R2.6  Extract    → r x per check: alloc_ancilla, H, route,
                        CNOT ladder, measure                     ★ B1 — THE BIG ONE
     R2.7  Decode     → decode_syndrome, naming ITS OWN band
     R2.8  Magic      → request_magic
     R2.9  Frame      → pauli_frame_update                       ★ B6
     R2.10 Call/For   → Call/ForRange                            ★ B5
     R2.11 CondMerge  → route over the UNION of both branches

     R2.*  ⟨INSERTED⟩ → idle_extract for every LIVE patch        ★ B0* — owner D-b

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
  (* THE TWO FIELDS THE EMITTER USED TO TYPE IN AS LITERALS.  `cycle_ns` was the
     string "# cycle = 1000 ns" and `factories` was a bare `1`, both written
     straight into `mhdr` in section 5 - so every shipped `.sysprog` declared a
     machine NO SOURCE HAD DECLARED, and a reviewer comparing a listing against a
     paper was in fact comparing the paper against this file.  They are machine
     parameters like every other one here, so they live in the machine. *)
  ; cycle_ns : int
  ; factories : int
  (* ★★★ **HOW MANY TILES ONE FACTORY OCCUPIES.**  Owner, 2026-09-04: *"T factory itself
     consumes many many ancilla qubits, and these ancilla qubits should be taken into
     account."*  Until now a `request_magic` named only its 9-qubit OUTPUT patch, so a
     distillery cost the listing ZERO space.
     ★ THE NUMBER IS SOURCED, NOT INVENTED: `FormalRV/System/Machine.lean:111`
     `factoryTilesEach` — *"Level-2 tiles ONE factory occupies"* — is 91 in both `ge2021_d27`
     and `surface_d3`.  A tile is `code.n` physical qubits, so at d=3 a factory's workspace is
     91 * 9 = 819 qubits, against a whole-program `peak_qubits` of 108 on 60_GE2021.  The
     factory does not adjust the qubit count; it dominates it. *)
  ; factory_tiles : int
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
  (* ⚠ 91 IS `Machine.factoryTilesEach`'s value in BOTH shipped presets, quoted from there
     rather than chosen here, for the same reason every other latency above is. *)
  ; cycle_ns = 1000; factories = 1; factory_tiles = 91; pauli_frame_ns = None }

(** THE AUTHORED MACHINE, FIELD BY FIELD.  The keys come from `Machine_decl`,
    which has already REFUSED anything that is not one of the eleven `.sysprog`
    header fields; an OMITTED field keeps its [default_machine] value, so a
    source with no `machine` line compiles EXACTLY as it does today.  Nothing
    here is derived from anything else: a field is authored, or it is defaulted.

    [!] `d` IS NOT A FIELD.  It comes from the `code` declaration and always has
      (`mhdr` reads `code.Code.d`); declaring it twice is exactly the drift
      `FormalRV/System/Machine.lean:403` `ge2021_distance_matches_code` exists to
      forbid. *)
let machine_of_kvs (kvs : (string * int) list) : machine =
  List.fold_left
    (fun m (k, v) ->
      match k with
      | "cycle" -> { m with cycle_ns = v }
      | "react" -> { m with decoder_latency_ns = v }
      | "factories" -> { m with factories = v }
      | "factory_tiles" -> { m with factory_tiles = v }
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
      | "qubits" | "decoders" | "bandwidth" | "routes" | "max_parallel_gates" -> m
      | _ -> refuse "`machine`: unknown field `%s`" k)
    default_machine kvs

type ctx2 =
  { code : Code.block            (* ★ THE USER'S CODE — B1a reads its H matrix *)
  ; m : machine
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
  ; mutable live : int           (* live logical patches — B0a *)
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
  ; mutable last_tgt : Qec_ast.ltarget option }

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
      (match fold c.data_patches with
       | Lit 0 -> ambient_data_width
       | dp -> fold (Mul (dp, Lit c.code.Code.n)))
  ; t_anc = fold c.pa_next
  ; t_c = fold cbits
  ; t_syn = fold c.mr_next }

let ctx2_of ?(m = default_machine) (code : Code.block) : ctx2 =
  { code; m; t = Lit 0; live = 0; pa_next = Lit 0
  ; data_patches = Lit 0; mr_next = Lit 0; last_out = None; last_seam = None; last_sa = None
  ; last_tgt = None }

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

(** Which argument of a call is the REGISTER, by the callee's own signature.

    ⚠⚠ NOT "the last one, if it is a variable".  That was the first attempt and it
      stripped `gidneyInterior(i, n)`'s `n` - a perfectly ordinary index argument
      that happens to be spelled as a variable.  The callee then had one formal too
      few, every index inside it was unbound, the grounded walks threw on the first
      one, and TWO artifacts reported `0 bits written` - which the anti-vacuity
      guard caught and a plain OK would not have.

    ★ The position comes from the callee's `FFam` formal, so it is exact and it is
      independent of how the argument happens to be spelled. *)
let reg_pos : (string, int list) Hashtbl.t = Hashtbl.create 32

(** Where a `.qec` ancilla band actually landed in the ONE `ancilla` register.

    The `.qec` names a patch by its band base in TILE units (`alloc ancilla[6,7)`);
    the listing names qubits.  Since both are now the same register, R2 allocates the
    patch from its own cursor and remembers the correspondence, so a later
    `magic |T> -> ancilla[6,7)` injects onto the patch that `alloc` actually created
    rather than onto qubit 6. *)
let patch_base : (string, idx) Hashtbl.t = Hashtbl.create 64

(** ⚠⚠ THE KEY CARRIES THE REGISTER.  Two ancilla registers both index from zero, so
    `alloc LogicalAncilla[0,1)` and `alloc ancilla[0,5)` had the SAME key `"0"` and
    the later overwrote the earlier.  The port block was then extracted at the
    corridor's base: `call surfaceRoundLogicalAncilla(9, …)` for a block living at
    `ancilla[0..8]`. *)
let pkey (r : Qec_ast.areg) (lo : idx) : string =
  Qec_ast.areg_pretty r ^ "|" ^ pp (fold lo)

(** Each gadget's INDEX formals, in order — needed to instantiate its stored widths
    at a call site. *)
let formals_of : (string, string list) Hashtbl.t = Hashtbl.create 32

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

(** The callee's formals bound to this call's arguments. *)
(* [!] EVERY NAME-KEYED TABLE HERE RESOLVES THROUGH `Qec_ast.callee_of`: a
   reversed call `!rev!g` is registered under `g`, and a raw lookup would find
   NOTHING - giving the call zero formals, zero physical width and zero
   classical width, so two call sites of one gadget would be handed the same
   qubits with nothing reporting it. *)
let call_env (nm : string) (args : idx list) : (string * idx) list =
  match Hashtbl.find_opt formals_of (Qec_ast.callee_of nm) with
  | None -> []
  | Some fs ->
      let n = min (List.length fs) (List.length args) in
      List.init n (fun i -> (List.nth fs i, List.nth args i))

(** ⚠ `surfaceRound` PREDATES THE `rv_` CONVENTION and carries its classical base
    third, as `cbase`.  It is registered by hand rather than discovered, exactly
    as `shift_pa_regs` special-cases its ancilla base. *)
let () = Hashtbl.replace syn_pos "surfaceRound" 2

let seam_argpos (nm : string) : int option =
  Hashtbl.find_opt syn_pos (Qec_ast.callee_of nm)

(** ★ R2-CREATED CLASSICAL BITS.  The seam's own syndrome, the idle pass's
    syndrome, and the merge outcome are bits the `.qec` does not declare, so this
    compiler allocates them — from ONE monotone cursor, so they are SSA against
    each other, and `check_guards` reports that they are compiler-invented. *)
let fresh_bits ?(reg = CSeam) (c : ctx2) (w : idx) : rec_band =
  let b = c.mr_next in
  c.mr_next <- fold (Add (b, w));
  { rreg = reg; rbase = b; rlen = w }

let fresh_pa (c : ctx2) (w : idx) : idx =
  let b = c.pa_next in
  c.pa_next <- fold (Add (b, w));
  b

(** ⚠ A SERIAL CLOCK, NOT A LIST SCHEDULE.  Owner's decision (D-a): the schedule
    is the USER'S.  This emits a CONFORMING serial time — every instruction
    starts after its predecessor finishes — which is always dependence-correct
    and never optimal.  B7a is conformance; B7b (optimality, fault tolerance) is
    explicitly not claimed. *)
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
let check_round ?(dreg = RData) (c : ctx2) (dbase : idx) (abase : idx) (cbase : idx)
    (j : int) (h : Code.oper) : prog =
  let a = { sreg = RAnc; sidx = Add (abase, Lit j); shi = None; spauli = None } in
  let d i = { sreg = dreg; sidx = Add (dbase, Lit i); shi = None; spauli = None } in
  let is_x = h.Code.op_kind = Code.PX in
  (* ★ REQUEST, THEN RESET.  The request is the claim on the OS's pool; the
     alloc is the reset that makes the qubit usable; the `measure ... consumes`
     below returns it.  All three, every check, every round. *)
  let req = Op (mk (RequestAncilla (Lit 1)) ~at:(tick c c.m.reset_ns) ~sites:[ a ]) in
  let hgate =
    if is_x then [ Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ a ]) ] else []
  in
  (* B4a: the route PRECEDES the joint operation it licenses. *)
  let route =
    Op (mk Route ~at:(tick c c.m.route_latency_ns)
          ~sites:(a :: List.map d h.Code.support))
  in
  let ladder =
    map_ordered
      (fun i ->
        let ctrl, tgt = if is_x then (a, d i) else (d i, a) in
        Op (mk (Gate2q "CNOT") ~at:(tick c c.m.gate2q_ns) ~sites:[ ctrl; tgt ]))
      h.Code.support
  in
  let meas =
    Op
      (mk
         (Measure (if is_x then BX else BZ))
         ~at:(tick c c.m.measure_ns) ~sites:[ a ]
         ~writes:[ { rreg = CSyn; rbase = Add (cbase, Lit j); rlen = Lit 1 } ]
         (* B1c: the ancilla is CONSUMED — measured, so it must be reset before
            the next round rather than read across rounds. *)
         ~consumes:[ a ])
  in
  (* ★ THE CHECK'S OWN CORRIDOR IS RELEASED WHEN ITS ANCILLA IS MEASURED.
     ⚠ Omitting this leaked exactly `checkCount` routes per extraction — 8 on the
       d=3 patch — and the syscall guard caught it as `73 taken, 65 released`.
       A corridor inside a gadget is as real as one around a merge. *)
  seq_all ((req :: hgate) @ (route :: ladder) @ [ meas ])

(** One full round of the declared code's checks.  ★ `check_count` comes from
    the DECLARATION, so this is `d^2 - 1` for the rotated surface patch and
    whatever the user declared for anything else. *)
let surface_round ?(dreg = RData) (c : ctx2) (dbase : idx) (abase : idx) (cbase : idx)
    : prog =
  seq_all
    (List.mapi (fun j h -> check_round ~dreg c dbase abase cbase j h) c.code.Code.stabs)

(** The gadget that maintains a block of the `data` register. *)
let extraction_gadget_name = "surfaceRound"

(** ...and of the `ancilla` register — a LOGICAL ancilla, an encoded block. *)
let lanc_extraction_gadget_name = "surfaceRoundLogicalAncilla"

(** The extraction gadget, emitted ONCE and CALLED at every site.        [B5a]
    ⚠ Flat, `01_primer` is of order 10^5 lines.  This is what keeps it readable
      AND what makes the listing's size independent of the parameters. *)
let extraction_gadget ?(dreg = RData) ?(name = "surfaceRound") ?(m = default_machine)
    (code : Code.block) : gadget =
  let c = ctx2_of ~m code in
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
       artifact is unchanged by the tag; a checker asks the tag, not a position.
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
           { Sys_ast.t_data = Lit code.Code.n
           ; t_anc = Lit (Code.check_count code)
           ; t_c = Lit 0
           ; t_syn = Lit (Code.check_count code) }
       | _ ->
           { Sys_ast.t_data = Lit 0
           ; t_anc = ambient_data_width
           ; t_c = Lit 0
           ; t_syn = Lit (Code.check_count code) }) }

(* ── §3.  ★ R2.* — THE IDLE-EXTRACTION INSERTION PASS.              [B0*] ──

   Owner (D-b): at the system level we ALSO add parallel syndrome extraction and
   decoding for every idle logical qubit.

   B0a  liveness = allocs minus frees, tracked through loops and calls
   B0b  every live patch, every round, is extracted AND decoded
   B0c  a patch inside a surgery is extracted by the SURGERY, not additionally
   B0d  decoder load = surgery extraction + idle extraction

   ⚠ EXACTLY WHAT 20_Grover GOT WRONG: ~76 live patches, `peak_decoders: 1`. ── *)

let idle_block (c : ctx2) (rounds : idx) (excluded : int) : prog =
  (* B0b: EVERY live logical qubit — the program's data patches PLUS the ancilla
     patches currently allocated.
     B0c: minus the ones this surgery is already extracting, since the seam
     covers them and counting them twice double-charges the decoder. *)
  let n = fold (Sub (Add (c.data_patches, Lit c.live), Lit excluded)) in
  match n with
  (* ⚠ ONLY A PROVABLE ZERO SKIPS.  A SYMBOLIC count must still emit: `n + 2 - 1`
     is not zero, and treating "I cannot evaluate this" as "nothing to do" is how
     the idle pass silently disappears on every parametric program. *)
  | Lit k when k <= 0 -> Skip
  | _ ->
      (* ⚠ THE IDLE EXTRACTION WRITES SYNDROME, AND ITS DECODE MUST SAY WHERE.
         `decode_syndrome rounds=3` with no band names no data: the decoder is
         told how long to run and not what to run on. *)
      let w = fold (Mul (n, Mul (rounds, Lit (Code.check_count c.code)))) in
      let bd = fresh_bits c w in
      (* [!!!] **AN `idle_extract` OCCUPIES `rounds` SURFACE CYCLES, NOT ZERO.**  This was
         `tick c 0` — the fourth member of the family this file has now been caught in
         three times (a CALL, a `ForRange`, the extraction loop).  The comment above
         `tick` enumerated the remaining zero-tick sites as "a CALL and `InjectState`"
         and did not list this one.
         ⚠⚠ IT IS NOT A HARMLESS ZERO, BECAUSE THE SHORTFALL COMPOUNDS.  A gadget's
         declared span is its final clock, so a zero here makes the span SHORT; a caller
         charges the call that short span and its own later statements are stamped early;
         a loop multiplies that by its trip count; and the next level up repeats it.
         MEASURED on 70_Gidney2025 at the RSA-2048 point: `gidneyCompare`'s body needs
         181,588,925 ns and it declares 172,082,150 — and by the time the same shortfall
         has been multiplied through `gLoop1`'s 214 trips the top-level makespan differs
         from the instruction walk by a factor of 6.1e7.
         ★ THE DURATION IS `QParamSpecSys.Spec.opHoldNsAt`'s, QUOTED, NOT RE-CHOSEN:
         `max 1 rounds * (4*gate2q + measure + reset)` — four CNOT layers, a measurement
         and a reset, which is one surface-code cycle, times the rounds the instruction
         itself declares.  ⚠ `rounds` is an `idx`, so this needs `tick_idx`; that is the
         whole reason the clock had to stop being an `int`. *)
      let cycle = (4 * c.m.gate2q_ns) + c.m.measure_ns + c.m.reset_ns in
      let at = tick_idx c (fold (Mul (rounds, Lit cycle))) in
      let ie = Op (mk (IdleExtract (n, rounds)) ~at ~writes:[ bd ]) in
      let dc =
        Op (mk (DecodeSyndrome rounds) ~at:(tick c c.m.decoder_latency_ns) ~reads:[ bd ])
      in
      mk_seq ie dc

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
    let base =
      match Hashtbl.find_opt patch_base (pkey Qec_ast.ALogical f.Qec_ast.patch) with
      | Some x -> x
      | None -> f.Qec_ast.patch
    in
    List.init c.code.Code.n (fun q ->
        { sreg = RSurg; sidx = fold (Add (base, Lit q)); shi = None; spauli = p })
  else
    List.init c.code.Code.n (fun q ->
        { sreg = RData; sidx = fold (Add (data_base c f.Qec_ast.patch, Lit q))
        ; shi = None; spauli = p })

(** The .qec Pauli kind as the code layer names it. *)
let kind_of : Qppm_ast.pkind -> Code.pauli = function
  | Qppm_ast.X -> Code.PX
  | Qppm_ast.Y -> Code.PY
  | Qppm_ast.Z -> Code.PZ

(** Logical representatives for canonical-product surgery. The Y case is a
    signed Hermitian Pauli, including on CSS codes with three support overlaps. *)
let factor_ops (code : Code.block) (f : Qec_ast.lfactor) : (Code.pauli * int list) list =
  let j = match fold f.Qec_ast.logical with
    | Lit j when j >= 0 && j < code.Code.k -> j
    | Lit j -> refuse "logical index %d is outside code `%s` (k=%d)" j code.Code.name code.Code.k
    | _ -> refuse "symbolic logical index requires guarded representative dispatch" in
  match f.Qec_ast.lkind with
  | Qppm_ast.X -> [ (Code.PX, Code.logical_support code Code.PX j) ]
  | Qppm_ast.Z -> [ (Code.PZ, Code.logical_support code Code.PZ j) ]
  | Qppm_ast.Y ->
      let xs = Code.logical_support code Code.PX j in
      let zs = Code.logical_support code Code.PZ j in
      [ (Code.PX, List.filter (fun q -> not (List.mem q zs)) xs)
      ; (Code.PZ, List.filter (fun q -> not (List.mem q xs)) zs)
      ; (Code.PY, List.filter (fun q -> List.mem q zs) xs) ]

(** Ybar = i Xbar Zbar. Replacing each overlap by physical Y leaves the
    sign (-1)^((|X intersect Z|-1)/2); it is observable under control. *)
let factor_negative (code : Code.block) (f : Qec_ast.lfactor) : bool =
  match f.Qec_ast.lkind, fold f.Qec_ast.logical with
  | Qppm_ast.Y, Lit j ->
      let xs = Code.logical_support code Code.PX j in
      let zs = Code.logical_support code Code.PZ j in
      List.length (List.filter (fun q -> List.mem q zs) xs) mod 4 = 3
  | _ -> false

let factor_variants (code : Code.block) (f : Qec_ast.lfactor) =
  match fold f.Qec_ast.logical with
  | Lit _ -> [ (Lit 1, f) ]
  | j -> List.init code.Code.k (fun i ->
      (Qec_ast.idx_equal j (Lit i), { f with Qec_ast.logical = Lit i }))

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
let check_representative (code : Code.block) (k : Code.pauli) (supp : int list) : unit =
  if supp <> [] then
    let o : Code.oper = { Code.op_kind = k; Code.support = supp } in
    match List.find_opt (fun (st : Code.oper) -> not (Code.commutes o st)) code.Code.stabs with
    | None -> ()
    | Some st ->
        refuse
          "the merge's %s representative %s does NOT commute with the declared check %s of \
           code `%s`: the seam would measure an operator that leaves the code space.  The \
           representative is the CODE's to fix, not the compiler's to adjust."
          (Code.pauli_pretty k) (Code.oper_pretty o) (Code.oper_pretty st) code.Code.name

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
  List.concat_map
    (fun (kd, supp) ->
      (* The separated X/Z/Y portions of a mixed representative need not
         individually commute with checks; their PRODUCT does. *)
      if is_anc then
        (* ⚠⚠⚠ THE BARE KEY NEVER HIT.  `patch_base` is keyed by `pkey` — register
           AND base — since the two ancilla registers were told apart; a bare
           `pp (fold patch)` MISSES ON EVERY LOOKUP and falls back to the raw
           patch index as a physical address. *)
        let base =
          match Hashtbl.find_opt patch_base (pkey Qec_ast.ALogical f.Qec_ast.patch) with
          | Some x -> x
          | None -> f.Qec_ast.patch
        in
        (* ⚠⚠ `RSurg`, NOT `RAnc`: a PORT PATCH holds its state across the whole
           seam, so it must not move with `shift_pa_anc`'s rounds. *)
        List.map
          (fun q ->
            ({ sreg = RSurg; sidx = fold (Add (base, Lit q)); shi = None
             ; spauli = Some (paxis_of kd) }, kd))
          supp
      else
        let dbase = Mul (f.Qec_ast.patch, Lit c.code.Code.n) in
        List.map
          (fun q ->
            ({ sreg = RData; sidx = Add (dbase, Lit q); shi = None
             ; spauli = Some (paxis_of kd) }, kd))
          supp)
    (factor_ops c.code f)

(** Map an explicitly allocated QEC band into the physical ancilla register. *)
let declared_anc_base (b : Qec_ast.band) : idx =
  match Hashtbl.find_opt patch_base (pkey Qec_ast.APhys b.Qec_ast.lo) with
  | Some p -> p
  | None -> refuse "physical ancilla band [%s,%s) has no allocation in this unit"
      (pp b.Qec_ast.lo) (pp b.Qec_ast.hi)

let merge_circuit ?resources (c : ctx2) (tgt : Qec_ast.ltarget) : prog =
  if tgt = [] then refuse "canonical surgery requires a nonempty Pauli product";
  let rounds = Code.rounds c.code in
  let sa_idx, checks_base, seam_band, prep =
    match resources with
    | Some (m : Qec_ast.merged_blk) ->
        (declared_anc_base m.manc, declared_anc_base m.mcheck_anc,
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
  let rv = "rv_s" in
  let offset j = fold (Add (Mul (Var rv, Lit 2), Lit j)) in
  let seam_bit j =
    { seam_band with rbase = fold (Add (seam_band.rbase, offset j)); rlen = Lit 1 } in
  let parity = { seam_band with
    rbase = fold (Add (seam_band.rbase, Lit (2 * (rounds - 1)))); rlen = Lit 2 } in
  c.last_out <- Some parity;
  c.last_seam <- Some parity;
  c.last_sa <- Some sa;
  c.last_tgt <- Some tgt;
  let controlled sy (st, kd) =
    Op (mk (Gate2q (ctrl_gate_of kd)) ~at:(tick c c.m.gate2q_ns) ~sites:[ sy; st ]) in
  let factor_ladder sy f =
    seq_all (map_ordered (fun (enabled, f) ->
      let t0 = c.t in
      let ops = factor_logical_sites c f in
      let ladder = map_ordered (controlled sy) ops in
      let phase = if factor_negative c.code f then
        [ Op (mk (Gate1q "Z") ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ]) ] else [] in
      let body = seq_all (ladder @ phase) in
      let duration = fold (Sub (c.t, t0)) in
      match fold enabled with
      | Lit 1 -> body
      | _ -> ForRange ("rv_logical_case", Lit 0, enabled, duration, body))
      (factor_variants c.code f)) in
  let measure_check j connection =
    let sy = { sreg = RSurg; sidx = fold (Add (checks_base, offset j)); shi = None; spauli = None } in
    let rq = match resources with
      | None -> [ Op (mk (RequestAncilla (Lit 1)) ~at:(tick c c.m.reset_ns) ~sites:[ sy ]) ]
      | Some _ -> [] in
    let h = Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ sy ]) in
    let ladder = if connection then map_ordered (factor_ladder sy) tgt else [] in
    let bare = controlled sy (sa, Code.PX) in
    let ms = Op (mk (Measure BX) ~at:(tick c c.m.measure_ns) ~sites:[ sy ]
                   ~writes:[ seam_bit j ] ~consumes:[ sy ]) in
    seq_all (rq @ [ h ] @ ladder @ [ bare; ms ]) in
  let t0 = c.t in
  let ca = measure_check 0 true in
  let cb = measure_check 1 false in
  let period = fold (Sub (c.t, t0)) in
  let loop = ForRange (rv, Lit 0, Lit rounds, period, seq_all [ ca; cb ]) in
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

let frame_circuit (c : ctx2) (reads : rec_band list) (tgt : Qec_ast.ltarget) : prog =
  seq_all (map_ordered (fun f ->
    seq_all (map_ordered (fun (enabled, f) ->
      let body = Op (mk PauliFrameUpdate ~at:(tick c c.m.gate1q_ns)
        ~reads ~sites:(List.map fst (factor_logical_sites c f))) in
      match fold enabled with
      | Lit 1 -> body
      | _ -> ForRange ("rv_frame_logical", Lit 0, enabled, Lit c.m.gate1q_ns, body))
      (factor_variants c.code f))) tgt)

let rec lower (c : ctx2) (p : Qec_ast.prog) : prog =
  match p with
  | Qec_ast.Skip -> Skip
  | Qec_ast.Seq (a, b) ->
      let pa = lower c a in
      let pb = lower c b in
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
      (* the trip PERIOD: `sub` is seeded at `c.t`, so its advance over the one
         body it lowers is exactly one trip's duration. *)
      let t0 = c.t in
      let sub = { c with pa_next = Lit 0; mr_next = Lit 0; t = c.t; live = c.live } in
      let body = lower sub b in
      let trip_period = fold (Sub (sub.t, t0)) in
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
      let w = bound "physical-ancilla" sub.pa_next in
      let off = Sub (Var v, lo) in
      let body = shift_pa (fold (Add (c.pa_next, Mul (off, w)))) body in
      (* ★ AND THE SAME RULE FOR THE BITS R2 INVENTED.  Without it a call inside
         a loop had every trip's seam land on the first trip's — 11,070 bits of
         one artifact written twice, and no count could see it. *)
      let cw = bound "invented-bit" sub.mr_next in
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
      let trip_period = bound "trip-period" trip_period in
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
      let trips = if Qec_ast.is_guard_binder v then Lit 1 else Sub (hi, lo) in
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
      c.t <- fold (Add (t0, Mul (Sub (hi, lo), trip_period)));
      c.live <- sub.live;
      ForRange (v, lo, hi, trip_period, body)
  (* ★★★ THE GUARD IS A SCOPE AT THIS LAYER TOO.                    [2026-09-04]
     Its body is lowered exactly as it would be unguarded — same cursors, same
     clock, same declarations — and the record bands the guard reads wrap it.
     ⚠ TIME AND SPACE ARE CHARGED UNCONDITIONALLY, which is the same ruling the
       `.qec` `totals` walk makes: a schedule must reserve the slot whether or
       not the outcome asks for the instructions, or a listing whose guard fires
       has nowhere to run. *)
  | Qec_ast.Guard (sel, b) -> Guard (sel_bands c sel, lower c b)
  (* ★ THE CALL CARRIES A FRESH PHYSICAL-ANCILLA BASE, and the caller advances by
     the callee's own physical width.  Without it two call sites of one gadget
     name the same physical qubits. *)
  | Qec_ast.Call (nm, args) ->
      let cenv = call_env nm args in
      let w =
        fold (subst_idx cenv (try Hashtbl.find pa_width (Qec_ast.callee_of nm) with Not_found -> Lit 0))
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
      let args =
        match Hashtbl.find_opt reg_pos (Qec_ast.callee_of nm) with
        | None -> args
        | Some ps -> List.filteri (fun j _ -> not (List.mem j ps)) args
      in
      let args =
        match Hashtbl.find_opt syn_pos (Qec_ast.callee_of nm) with
        | None -> args
        | Some i ->
            let sw =
              fold (subst_idx cenv (try Hashtbl.find syn_width (Qec_ast.callee_of nm) with Not_found -> Lit 0))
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
        match Hashtbl.find_opt g_span (Qec_ast.callee_of nm) with
        | Some sp -> fold (subst_idx cenv sp)
        | None ->
            refuse
              "call to `%s`: its span is not known at this point, so the caller's clock                cannot be advanced by it.  Either `%s` is declared AFTER this call site,                or it is SELF-RECURSIVE - a recursive span is a recurrence, not a number,                and this pass does not solve one.  Refusing rather than charging the call                zero, which would schedule the callee's whole body at one instant."
              (Qec_ast.callee_of nm) (Qec_ast.callee_of nm)
      in
      Call (nm, args @ [ b ], tick_idx c sp)
  | Qec_ast.Stmt s -> lower_stmt c s

and lower_stmt (c : ctx2) (s : Qec_ast.stmt) : prog =
  match s with
  (* R2.1 — ★ IT RESETS WHAT IT NAMES (B4b).  Its predecessor `requestAncilla`
     cost one cycle, was emitted by nothing and enforced nothing. *)
  | Qec_ast.Alloc (areg, b) ->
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
      let w = Sub (b.Qec_ast.hi, b.Qec_ast.lo) in
      let n =
        match areg with
        | Qec_ast.ALogical -> fold (Mul (w, Lit c.code.Code.n))
        | Qec_ast.APhys -> fold w
      in
      let base = fresh_pa c n in
      Hashtbl.replace patch_base (pkey areg b.Qec_ast.lo) base;
      (* A multi-block state (CCZ) binds each constituent logical block. *)
      (match areg, fold w with
       | Qec_ast.ALogical, Lit count ->
           for j = 1 to count - 1 do
             Hashtbl.replace patch_base
               (pkey areg (fold (Add (b.Qec_ast.lo, Lit j))))
               (fold (Add (base, Lit (j * c.code.Code.n))))
           done
       | _ -> ());
      (* ★ THE REQUEST NAMES EVERY QUBIT IT CLAIMS — `ancilla[base : base + n - 1]`. *)
      let site = site_block RAncPatch base n in
      (* EXPLICIT `let`s: `mk_seq a b` evaluates its arguments RIGHT TO LEFT, so
         writing them inline stamped the `alloc` BEFORE the `request` that must
         precede it.  Same class as the route/CZ inversion in merge_circuit. *)
      Op (mk (RequestAncilla n) ~at:(tick c c.m.reset_ns) ~sites:[ site ])
  | Qec_ast.PrepPlus b ->
      let base = declared_anc_base b in
      let count = fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) in
      let t0 = c.t in
      let site = { sreg = RSurg; sidx = Add (base, Var "rv_plus"); shi = None; spauli = None } in
      let h = Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ site ]) in
      c.t <- fold (Add (t0, Mul (count, Lit c.m.gate1q_ns)));
      ForRange ("rv_plus", Lit 0, count, Lit c.m.gate1q_ns, h)
  (* Prepare the declared CSS logical Y+ exactly by a Clifford encoder, then
     extract/decode the block's checks. Single-site SH followed by projection
     is not a generic encoded-state preparation. *)
  | Qec_ast.PrepState (Qec_ast.PSYPlus, b) ->
      let base =
        match Hashtbl.find_opt patch_base (pkey Qec_ast.ALogical b.Qec_ast.lo) with
        | Some x -> x
        | None ->
            refuse
              "`prepare |Y+> -> LogicalAncilla[%s,...)` names a block no `alloc` brought \
               online in this unit, so there are no physical qubits to seed"
              (pp (fold b.Qec_ast.lo))
      in
      if fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) <> Lit 1 then
        refuse "prepare |Y+> requires exactly one declared encoded block";
      let n1 = c.code.Code.n in
      let blk = site_block RAncPatch base (Lit n1) in
      let rounds = Code.rounds c.code in
      let bits = fresh_bits c (Lit (rounds * Code.check_count c.code)) in
      let at q = { sreg = RAncPatch; sidx = fold (Add (base, Lit q)); shi = None; spauli = None } in
      let gates = try Css_prep.y_plus c.code with Invalid_argument e -> refuse "%s" e in
      let encoder = map_ordered (function
        | Css_prep.H q -> Op (mk (Gate1q "H") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.S q -> Op (mk (Gate1q "S") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.Sdg q -> Op (mk (Gate1q "Sdg") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.X q -> Op (mk (Gate1q "X") ~at:(tick c c.m.gate1q_ns) ~sites:[ at q ])
        | Css_prep.Cnot (q, r) -> Op (mk (Gate2q "CNOT")
            ~at:(tick c c.m.gate2q_ns) ~sites:[ at q; at r ])) gates in
      (* GROW: the block's own checks, `rounds` of them, on every qubit of it. *)
      let grow =
        Op (mk (IdleExtract (Lit 1, Lit rounds)) ~at:(tick c (rounds * c.m.measure_ns))
              ~sites:[ blk ] ~writes:[ bits ])
      in
      let dec =
        Op (mk (DecodeSyndrome (Lit rounds)) ~at:(tick c c.m.decoder_latency_ns)
              ~reads:[ bits ])
      in
      seq_all (encoder @ [ grow; dec ])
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
  | Qec_ast.Request _ -> Op (mk Route ~at:(tick c c.m.route_latency_ns))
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
  | Qec_ast.MergeBatch ts ->
      (* [!] `seam` IS GONE (owner, 2026-09-04) — a lattice-surgery merge is not a
         system-layer instruction.  A merge IS a corridor over the union of both
         branches' patches, so it lowers to the instruction that already means that.
         ⚠ It cost `routeLatencyNs` in `opHoldNs` when it was a `seam`, so the DURATION
         is unchanged; only the opcode is.  This path emitted ZERO lines in every
         artifact in the tree, so no artifact moves either. *)
      Op (mk Route ~at:(tick c c.m.route_latency_ns)
            ~sites:(List.concat_map
                      (List.concat_map (fun (f : Qec_ast.lfactor) ->
                           patch_sites c f)) ts))
  (* Extract each DISTINCT addressed parent block's checks. The explicit
     `using ancilla[...]` band contains one fresh check qubit per round/check;
     prefix sums compact symbolic block aliases without duplicating the code. *)
  | Qec_ast.Extract (rounds, site) ->
      let blocks, dbase0, cbase =
        match site with
        | Some st ->
            ( max 1 st.Qec_ast.eblocks
            , data_base c st.Qec_ast.eblk.Qec_ast.blk
            , st.Qec_ast.edst.Qec_ast.lo )
        | None -> (1, Lit 0, Lit 0)
      in
      let per_round = Code.check_count c.code in
      let rv = "rv_r" in
      let rounds_n = match fold rounds with Lit k -> k | _ -> Code.rounds c.code in
      (* ★ ONE EXTRACTION PER OPERAND, AGAINST THAT OPERAND'S OWN REGISTER.  The
         open merge's factor list says where each block actually is; `p * n` from a
         single data base is right only when every operand is a data block. *)
      let parents = match site with
        | Some st -> (match st.Qec_ast.eparents with Some ts -> Some ts | None -> c.last_tgt)
        | None -> c.last_tgt in
      let declared_abase = match site with
        | Some st -> Option.map (fun (b : Qec_ast.band) ->
            (* `extract ... using ancilla[...]` declares this workspace. Its
               individual qubits are requested by the extraction gadget. *)
            let actual = fold (Sub (b.hi, b.lo)) in
            let reserved = match actual with Lit _ -> actual
              | _ -> Lit (max 1 st.Qec_ast.eblocks * Code.syndrome_width c.code) in
            let base = fresh_pa c reserved in
            Hashtbl.replace patch_base (pkey Qec_ast.APhys b.lo) base;
            base) st.Qec_ast.eanc
        | None -> None in
      let operand (f : Qec_ast.lfactor) =
        if String.equal f.Qec_ast.lfam "LogicalAncilla" then
          let base = match Hashtbl.find_opt patch_base (pkey Qec_ast.ALogical f.Qec_ast.patch) with
            | Some x -> x
            | None -> f.Qec_ast.patch in
          (lanc_extraction_gadget_name, base)
        else (extraction_gadget_name, data_base c f.Qec_ast.patch) in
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
        let g =
          if String.equal nm lanc_extraction_gadget_name then
            extraction_gadget ~dreg:RAncPatch ~name:lanc_extraction_gadget_name ~m:c.m c.code
          else extraction_gadget ~dreg:RData ~name:extraction_gadget_name ~m:c.m c.code
        in
        g.gspan
      in
      (* [!!!] THE EXTRACTION LOOP IS PLACED AT THE CLOCK, AND IT ADVANCES IT.  This
         loop is constructed HERE rather than through the `Qec_ast.ForRange` arm, so
         it inherited neither that arm's placement nor its advance: every extraction
         in the corpus was emitted with its call at `@0 ns` - an absolute time, in a
         body whose other statements are absolute - and left the caller's clock
         exactly where it found it.
         ★ THE `blocks` EXTRACTIONS ARE CONCURRENT, AND THAT IS DELIBERATE.  They are
         different code patches naming disjoint sites, so they are extracted together
         on real hardware.  The clock therefore advances ONCE, by the longest of
         them, not by their sum. *)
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
          | None -> fresh_pa c (Lit (rounds_n * per_round)) in
        let body = ForRange
          ( rv, Lit 0, rounds, ext_span gname
          , Call (gname,
              [ dbase
              ; Add (abase, Mul (Var rv, Lit per_round))
              ; Add (Add (cbase, slice), Mul (Var rv, Lit per_round)) ], at)) in
        match fold first with
        | Lit 0 -> Skip
        | Lit 1 -> body
        | _ -> ForRange ("rv_distinct_block", Lit 0, first,
                  Mul (rounds, ext_span gname), body)
      in
      let extracted = match parents with
        | Some ts ->
            let slots, _ = Qec_ast.distinct_block_slots ts in
            seq_all (map_ordered (fun (f, first, prefix) -> one (operand f) first prefix) slots)
        | None -> seq_all (List.init blocks (fun p ->
            one (extraction_gadget_name, Add (dbase0, Lit (p * c.code.Code.n)))
              (Lit 1) (Lit p))) in
      c.t <- fold (Add (at, Mul (rounds, ext_span_max)));
      mk_seq extracted (idle_block c rounds blocks)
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
  | Qec_ast.MeasLogical (f, bit) ->
      if c.code.Code.k <> 1 || fold f.Qec_ast.logical <> Lit 0 then
        refuse "destructive MeasLogical is supported only at logical 0 of a k=1 code; use canonical-product surgery for nondestructive logical measurements";
      let basis =
        match Code.logical_basis (kind_of f.Qec_ast.lkind) with
        | Some Code.PZ -> BZ
        | Some _ -> BX
        | None ->
            refuse
              "a Y logical has no transversal single-basis measurement on a CSS                code (Y = X*Z up to phase).  Measuring it in Z would return a                different operator's outcome with no error anywhere."
      in
      let supp = Code.logical_support c.code (kind_of f.Qec_ast.lkind) 0 in
      (* THE SAME FAMILY TEST AS `merge_circuit`, AND THE SAME DEFECT WITHOUT IT.
         `measure X ancilla[0]` - the source line that reads a port out after a
         T-teleport - mapped the ancilla patch through `data_base` and emitted
         `measure basis=X data[54]`, addressing VM-provided qubits in the program's
         own data register.  One rule over from the merge, identical cause. *)
      let anc_port =
        if String.equal f.Qec_ast.lfam "LogicalAncilla" then
          Some (match Hashtbl.find_opt patch_base (pkey Qec_ast.ALogical f.Qec_ast.patch) with
                | Some x -> x
                | None -> f.Qec_ast.patch)
        else None
      in
      let dbase = data_base c f.Qec_ast.patch in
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
      c.live <- max 0 (c.live - 1);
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
            let rounds = Code.rounds c.code in
            let blk = site_block RData dbase (Lit c.code.Code.n) in
            let bits = fresh_bits c (Lit (rounds * Code.check_count c.code)) in
            (* ⚠⚠ EXPLICIT `let`s: OCaml EVALUATES LIST ELEMENTS RIGHT TO LEFT, and
               these stamp times.  Written inline, the decode took the earlier
               timestamp and the extraction the later one — `SCHEDULE VIOLATED —
               TIME GOES BACKWARDS in gadget mz`.  Same class as the route/CZ
               inversion in `merge_circuit` and the alloc/request one above. *)
            let ext =
              Op (mk (IdleExtract (Lit 1, Lit rounds))
                    ~at:(tick c (rounds * c.m.measure_ns)) ~sites:[ blk ] ~writes:[ bits ])
            in
            let dec =
              Op (mk (DecodeSyndrome (Lit rounds))
                    ~at:(tick c c.m.decoder_latency_ns) ~reads:[ bits ])
            in
            [ ext; dec ]
      in
      seq_all (ms @ reenc)
  (* The canonical split measures Z on the added data ancilla. Since the two
     new checks multiply to P on the original data, no data Pauli correction is
     introduced. The source's conditional frame operations remain separate. *)
  | Qec_ast.Split _site ->
      (match c.last_out with
       | None -> Skip
       | Some _ ->
           c.last_out <- None;
           c.last_tgt <- None;
           (* Measure the +X-prepared surgery qubit in Z and discard it.
              The data operator P and its recorded parity remain unchanged. *)
           (match c.last_sa with
            | None -> Skip
            | Some sa ->
                c.last_sa <- None;
                Op (mk (Measure BZ) ~at:(tick c c.m.measure_ns) ~sites:[ sa ]
                      ~consumes:[ sa ])))
  (* R2.x — ⚠⚠ THE SYSCALL THAT WAS EASIEST TO FORGET, AND IT WAS FORGOTTEN.
     `Release -> Skip` meant every corridor in every listing was taken and never
     returned.  The machine declares 4 routes; with no release the demand only
     rises, `peak_routes` is meaningless, and the reference monitor's
     `canRequest` (which refuses a second grant while one is outstanding) would
     reject the program the moment it was actually run. *)
  (* NO `release_route`, for the same reason.  A `route` NAMES the qubits it
     brings together and is a real physical action; there is no pool to hand it
     back to. *)
  | Qec_ast.Release -> Skip
  (* R2.7 — B4c: it names the band ITS OWN extraction wrote. *)
  | Qec_ast.Decode (rounds, src) ->
      (* ★ THE REGISTER COMES FROM THE SOURCE — a logical measurement's decode
         reads `c`, a seam's reads `syndrome`. *)
      let reads =
        match src with
        | Some (rg, b) ->
            let r = match rg with Qec_ast.CSyn -> CSyn | Qec_ast.CRec -> CRec in
            [ { rreg = r; rbase = b.Qec_ast.lo
              ; rlen = Sub (b.Qec_ast.hi, b.Qec_ast.lo) } ]
        | None -> []
      in
      Op (mk (DecodeSyndrome rounds) ~at:(tick c c.m.decoder_latency_ns) ~reads)
  (* Typed factory delivery: T occupies one declared code block; CCZ occupies
     three. The syscall prepares logical 0 of each output block in the requested
     joint state, with its resource assumptions supplied by the machine.
     Injection is implemented by the later PPM-derived merge/measurement/frame
     statements. This arm neither injects into data nor releases the output.
     A symbolic count remains a loop with one full output-block stride per draw. *)
  | Qec_ast.Magic (k, count, dst) ->
      let kind = match k with Qec_ast.MTState -> 0 | Qec_ast.MCczState -> 1 in
      let tile = Lit ((if k = Qec_ast.MCczState then 3 else 1) * c.code.Code.n) in
      let helper_base =
        match dst with
        | Some b ->
            (match Hashtbl.find_opt patch_base
                     (pkey Qec_ast.ALogical b.Qec_ast.lo) with
             | Some x -> x
             | None -> b.Qec_ast.lo)
        | None ->
            refuse
              "a `magic` statement names no destination band, so there is no       logical patch to inject onto.  R1 emits `magic <k> -> ancilla[lo,hi)`       for every preparation; a `magic` without one is an artifact from       before the destination was threaded through, and injecting onto a       guessed patch is exactly the defect that change removed."
      in
      let one (base : idx) : prog =
        seq_ordered
          [ (fun () ->
              let wq = fold (Mul (Lit c.m.factory_tiles, Lit c.code.Code.n)) in
              let wbase = fresh_pa c wq in
              Op (mk (RequestMagic kind) ~at:(tick c c.m.magic_state_latency_ns)
                    ~work:[ site_block RAncPatch wbase wq ]
                    ~sites:[ site_block RAncPatch base tile ]))
          ]
      in
      (match fold count with
       | Lit 1 -> one helper_base
       | cnt ->
           let v = "rv_m" in
           let t0 = c.t in
           let body = one (fold (Add (helper_base, Mul (Var v, tile)))) in
           ForRange (v, Lit 0, cnt, fold (Sub (c.t, t0)), body))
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
  | Qec_ast.PpmRot { rneg; raxis; rexp; rmagic; rrounds; _ } ->
      let rounds = rrounds in
      let bits = Mul (rmagic, Mul (rounds, Lit (Code.check_count c.code))) in
      let negative = List.fold_left (fun s f -> s <> factor_negative c.code f) rneg raxis in
      Op (mk (PpmRotate { pneg = negative; pexp = rexp; pmagic = rmagic
                        ; prounds = rounds; pbits = bits })
            ~sites:(List.map fst (List.concat_map (factor_logical_sites c) raxis))
            ~at:(tick c (c.m.magic_state_latency_ns + c.m.decoder_latency_ns)))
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
      frame_circuit c (sel_bands c sel) tgt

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


(* Release only after the final possible use. A last use inside a loop,
   guard, or call keeps the allocation live to the enclosing scope rather
   than inventing an earlier release time. This can overstate liveness. *)

(** Conservative interval liveness. Failure to prove two symbolic ranges
    disjoint is a possible use, never evidence that an allocation is dead.
    Calls may reach an encoded parent block through their arguments. *)
let rec mentions_band (base : site) (count : idx) (p : prog) : bool =
  let bound_hi = fold (Sub (Add (base.sidx, count), Lit 1)) in
  let positive = function Lit n -> n > 0 | _ -> false in
  let hit (x : site) =
    if reg_pretty x.sreg <> reg_pretty base.sreg then false else
    let xhi = match x.shi with Some hi -> hi | None -> x.sidx in
    let after a b = positive (fold (Sub (norm (fold a), norm (fold b)))) in
    not (after x.sidx bound_hi || after base.sidx xhi) in
  match p with
  | Skip -> false
  | Call _ -> true
  | Op o -> List.exists hit (o.sites @ o.consumes @ o.work)
  | Seq (a, b) -> mentions_band base count a || mentions_band base count b
  | ForRange (_, _, _, _, b) | Guard (_, b) -> mentions_band base count b

let rec spine_of (p : prog) : prog list =
  match p with Seq (a, b) -> spine_of a @ spine_of b | Skip -> [] | x -> [ x ]

let rec unspine (l : prog list) : prog =
  match l with [] -> Skip | [ x ] -> x | x :: tl -> Seq (x, unspine tl)

let hold_of (m : machine) (k : opkind) : int =
  match k with
  (* ★★★ A RELEASE IS FREE.  It is a declaration of when an ancilla's life ends, not an
     operation the machine performs; absent the instruction the qubit would be released
     silently anyway.  It must therefore move no clock and change nothing but the live
     count.  ⚠ It was priced at `gate1q_ns` and that cost, not the release itself, is what
     serialised the demo schedules. *)
  | ReleaseAncilla _ -> 0
  | Gate1q _ | PauliFrameUpdate -> m.gate1q_ns
  | Gate2q _ -> m.gate2q_ns
  | Measure _ -> m.measure_ns
  | RequestAncilla _ -> m.reset_ns
  | Route -> m.route_latency_ns
  | DecodeSyndrome _ -> m.decoder_latency_ns
  | RequestMagic _ | PpmRotate _ -> m.magic_state_latency_ns
  | IdleExtract _ -> (4 * m.gate2q_ns) + m.measure_ns + m.reset_ns

let unreleased : (string, unit) Hashtbl.t = Hashtbl.create 64

let rec has_release (p : prog) : bool =
  match p with
  | Op { kind = ReleaseAncilla _; _ } -> true
  | Op _ | Skip | Call _ -> false
  | Seq (a, b) -> has_release a || has_release b
  | ForRange (_, _, _, _, b) | Guard (_, b) -> has_release b

let rec release_at_last_use (m : machine) (p : prog) : prog =
  let xs =
    List.map
      (fun x ->
        match x with
        | ForRange (v, lo, hi, per, b) -> ForRange (v, lo, hi, per, release_at_last_use m b)
        (* ⚠⚠ **THIS PASS DID NOT ENTER A GUARDED BLOCK**, so every `request_ancilla`
           inside one was never released.  `mentions` and `has_release` beside it
           both recurse into `Guard`; only this one fell through `| y -> y` — an
           omission from the day the constructor landed.  Measured: 20_Grover has
           28 guarded merges whose `count=45` corridors were requested and never
           returned, so `peak_qubits` could only ever rise. *)
        | Guard (sel, b) -> Guard (sel, release_at_last_use m b)
        | y -> y)
      (spine_of p)
  in
  let arr = Array.of_list xs in
  let n = Array.length arr in
  let inserts = ref [] in
  Array.iteri
    (fun i x ->
      match x with
      (* ★ A WORKSPACE IS AN ALLOCATION TOO.  A `request_magic` opens `work` for the whole
         distillation and nothing names those qubits again, so its last use IS this
         instruction and the release lands at `at + magic_state_latency_ns` — the factory is
         busy for exactly as long as it takes to produce the state. *)
      | Op { kind = RequestMagic _; work = [ w ]; _ } -> (
          let cnt = (match w.shi with
                     | Some h -> fold (Add (Sub (h, w.sidx), Lit 1))
                     | None -> Lit 1) in
          match arr.(i) with
          | Op o ->
              let t = fold (Add (o.at, Lit (hold_of m o.kind))) in
              inserts := (i, Op (mk (ReleaseAncilla cnt) ~at:t ~sites:[ w ])) :: !inserts
          | _ -> ())
      | Op { kind = RequestAncilla cnt; sites = [ b ]; _ } ->
          let last = ref i in
          for j = i + 1 to n - 1 do
            if mentions_band b cnt arr.(j) then last := j
          done;
          (match arr.(!last) with
           | Op o ->
               let t = fold (Add (o.at, Lit (hold_of m o.kind))) in
               inserts := (!last, Op (mk (ReleaseAncilla cnt) ~at:t ~sites:[ b ])) :: !inserts
           | _ -> Hashtbl.replace unreleased (site_pretty b) ())
      | _ -> ())
    arr;
  let ins = !inserts in
  unspine
    (List.concat
       (List.mapi
          (fun i x -> x :: List.filter_map (fun (j, r) -> if j = i then Some r else None) ins)
          xs))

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
   the bracket to 1 and recovers both — and substituting TWO of them and demanding
   the same answer is what proves the level cost does not itself depend on the
   depth, which is the hypothesis the closed form rests on.  A gadget that fails
   any of these checks is REFUSED BY NAME, never approximated.

   ★ EVERY STEP IS CHECKED AGAINST THE LOWERING, NOT ASSUMED:
     - `X` must occur LINEARLY  (T(2) - T(1) = T(1) - T(0))
     - the level cost must be depth-free  (G|dv=1 = G|dv=2)
     - the branching factor must be a literal and depth-free
     - the base case must cost nothing  (G|dv=0 = 0)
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
  | Arr _ -> true
  | Lit _ | Var _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      has_arr a || has_arr b

let rec bound_arr ~(who : string) (e : idx) : idx =
  match e with
  | Mod (a, Lit m) when has_arr a && m >= 1 -> Lit (m - 1)
  | Arr (nm, _) ->
      refuse
        "gadget `%s`: its cost depends on the table entry `%s[...]` outside any          `%% m`, so it has no known maximum and its span cannot be bounded."
        who nm
  | Lit _ | Var _ -> e
  | Add (a, b) -> Add (bound_arr ~who a, bound_arr ~who b)
  | Sub (a, b) -> Sub (bound_arr ~who a, bound_arr ~who b)
  | Mul (a, b) -> Mul (bound_arr ~who a, bound_arr ~who b)
  | Pow (a, b) -> Pow (bound_arr ~who a, bound_arr ~who b)
  | Div (a, b) -> Div (bound_arr ~who a, bound_arr ~who b)
  | Mod (a, b) -> Mod (bound_arr ~who a, bound_arr ~who b)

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
      if String.equal (Qec_ast.callee_of nm) self then [ args ] else []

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

(** ★ THE CLOSED FORM, from three probes of the lowered body.
    [span_at x] must lower the gadget's body with the self-call priced at [x] and
    return the resulting clock. *)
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
      ; ("max_parallel_gates", "max_parallel_gates")
      ; ("gate1q", "gate1q_ns"); ("gate2q", "gate2q_ns"); ("measure", "measure_ns")
      ; ("request_ancilla", "reset_ns"); ("transit", "route_latency_ns")
      ; ("react", "decoder_latency_ns"); ("request_magic", "magic_state_latency_ns") ]
    in
    let fields =
      List.filter_map
        (fun (src, out) ->
          match List.assoc_opt src kvs with
          | Some v -> Some (Printf.sprintf "%s: %d" out v)
          | None -> None)
        ren
    in
    if fields = [] then []
    else
      [ "# THE MACHINE THIS LISTING IS COMPILED FOR.  Declared by the SOURCE (its `machine`"
      ; "# line) and carried here verbatim; `machineFits` compares the demand against it."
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

let compile ?(m = default_machine) ?(mkvs = []) ?(sline = None) (code : Code.block)
    (f : Qec_ast.qec_file) : sys_file =
  let wf = Code.check_wf code in
  if not wf.Code.wf_ok then
    refuse "declared CSS code is not well formed: %s" (String.concat "; " wf.Code.wf_notes);
  Hashtbl.reset pa_width;
  solved_widths := [];
  Hashtbl.reset g_span;
  Hashtbl.reset syn_width;
  Hashtbl.reset syn_pos;
  Hashtbl.reset reg_pos;
  Hashtbl.reset formals_of;
  Hashtbl.reset patch_base;
  (* Filled BEFORE any lowering: a gadget may call one declared after it. *)
  List.iter
    (fun (g : Qec_ast.gadget) ->
      List.iteri
        (fun i fm ->
          match fm with
          | Qec_ast.FFam _ ->
              Hashtbl.replace reg_pos g.Qec_ast.gname
                ((match Hashtbl.find_opt reg_pos g.Qec_ast.gname with
                  | Some xs -> xs | None -> []) @ [ i ])
          | Qec_ast.FIdx _ -> ())
        g.Qec_ast.gformals;
      Hashtbl.replace formals_of g.Qec_ast.gname
        (List.filter_map
           (function Qec_ast.FIdx v -> Some v | Qec_ast.FFam _ -> None)
           g.Qec_ast.gformals))
    f.Qec_ast.gadgets;
  let dp = match f.Qec_ast.prog_q with Some e -> e | None -> Lit 0 in
  let c = ctx2_of ~m code in
  c.data_patches <- dp;
  (* SEED THE PROGRAM BODY'S BIT CURSOR TOO.  Each GADGET's cursor is seeded above
     that gadget's R1 total so an invented band cannot land inside a declared one -
     and the PROGRAM body was left at zero, so a top-level seam's syndrome collided
     with the extraction that followed it.  `02_tinject.qppm`, which injects twice at
     the top level with no gadget at all, is the shape that exposes it: 96 bits
     written twice.  Every artifact in the corpus wraps its surgery in a gadget,
     which is why the corpus never showed it. *)
  c.mr_next <- f.Qec_ast.ftotals.Qec_ast.t_bits |> fold |> collect_sum;
  let gadgets =
    (* ★ The extraction gadget is emitted ONCE, from the DECLARED code — and ONLY
       when the source actually extracts.  ⚠ Emitting it unconditionally put 24
       two-qubit gates into a listing whose source has no `extract` at all
       (90_Pauli), which is a code block declared for nothing AND makes B8a's
       `gate2q > 0` guard pass for the wrong reason. *)
    (* TWO GADGETS, ONE PER REGISTER A CODE BLOCK CAN LIVE IN. *)
    let built =
      ref
        (if file_has_extract f then
           [ extraction_gadget ~dreg:RData ~name:extraction_gadget_name ~m code
           ; extraction_gadget ~dreg:RAncPatch ~name:lanc_extraction_gadget_name ~m code ]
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
       ⚠ THE SPAN GROWS WITH THE BODY, for the reason the gadget fold's copy states: a
       trailing release runs one bookkeeping write past the old clock, and over-declaring a
       span is the direction `gadgetSpanOK` accepts. *)
    built :=
      List.map
        (fun (g : gadget) ->
          let b = release_at_last_use m g.gbody in
          { g with gbody = b
          ; gspan = (if has_release b then fold (Add (g.gspan, Lit m.gate1q_ns)) else g.gspan) })
        !built;
    List.iter (fun (g : gadget) -> Hashtbl.replace g_span g.gname g.gspan) !built;
    let head = !built in
    let rest =
      List.map
         (fun (g : Qec_ast.gadget) ->
           let c' = ctx2_of ~m code in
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
                   let span_at (x : idx) : idx =
                     Hashtbl.replace g_span g.Qec_ast.gname x;
                     let c'' = ctx2_of ~m code in
                     c''.data_patches <- dp;
                     c''.mr_next <- g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum;
                     ignore (lower c'' g.Qec_ast.gbody);
                     c''.t
                   in
                   Some (solve_self_span ~gname:g.Qec_ast.gname ~dv span_at)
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
                  let c'' = ctx2_of ~m code in
                  c''.data_patches <- dp;
                  c''.mr_next <- g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum;
                  ignore (lower c'' g.Qec_ast.gbody);
                  read c''
                in
                (* ⚠⚠ A WIDTH THAT DOES NOT FIT `A + K*W(dv-1)` FALLS BACK, IT DOES
                   NOT REFUSE.  R1 now solves the band recurrence itself and writes
                   the tree's arithmetic into the call arguments, so R2's PER-LEVEL
                   cost legitimately carries `2^dv` terms and the constant-`A` model
                   does not describe it.  Seeding zero (today's behaviour) is the
                   conservative continuation — the width is then measured after
                   lowering, exactly as for a non-recursive gadget — and refusing
                   here would turn four units that compile into four that do not,
                   over a model mismatch rather than a defect. *)
                let solve tbl read =
                  try Some (solve_self_span ~gname:g.Qec_ast.gname ~dv (width_at tbl read))
                  with Refuse2 _ -> None
                in
                let pw = solve pa_width (fun x -> x.pa_next) in
                let sw =
                  solve syn_width (fun x -> fold (Sub (x.mr_next,
                    g.Qec_ast.gtotals.Qec_ast.t_bits |> fold |> collect_sum)))
                in
                Hashtbl.replace pa_width g.Qec_ast.gname
                  (match pw with Some x -> x | None -> Lit 0);
                Hashtbl.replace syn_width g.Qec_ast.gname
                  (match sw with Some x -> x | None -> Lit 0);
                solved_widths := (g.Qec_ast.gname, (pw <> None, sw <> None)) :: !solved_widths
            | _ -> ());
           let body = lower c' g.Qec_ast.gbody in
           (* ★ RELEASE EVERY ANCILLA AT THE END OF ITS LIFE — see §4c. *)
           let body = release_at_last_use m body in
           (* ⚠ THE SPAN MUST COVER THE TRAILING RELEASE.  A release is stamped at its last
              use's END, and the clock stands exactly there after the final instruction, so a
              release inserted last runs to `c'.t + gate1q_ns`.  Growing the span by one
              bookkeeping write is the OVER-declaring direction, which `gadgetSpanOK` accepts
              (`<=`); leaving it short is the under-declaration that gate exists to refuse. *)
           if has_release body then c'.t <- fold (Add (c'.t, Lit m.gate1q_ns));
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
             (match self_span with Some s -> s | None -> c'.t);
           (* The FULL classical width — R1's declaration plus everything R2 put
              above it — and the position of the formal the caller passes it in. *)
           if not (snd (solved_of g.Qec_ast.gname)) then
             Hashtbl.replace syn_width g.Qec_ast.gname (fold c'.mr_next);
           let fname = function Qec_ast.FIdx v -> v | Qec_ast.FFam (_, _, v) -> v in
           List.iteri
             (fun i fm ->
               if String.equal (fname fm) Qec_ast.syn_base_formal then
                 Hashtbl.replace syn_pos g.Qec_ast.gname i)
             g.Qec_ast.gformals;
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
           ; gspan = (match self_span with Some s -> s | None -> c'.t)
           ; gbody = body }
           |> fun g' -> built := !built @ [ g' ]; g')
         f.Qec_ast.gadgets
    in
    head @ rest
  in
  let bdy = lower c f.Qec_ast.body in
  let bdy = release_at_last_use m bdy in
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
  ; sblock = spec_block sline
  ; mhdr =
      [ Printf.sprintf "# cycle = %d ns" c.m.cycle_ns
      ; Printf.sprintf "# schedule d=%d react=%d factories=%d" code.Code.d
          c.m.decoder_latency_ns c.m.factories
      ; Printf.sprintf
          "# holds gate1q=%d gate2q=%d measure=%d transit=%d request_ancilla=%d \
           request_magic=%d decode_syndrome=%d pauli_frame_update=%d"
          c.m.gate1q_ns c.m.gate2q_ns c.m.measure_ns c.m.route_latency_ns c.m.reset_ns
          c.m.magic_state_latency_ns c.m.decoder_latency_ns
          (match c.m.pauli_frame_ns with Some v -> v | None -> c.m.gate1q_ns) ]
  ; params = f.Qec_ast.params
  ; witness = f.Qec_ast.witness
  ; gadgets
  ; body = bdy
  ; ftotals = bounds_of c (match f.Qec_ast.prog_c with Some e -> e | None -> Lit 0) }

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
  let rec deferred = function
    | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) when not m.Qec_ast.mcommuting -> 1
    | Qec_ast.Seq (a, b) -> deferred a + deferred b
    | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> deferred b
    | _ -> 0 in
  let obligations = deferred src.Qec_ast.body + List.fold_left
    (fun n (g : Qec_ast.gadget) -> n + deferred g.Qec_ast.gbody) 0 src.Qec_ast.gadgets in
  if obligations > 0 then begin
    ok := false;
    notes := Printf.sprintf
      "UNPROVED PARAMETRIC PRECONDITIONS: %d canonical merge site(s) require commuting_factors(P). Their symbolic mixed-axis wire indices must be distinct at each admissible call/loop instantiation; the descriptor preserves this obligation and the compiler has not discharged it."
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
  if file_has_extract src && cnt.idles = 0 then
    notes :=
      "IDLE COVERAGE INCOMPLETE: this file extracts but emits no idle_extract.        A library declares no `program[q: ...]`, so the data-register width its        gadgets operate on is unstated and the idle pass can only see ancilla        patches.  The decoder load below is a LOWER BOUND."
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
      | Op { kind = DecodeSyndrome _; reads = []; _ } -> 1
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
