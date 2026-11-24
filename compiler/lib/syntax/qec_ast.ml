(* ────────────────────────────────────────────────────────────────────────────
   THE EXECUTABLE .qec AST. The faithful Lean counterpart is
   FormalRV/QParamQEC/Syntax.lean; QEC/Kernel/Syntax.lean is a resource projection.

   Programs retain skip, statement, sequence, forRange, call, and runtime guard
   nodes. A call remains one node regardless of the callee's size. Preparations,
   logical indices, record selectors, and code specifications are executable data.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr

(* ── §1.  Addressing.  `family[block][logical]` — three components. ──────── *)

(** Which classical register a band lives in.                     [owner 3,4]
    `syndrome[i]` is what the DECODER consumes; `c[i]` holds ALGORITHM outcomes.
    Two registers, two index spaces — and `c` is the upper layer's own spelling
    (`.qppm` writes `-> c[0]`). *)
type creg = CSyn | CRec

let creg_pretty = function CSyn -> "syndrome" | CRec -> "c"


(** A half-open band `[lo, hi)`. *)
type band = { lo : idx; hi : idx }

(** **WHAT A CONDITIONAL FRAME IS CONDITIONED ON.**          [owner, 2026-09-04]

    IT USED TO BE A BARE `idx`, AND THE INDEX CAME FROM THE WRONG LANGUAGE.  The `.qppm` has
      TWO classical registers (`qppm_ast.ml`, `type creg = C | M`): `m[k]` is a MEASUREMENT
      OUTCOME and `c[k]` the program's own record.  `rules1.ml`'s `of_csite` was
      `let of_csite s = of_gexpr s.cidx` — the index passed through VERBATIM and the register was
      dropped — while the measurement's DESTINATION was allocated from a fresh cursor.  So a gadget
      wrote `-> c[bits*84, bits*84+3)` and its own `frame on c[0]` read bit 0.  Measured: 6,878
      guards in the corpus, of which 6,870 name a slot some measurement in the same unit wrote, and
      6,122 slots are REWRITTEN within one unit — so the map is a LAST-WRITER map, which is SSA
      renaming and not a table that can be built once.

    `SelBits` IS THE HONEST FORM FOR A LOGICAL READ.  A destructive read of one patch writes the
      transversal outcome across a `c` band, and the LOGICAL outcome is that band's XOR-parity —
      so naming the band says exactly what the guard depends on, and `check_bits` can find the
      writer.  3,457 of the corpus's guards are this shape.

    `SelSeam` EXISTS BECAUSE THE `.qec` CANNOT NAME A MERGE'S OUTCOME, AND MUST NOT PRETEND TO.
      3,413 guards condition on a k>=2 merge, whose answer is the FINAL ROUND'S PAIR of the seam —
      bits R2 allocates while emitting the rounds and that appear in no `.qec` text.  R1 could
      declare a band for them only by inventing a third bit for an answer the check outcomes
      already carry, which is exactly the `obit` defect `rules2.ml` records: *"you cannot measure
      one operator twice … inventing a third bit for the answer claims a measurement that never
      happened."*  So the `.qec` names the SEAM, and R2 — which owns those bits — resolves it. *)
type csel =
  (** The XOR-parity of a declared band, and the LOOP DEPTH THE WRITER WAS BOUND AT.

      THE DEPTH IS NOT BOOKKEEPING — WITHOUT IT THE LOOP RULE SHIFTS A REFERENCE.  A selector
        NAMES a band; it does not declare one.  When a guard inside a loop resolves to a slot whose
        measurement is OUTSIDE it, the band it holds is already absolute, and `shift_rec`'s per-trip
        base must not touch it.  Shifting it anyway moved the guard onto bits nothing wrote — or,
        worse, onto a DIFFERENT measurement's band, which no check can see.  Reproduced: one source
        guard `when m[1]` emitted `c[0,3)` above a loop and `c[i*3 + 3,i*3 + 6)` inside it.
      EXACTLY `lfactor.bound_depth`, ONE REGISTER OVER, and for the same reason — that field's
        own note is *"the loop rule SHIFTED THE ALLOCATION AND NOT THE USE"*, this is its mirror:
        the use is shifted and the allocation is not.
      NOT PRINTED.  It is how R1 decides what to move, not something the `.qec` text states. *)
  | SelBits of creg * band * int
  (** The parity of the currently-open seam.  Resolved by R2 against its own `last_out`; a
      `SelSeam` with no open merge is a source defect, not a band this layer can guess. *)
  | SelSeam
  (** A CELL OF THE SOURCE RECORD REGISTER, BY ITS SOURCE INDEX.  The `.qppm`'s own classical
      register (`c` or `m`), kept in the `.qec` when a unit reads a record no writer in that unit
      accounts for: a gadget is lowered once, on its own, so the read names the cell by the source
      index its own formals give, and nothing is supplied by a caller.  `StoreSrc` writes it after
      every measurement into that register.  Source indices are global, so no frame relocates
      it. *)
  | SelSrc of Qppm_ast.creg * idx
  (** The negation of a selector: true when its parity is 0 (owner-approved,
      2026-09-27).  A guard list is a conjunction, so `[s; SelNot t]` reads
      "s and not t", and a runtime if/else is a pair of guards on `s` and
      `SelNot s`.  Never nested (see [negate]). *)
  | SelNot of csel

(** The negation of a selector, without double negation. *)
let negate = function SelNot s -> s | s -> SelNot s

(** One factor of a logical Pauli product.
    `logical` is ALWAYS WRITTEN, as `Lit 0` in the surface case, never omitted:
      the logical index selects a different cost INSIDE one block. *)
type lfactor =
  { lfam : string          (* WHICH FAMILY.  Without this an `anc` factor printed
                              as `Q[...]` — two disjoint registers rendered into
                              one address space, which is A5b failing silently. *)
  ; patch : idx
  ; logical : idx
  ; lkind : Qppm_ast.pkind
  (* THE LOOP DEPTH AT WHICH THIS PATCH WAS BOUND — 0 for the unit's top level,
     1 for a patch a `prepare` inside one loop body brought online, and so on.
     Meaningful for a `LogicalAncilla` factor only; a data factor carries 0.

     WITHOUT IT THE LOOP RULE SHIFTED THE ALLOCATION AND NOT THE USE.
       `shift_lanc` moved `alloc LogicalAncilla[…)` and the magic destination
       per trip — bands, which are always the body's own — and left every
       FACTOR alone, because a factor may name a patch bound OUTSIDE the loop
       and a value cannot tell the two apart (`Lit 0` is the first patch of the
       body and of the gadget alike).  So Shor's `nparH` allocated
       `LogicalAncilla[i*3, i*3 + 1)` and merged against `LogicalAncilla[0]` on
       every trip; R2's `patch_base` lookup then missed on every trip but the
       first and fell back to the RAW patch index as a physical address, and the
       second port of the body was addressed as `ancilla[1], [4], [7]` — inside
       the first port's nine qubits — while its own `request_ancilla` sat at
       `ancilla[109]`.  17 of the 36 artifacts carried the same mismatch (693
       factors in CainXu2026 alone).

     THE DEPTH IS WHAT THE VALUE CANNOT SAY: a use is shifted by exactly the
       loops it was bound inside, which is exactly the loops that shifted its
       `alloc`. *)
  ; bound_depth : int
  (* Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A): a RECORD-SELECTED
     factor, printed `Z[F[b][l]]^c[lo,hi)`.  Present exactly when the selector's parity is 1; on one
     logical, present factors combine by XOR of their letters (X + Z = Y), sign +.  [None] is the old
     unconditional factor. *)
  ; lsel : csel option }

type ltarget = lfactor list

let patches (t : ltarget) : idx list = List.map (fun f -> f.patch) t

(** A symbolic address `family[block][logical]` — the `T0[0][0]` an extract names. *)
type saddr = { fam : string; blk : idx; log : idx }

(** The block a merge BINDS.  `n` is CHECKED against the operands (A7c) — a
    merge preserves data — so it is a claim, not a label. *)
(* ── TWO ANCILLA REGISTERS AT THE QEC LAYER, SIMULTANEOUSLY.        [owner] ──

   Owner: *"there are two types of ancilla at .qec program simultaneously:
   LogicalAncilla, that is used just to facilitate logical level computation (T
   injection), and physical ancilla used for Lattice Surgery / store syndrome data for
   decoding."*

   They are not two spellings of one thing - they are two registers with two index
   spaces, two allocators, and two units:

     LogicalAncilla   an ENCODED ancilla: a whole code block, with a declared QEC
                      TYPE, holding a logical state.  A magic-state port is one.
                      It is a REGISTER, declared in the program header beside
                      `LogicData`, because a reader has to know what code the
                      factory emits into.

     ancilla          PHYSICAL ancilla: the lattice-surgery routing region and the
                      qubits a syndrome round consumes.  It carries no logical
                      state and has no code type - it is raw space.

   I HAD COLLAPSED THEM, and the collapse was invisible because a merge's chain
     and a T-port were both handed out by ONE allocator from ONE cursor.  So
     `merge … with LogicalAncilla[1,6)` claimed the surgery corridor was an encoded
     block, and `merge_anc_band` priced the corridor with the DATA code's distance
     while the port had no declared code at all. *)
type areg =
  | ALogical                    (* `LogicalAncilla` — an encoded ancilla block *)
  | APhys                       (* `ancilla` — physical routing / syndrome space *)
  | ALogicalOf of string
      (* `LogicalAncilla@CODE` — an encoded ancilla block of the declared code CODE
         (docs/design/COVER_ACCESS_PROPOSAL.md, B).  Its blocks are numbered in the frame of
         `LogicalAncilla`: an index names one block, of one code. *)

(* The family of the encoded ancilla blocks of the file's code, and of a declared code. *)
let lanc = "LogicalAncilla"
let lanc_of (code : string) = lanc ^ "@" ^ code
(* The code a family of encoded ancilla blocks names: `LogicalAncilla@CODE`. *)
let lanc_code (fam : string) : string option =
  let n = String.length lanc in
  if String.length fam > n + 1 && String.sub fam 0 (n + 1) = lanc ^ "@"
  then Some (String.sub fam (n + 1) (String.length fam - n - 1)) else None
(* Whether a family is one of encoded ancilla blocks, of the file's code or of a declared one. *)
let is_lanc (fam : string) = String.equal fam lanc || lanc_code fam <> None

let areg_pretty = function ALogical -> lanc | APhys -> "ancilla" | ALogicalOf code -> lanc_of code

(* `manc` IS ALWAYS PHYSICAL.  It is the lattice-surgery corridor, which is exactly
   what the owner classifies as physical ancilla. *)
(* A canonical product merge is a dependent code construction, not a code with
   parameters determined by the NUMBER OF FACTORS. Several logical factors can
   belong to one block. Its checks are the distinct parent blocks' checks plus
   P*X[a] and X[a]; its physical width includes a. No distance is asserted.
   These are check OBSERVABLES. Their signed eigenvalue branch comes from the
   decoded mout outcomes (new checks) and extraction outcomes (base checks),
   rather than asserting a +1 code sector independent of the measurement. *)
(** A parametric family of factors (owner-approved, 2026-09-27: a family in a
    merge target): for fbinder in [flo, fhi) with fmask = 1, the factor
    ffactor, which may mention fbinder. *)
(* `finput` (`mask=input`, owner decision 2026-10-06, option A): the members' selection bits are
   host-input classical bits read at run time, one per member per execution of the merge, not a
   value folded at compile time.  R1 sets it exactly when the mask reads an array (a parameter
   table such as `T`); below the `.qec` each execution reads its own single-assignment band of
   source cells (the staged compiler's allocation), and the classical charge follows them. *)
type fan = { fbinder : string; flo : idx; fhi : idx; fmask : idx; ffactor : lfactor; finput : bool
           (* with `finput`: member v's selection bit is source cell `fsrc + (v - flo)`, an absolute
              address (source cells are never relocated below the .qec), single-assignment over the
              program by R1's source frame (`rv_srcbase`); printed `mask=input source c[FSRC]` *)
           ; fsrc : idx option
           (* `mask=record c[FREC]` (`record-fanout`, by R1 and by the chain, `Lower_alloc.fan_block ~select`): member v's
              selection bit is the record `frec + (v - flo)`, decoded before the merge, one record per member in
              the unit's `c` frame.  The member runs under a guard on it; a guard is charged as taken. *)
           ; frec : idx option }

(* An expression that reads an array (a parameter table): `Arr` or `TableMax` anywhere in it. *)
let rec reads_array (e : idx) : bool = match e with
  | Arr _ | TableMax _ -> true
  | Lit _ | Var _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> reads_array a || reads_array b
  | IfLt (a, b, c, d) -> reads_array a || reads_array b || reads_array c || reads_array d
  | _ -> true

type merged_blk =
  { mty : string; mname : string; manc : band
  ; mcheck_anc : band  (* fresh syndrome qubits for conn and bare, every round *)
  ; mout : band      (* their recorded check outcomes, in c[] *)
  ; mcommuting : bool  (* true when source factor separation is discharged *)
  (* The target's parametric family, if any: the merge measures the product of
     its fixed factors and every member, and its extraction extracts every
     member's block.  Printed in the target: `merge X[a] * PROD v from lo to hi
     if mask . X[F[v][0]]`.  The template is the fixed factors'. *)
  ; mfan : fan option }

(** What a split YIELDS.  Symmetric to the merge, deliberately: "a split must
    yield exactly what was merged" is a property no reader could even STATE
    before this carried its operands. *)
type split_site = { sblk : string; yields : ltarget }

(** Parent-check extraction. eparents identifies the addressed blocks and
    deduplication is by (family, block), not logical index. eblocks bounds the
    workspace capacity; eanc and edst name the exact fresh-check/record bands. *)
type extract_site =
  { eblk : saddr; edst : band; eblocks : int
  ; eanc : band option
  ; eparents : ltarget option
    (* The check phase extracted (`phase=NAME`, YOKED_COLD_STORAGE_PROPOSAL.md P1): `None` is
       every declared check, as before phases existed. *)
  ; ephase : string option
    (* `over FAM[PLO,PHI)` on a family merge's extraction (owner decision 2026-10-06): the members
       of the merge's `* PROD` family are extracted per BLOCK of the half-open block range
       [PLO, PHI) of family FAM, not per member: one round of every block in the range per round,
       so the band is (fixed parents + PHI - PLO) x rounds x checks.  A block of the range that no
       member names, or whose members are all unselected, is extracted too (a stated over-count).
       R1 prints it only for codes with k > 1 and computes the range by natural-number interval
       arithmetic, so every member's block lies in it by construction (a producer-side guarantee);
       the AUTHORITATIVE check that every member's block is in the range is the staged compiler's
       P2 refusal.  `None` is the per-member band, as before. *)
  ; erange : (string * band) option }

(** Exact 0/1 equality over natural-number indices, using truncated subtraction. *)
let idx_equal a b =
  let a,b = cancel_equal_addends (fold a) (fold b) in
  let a = norm a and b = norm b in
  if equal_shared a b then Lit 1
  else fold (Sub (Lit 1, Add (Sub (a, b), Sub (b, a))))

(** A parent block contributes checks only on its first occurrence. The prefix
    counts DISTINCT addressed (family, block) pairs, including symbolic aliases.
    Logical indices do not distinguish blocks. *)
(* Before R1 relocation, equal local indices from different logical allocation
   scopes name disjoint blocks. R2 uses the default addressed-block interpretation. *)
let distinct_block_slots ?(separate_logical_scopes=false) (t : ltarget) :
    (lfactor * idx * idx) list * idx =
  let rec go seen count = function
    | [] -> ([], count)
    | f :: rest ->
        let first = List.fold_left
          (fun a g -> if (f.lfam <> g.lfam && not (is_lanc f.lfam && is_lanc g.lfam)) ||
             (separate_logical_scopes && is_lanc f.lfam &&
              f.bound_depth <> g.bound_depth) then a
           else fold (Mul (a, Sub (Lit 1, idx_equal f.patch g.patch))))
          (Lit 1) seen in
        let tail, total = go (f :: seen) (fold (Add (count, first))) rest in
        ((f, first, count) :: tail, total)
  in go [] (Lit 0) t

(** A region — what an alloc or a corridor request names. *)
type region = RCells of (idx * idx) list | RRect of idx * idx * idx

type magic_kind = MTState | MCczState | MAutoCczState

(** **A LOGICAL STATE THAT IS PREPARED, NOT DISTILLED.**          [2026-09-04]

    `|Y+>` WAS LOWERED TO A BARE `alloc` AND THE STATE WAS ERASED.  R1.12's
      own note is right that `|Y+>` is a STABILISER state and must not go to a T
      factory — and `alloc LogicalAncilla[k,k+1)` says only that a block exists.
      `CainXu2026`'s quarter-rotation gadget needs the Y EIGENSTATE; the
      emitted `.qec` allocated a patch, the `.sysprog` requested nine ordinary
      ancillas, and the merge that consumes the port measured against a block in
      no particular state.  Its preparation cost was unstated for the same reason.

    The state has a code-dependent preparation contract. Rules2 uses the CSS
    Clifford encoder in css_prep.ml, starting with fresh physical |0> qubits,
    followed by the declared parent checks. A physical seed followed only by
    syndrome projection is not a general encoded-Y preparation.

    Owner-approved generalisation (2026-09-27): the +1 eigenstate of logical
    Z, X or Y ([PSZero], [PSPlus], [PSYPlus]), on a freshly allocated logical
    ancilla block or on an existing logical qubit.  Preparing an existing
    qubit discards its state, so a destructive read followed by a preparation
    is a reset. *)
type pstate = PSZero | PSPlus | PSYPlus

(** Where a [PrepState] prepares its state.
    - [PFresh b]: the one `LogicalAncilla` block [b] that was just allocated;
      it moves with its `alloc`.
    - [PLogical f]: an existing logical qubit, named by a factor whose Pauli
      letter is the state's (Z for |0>, X for |+>, Y for |Y+>, see [prep_factor]);
      it moves exactly as a factor does.
    - [PFreshOf (code, b)]: [PFresh b] for the one `LogicalAncilla@code` block [b]. *)
type pdest = PFresh of band | PLogical of lfactor | PFreshOf of string * band

let pstate_pauli = function PSZero -> Qppm_ast.Z | PSPlus -> Qppm_ast.X | PSYPlus -> Qppm_ast.Y

(** The destination of a preparation on an existing logical qubit, its letter
    set from the state. *)
let prep_factor (s : pstate) (f : lfactor) : pdest = PLogical { f with lkind = pstate_pauli s }

(* ── §2.  The statement. ──────────────────────────────────────────────────── *)

(* ---- High-rate (parallel) surgery stated at the .qec layer ------------------------------------------
   Owner decisions 2026-10-06 ("support expressing high-rate surgery syntactically at the qec layer"; fault
   tolerance out of scope). A `part` is the ancilla system of one block, every row explicit; a `system` instantiates parts
   on slots and adds bridge rows. Literal indices only (option O1). Letters are Qppm_ast.pkind. *)
type part_row =
  | PrInit of int * int                                     (* init |0> a[lo,hi) *)
  | PrNew of bool * (Qppm_ast.pkind * int) option * int list (* new [-] [L[q]] X[a.i]..: one new check *)
  | PrDeform of int * int                                   (* deform i Z[a.k]: base check i times Z on a.k *)
  | PrFlux of int list
      (* flux Z[a.k]..: a check on part ancilla alone, Z on each named qubit: a cycle or face of the ancilla
         hypergraph (the checks C (x) D1 + E (x) D0 of a thickened gadget, arXiv:2607.28605 Definition
         length-m-thickening). It commutes with every new check only when it meets each one's ancilla evenly;
         admission checks that. Listed after the new checks in a round. *)
  | PrGives of int * bool * (Qppm_ast.pkind * int) list * int list * int list
      (* gives[g] [-] L[l].. = new[i].. [base j..]: the product of the named new checks and kept base checks *)
  | PrBy of (Qppm_ast.pkind * int) list * int list          (* by L[l].. a[k]..: frame row, operator then bits *)
  | PrRead of int * int                                     (* read Z a[lo,hi) *)
type surgery_part =
  { pname : string; pcode : string; psites : int; pancilla : int; pcokernel : int; prows : part_row list
  ; pfamily : (string * int * int) option
      (* `symmetry=NAME cyclic=A,G` (adoption design O6, step 3): the part is invariant under the code
         symmetry NAME; its ancilla below A and its gives below G are laid out block-cyclically, so that rows may
         be written as families `ALL s < m . ROW` (expanded by the reader; the rows here are literal) *) }
type system_bit = SbAnc of int * int | SbBridge of int      (* s.a[k] | bridge[b] *)
type system_row =
  | SrSlot of int * int * string                            (* slot lo[..hi) PART: slots lo .. hi-1 *)
  | SrProduct of int * (int * int) list                     (* product[j] s.gives[g].. *)
  | SrBridge of int * (int * int) list                      (* bridge[b] s.new[i]..: X site in each named check *)
  | SrBy of (int * Qppm_ast.pkind * int) list * system_bit list
      (* by L[s.l].. bits: frame row of slot-qualified logical rows *)
  | SrFlux of int * int list * int list
      (* flux[s] s.a[k].. bridge[b]..: a check of slot s's round, Z on the named part ancilla of slot s and on the
         named bridge qubits: a face or cycle of a thickened gadget whose qubits are shared between slots
         (arXiv:2607.28605, Definition bridging-hypergraph-surgery with Definition length-m-thickening).
         Admission checks that it meets every new check of every slot evenly. *)
type surgery_system = { sname : string; smeasures : int; sbridges : int; srows : system_row list
                       ; sfamily : (string * int) option   (* `symmetry=NAME cyclic=G`: products below G cyclic *) }
(* `symmetry NAME of CODE shift=m labels=c` (adoption design O6, step 3): the permutation that shifts every
   qubit index and every check index cyclically inside its block of m (x -> m (x / m) + (x mod m + 1) mod m),
   acting on the declared rows' labels by i -> (i + c) mod (c m) below c m and fixing the others. Admission
   checks it exactly: each check maps to the check of the shifted index, each orbit row to the row of the shifted
   label, as operators. *)
type code_symmetry = { yname : string; ycode : string; yorder : int; ystride : int }
(* `placement FAMILY:` with rows `region [LO, HI) at block B` (adoption design O6, step 4 revised; owner
   decision 2026-10-07). Placement is a renaming of the
   family's flat qubit indices onto (block, label), chosen by the compiler; the program does not see it. An index
   p in region i lives at block B_i + (p - LO_i) / u, label (p - LO_i) mod u, with u = the code's orbit labels per
   block (the 16 x 91 = 1456 of LP24; the fixed labels of a placed block stay unused); every other index is packed
   densely in the first blocks, at p minus the lengths of the regions below it. Bounds are index expressions in
   the parameters. *)
type placement = { plfam : string; plunit : int; plregions : (Gexpr.idx * Gexpr.idx * Gexpr.idx) list }
(* `cat NAME on CODE weight=W verify=M:` with rows `gives[g] L[l].. = [-] P[q]..`
   (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A): logical Pauli products of one block of CODE, each with the
   physical representative a cat state couples to. W is the weight of the cat states of a measurement through
   this declaration (a lighter representative leaves cat qubits uncoupled) and M the number of their
   verification rounds. A row is a claim: admission checks that the representative is the product of the
   declared logical rows times checks, sign included, and that its weight is at most W
   (`Cat_measure_certificate`). *)
type cat_row =
  { cgindex : int
  ; cglogical : (Qppm_ast.pkind * int) list     (* letter, logical qubit of the block *)
  ; cgnegative : bool
  ; cgphysical : (Qppm_ast.pkind * int) list }  (* letter, data qubit of the block *)
type cat_decl = { cname : string; ccode : string; cweight : int; cverify : int; crows : cat_row list }
type surgery_decl =
  | SPart of surgery_part | SSystem of surgery_system | SSym of code_symmetry | SPlace of placement
  | SCat of cat_decl

(* The index maps of a symmetry of order m and stride c, applied s times: block-cyclic for qubits, checks, new
   checks and the cyclic part of the ancilla / gives / products; by c per step for orbit labels. *)
(** The values of a statement family's binder: LO .. HI - 1, both literal after folding. *)
let family_range (lo : idx) (hi : idx) : int list =
  match fold lo, fold hi with
  | Lit a, Lit b -> List.init (max 0 (b - a)) (fun i -> a + i)
  | _ -> raise (Refused "a surgery family's bounds are not literal")

let subst_lfactor (env : (string * idx) list) (f : lfactor) : lfactor =
  let rec sel = function
    | SelBits (r, b, d) -> SelBits (r, { lo = fold (subst_idx env b.lo); hi = fold (subst_idx env b.hi) }, d)
    | SelNot x -> SelNot (sel x)
    | SelSrc (r, i) -> SelSrc (r, fold (subst_idx env i))
    | SelSeam -> SelSeam in
  { f with patch = fold (subst_idx env f.patch); logical = fold (subst_idx env f.logical); lsel = Option.map sel f.lsel }

(** The members of a family whose bounds are numbers, in the binder's order: its factor at each
    value.  [None] when a bound is not a number in the unit. *)
let fan_members (fn : fan) : lfactor list option =
  match fold fn.flo, fold fn.fhi with
  | Lit lo, Lit hi ->
      (try Some (List.init (max 0 (hi - lo)) (fun i -> subst_lfactor [ (fn.fbinder, Lit (lo + i)) ] fn.ffactor))
       with Refused _ -> None)
  | _ -> None

(** The rows of a family a block can be laid over (COVER_ACCESS_PROPOSAL, D): X factors with no
    selector on one block named by a number, each row a number, no row twice, the mask a parameter
    expression.  The block and the rows in the binder's order. *)
let fan_rows (fn : fan) : (lfactor * int list) option =
  if fn.finput || fn.fsrc <> None || fn.frec <> None then None else
  match fan_members fn with
  | None | Some [] -> None
  | Some (first :: _ as members) ->
      let row (f : lfactor) = match fold f.patch, fold f.logical with
        | Lit b, Lit l when f.lkind = Qppm_ast.X && f.lsel = None && String.equal f.lfam first.lfam
                            && fold first.patch = Lit b -> Some l
        | _ -> None in
      let rows = List.filter_map row members in
      if List.length rows = List.length members && List.length (List.sort_uniq compare rows) = List.length rows
      then Some (first, rows) else None

(** A surgery statement's products, the family expanded after the listed ones (linear in the window's size). *)
let surgery_products ~products ~(pfam : (string * idx * idx * ltarget) option) : ltarget list =
  match pfam with
  | None -> products
  | Some (v, lo, hi, t) -> products @ List.map (fun x -> List.map (subst_lfactor [ (v, Lit x) ]) t) (family_range lo hi)

(** A surgery statement's bound blocks, the family expanded after the listed ones. *)
let surgery_blocks ~blocks ~(bfam : (string * idx * idx * string * idx) option) : (string * idx) list =
  match bfam with
  | None -> blocks
  | Some (v, lo, hi, f, e) -> blocks @ List.map (fun x -> (f, fold (subst_idx [ (v, Lit x) ] e))) (family_range lo hi)

let sym_cyc m x s = m * (x / m) + (x mod m + s) mod m
let sym_below bound m x s = if x < bound then sym_cyc m x s else x
let sym_label c m l s = if l < c * m then (l + c * s) mod (c * m) else l

(* Row s of the family whose seed is [r] (s = 0 gives [r] itself). *)
let expand_part_row ~m ~c ~a_cyc ~g_cyc (r : part_row) (s : int) : part_row =
  let anc = List.map (fun k -> sym_below a_cyc m k s) in
  let lab = List.map (fun (l, i) -> (l, sym_label c m i s)) in
  match r with
  | PrNew (neg, site, ancs) ->
      PrNew (neg, Option.map (fun (l, q) -> (l, sym_cyc m q s)) site, List.sort compare (anc ancs))
  | PrDeform (i, k) -> PrDeform (sym_cyc m i s, sym_below a_cyc m k s)
  | PrFlux ks -> PrFlux (List.sort compare (anc ks))
  | PrGives (g, neg, ops, ns, bs) ->
      (* the lists of a `gives` row are sets: kept sorted, as the generator prints them *)
      PrGives (sym_below g_cyc m g s, neg, lab ops, List.sort compare (List.map (fun i -> sym_cyc m i s) ns),
               List.sort compare (List.map (fun i -> sym_cyc m i s) bs))
  | PrBy (ops, bits) -> PrBy (lab ops, List.sort compare (anc bits))
  | PrInit _ | PrRead _ -> r
let expand_system_row ~m ~g_cyc (r : system_row) (s : int) : system_row =
  match r with
  | SrProduct (j, l) -> SrProduct (sym_below g_cyc m j s, List.map (fun (sl, g) -> (sl, sym_below g_cyc m g s)) l)
  | r -> r

type stmt =
  (* THE TAG SAYS WHICH REGISTER.  `alloc ancilla[…)` is a surgery corridor;
     `alloc LogicalAncilla[…)` brings an encoded ancilla block online. *)
  | Alloc of areg * band
  (** Physical surgery data ancilla, explicitly in the +1 X eigenstate. *)
  | PrepPlus of band
  (* [!!!] `Free` IS GONE (2026-09-04).  It was NULLARY — it could not say WHICH patch it
     retired — and NOTHING IN THE COMPILER EVER CONSTRUCTED IT: only this type, the
     printer, and R2's consumer mentioned it.  Measured across the three Audit papers:
     688 / 424 / 304 `alloc` statements and **0 / 0 / 0** `free`.
     [!!] AND THE OTHER IMPLEMENTATION OF THIS LANGUAGE REFUSES THE KEYWORD OUTRIGHT.
       `readStmt` in `FormalRV/QParamQEC/File/Reader.lean`: *"`free` is not part of this language — `alloc`
       is a flat declaration and the `anc:` header states the total.  Remove it."*  So a
       `free` this printer emitted would have been rejected by the Lean reader; the two
       halves of one dialect disagreed, and the half nobody exercised was this one.
     [!] WHY R1 NEVER EMITTED ONE, which is the real content and is NOT a defect:
       `rules1.ml` — *"ITS `free` IS NOT EMITTED BY DEFAULT, DELIBERATELY.  A |Y+> must
       stay live until the gadget consuming it measures it, and the artifact does not say
       when that is.  Freeing immediately would UNDER-state peak tiles, which is the
       forbidden direction; leaving it allocated over-states liveness, which is the safe
       one."*  The `.qec` layer does not know when a qubit dies.  That is why
       `release_ancilla` at the SYSTEM layer cannot be injected from here, and why it is
       declared by hand until a liveness pass exists. *)
  | Request of region                                   (* SYSCALL *)
  | MergeOp of ltarget * merged_blk option
  | CondMerge of csel list * ltarget * ltarget          (* selective destruction *)
  (* Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B): commuting products measured
     in ONE shared set of rounds, product i with its own helper ancilla (manc slot i), 2*rounds check qubits
     and 2*rounds outcome bits (mcheck_anc / mout slice i).  Without a descriptor it is the legacy refused
     form. *)
  | MergeBatch of ltarget list * merged_blk option
  | Extract of idx * extract_site option
  | Split of split_site option
  (* `SYS W = surgery P0 & P1 .. on B0, B1 .. with ancilla[lo,hi) -> c[lo,hi) commuting=.. distinct=..` *)
  (* `pfam`: a product family `& ALL v from LO to HI . TARGET` after the listed products; `bfam`: a block family
     `, ALL v from LO to HI . FAM[e]` after the listed blocks. LO and HI fold to literals. Read the statement's
     products and blocks through `surgery_products` / `surgery_blocks`, which expand the families (in v order,
     after the listed entries), never through the raw fields. *)
  | Surgery of { sys : string; wname : string; products : ltarget list; blocks : (string * idx) list
               ; pfam : (string * idx * idx * ltarget) option; bfam : (string * idx * idx * string * idx) option
               ; sanc : band; sout : band; scommuting : bool; sdistinct : bool }
  (* `extract surgery W rounds=r using ancilla[..) -> syndrome[..)` *)
  | ExtractSurgery of string * idx * band * band
  (* `P0 & P1 .. = split W -> c[lo,hi)` *)
  (* the yielded products: the listed ones, then the family `& ALL v from LO to HI . TARGET` (surgery_products) *)
  | SplitSurgery of ltarget list * (string * idx * idx * ltarget) option * string * band
  (* `CAT W = catmeasure P0 & P1 .. on F[e] with ancilla[lo,hi) rounds=R -> c[lo,hi) commuting=.. disjoint=..`
     `CATF+CATG W = catmeasure P0 & .. on F[e], G[e'] stitch=K with ancilla[lo,hi) rounds=R -> c[lo,hi) ..`
     (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A): each product, of logical rows of the one or two blocks,
     is measured through a verified cat state on the representative that the block's declaration (CATF for
     F[e], CATG for G[e']) gives for the product's part on that block, once a cycle for R cycles, each block's
     syndrome round between two couplings. A product with a part on both blocks has a cat state at each,
     stitched into one by K Bell pairs (`cmstitch`; 0 when the statement has no such product).
     The outcome band holds one bit a product, `c[lo + j]`: the parity of the last cycle's readout, which the
     statement's `decode` corrects by the vote over the cycles; then one bit for each product on both blocks,
     in the products' order: when it is set, the stitches have applied the product's part on the first block
     to the data, and a `frame` on that bit follows the statement.
     The ancilla band is the room of the cat qubits: for each product, twice the declared cat weight of every
     block it is on, and 2 K for its stitch. The blocks are left encoded. `cmdisjoint`: the representatives
     measured together on a block have disjoint supports. *)
  | CatMeasure of { cmcats : string list; cmname : string; cmproducts : ltarget list
                  ; cmblocks : (string * idx) list; cmstitch : int
                  ; cmanc : band; cmrounds : idx; cmout : band; cmcommuting : bool; cmdisjoint : bool
                  ; cmvia : bool }
  (** `catmeasure ... via frame` (owner decision 2026-11-24, docs/design/CAT_STATE_BLOCKS_PROPOSAL.md,
      "Run-time block frames"): the products are measured through the blocks' run-time Clifford frames
      (`frame clifford`), each part as its block's frame conjugates it.  Its representative is chosen at
      run time and is not in the text: the statement is charged at its cats' declared weight, the bound a
      representative of every conjugated product is assumed to meet (a premise), and a classical read of
      the frames precedes it.  Without `via frame`, the representatives of the catalog, as before.

      `frame clifford on F[b] [-]P`: the quarter rotation exp(-i pi/4 P) on the product P of logical qubits
      of the one block F[b] (exp(+i pi/4 P) with `-`), the rotation the source's `|Y+>` gadget on P applies
      (M(P Z_y), M(X_y), the frames P; a negative one's frame P besides), not executed: it is composed into
      the block's run-time frame, a classical update, and later measurements on the block are made
      `via frame`.  Every factor of P is on F[b]. *)
  | CliffordFrame of { cfneg : bool; cfaxis : ltarget }
  | Release                                             (* SYSCALL *)
  (* A DECODE NAMES ITS REGISTER AS WELL AS ITS RANGE.  A logical
     measurement's decode reads `c`; a seam's reads `syndrome`.  Hardcoding one
     made a decode claim to read a band the writer never wrote. *)
  | Decode of idx * (creg * band) option                (* SYSCALL *)
  | Magic of magic_kind * idx * band option             (* SYSCALL *)
  (** `prepare |Y+> -> LogicalAncilla[lo,hi)` — the state, on the block that was
      just allocated; `prepare |0> -> LogicData[b][l]` — the state, on an existing
      logical qubit, discarding its previous state.  SEPARATE FROM `Magic`, so
      no resource column charges it a distilled state, and separate from `Alloc`,
      so nothing reads "a block exists" as "a block holds a known state". *)
  | PrepState of pstate * pdest
  (* THE NEW ARM.                                                     [A4a] *)
  | Frame of ltarget
  (** A frame update conditioned on the XOR-parity of earlier outcome slots —
      the image of `.qppm`'s `when c[e]: frame P`.  Classical, zero physical
      operations, but NOT zero information: without it the outcome sign in A4c
      is unrecoverable. *)
  | CondFrame of csel list * ltarget
  (** A PARAMETRIC ROTATION — `ppmrot` KEPT AS AN INSTRUCTION, NOT DECOMPOSED.

      Owner, 2026-08-31: *"In qppm program, there is a special instruction
      ppmrot ... There should be corresponding instruction at both QEC Layer and
      system Layer, where the Resource is calculated from the Code parameters."*

      IT WAS DECOMPOSED TO `alloc; magic; free` AND THE ANGLE WAS DROPPED.
        `Drops.rot_detail` counted it, which made the loss visible and did not
        make it survivable: a rotation at symbolic depth pi/2^exp has no fixed
        Clifford+T sequence, so the exponent IS the instruction.  Decomposing it
        threw away the one thing that distinguishes this rotation from any other.

      The fields are the source's own: the angle (`neg`, `exp`), the AXIS it
      turns about, the magic count, and the two bands it declares.  What this
      layer ADDS is that `rounds` and the syndrome width are computed from the
      DECLARED CODE, not assumed. *)
  (** A LOGICAL PAULI MEASUREMENT — DESTRUCTIVE, AND **NOT** A SYNDROME ROUND.

      Owner, 2026-08-31: *"Make sure you correctly compile Logical Pauli
      Measurements / Syndrome Extraction with respect to the Code type."*

      A ONE-FACTOR `measure` USED TO LOWER TO `extract; decode`, WHICH IS A
        DIFFERENT OPERATION.  A syndrome extraction measures the STABILISERS and
        leaves the logical state alone; a logical measurement measures the
        LOGICAL OPERATOR and collapses it.  Emitting the first where the second
        was meant produces a program that runs, costs about the right amount, and
        never reads the answer — and because `QECStmt.extract` carried no axis,
        the Pauli kind was dropped too (`Drops.axis_erased`, 60 sites in
        primer alone).

      `tgt` carries the patch, the logical index AND the kind; `dst` is the
      one-bit band the outcome lands in.  The system layer reads the kind to pick
      the measurement basis, and the code's declared logical representative to
      pick the support. *)
  | MeasLogical of lfactor * band
  (** Record parity: write to the band the XOR over binder < count of (the
      selectors' parities AND the 0/1 mask).  Selectors and mask may mention
      the binder; the mask reads no record.  Owner-approved (2026-09-27): the
      selector list is a CONJUNCTION (non-empty); a singleton is the one-selector
      form. *)
  | ParityRec of string * idx * idx * csel list * band
  (** `source c[i] <- <selector>`: the parity the selector names, stored in cell `i` of the
      source record register.  The cell is mutable, as the source record is: a later store to the
      same index overwrites it. *)
  | StoreSrc of Qppm_ast.creg * idx * csel
  | PpmRot of
      { rneg : bool
      ; rcommuting : bool     (* source factorwise commutation discharged, not synthesis correctness *)
      ; raxis : ltarget
      ; rexp : idx            (* the angle is pi/2^rexp *)
      ; rmagic : idx          (* magic states consumed *)
      ; ranc : band           (* the ancilla band it declares *)
      ; rbits : band          (* the classical synthesis band it declares *)
      ; rrounds : idx }       (* FROM THE CODE: rounds = d *)
  (** `transversal G F[e1] F[e2]` (two blocks of one code, G = CX: control then target) or
      `transversal G F[e]` (one block): the physical layer of G on the blocks' corresponding
      qubits, a logical gate on every logical of the blocks at once
      (docs/design/TRANSVERSAL_GATES.md).  A unitary: it writes and reads no record.  Admitted
      only for a code whose transversal action is certified (`Sysc_transversal`).  A block is a
      factor that names its family and patch only ([block_factor]: logical 0, kind Z, printed
      `F[e]`): a `LogicalAncilla` block carries the loop depth it was bound at, so `shift_lanc`
      moves it with its own `alloc`, as every other use of the block.

      `transversal CX F[e] X[G[b][j1]] ..` and `transversal CX Z[G[b][j1]] .. F[e]`
      (docs/design/COVER_ACCESS_PROPOSAL.md, A): the block F[e], the cover, and distinct logical
      rows of one letter of a block of another code; one CNOT between cover qubit i and the i-th
      qubit of the support of the rows' product, the cover the control for X rows and the target
      for Z rows.  [tblocks] holds the cover first and the rows after it for X rows, the rows
      first and the cover last for Z rows; the cover of Z rows carries the kind Y, which no row
      has, so that a list reads one way only.  Build and read it with [cover_operands] and
      [transversal_form]. *)
  | Transversal of { tgate : string; tblocks : ltarget }
  (** `transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]`
      (docs/design/COVER_ACCESS_PROPOSAL.md, D): the block F[e], the cover, laid over the union of
      the supports of the family's rows, the logical X rows j(v) of one block G[b] for v in
      [lo, hi).  With q_0 < q_1 < .. the qubits of that union, covering qubit i is paired with q_i,
      whatever the masks; the CNOT of a pair, the cover its control, runs when an odd number of the
      rows with mask 1 hold its data qubit.  The layer is the CX from the cover onto the product of
      the selected rows.  The bounds and every member's row are numbers in the unit; the mask is a
      0/1 parameter expression, as a merge family's ([fan]), without an input or record mask. *)
  | TransversalFan of { ugate : string; ucover : lfactor; ufan : fan }

(* ── §3. The program: symbolic structure and runtime guards. ─────────────── *)

(** QPPM and QEC calls resolve by their exact declaration name. The upstream circuit
    pass materializes an inverse as a separate [!rev!g] definition before PPM
    lowering. Its PPM measurements, records, resource widths, and frames may differ
    from the forward body, so no lookup may strip the marker or fall back to [g].
    Only display formatting translates that internal name to [uncompute g]. *)
(* The factor a transversal statement uses for a whole block: family and patch, logical 0, kind Z.
   [depth] is the loop depth the block was bound at (`bound_depth`; 0 for a data block). *)
let block_factor ?(depth = 0) (fam : string) (patch : idx) : lfactor =
  { lfam = fam; patch; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = depth; lsel = None }

(* The operands of a transversal statement: whole blocks, or a cover and the logical rows of one
   letter it is laid over. *)
type transversal_form =
  | TBlocks of ltarget
  | TCover of { cover : lfactor; letter : Qppm_ast.pkind; rows : ltarget }

let cover_operands (cover : lfactor) (letter : Qppm_ast.pkind) (rows : ltarget) : ltarget =
  let block = { cover with logical = Lit 0; lsel = None } in
  match letter with
  | Qppm_ast.X -> { block with lkind = Qppm_ast.Z } :: rows
  | _ -> rows @ [ { block with lkind = Qppm_ast.Y } ]

let transversal_form (operands : ltarget) : transversal_form =
  let whole (f : lfactor) = f.lkind = Qppm_ast.Z && fold f.logical = Lit 0 && f.lsel = None in
  match operands, List.rev operands with
  | cover :: (_ :: _ as rows), _ when whole cover && List.for_all (fun (f : lfactor) -> f.lkind = Qppm_ast.X) rows ->
      TCover { cover; letter = Qppm_ast.X; rows }
  | _, cover :: (_ :: _ as rows) when cover.lkind = Qppm_ast.Y ->
      TCover { cover = { cover with lkind = Qppm_ast.Z }; letter = Qppm_ast.Z; rows = List.rev rows }
  | _ -> TBlocks operands

let rev_prefix = Prog.rev_prefix
let is_reversed = Prog.is_reversed

(** How a call is written in a `.qec` / `.sysprog` listing.  [!] THE SURFACE
    KEYWORD IS `uncompute`, THE SAME ONE `.prog` USES - the internal `!rev!`
    marker is an AST convention and has no business in an artifact a person
    reads. *)
let call_pretty (nm : string) (args : string) : string =
  if is_reversed nm then Printf.sprintf "uncompute %s(%s)" (Prog.callee_of nm) args
  else Printf.sprintf "%s(%s)" nm args

type prog =
  | Skip
  | Stmt of stmt
  | Seq of prog * prog
  | ForRange of string * idx * idx * prog
  | Call of string * idx list
  (** **A RUNTIME-GUARDED BLOCK — `when <selector>: <body>`.**   [2026-09-04]

      **IT DID NOT EXIST, AND ITS ABSENCE MADE EVERY COMPOUND CORRECTION
        UNCONDITIONAL.**  R1.8 had exact rows for the two guarded bodies the `.qec`
        could already say — a frame (`CondFrame`) and a merge (`CondMerge`) — and a
        third arm that emitted anything ELSE with its guard STRIPPED, counting the
        loss as `cond_flattened`.  Measured: 111 flattened blocks in
        `MeasAdder` alone, and in `GE2021`'s `gExpAllMeasure` the `.qppm`
        guards a CNOT and a final `X(expWire+g)` with `when c[cb+g]` while the
        `.qec` emitted `frame X[LogicData[expWire+g][0]]` unconditionally.  For an
        exponent qubit that starts at zero the source skips the correction and the
        target applies it — the cleaned exponent comes out as one.

      AN OVER-CHARGED RESOURCE BOUND IS A LEGITIMATE ARTIFACT; A DIFFERENT
        PROGRAM IS NOT.  "Costs at least as much" was the only defence the
        flattening ever had, and a `.qec` is read as what the machine RUNS.

      THE SELECTOR LIST IS A CONJUNCTION.  Nested `when`s in the source compose
        by appending, which is what `CondFrame`/`CondMerge` already mean by
        carrying a LIST. *)
  | Guard of csel list * prog

(** Syntax nodes — the size of the PRINTED program, independent of every
    parameter.  A `Call` is ONE node whatever the callee contains. *)
let rec nodes : prog -> int = function
  | Skip -> 1
  | Stmt _ -> 1
  | Seq (a, b) -> 1 + nodes a + nodes b
  | ForRange (_, _, _, b) -> 1 + nodes b
  | Guard (_, b) -> 1 + nodes b
  | Call _ -> 1

(** THE ANTI-VACUITY COMPANION FOR EVERY COST COLUMN.               [C3]
    A cost walk has no gadget environment, so it CANNOT price a Call — the body
    is deliberately not in the node.  Every column therefore charges an
    unresolved call ZERO, and zero is what a dropped gadget, an undeclared
    callee and a silently-skipped constructor ALL look like.  Quote this beside
    any number you report. *)
let rec has_call : prog -> bool = function
  | Skip | Stmt _ -> false
  | Seq (a, b) -> has_call a || has_call b
  | ForRange (_, _, _, b) | Guard (_, b) -> has_call b
  | Call _ -> true

(** The names a program calls, in order — what a file must declare for. *)
let rec call_names : prog -> string list = function
  | Skip | Stmt _ -> []
  | Seq (a, b) -> call_names a @ call_names b
  | ForRange (_, _, _, b) | Guard (_, b) -> call_names b
  | Call (nm, _) -> [ nm ]

(** The source record register cells a program reads, in order: the `source c[i]`
    selectors of its guards and of its selector-carrying statements. *)
let source_cells (sels : csel list) : (Qppm_ast.creg * idx) list =
  List.filter_map (function SelSrc (r, i) | SelNot (SelSrc (r, i)) -> Some (r, i) | _ -> None) sels

let rec source_reads : prog -> (Qppm_ast.creg * idx) list = function
  | Skip | Call _ -> []
  | Stmt (CondFrame (s, _) | CondMerge (s, _, _)) -> source_cells s
  | Stmt (ParityRec (_, _, _, s, _)) -> source_cells s
  | Stmt (StoreSrc (_, _, s)) -> source_cells [ s ]
  | Stmt _ -> []
  | Seq (a, b) -> source_reads a @ source_reads b
  | ForRange (_, _, _, b) -> source_reads b
  | Guard (s, b) -> source_cells s @ source_reads b

(** The covering blocks of a body's transversal statements over logical rows, in order; a call is
    not entered. *)
let rec cover_layers : prog -> lfactor list = function
  | Skip | Call _ -> []
  | Stmt (Transversal t) -> (match transversal_form t.tblocks with TCover c -> [ c.cover ] | TBlocks _ -> [])
  | Stmt (TransversalFan x) -> [ x.ucover ]
  | Stmt _ -> []
  | Seq (a, b) -> cover_layers a @ cover_layers b
  | ForRange (_, _, _, b) | Guard (_, b) -> cover_layers b

(** Sequencing that absorbs `Skip`.  NOT COSMETIC: `nodes` charges 1 for a
    Skip and 1 for each Seq, so a body that erased entirely would print as a
    tree of several hundred nodes of nothing — and "the body erased entirely" is
    exactly the test the `cond` rule needs. *)
let mk_seq (a : prog) (b : prog) : prog =
  match (a, b) with Skip, x -> x | x, Skip -> x | x, y -> Seq (x, y)

let seq_all (ps : prog list) : prog = List.fold_left mk_seq Skip ps

(* ── §4.  The file. ───────────────────────────────────────────────────────── *)

(** A gadget's formal: either a plain index name, or a CODE-FAMILY binding
    `Surface[2] Q` — which is how a gadget names the patches it operates on. *)
(* A REGISTER FORMAL'S FIRST SLOT IS THE CODE *TYPE*, NOT THE FAMILY NAME.

   It was `FFam (fam, 1, fam)`, printing `Q[1] Q`, and the readers resolve that slot against the
   `codes:` TYPE table - which lists `Surface` and `merged2`.  There is no type called `Q`, so the
   program header named a code that does not exist.  The live corpus writes `Surface[2*n] P`.

   AND THE COUNT IS SYMBOLIC.  `gadget_call.qec` declares `Surface[2*n] P` against
   `program[q: 2*n, ...]`: the number of blocks IS the program's logical width, which is an
   expression.  An `int` cannot hold it, and rounding it to 1 declared a one-block register for a
   program addressing `2*n` of them. *)
type formal = FIdx of string | FFam of string * idx * string

(* A declared width in a gadget or program header is DERIVED (`Rules1` sums the blocks), so
   it is spelled through the shared normal form like every other emitted index; the hook is
   installed by `Canon_emit.enable` (2026-09-24: `Surface[n*3 + 3 + n*3 + n*3]` was the gap). *)
let width_normalizer : (idx -> idx) option ref = ref None
let formal_pretty = function
  | FIdx v -> v
  | FFam (ty, cnt, v) ->
      let w = match !width_normalizer with Some f -> f (fold cnt) | None -> fold cnt in
      Printf.sprintf "%s[%s] %s" ty (pp w) v

(** WHAT A `.qec` DECLARATION MUST STATE.                        [owner 0]
    The same totals the `.sysprog` declares: classical bits, ancilla qubits and
    data qubits this gadget uses.  A reviewer can then check the SSA bounds and
    the resource claims without reading the body.
    COMPUTED, never asserted. *)
type totals = { t_bits : idx; t_anc : idx; t_qubits : idx }

type gadget =
  { gname : string; gformals : formal list; gbody : prog; gtotals : totals
  ; grequires : Requires.t     (* the `.qppm` spec's precondition, when carried (`requires`) *)
    (* `magic_in |K> -> LogicalAncilla[lo,hi)` header clauses (owner decision 2026-10-07, the
       `prefetch-magic` pass): on entry the gadget's own frame blocks [lo, hi) of LogicalAncilla
       hold one delivered state of kind K, written by the caller (Qec_magic_in checks every call).
       R1 never prints one; `[]` is the gadget as before. *)
  ; gmagic_in : (magic_kind * band) list }

type qec_file =
  { (* [!!!] THE PARAMETER NAMES, AND THEY WERE DROPPED AT THIS BOUNDARY.  A `.qppm`
       declares `params  n, a, rec`; this record had no field for them, so every emitted
       `.qec` and every `.sysprog` below it was UNPARAMETERISED - and a parametric listing
       with no parameter point cannot be priced at all.  `QParamSys/Parser.lean` refuses a
       `witness` that binds a name no `params` line declares, which is the control that
       makes the pair mean something; with neither emitted, that control had nothing to
       check and every listing passed it vacuously. *)
    params : string list                (* `params  n, a, rec` *)
  ; witness : (string * int) list       (* `witness n=4, a=5` *)
  ; codes : Code.block list             (* the `codes:` section — THE USER'S    *)
  ; merged_decls : (string * string * int) list  (* template, base code, factors *)
  ; fsurgery : surgery_decl list   (* `part` / `system` blocks of the codes section, in order *)
  ; gadgets : gadget list
  ; prog_formals : formal list
  ; prog_q : idx option
  ; prog_c : idx option
  ; prog_anc : idx option
  ; body : prog
  ; ftotals : totals }

(** The source record register cells a file reads: its body, then each gadget. *)
let file_source_reads (f : qec_file) : (Qppm_ast.creg * idx) list =
  source_reads f.body @ List.concat_map (fun g -> source_reads g.gbody) f.gadgets

(* ── §5.  The DROP LEDGER.                                             [C2]

   A DROP THAT IS NOT COUNTED IS THE DEFECT.  Every rule either produces a
   statement, or raises a NAMED error, or increments a NAMED field here.  There
   is no fourth outcome and no catch-all arm anywhere in the walk.

   The loss fields must be zero. Historical handled-case counters remain for
   diagnostics and are distinguished by [drops_lost]; they are not losses.
   ────────────────────────────────────────────────────────────────────────── *)

type drops =
  { mixed_axis : int          (* handled mixed-axis merges; all factors retained *)
  ; axis_erased : int         (* a 1-factor read: Extract carries no axis *)
  ; outcome_slot : int        (* the destination slot of a `meas` *)
  ; cond_merged : int         (* a `when` encoded EXACTLY as a condMerge *)
  ; cond_flattened : int      (* A9a — emitted UNCONDITIONALLY *)
  ; magic_site_erased : int   (* `magic` carries no destination *)
  (* A merge factor naming an ancilla slot no `prepare` brought online.  NOT a
     dropped detail like the others - a defect in the SOURCE, surfaced here
     because this is the record every run already prints. *)
  ; anc_unprepared : int
  ; y_prep_unfreed : int      (* a |Y+> alloc with no matching free *)
  (* MUST BE 0 once `PrepState` lands — the arm that dropped the SPECIES of a
     logical preparation.  Kept as a column for the same reason `frame_p` is: a
     drop that stops being counted is a drop nobody notices coming back. *)
  ; prep_state_erased : int
  ; rot_detail : int          (* a ppmRot's angle, axis and synthesis band *)
  ; frame_p : int             (* A4d — MUST BE 0 once the Frame arm lands *)
  ; frame_c : int }

let drops_zero =
  { mixed_axis = 0; axis_erased = 0; outcome_slot = 0; cond_merged = 0
  ; cond_flattened = 0; magic_site_erased = 0; anc_unprepared = 0
  ; y_prep_unfreed = 0; prep_state_erased = 0
  ; rot_detail = 0; frame_p = 0; frame_c = 0 }

let drops_add a b =
  { mixed_axis = a.mixed_axis + b.mixed_axis
  ; axis_erased = a.axis_erased + b.axis_erased
  ; outcome_slot = a.outcome_slot + b.outcome_slot
  ; cond_merged = a.cond_merged + b.cond_merged
  ; cond_flattened = a.cond_flattened + b.cond_flattened
  ; anc_unprepared = a.anc_unprepared + b.anc_unprepared
  ; magic_site_erased = a.magic_site_erased + b.magic_site_erased
  ; y_prep_unfreed = a.y_prep_unfreed + b.y_prep_unfreed
  ; prep_state_erased = a.prep_state_erased + b.prep_state_erased
  ; rot_detail = a.rot_detail + b.rot_detail
  ; frame_p = a.frame_p + b.frame_p
  ; frame_c = a.frame_c + b.frame_c }

(** Information loss, excluding the handled-case counters [mixed_axis] and
    [cond_merged]. Mixed factors survive in the canonical product target;
    known noncommuting aliases are refused by [Rules1.check_pauli_factors]. *)
let drops_lost (d : drops) : int =
  d.axis_erased + d.outcome_slot + d.cond_flattened
  + d.magic_site_erased + d.y_prep_unfreed + d.prep_state_erased + d.rot_detail
  + d.frame_p + d.frame_c

let drops_report (d : drops) : string =
  Printf.sprintf
    "mixedAxis=%d axisErased=%d outcomeSlot=%d condMerged=%d condFlattened=%d \
     magicSiteErased=%d ancUnprepared=%d yPrepUnfreed=%d prepStateErased=%d rotDetail=%d frameP=%d frameC=%d  (lost=%d)"
    d.mixed_axis d.axis_erased d.outcome_slot d.cond_merged d.cond_flattened
    d.magic_site_erased d.anc_unprepared d.y_prep_unfreed d.prep_state_erased
    d.rot_detail d.frame_p d.frame_c
    (drops_lost d)

(* ── §6.  BAND SHIFTING — THE MACHINERY SSA NEEDS.                  [A8d]

   A gadget body is lowered with its cursors starting at ZERO, so its bands read
   `c[0,72) c[72,96) ...` — pure offsets.  It is then SHIFTED by a symbolic base,
   and the base is a FORMAL the call site supplies.  A call inside a loop passes
   `base + (v - lo) * W`, so trip `v` writes a band no other trip writes.

   WITHOUT THIS A GADGET CALLED TWICE WRITES THE SAME BITS.  Measured on
     MeasAdder: `gidneyInterior(i)` is called inside `for i` and its body held
     absolute bands, so every trip decoded the same `c[9912,9936)`.  Single
     assignment is not a style rule here — two trips' syndromes landing in one
     band is a decoder reading one trip's data as another's. ─────────────────── *)

(** Apply [f] to the LAST element of [xs].  THE CALL ARGUMENT CONVENTION IS
    POSITIONAL AND IT IS STATED HERE ONCE: every emitted call ends with
    `..., #ab, #cb` — ancilla base second-to-last, syndrome base last, matching
    the formals `params @ [anc_base_formal; syn_base_formal]`. *)
let shift_last (xs : idx list) (f : idx -> idx) : idx list =
  match List.rev xs with [] -> [] | h :: t -> List.rev (f h :: t)

(** Apply [f] to the element [k] places from the end (0 = last). *)
let shift_nth_from_end (k : int) (xs : idx list) (f : idx -> idx) : idx list =
  List.rev (List.mapi (fun i e -> if i = k then f e else e) (List.rev xs))

(** Add [base] to every classical band the program writes. *)
(* Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A): a record-selected factor's
   selector names a band like a guard's, so every walk that moves the guard's register moves it too. *)
let map_factor_sels (g : csel list -> csel list) (s : stmt) : stmt =
  let f (x : lfactor) = match x.lsel with
    | None -> x
    | Some sel -> (match g [ sel ] with [ sel ] -> { x with lsel = Some sel } | _ -> x) in
  let t = List.map f in
  match s with
  | MergeOp (tg, m) -> MergeOp (t tg, Option.map (fun m ->
      {m with mfan=Option.map (fun fan -> {fan with ffactor=f fan.ffactor}) m.mfan}) m)
  | MergeBatch (ts, m) -> MergeBatch (List.map t ts, m)
  | Extract (r, Some e) -> Extract (r, Some {e with eparents=Option.map t e.eparents})
  | Split (Some sp) -> Split (Some { sp with yields = t sp.yields })
  | PrepState (state, PLogical x) -> PrepState (state, PLogical (f x))
  | Frame tg -> Frame (t tg)
  | CondFrame (l, tg) -> CondFrame (l, t tg)
  | MeasLogical (x, bd) -> MeasLogical (f x, bd)
  | CondMerge (l, t1, t2) -> CondMerge (l, t t1, t t2)
  | PpmRot r -> PpmRot {r with raxis=t r.raxis}
  | Surgery s -> Surgery {s with products=List.map t s.products;
      pfam=Option.map (fun (v,lo,hi,p) -> v,lo,hi,t p) s.pfam}
  | SplitSurgery (ps,pfam,w,b) -> SplitSurgery (List.map t ps,
      Option.map (fun (v,lo,hi,p) -> v,lo,hi,t p) pfam,w,b)
  | CatMeasure c -> CatMeasure {c with cmproducts=List.map t c.cmproducts}
  | CliffordFrame c -> CliffordFrame {c with cfaxis=t c.cfaxis}
  | x -> x

let rec shift_syn (base : idx) (above : int) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  (* A GUARD'S SELECTOR IS A BAND NOW, SO IT MOVES WITH THE BAND IT NAMES.  [owner, 2026-09-04]
     MISSED HERE, A GUARD READS BITS NOBODY WROTE — the exact defect this pair of walks was
       already fixed for once: the measurement's band shifted per trip and the guard's did not, so
       `check_bits` reported `c[9396] READ UNWRITTEN` inside a loop whose writer was two lines up.
     ONLY ITS OWN REGISTER.  A `CRec` selector moves with the `c` base and a `CSyn` one with the
       syndrome base; `SelSeam` names bits R2 owns and moves with neither. *)
  let selm (want : creg) (l : csel list) : csel list =
    List.map
      (function
        (* `d > above` — the same test `shift_lanc` applies to a factor, and the same reason. *)
        | SelBits (r, bd, d) when r = want && d > above -> SelBits (r, b bd, d)
        | SelNot (SelBits (r, bd, d)) when r = want && d > above -> SelNot (SelBits (r, b bd, d))
        | x -> x)
      l
  in
  let st : stmt -> stmt = function
    | CondFrame (l, tg) -> CondFrame (selm CSyn l, tg)
    | CondMerge (l, tt, te) -> CondMerge (selm CSyn l, tt, te)
    | Extract (r, Some si) -> Extract (r, Some { si with edst = b si.edst })
    | ExtractSurgery (w, r, checks, syn) -> ExtractSurgery (w, r, checks, b syn)
    (* A `c`-REGISTER DECODE WAS SHIFTED TWICE.  This arm matched EVERY decode
       — `Some (rg, bd)` for any register — and `shift_rec` matches the `CRec`
       ones too, so a logical readout's decode moved by the syndrome base AND the
       `c` base: `measure X[…] -> c[i*9, i*9+3)` followed by
       `decode rounds=3 c[i*9 + i*144, …)`, reading bits nobody wrote, in every
       gadget of every artifact (the `nparH` body of Shor shows all three).
       The syndrome base has no business in the `c` index space — this walk
       moves the syndrome register ONLY, exactly as the note below says of
       `MeasLogical`. *)
    | Decode (r, Some (CSyn, bd)) -> Decode (r, Some (CSyn, b bd))
    | StoreSrc (r, i, s) -> StoreSrc (r, i, List.hd (selm CSyn [ s ]))
    (* A MEASUREMENT RECORD SHIFTS TOO, AND FORGETTING IT COST A COLLISION
       THE SAME DAY.  `MeasLogical` was added and this walk was not updated, so
       every gadget's outcome bit stayed at its zero-relative offset: two
       gadgets called at different bases both wrote bit 48.  The SSA checker
       caught it — which is the whole reason it grounds the program instead of
       trusting the by-construction argument. *)
    (* `shift_syn` MOVES THE SYNDROME REGISTER ONLY.  A logical measurement's
       outcome lives in `c`, a DIFFERENT index space with its own base — see
       `shift_c`.  Shifting it here would move it by the wrong base. *)
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (map_factor_sels (selm CSyn) (st x))
  | Seq (a, c) -> Seq (shift_syn base above a, shift_syn base above c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_syn base above body)
  (* A GUARD IS A SCOPE, NOT A STATEMENT: its SELECTOR moves with the register
     the guard reads, exactly as `CondFrame`'s does, and its body is shifted like
     any other block. *)
  | Guard (sel, body) -> Guard (selm CSyn sel, shift_syn base above body)
  (* A CALL'S BASE ARGUMENT MUST SHIFT TOO, AND FORGETTING IT IS INVISIBLE.
     The last two arguments of every emitted call are `#ab, #cb` — the bases the
     callee's own bands are written relative to.  Returning the call unchanged
     left `gidneyInterior(i, 0, 0)` on EVERY trip of its loop: the gadget was
     correctly parameterised, the loop correctly advanced its cursor, and the two
     never met.  The text parses, the widths are right, and every trip decodes
     the same bits. *)
  (* THE REGISTER ARGUMENT IS APPENDED LAST, so every from-the-end index moved by one.
     The reader partitions a gadget's formals into index formals and register declarations and
     rebuilds the binding order as `indexFormals ++ registerBases` - so wherever the DECLARATION
     sits in the signature, the CALL must pass the register LAST.  The convention is therefore
     `..., rv_ancbase, rv_synbase, rv_recbase, <register>`. *)
  (* THE CONVENTION, with two ancilla registers and two register arguments:
       …, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase,
          <LogicData>, <LogicalAncilla>
     counted from the END: 0 LogicalAncilla, 1 LogicData, 2 rec, 3 syn, 4 lanc, 5 anc. *)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 3 args (fun e -> Add (base, e)))

(** Add [base] to every PHYSICAL ancilla band — corridors and the merge chain.
    Two registers, two shifts: a logical-ancilla band must NOT move with a
      corridor, or a gadget's T-port lands wherever its routing happens to. *)
let rec shift_anc (base : idx) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  let st : stmt -> stmt = function
    | Alloc (APhys, bd) -> Alloc (APhys, b bd)
    | PrepPlus bd -> PrepPlus (b bd)
    | Surgery s -> Surgery {s with sanc=b s.sanc}
    | CatMeasure c -> CatMeasure {c with cmanc=b c.cmanc}
    | ExtractSurgery (w, r, checks, syn) -> ExtractSurgery (w, r, b checks, syn)
    | PpmRot r -> PpmRot { r with ranc = b r.ranc }
    | MergeOp (t, Some m) ->
        MergeOp (t, Some { m with manc = b m.manc; mcheck_anc = b m.mcheck_anc })
    | MergeBatch (t, Some m) ->
        MergeBatch (t, Some { m with manc = b m.manc; mcheck_anc = b m.mcheck_anc })
    | Extract (r, Some si) ->
        Extract (r, Some { si with eanc = Option.map b si.eanc })
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (st x)
  | Seq (a, c) -> Seq (shift_anc base a, shift_anc base c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_anc base body)
  | Guard (sel, body) -> Guard (sel, shift_anc base body)
  (* Positional convention: `..., #ab, #cb, #cr` — ancilla base is third from
     the end, syndrome second, `c` last. *)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 5 args (fun e -> Add (base, e)))

(** Add [base] to every LOGICAL ancilla band — encoded ancilla blocks and the magic
    destination that names one — AND to every `LogicalAncilla` factor whose patch
    was bound deeper than [above], i.e. inside the body being shifted.

    THE FACTORS WERE NOT SHIFTED, AND THE `.qec` CONTRADICTED ITSELF: inside a
      loop the `alloc` said `LogicalAncilla[i*3, i*3 + 1)` and the merge three lines
      later said `LogicalAncilla[0]`, on every trip.  See `lfactor.bound_depth` for
      what that did one layer down.  A patch bound OUTSIDE the loop (depth <=
      [above]) is not the body's to move: its `alloc` was not shifted, so its uses
      must not be either. *)
let rec shift_lanc (base : idx) (above : int) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  let f (x : lfactor) : lfactor =
    if is_lanc x.lfam && x.bound_depth > above then
      { x with patch = Add (base, x.patch) }
    else x
  in
  let t (xs : ltarget) : ltarget = List.map f xs in
  let st : stmt -> stmt = function
    | Alloc (ALogical, bd) -> Alloc (ALogical, b bd)
    | Alloc (ALogicalOf code, bd) -> Alloc (ALogicalOf code, b bd)
    (* [!!] IT MOVES WITH ITS OWN alloc, OR THE PAIR COMES APART.  A prepare that
       stayed put while the alloc shifted named a block nothing had brought
       online, and R2 refused the whole unit by name - which is the right failure
       and the wrong cause. *)
    | PrepState (sp, PFresh bd) -> PrepState (sp, PFresh (b bd))
    | PrepState (sp, PFreshOf (code, bd)) -> PrepState (sp, PFreshOf (code, b bd))
    | PrepState (sp, PLogical x) -> PrepState (sp, PLogical (f x))
    | Magic (k, c, Some bd) -> Magic (k, c, Some (b bd))
    | MergeOp (tg, m) ->
        MergeOp (t tg, Option.map (fun m ->
          { m with mfan = Option.map (fun fn -> { fn with ffactor = f fn.ffactor }) m.mfan }) m)
    | Extract (r, Some si) ->
        (* a direct extraction of an encoded ancilla block names it twice, in its address and as
           its one parent: the address follows the parent *)
        let parents = Option.map t si.eparents in
        let eblk = match parents with
          | Some [ p ] when is_lanc si.eblk.fam && String.equal p.lfam si.eblk.fam -> { si.eblk with blk = p.patch }
          | _ -> si.eblk in
        Extract (r, Some { si with eparents = parents; eblk })
    | Surgery s ->
        (* A slot has no separate depth tag: recover it from the exact original
           product factors bound to that slot, before moving either side. *)
        let originals=List.concat s.products @
          (match s.pfam with None->[]|Some(_,_,_,xs)->xs) in
        let block (fam,patch) =
          if fam<>areg_pretty ALogical then fam,patch else
          let depths=List.filter_map(fun (x:lfactor) ->
            if x.lfam=fam && fold x.patch=fold patch then Some x.bound_depth else None) originals
            |> List.sort_uniq compare in
          match depths with
          | [depth] -> fam,(if depth>above then Add(base,patch) else patch)
          | _ -> invalid_arg "shift_lanc: surgery slot has no unambiguous product binding depth" in
        let bfam=match s.bfam with
          | Some(_,_,_,fam,_) when fam=areg_pretty ALogical ->
              invalid_arg "shift_lanc: logical-ancilla block family has no binding depth"
          | bfam -> bfam in
        Surgery {s with products=List.map t s.products;blocks=List.map block s.blocks;bfam;
          pfam=Option.map(fun(v,lo,hi,xs)->v,lo,hi,t xs)s.pfam}
    | SplitSurgery (ps,pfam,w,rd) ->
        SplitSurgery(List.map t ps,Option.map(fun(v,lo,hi,xs)->v,lo,hi,t xs)pfam,w,rd)
    | CatMeasure c ->
        (* a block moves as the factors bound to it do (the rule of a surgery slot, above) *)
        let block (fam,patch) =
          if fam<>areg_pretty ALogical then fam,patch else
          let depths=List.filter_map(fun (x:lfactor) ->
            if x.lfam=fam && fold x.patch=fold patch then Some x.bound_depth else None) (List.concat c.cmproducts)
            |> List.sort_uniq compare in
          match depths with
          | [depth] -> fam,(if depth>above then Add(base,patch) else patch)
          | _ -> invalid_arg "shift_lanc: a catmeasure block has no unambiguous product binding depth" in
        CatMeasure {c with cmproducts=List.map t c.cmproducts;cmblocks=List.map block c.cmblocks}
    | CliffordFrame c -> CliffordFrame {c with cfaxis=t c.cfaxis}
    | CondMerge (l, t1, t2) -> CondMerge (l, t t1, t t2)
    | MergeBatch (ts, m) -> MergeBatch (List.map t ts, m)
    | Split (Some s) -> Split (Some { s with yields = t s.yields })
    | Frame tg -> Frame (t tg)
    | CondFrame (l, tg) -> CondFrame (l, t tg)
    | MeasLogical (x, bd) -> MeasLogical (f x, bd)
    | PpmRot r -> PpmRot { r with raxis = t r.raxis }
    | Transversal x -> Transversal { x with tblocks = t x.tblocks }
    | TransversalFan x -> TransversalFan { x with ucover = f x.ucover; ufan = { x.ufan with ffactor = f x.ufan.ffactor } }
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (st x)
  | Seq (a, c) -> Seq (shift_lanc base above a, shift_lanc base above c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_lanc base above body)
  | Guard (sel, body) -> Guard (sel, shift_lanc base above body)
  (* one further from the end than the physical base: the convention is
     `…, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, <registers>` *)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 4 args (fun e -> Add (base, e)))

(** THE TWO SYNTHETIC FORMALS every gadget gains.  Named with a leading `#` so
    no source line can write one: the `.qec` reader strips `#` to end of line, so
    these are unforgeable exactly as the loop binders are. *)
(** GENERATED NAMES CARRY NO SPECIAL CHARACTER.               [owner]

    THEY USED `#`, AND `#` IS THE COMMENT CHARACTER.  `QParamQEC/Parser.lean`
      :56 is `((l.splitOn "#").headD "").trim`, so every emitted line containing
      `#ab` was TRUNCATED ON READ:

          alloc ancilla[#ab,#ab + 5)   ->   alloc ancilla[

      The round-trip was broken for EVERY gadget, and the in-tree note I took the
      convention from says why it looked safe — "clean strips everything from `#`
      to end of line, so no source line can name one".  That makes the names
      unforgeable in SOURCE and unreadable in the ARTIFACT, which is the wrong
      half of the trade.

    UNFORGEABILITY IS NOW ENFORCED, NOT LEXICAL: the reserved prefix `rv_` is
      a perfectly ordinary identifier, and `Qppm_parse` REFUSES it in source. *)
let reserved_prefix : string = "rv_"

(* SPELLED OUT.  Owner: *"Please use ancilla directly, not anc!"* - and the rule is
   not only about registers: a formal named `rv_ancbase` is an abbreviation a reader
   has to expand, in a file whose whole purpose is being read. *)
let anc_base_formal : string = "rv_ancillabase"

(** The LOGICAL ancilla register's base — its own, because its index space is its
    own.  A gadget called twice needs disjoint encoded ancillas exactly as it needs
    disjoint corridors, and one base cannot separate both. *)
let lanc_base_formal : string = "rv_logicalancillabase"
let syn_base_formal : string = "rv_synbase"

(** THE `c` REGISTER'S BASE.                                     [owner 4]
    IT WAS MISSING, AND THE CHECKER CAUGHT IT THE MOMENT `c` BECAME ITS OWN
      REGISTER: `gidFirstRevPatched` and its callee `gidFirstRev` both wrote
      `c[0..2]`.  While syndrome and answers shared one register they shared one
      base and one cursor; splitting the registers without splitting the bases
      would have been a silent regression. *)
let rec_base_formal : string = "rv_recbase"

(** The SOURCE frame base (owner decision 2026-10-07, option A for S1 phase 2a): a gadget whose body (or a
    callee's) reads host-input selection bits (`mask=input`) gets this formal, right after its source
    formals; its cells are `rv_srcbase + k`, absolute, so nothing below the .qec relocates them. *)
let src_base_formal : string = "rv_srcbase"

(** **THE DATA REGISTER'S BASE — the view an enclosing `@ shift(e)` gives the
    callee.**                                                   [2026-09-04]

    IT WAS DROPPED AT EVERY CALL.  R1.17 applies `@ shift(e)` to the SOURCE's
      flat index through `ctx.wire_off`, and `of_factor` reads it — but the call
      constructor did not pass it, so a gadget invoked under a shift was compiled
      as if there were none.  `Gidney2025` calls `gidneyAddNoCarry` inside
      `@ shift(dlogBase):`; following its callees reaches `gidneyFirst` acting on
      `LogicData[2]` where the source says `dlogBase + 2`.  At the shipped
      `dlogBase = 1356` the emitted program touches block 2 and the source's
      block 1358 — two different qubits, no diagnostic anywhere.

    IT IS A FORMAL, NOT A REWRITE.  A gadget body is compiled ONCE with its data
      indices written `rv_database + k`; the caller supplies its own accumulated
      offset, so nested shifts COMPOSE by addition exactly as the three other
      bases do, and every existing grounded walk gets the absolute index for free
      because the formal is bound positionally like any other.

    FIRST IN THE SYNTHETIC BLOCK, so `shift_syn`/`shift_anc`/`shift_lanc`/
      `shift_rec` — which count from the END — keep their positions. *)
let data_base_formal : string = "rv_database"

(** Add [base] to every `c`-register band — logical-measurement outcomes and the
    decodes that read them. *)
let rec shift_rec (base : idx) (above : int) (p : prog) : prog =
  let b (x : band) : band = { lo = Add (base, x.lo); hi = Add (base, x.hi) } in
  (* A GUARD'S SELECTOR IS A BAND NOW, SO IT MOVES WITH THE BAND IT NAMES.  [owner, 2026-09-04]
     MISSED HERE, A GUARD READS BITS NOBODY WROTE — the exact defect this pair of walks was
       already fixed for once: the measurement's band shifted per trip and the guard's did not, so
       `check_bits` reported `c[9396] READ UNWRITTEN` inside a loop whose writer was two lines up.
     ONLY ITS OWN REGISTER.  A `CRec` selector moves with the `c` base and a `CSyn` one with the
       syndrome base; `SelSeam` names bits R2 owns and moves with neither. *)
  let selm (want : creg) (l : csel list) : csel list =
    List.map
      (function
        (* `d > above` — the same test `shift_lanc` applies to a factor, and the same reason. *)
        | SelBits (r, bd, d) when r = want && d > above -> SelBits (r, b bd, d)
        | SelNot (SelBits (r, bd, d)) when r = want && d > above -> SelNot (SelBits (r, b bd, d))
        | x -> x)
      l
  in
  let st : stmt -> stmt = function
    | PpmRot r -> PpmRot { r with rbits = b r.rbits }
    | MeasLogical (f, bd) -> MeasLogical (f, b bd)
    | Surgery s -> Surgery {s with sout=b s.sout}
    | CatMeasure c -> CatMeasure {c with cmout=b c.cmout}
    | SplitSurgery (ts, pfam, w, rd) -> SplitSurgery (ts, pfam, w, b rd)
    | ParityRec (v, n, m, s, bd) -> ParityRec (v, n, m, selm CRec s, b bd)
    | StoreSrc (r, i, s) -> StoreSrc (r, i, List.hd (selm CRec [ s ]))
    | MergeOp (t, Some m) ->
        let fan fn = { fn with frec = Option.map (fun e -> Add (base, e)) fn.frec } in
        MergeOp (t, Some { m with mout = b m.mout; mfan = Option.map fan m.mfan })
    | MergeBatch (t, Some m) -> MergeBatch (t, Some { m with mout = b m.mout })
    | Decode (r, Some (CRec, bd)) -> Decode (r, Some (CRec, b bd))
    | CondFrame (l, tg) -> CondFrame (selm CRec l, tg)
    | CondMerge (l, tt, te) -> CondMerge (selm CRec l, tt, te)
    | x -> x
  in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (map_factor_sels (selm CRec) (st x))
  | Seq (a, c) -> Seq (shift_rec base above a, shift_rec base above c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_rec base above body)
  | Guard (sel, body) -> Guard (selm CRec sel, shift_rec base above body)
  | Call (nm, args) -> Call (nm, shift_nth_from_end 2 args (fun e -> Add (base, e)))

(** Add [base] to every SOURCE-frame address the program names: a `mask=input` family's cell base, and the
    `rv_srcbase` argument of a call to a gadget that has one ([has_source]).  That argument stands right
    after the callee's source formals, so it is the 8th from the end (the seven frame roles follow it).
    Nothing else moves: source cells written or read by `source c[..]` statements keep their absolute
    addresses, as below the .qec. *)
let rec shift_src ~(has_source : string -> bool) (base : idx) (p : prog) : prog =
  let st : stmt -> stmt = function
    | MergeOp (t, Some ({ mfan = Some fn; _ } as m)) when fn.fsrc <> None ->
        MergeOp (t, Some { m with mfan = Some { fn with fsrc = Option.map (fun s -> Add (base, s)) fn.fsrc } })
    | x -> x in
  match p with
  | Skip -> Skip
  | Stmt x -> Stmt (st x)
  | Seq (a, c) -> Seq (shift_src ~has_source base a, shift_src ~has_source base c)
  | ForRange (v, lo, hi, body) -> ForRange (v, lo, hi, shift_src ~has_source base body)
  | Guard (sel, body) -> Guard (sel, shift_src ~has_source base body)
  | Call (nm, args) when has_source nm -> Call (nm, shift_nth_from_end 7 args (fun e -> Add (base, e)))
  | Call _ -> p

(** THE `.qec` DECLARATION TOTALS, COMPUTED FROM THE BODY.        [owner 0]

    `bits`   the highest classical bit written, +1 (extracts and logical reads)
    `anc`    ancilla tiles allocated
    `qubits` DISTINCT patches the body names

    A loop multiplies its body by its trip count, symbolically when the bounds
      are symbolic — `3*n` is the honest answer, and inventing a numeral for it
      would be the fabricated-figure defect these declarations exist to expose. *)
(** A CALL CONTRIBUTES ITS CALLEE'S TOTALS.  Without this a program made of
    calls declared `anc: 0, q: 1` — a number that is arithmetically the walk's
    own answer and useless as a review aid, which is the whole point of these
    declarations.

    BITS ARE ASSIGNED, NOT MAXED, and that is sound because the band cursor is
      MONOTONE: bands are handed out in increasing order, so the last write in
      program order is the highest.  A symbolic `max` is not available and
      guessing one would be worse than relying on the discipline that is
      actually enforced (the SSA checker). *)
(** A CONSERVATIVE UPPER BOUND ON TWO NON-NEGATIVE INDICES.

    `t_bits` was `bits := fold b.hi` — an ASSIGNMENT, so the declared total was
    whichever band happened to come LAST in the body.  `probe` declares
    `uses c: 3` and its body writes `syndrome[0,72)`: the header understated the
    gadget's classical footprint by a factor of 24, and a declaration that exists
    to bound indices bounded nothing.

    It is also a bound over BOTH registers at once.  `syndrome[]` and `c[]` are
      separate index spaces, so their union is an over-count — the safe
      direction for a bound, and the direction R2 needs: it seeds its own bit
      cursor above this number, and an under-count there puts an invented band
      on top of a declared one. *)
let max_idx (a : idx) (b : idx) : idx =
  match (fold a, fold b) with
  | Lit x, Lit y -> Lit (max x y)
  | a', b' when a' = b' -> a'
  (* Symbolic: no order to appeal to, and both are non-negative, so their SUM is
     an upper bound on their max.  Loose, never wrong, and never silently 0. *)
  | a', b' -> fold (Add (a', b'))

(** Recognize the names generated for R1.6 guards. An independently supplied QEC
    file can use these names too, so this is only a hint. [Loop_reservation]
    checks the actual trip bound before admitting the one-slot optimization. *)
let is_guard_binder (v : string) : bool =
  let pl = String.length reserved_prefix in
  String.length v > pl
  && String.sub v 0 pl = reserved_prefix
  && (v.[pl] = 'g' || v.[pl] = 'e')

(* THE TOTALS LEAKED EVERY LOOP BINDER AND EVERY CALLEE FORMAL.

   This walk carried two accumulators through the whole body and folded each
   band's `hi` into them VERBATIM.  Inside `for 0 <= i < n` a band is
   `syndrome[i*144, i*144+48)`, so the gadget header said `c: i*144 + 48 + …`
   — `i` is bound by nothing at the header.  A call `qubitSwap(…, r*27, …)`
   inside `for 0 <= r < n` put `c: r*27 + 504` on `revRegSwap`.  And a call
   contributed its callee's totals in the CALLEE'S formal names: `nparH`'s
   `ancilla: n*5 + …` was added to the caller's total as `n*…` when the call
   passed `m`.  The grounded checkers evaluate what the header says, and 25 of
   the 36 corpus artifacts stopped at the first unbound name — "parameter `i`
   has no witness value" — collecting nothing and reporting `0 bits written`.
   Adding `i`/`n`/`rv_d0` to a witness would have grounded the leak at an
   arbitrary number, which is a header that is wrong instead of one that is
   unreadable.

   THE TOTAL IS NOW WELL-SCOPED.  Each loop body is totalled on its own and the
     binder is CLOSED on exit — bits at the LAST trip `hi - 1` (every index R1
     emits inside a loop is `base + (v - lo)*W`, monotone in `v`, so the last trip
     is the bound), ancilla as `trips * width(hi - 1)` (the per-trip width can
     grow with the binder only through a triangular inner loop, and it is monotone
     there too).  A callee's totals are instantiated at the call's arguments —
     the same positional binding `Sys_ast.totals_env` and R2's `call_env` use.
   A GUARD LOOP IS ONE TRIP AT MOST.  R1.6 lowers `if p then x else y` as two
     loops bounded by the Iverson bracket of `p`, and multiplying by `hi - lo`
     there multiplied by the bracket — an expression over the ENCLOSING scope
     (`2^w`, `j`, the caller's `bits`), which is how `ancilla:` on
     `!ctl!condAdd` came to name `rv_d0`.  The branch bodies are lowered in the
     caller's own context (no shift, no binder in their bands), so `1` is the
     trip bound and `hi - 1` closes nothing. *)
let rec totals_env (gs : gadget list) (p : prog) : totals =
  let pat : (string, unit) Hashtbl.t = Hashtbl.create 32 in
  let seepatch (t : ltarget) =
    List.iter (fun f -> Hashtbl.replace pat (f.lfam ^ pp (fold f.patch)) ()) t
  in
  (* `go q` is the pair (bits bound, ancilla total) of `q`, both closed over
     every binder `q` introduces. *)
  let rec go (q : prog) : idx * idx =
    match q with
    | Skip -> (Lit 0, Lit 0)
    | Call (nm, args) -> (
        match List.find_opt (fun (g : gadget) -> String.equal g.gname nm) gs with
        | None -> (Lit 0, Lit 0)
        | Some g ->
            let t = g.gtotals in
            (* THE CALLEE'S FORMALS, BOUND TO THIS CALL'S ARGUMENTS.  `gformals`
               and `args` are positionally aligned; only scalar formals can occur
               in an arithmetic total, regardless of the number of typed families. *)
            let rec zip fs xs =
              match (fs, xs) with
              | FIdx f :: fs', x :: xs' -> (f, x) :: zip fs' xs'
              | _ :: fs', _ :: xs' -> zip fs' xs'
              | _ -> []
            in
            let cenv = zip g.gformals args in
            (* Resolve the scalar by formal name before erasing typed families.
               Their count can vary; a family identifier is never a record base. *)
            let bits =
              match List.assoc_opt rec_base_formal cenv with
              | Some cr -> fold (Add (cr, subst_idx cenv t.t_bits))
              | None -> fold (subst_idx cenv t.t_bits)
            in
            let anc = fold (subst_idx cenv t.t_anc) in
            for i = 0 to (match fold t.t_qubits with Lit k -> k | _ -> 0) - 1 do
              Hashtbl.replace pat (nm ^ "/" ^ string_of_int i) ()
            done;
            (bits, anc))
    | Seq (a, b) ->
        let b1, a1 = go a in
        let b2, a2 = go b in
        (max_idx b1 b2, fold (Add (a1, a2)))
    (* A GUARDED BLOCK IS DECLARED AS IF IT RUNS.  A declaration is a CEILING —
       the same ruling `Ite` gets one layer up — and a resource the machine may
       have to supply must be declared whether or not the outcome asks for it. *)
    | Guard (_, b) -> go b
    | ForRange (v, lo, hi, b) ->
        let bb, ab = go b in
        (* CLOSE AT THE DOMINATING TRIP, NOT BLINDLY AT THE LAST.  A per-trip
           total that SHRINKS with the binder (80_CainXu `qclaCarry`: `for s < lg`
           allocates `(n/2^s - 1)*5904` per trip) closed at `hi-1` declared the
           NARROWEST trip times the trip count — an `ancilla:` header smaller
           than the register the body writes.  `Gexpr.bound_over` closes at
           whichever endpoint dominates; `hi-1` stays the fallback for a total
           with no known direction, and a loop whose width had none was already
           refused by the loop rule (R1.3–R1.5, `slot_width`), so nothing reaches
           the fallback with a shrinking total. *)
        let last = fold (Sub (hi, Lit 1)) in
        let close (x : idx) : idx =
          match Gexpr.bound_over ~v ~lo ~hi x with
          | Some b -> b
          | None -> fold (subst_idx [ (v, last) ] x)
        in
        let trips = Loop_reservation.reserved
          (Loop_reservation.admit ~guard_candidate:(is_guard_binder v) ~lo ~hi) in
        (close bb, fold (Mul (trips, close ab)))
    | Stmt s -> (
        match s with
        | Extract (_, Some si) ->
            (si.edst.hi, (match si.eanc with None -> Lit 0
               | Some b -> fold (Sub (b.hi, b.lo))))
        | Surgery s ->
            List.iter seepatch (surgery_products ~products:s.products ~pfam:s.pfam);
            (s.sout.hi, Lit 0)
        | CatMeasure c ->
            List.iter seepatch c.cmproducts;
            (c.cmout.hi, Lit 0)
        | ExtractSurgery (_, _, _, syn) -> (syn.hi, Lit 0)
        | SplitSurgery (ps, pfam, _, rd) ->
            List.iter seepatch (surgery_products ~products:ps ~pfam);
            (rd.hi, Lit 0)
        | MeasLogical (f, b) ->
            Hashtbl.replace pat (f.lfam ^ pp (fold f.patch)) ();
            (b.hi, Lit 0)
        | PrepState (_, PLogical f) ->
            Hashtbl.replace pat (f.lfam ^ pp (fold f.patch)) ();
            (Lit 0, Lit 0)
        | ParityRec (_, _, _, _, b) -> (b.hi, Lit 0)
        (* ONLY THE PHYSICAL REGISTER IS COUNTED HERE.  The declaration field
           `ancilla:` bounds physical space; an encoded ancilla is a BLOCK and is
           declared by its typed register in the header, like `LogicData`. *)
        | Alloc (APhys, b) -> (Lit 0, fold (Sub (b.hi, b.lo)))
        | Alloc ((ALogical | ALogicalOf _), _) -> (Lit 0, Lit 0)
        | MergeOp (t, m) -> seepatch t;
            ((match m with Some m -> m.mout.hi | None -> Lit 0), Lit 0)
        | CondMerge (_, a, b) -> seepatch a; seepatch b; (Lit 0, Lit 0)
        | Split (Some st) -> seepatch st.yields; (Lit 0, Lit 0)
        | Frame t | CondFrame (_, t) | CliffordFrame { cfaxis = t; _ } -> seepatch t; (Lit 0, Lit 0)
        | PpmRot r -> seepatch r.raxis;
            (r.rbits.hi, fold (Sub (r.ranc.hi, r.ranc.lo)))
        | _ -> (Lit 0, Lit 0))
  in
  let bits, anc = go p in
  { t_bits = fold bits; t_anc = anc; t_qubits = Lit (Hashtbl.length pat) }

let totals_of (p : prog) : totals = totals_env [] p

(** A NEGATED SELECTOR ON PAULI FRAMES IS EXPANDED, NOT LOWERED.
    Pauli frame updates compose by XOR, and (1 xor n) multiplied out over the
    negated conjuncts is the XOR of the positive conjunctions over every subset
    of them: a frame conditioned on `[p; ¬n]` is the frame on `[p]` together
    with the frame on `[p; n]`.  A conditional frame, or a guard whose body is
    only frames, is rewritten that way, so no negated selector reaches a frame.
    Nothing else is rewritten: a negated guard around a measurement or a merge
    stays for its consumer to lower or refuse. *)
let is_negated = function SelNot _ -> true | _ -> false

let expand_negated_frames (p : prog) : prog =
  let rec frames_only = function
    | Skip | Stmt (Frame _ | CondFrame _) -> true
    | Seq (a, b) -> frames_only a && frames_only b
    | Guard (_, b) -> frames_only b
    | _ -> false in
  let subsets l = List.fold_right (fun x acc -> acc @ List.map (fun s -> x :: s) acc) l [ [] ] in
  let expand sels make =
    let pos, negs = List.partition (fun s -> not (is_negated s)) sels in
    let negs = List.map (function SelNot s -> s | s -> s) negs in
    seq_all (List.map (fun s -> make (pos @ s)) (subsets negs)) in
  (* Unchanged subtrees are returned as they are (physically), so a program with
     no negated frame comes back as the same value. *)
  let rec go p = match p with
    | Stmt (CondFrame (sels, t)) when List.exists is_negated sels ->
        expand sels (fun l -> if l = [] then Stmt (Frame t) else Stmt (CondFrame (l, t)))
    | Guard (sels, body) when List.exists is_negated sels && frames_only body ->
        let body = go body in
        expand sels (fun l -> if l = [] then body else Guard (l, body))
    | Guard (sels, body) -> let b = go body in if b == body then p else Guard (sels, b)
    | Seq (a, b) -> let a' = go a and b' = go b in if a' == a && b' == b then p else Seq (a', b')
    | ForRange (v, lo, hi, b) -> let b' = go b in if b' == b then p else ForRange (v, lo, hi, b')
    | Skip | Stmt _ | Call _ -> p in
  go p

let expand_negated_frames_file (f : qec_file) : qec_file =
  { f with body = expand_negated_frames f.body;
           gadgets = List.map (fun g -> { g with gbody = expand_negated_frames g.gbody }) f.gadgets }
