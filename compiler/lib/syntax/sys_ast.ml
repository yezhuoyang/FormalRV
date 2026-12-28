(* The .sysprog AST + printer.  Mirrors FormalRV/System/SysProg.lean.

   This is where lattice surgery and syndrome extraction become Clifford
     circuits.  An `extract ... rounds=r` is not an opcode down here: it is `r`
     rounds of the declared code's checks, each `alloc_ancilla`, (`H`), `route`,
     a CNOT ladder and a `measure`.

   The give-away that a listing was never lowered is `gate2q: 0`.
     That is checklist B8a, and `count_file`
     below is what makes it checkable. *)

open Gexpr

(* The printer's fold, and only the printer's.  `Gexpr.norm` collapses an
   `Add` spine's literals; it is not in `Gexpr.fold` because `Ppmc` prints
   through that one and `progc --check` is 20/22 byte-identical against the
   Lean emitter.  Value-preserving, so a number this changes is still the
   same number - only its spelling, hundreds of terms long, gets shorter. *)
let render_normalizer = ref None
let render_printer = ref None
let pp expression = match !render_printer with
  | Some show -> show expression | None -> Gexpr.pp expression
let fold_pr (e : idx) : idx =
  let normalize = Option.value ~default:norm !render_normalizer in
  normalize (fold e)

(** [idx_pred e] — `e - 1`, spent against the Add spine's literal when there is one.

    `Sub (e, Lit 1)` is arithmetically right and prints badly.  Every inclusive
      upper endpoint below is `base + len - 1`, and on a symbolic length that comes
      out as `syndrome[174:n*24 + 174 - 1]` — a trailing `- 1` on a spine that
      already carries a literal `174`, which `norm` cannot collect because the
      subtraction sits outside the spine.  Reaching into the spine keeps the endpoint
      in the same shape as every other index in the artifact: `n*24 + 173`.

    Value-preserving, and it falls back to the honest `e - 1` when the spine holds
      no literal to spend — `n*24 - 1` is then what the reader sees, which is exact.
    It never borrows past zero: a literal `0` is left alone, so `Sub` (monus) still
      governs the empty case rather than a negative literal appearing in a listing. *)
let idx_pred (e : idx) : idx =
  let rec go = function
    | Lit n when n >= 1 -> Some (Lit (n - 1))
    | Add (a, b) -> (
        match go b with
        | Some b' -> Some (Add (a, b'))
        | None -> ( match go a with Some a' -> Some (Add (a', b)) | None -> None))
    | _ -> None
  in
  let e = fold_pr e in
  match go e with Some r -> fold_pr r | None -> Sub (e, Lit 1)

(* One endpoint convention for physical sites and record bands. Natural subtraction
   needs the shifted empty lower endpoint to avoid inventing index zero. *)
let inclusive_endpoints base count =
  fold_pr (Add (base, Sub (Lit 1, count))), fold_pr (idx_pred (Add (base, count)))

(* §1.  Registers and sites. *)

(** Which register a site names.  Four, not one: `patch` is logical (a whole
    code block), `d`/`a` are physical data and ancilla qubits, `s` is a syndrome
    bit.  Conflating them is how a logical index gets used as a physical one. *)
(** The ancilla patch is a register of its own.  A `.qec` `alloc anc[lo,hi)`
    names an ancilla **patch** — a whole logical code block used as a merge seam
    or to hold a |Y+> — while a syndrome round's `a[...]` names a **physical**
    qubit inside one patch.  They are not the same object
    and they are not even the same unit. *)
(** Which basis a measurement is taken in. *)
type basis = BX | BZ

let basis_pretty = function BX -> "X" | BZ -> "Z"

(** **Which Pauli acts on a site.**

    In the `.qppm`, `frame X q[1]`, the Pauli frame update has a clear Pauli type.  At the system
    layer it is as explicit: a `pauli_frame_update` states the exact string of Paulis it updates.

    The `.qec` carries the axis per factor —
      `frame on c[0] Z[LogicData[0][0]] X[LogicData[1][0]]` — and `rules2.ml`'s `patch_sites`
      returns the patch's qubits without `lkind`.  Without the axis on the site a frame update
      says which qubits and never which operator, and `Z ⊗ X` and `X ⊗ Z` print identically.
      Products that mix two axes occur in the corpus (474 of 7,293 `frame` statements at one
      count).

    The loss would be ambiguity, not falsity, and the distinction is worth keeping straight.  The
      all-ones Z string is a valid logical-Z representative for every code in `code.ml`'s registry
      (rotated surface d=3/5/7, Steane, LP2), so an axis-free line does not name a different
      operator — it names one that can be read as either.  What makes the axis load-bearing is
      that it cannot be recovered: `log_x` is column 0 and `log_z` is row 0 on the rotated patch
      (`code.ml`), two different qubit sets — while on Steane and LP2 `log_x = log_z` exactly, so
      even the support cannot tell them apart.

    On the site, not on the op, and the `.qec` is why: a frame is a product whose axis differs
      per factor, so an op-level field could not express `Z[a] X[b]` at all — the same argument
      that put the register on the site rather than on the instruction.
    `None` everywhere else.  A `CNOT`, a `route` or a `measure` operand has no axis of its own;
      a measurement's basis is one field of the instruction because it has exactly one. *)
type paxis = PaX | PaY | PaZ

let paxis_pretty = function PaX -> "X" | PaY -> "Y" | PaZ -> "Z"

(** Which distilled state a `request_magic` delivers.  The spelling is the `.qec`'s own —
    `1 magic |T> -> LogicalAncilla[6,7)` — so one name travels both layers. *)
let magic_state_pretty = function
  | 0 -> "|T>"
  | 1 -> "|CCZ>"
  | 2 -> "|AutoCCZ>"
  | 3 -> "|Y+>"
  (* Not silently `|T>`.  An unknown kind is a compiler that grew a constructor and did not
     grow this table, and printing the wrong state name is worse than printing an odd one. *)
  | k -> Printf.sprintf "|?%d>" k

type reg = RPatch | RData | RAnc | RAncPatch | RSurg | RSyn

let reg_pretty = function
  (* One name per register, spelled out, with no abbreviations: `ancilla` and
     `data` are what they are. *)
  (* One spelling, and therefore one index space.  Two names for one register is
     exactly what the naming rule forbids - but printing `RAnc` and `RAncPatch` the
     same from separate cursors would be worse than an abbreviation:
     `ancilla[7]` would mean a physical qubit in one line and a whole logical
     patch in another, and one index could be allocated as both.
     So there is one cursor (`rules2.ml`, the `Alloc` rule): a patch is a
       range of the one `ancilla` register - `request_ancilla count=5 ancilla[b]`
       means qubits `b .. b+4` - and nothing else can be handed those indices.  The
       tag survives only so a checker can still say which allocation was a patch. *)
  (* `RPatch` has no construction site.  A logical patch is emitted as the
     range of `data` qubits it is (`patch_sites`, rules2.ml), so the constructor
     appears only in this match; it prints as `data` so that a later
     use of it cannot put a fifth register name into an artifact. *)
  | RPatch | RData -> "data" | RAnc | RAncPatch -> "ancilla"
  (* The surgery ancilla is a **data** qubit the merge adds, not a syndrome
     ancilla.  It lives for the whole seam and is measured out at the split,
     whereas an `a[..]` is consumed every round.
     Under the syndrome ancillas' tag it would give a self-CNOT: the round
       loop's `shift_pa` would shift the surgery ancilla along with the syndrome
       ancillas, so `CNOT [a[i], a[i]]` — a gate that clears the wire — would be
       emitted into every round of every merge. *)
  (* The surgery ancilla is requested with `request_ancilla`, so it is an
     ancilla by the convention above; its index space is the same one. *)
  | RSurg -> "ancilla" | RSyn -> "syndrome"

(** A site may be a whole block, and three opcodes name one.

    `shi` is the last index of the run, inclusive, exactly as a `rec_band`'s `hi` is and as the
    printer's run-collapse means.  `None` is a single qubit.

    Without it a block is named by its first qubit only.  `request_magic factory=0
      ancilla[756]` delivers a distilled |T> onto a whole nine-qubit surface patch and would name
      one index of it; so would `release_ancilla count=9 ancilla[756]` and `request_ancilla
      count=9 ancilla[0]`.  If the count is 9, the ancilla is
      `ancilla[0:8]` — and a magic patch is the same claim with no count field to read it from.

    The extent is on the site, not a printer special case.  A range that `op_line` reconstructs
      from `count=` could never cover `request_magic`, whose
      width is the code's block size and appears in no field of the instruction — so the extent
      is in the site, where every consumer can see it rather than only the printer.

    Mirrors `FormalRV/System/SysProg.lean`'s `Site.hi`: the Lean reader
      parses `ancilla[a:b]` into an endpoint. *)
type site = { sreg : reg; sidx : idx; shi : idx option
            (** Meaningful for a frame operand and nothing else — see `paxis`. *)
            ; spauli : paxis option }

(* A reusable helper may retain the spelling of its local, already proved
   operands. Remove one explicit additive base before printing the local
   expression, then append the base outside that entire expression. Never move
   a base through natural subtraction. This changes no scheduling or ownership. *)
let local_index base expression =
  let rec remove = function
    | Var name when name=base -> Some (Lit 0)
    | Add(a,b) ->
        if mentions base a && not(mentions base b) then
          Option.map (fun rest -> Add(rest,b)) (remove a)
        else if mentions base b && not(mentions base a) then
          Option.map (fun rest -> Add(a,rest)) (remove b)
        else None
    | _ -> None in
  match remove expression with
  | Some value -> fold_pr value
  | None -> invalid_arg ("relative operand printer: missing or nonadditive base " ^ base)

let suffixed_index base local = "(" ^ pp (fold_pr local) ^ ") + " ^ base

let relative_quantum relative = function
  | RAnc | RAncPatch | RSurg -> Option.map fst relative
  | _ -> None

let index_pretty relative expression = match relative with
  | None -> pp (fold_pr expression)
  | Some base -> suffixed_index base (local_index base expression)

let site_pretty ?relative (s : site) : string =
  (* Axis then operand, the spelling both layers above already use: `frame X q[1]` in the
     `.qppm`, `Z[LogicData[0][0]]` in the `.qec`.  One space, never two — two spaces delimit the
     instruction's fields, so `Z  data[0]` would read as an opcode argument and an operand list. *)
  let ax = match s.spauli with None -> "" | Some p -> paxis_pretty p ^ " " in
  let show = index_pretty (relative_quantum relative s.sreg) in
  match s.shi with
  | None -> Printf.sprintf "%s%s[%s]" ax (reg_pretty s.sreg) (show s.sidx)
  | Some h ->
      Printf.sprintf "%s%s[%s:%s]" ax (reg_pretty s.sreg) (show s.sidx) (show h)

(** One qubit. *)
let site_at (r : reg) (i : idx) : site = { sreg = r; sidx = i; shi = None; spauli = None }

(** One qubit, and the Pauli acting on it. *)
let site_pauli (r : reg) (i : idx) (p : paxis) : site =
  { sreg = r; sidx = i; shi = None; spauli = Some p }

(** The block `base .. base + n - 1`.  A width of literally 1 is a single site, not a
    degenerate range: `ancilla[7]` and `ancilla[7:7]` would be two spellings of one qubit, and the
    corpus uses the first. *)
let site_block (r : reg) (base : idx) (n : idx) : site =
  match fold_pr n with
  | Lit 1 -> site_at r base
  | _ ->
      let lo,hi = inclusive_endpoints base n in
      { sreg = r; sidx = lo; shi = Some hi; spauli = None }

(** Which classical register a band lives in.

    Two registers, not one.  `syndrome[i]` holds what the decoder consumes;
      `c[i]` holds algorithm outcomes — a logical measurement's result, the
      thing the program was run to learn.  In one register a
      syndrome bit and an answer bit would share an index space and only the SSA
      cursor would keep them apart.  `c` also follows the upper layer: the `.qppm`
      writes `-> c[0]`. *)
(** Three tags, two registers.  `CSeam` prints as `syndrome` and is one:
    what separates it from `CSyn` is not where the bits live but who allocated
    them — R1 declares a `CSyn` band in the `.qec` text and shifts it per loop
    trip and per call site with its own cursors; R2 invents a `CSeam` band (a
    seam's own syndrome, an idle pass's) that appears in no `.qec` text and that
    R2 must therefore shift itself.

    The tag exists because the shifts must not compose.  Applying R2's per-trip
      shift to a band R1 had already shifted moves it twice; applying none to an
      invented band leaves every trip of a loop writing the same bits.  With one
      tag for both there is no rule that is right for both: a call
      inside a loop would have every trip's seam land on the first trip's.

    A checker must key on the printed name, not the tag: `CSeam` and `CSyn`
      are the same register in the artifact, and a checker that treats them as
      two cannot see a collision between them. *)
(* CScratch is R2-owned classical storage: it prints as c like authored CRec,
   but follows the invented-bit cursor and its loop/call relocation.
   CSrc is the source record register: one mutable cell per source record index,
   in source coordinates, so no loop or call relocates it and a store may
   overwrite a cell. It is classical memory, not a declared record register. *)
type creg = CSyn | CSeam | CRec | CScratch | CSrc of Qppm_ast.creg

let creg_pretty = function
  | CSyn | CSeam -> "syndrome" | CRec | CScratch -> "c"
  | CSrc r -> "source " ^ Qppm_ast.creg_pretty r

(** A run of classical measurement records, `base ..< base + len`.
    `len` is the bit count and it is symbolic, so one line covers `n` bits at
    any `n` and the listing's size does not depend on the register width. *)
type rec_band = { rreg : creg; rbase : idx; rlen : idx }

(** One meaning for `[a:b]` in the whole artifact: `a` is the low index and `b`
    is the high one, inclusive.

    Parametric indexing follows the convention that the smaller index is
    on the left side and the larger index on the right side.

    A band printed `base:LEN` would give the same three characters two meanings one field
      apart.  `site_list_pretty` collapses a run to `data[lo:hi]` — the second endpoint is
      the last index.  With `base:LEN`, `syndrome[168:6]` would be six bits
      starting at 168 and `data[168:6]` a descending run, and no rule
      in the artifact would say which reading applies where: a reader would have to know
      the field to know the grammar.

    The length is not lost, it is derived: `hi = base + len - 1`, so a band
      says exactly how many bits it holds, and `rlen` — which every checker, the
      decoder load and the resource line read — is the stored field.  Only the spelling
      differs.

    A one-bit band drops the colon entirely: a single bit is `syndrome[rv_s*2 + 168]`,
      which is also exactly how a single site prints.  Only a literal 1 collapses:
      a symbolic length that happens to be 1 at some parameter point is still a band,
      and printing it as a bare index would make the artifact's shape depend on a
      witness the file need not carry. *)
(* Inclusive natural endpoints need an explicit empty encoding at base zero:
   [base : base+len-1] otherwise invents bit zero when both base and len are zero.
   The added monus is zero for every nonempty band and one for every empty band.
   This preserves the key list for all parameter values, including symbolic zero.
   Numerical admission may still reject empty operands; printing must not invent one. *)
let band_endpoints (b : rec_band) : idx * idx =
  inclusive_endpoints b.rbase b.rlen

let band_pretty ?relative (b : rec_band) : string =
  let base = match relative,b.rreg with
    | Some(_,base),(CSyn | CSeam) -> Some base
    | _ -> None in
  let local = match base with
    | None -> b
    | Some base ->
        if mentions base b.rlen then invalid_arg "relative record count contains its base";
        {b with rbase=local_index base b.rbase} in
  let lo, hi = band_endpoints local in
  let show = match base with None -> pp | Some base -> suffixed_index base in
  match fold_pr b.rlen with
  | Lit 1 -> Printf.sprintf "%s[%s]" (creg_pretty b.rreg) (show lo)
  | _ ->
      Printf.sprintf "%s[%s:%s]" (creg_pretty b.rreg) (show lo) (show hi)

(* §2.  The fixed instruction set. *)

type opkind =
  | Gate1q of string                     (* H, S, X, Z, ... *)
  | Gate2q of string                     (* CNOT, CZ *)
  (** The basis is named, not numbered.  `basis=1` would require the reader to know
      a convention that appears nowhere in the artifact; `basis=X` does not. *)
  | Measure of basis
  | Route
  (** The magic state, and it is the **kind** — `0` is `|T>`, `1` is `|CCZ>`.

      It is printed `state=…`, not `factory=%d`: that label would be false.  A field named
        `factory` reads as a count or an index of factories.  The
        integer is not a factory: `rules2.ml`'s Magic arm computes it as
        `match k with MTState -> 0 | MCczState -> 1` and it is the only trace of which
        state the syscall delivers.  Everything downstream binds it as `_`.

      Named, not numbered — the same rule as `basis=X`
        three constructors up.  `state=|T>` is checkable by a reader; `factory=0` is not.
        The numeric code exists only inside this IR, where the table lives.

      And there is no `factory=` field: factories are a virtual resource.
        A factory index is a placement, and this layer places
        nothing: all qubits are virtual, `route` is deliberately
        mechanism-free, and an ancilla is drawn from an unbounded supply rather than assigned a
        cell.  A magic state is the same kind of draw.
      The supply is modelled where a supply belongs, as a count.
        `machine { factories: N }` states how many exist and `peakOf wMagic` counts how many are in
        flight at once; `machineFits` compares the two.  Both are index-blind (`wMagic` matches
        `.requestMagic _`), so a bank position would feed no reported number — it would be
        decoration that reads as a claim. *)
  | RequestMagic of int
  | DecodeSyndrome of idx
  | DecodeSyndromeInput of idx * idx
  (* `stream-decodes` (docs/design/STREAMED_DECODE.md): rounds, the bits, the window (ns) over
     which its rounds wrote them; the VM's streamed decode *)
  | DecodeSyndromeStreamed of idx * idx * idx
  | PauliFrameUpdate
  (* `software-frames`: an update of the controller's table, naming its targets and touching no qubit
     (docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md) *)
  | PauliFrameTable
  (* Record parity: write one record bit, the XOR over binder < count of
     (the AND of the bands' parities, AND the 0/1 mask).  A singleton list is
     the one-band form.  Bands and mask may mention the binder; the last field is
     the number of record bits actually read.  The op's `reads` is the hull of
     the family, used only for bounds. *)
  | ParityRecord of string * idx * idx * rec_band list * idx
  (** Idle syndrome extraction — `patches` logical qubits, `rounds` rounds,
      one line.

      Every live logical qubit is extracted and decoded continuously, not
        only where the `.qec` says `extract`.  A patch holding data between
        operations is still measured every round and still occupies a decoder
        lane — that is what keeping it alive means.  Without this the decoder
        demand of a listing is the count of its explicit decodes, which
        under-reports by the live-patch count: Grover holds ~76 patches live
        and would report `peak_decoders: 1`.

      It exists only at this layer, and that is the design (D-b).  At
        the `.qec` layer an `extract` is inserted deliberately, for a
        lattice-surgery seam, because that layer cannot express parallelism —
        idle extraction there would be an unschedulable claim about everything
        happening at once.  Here it is one instruction with a start time, and
        the parallelism lives in the schedule. *)
  | IdleExtract of idx * idx
  (** Syscall: hand the routing corridor back.
      It was emitted as nothing.  `Release -> Skip` meant every `route` in
        every listing was taken and never returned — the corridor count only
        ever went up, so a schedule could never find the machine's 4 routes
        exhausted and `peak_routes` was meaningless.  A syscall that is easy to
        forget is exactly the one to make a constructor. *)
  (** Request fresh physical ancillas in the tensor-product state |0>.
      This syscall includes reset and is charged `reset_ns`; there is no
      separate reset opcode. The returned sites are uncorrelated with existing
      data. Preparation circuits may therefore apply H for |+>, or a CSS
      encoder for an encoded state. A measurement's `consumes` field or an
      explicit ReleaseAncilla returns these physical resources to the pool. *)
  | RequestAncilla of idx
  (** The symmetric release.  Costs no qubit, no service and no magic — it exists so the
      VM and the prover learn when the ancillas stop being live.  `count` and the site
      together name the range, exactly as `RequestAncilla` does. *)
  | ReleaseAncilla of idx
  (** The parametric rotation at the system layer.
      Carries the angle and the resource computed from the code: how many magic
      states, how many extraction rounds each injection costs, and how many
      syndrome bits that produces.  The three numbers are `magic`, `rounds`
      and `bits` — not one aggregate — because a schedule needs the factory
      demand, the time and the decoder load separately. *)
  (** **`pneg` — without it, `+pi/8 P` and `-pi/8 P` are the same
      instruction.**
      The `.qec` distinguishes them (`ppmrot(-pi/2^e)` vs `ppmrot(pi/2^e)`).  Without
      the sign here, `Shor`'s `qftInv` would emit `-pi/8 Z0`, `-pi/8 Z1`
      and `+pi/8 Z0Z1` as three lines differing only in their start time.  A VM
      cannot recover which unitary to run from that, at any angle convention.
      The operands are not a field here.  They ride in the op's own `sites`,
        each carrying its axis in `site.spauli` — the same carrier
        `pauli_frame_update` uses — so the opcode is not widened. *)
  | PpmRotate of { pneg : bool; pexp : idx; pmagic : idx; prounds : idx; pbits : idx }
  (* A paper's premise (docs/design/PREMISE_LAYER.md): one operation priced by the machine file's
     `spec premise.NAME`, holding its sites, writing its records; never a figure of record alone *)
  | Premise of string

(* Scratch (FORMALRV_STREAM_DECODE=1): decoder jobs are streamed, see rules2. *)
let streamed_decodes () = Sys.getenv_opt "FORMALRV_STREAM_DECODE" = Some "1"
(* Scratch (FORMALRV_BACKGROUND=1): maintained blocks are a background service. *)
let background_maintenance () = Sys.getenv_opt "FORMALRV_BACKGROUND" = Some "1"

let opkind_pretty = function
  | Gate1q g -> g
  | Gate2q g -> g
  | Measure b -> Printf.sprintf "measure  basis=%s" (basis_pretty b)
  | Route -> "route"
  | RequestMagic k -> Printf.sprintf "request_magic  state=%s" (magic_state_pretty k)
  | DecodeSyndrome r -> Printf.sprintf "decode_syndrome  rounds=%s" (pp (fold_pr r))
  | DecodeSyndromeInput (r, input) -> Printf.sprintf
      "decode_syndrome  rounds=%s  input_ns=%s ns" (pp (fold_pr r)) (pp (fold_pr input))
  | DecodeSyndromeStreamed (r, bits, window) -> Printf.sprintf
      "decode_syndrome  rounds=%s  bits=%s  streamed  window_ns=%s ns" (pp (fold_pr r)) (pp (fold_pr bits)) (pp (fold_pr window))
  | PauliFrameUpdate -> "pauli_frame_update"
  | PauliFrameTable -> "pauli_frame_update  table"
  | ParityRecord (v, n, m, bd, bits) ->
      Printf.sprintf "parity  bits=%s  \xe2\x8a\x95 %s < %s . (%s \xe2\x88\xa7 %s)"
        (pp (fold_pr bits)) v (pp (fold_pr n))
        (String.concat " \xe2\x88\xa7 " (List.map band_pretty bd)) (pp (fold_pr m))
  | IdleExtract (p, r) ->
      Printf.sprintf "idle_extract  patches=%s  rounds=%s" (pp (fold_pr p)) (pp (fold_pr r))
  | RequestAncilla n -> Printf.sprintf "request_ancilla  count=%s" (pp (fold_pr n))
  | ReleaseAncilla n -> Printf.sprintf "release_ancilla  count=%s" (pp (fold_pr n))
  | PpmRotate r ->
      Printf.sprintf "ppm_rotate  angle=%spi/2^%s  magic=%s  rounds=%s  bits=%s"
        (if r.pneg then "-" else "")
        (pp (fold_pr r.pexp)) (pp (fold_pr r.pmagic)) (pp (fold_pr r.prounds))
        (pp (fold_pr r.pbits))
  | Premise n -> Printf.sprintf "premise  name=%s" n

(* A record parity's family band relocates with the op's `reads` and `writes`. *)
let map_parity_band f = function
  | ParityRecord (v, n, m, bd, bits) -> ParityRecord (v, n, m, List.map f bd, bits)
  | k -> k

(* Scratch (FORMALRV_STREAM_DECODE=1, docs/design/STREAMED_DECODE.md): the input of a streamed
   decode, derived by R2.  [swindow] ns: the span of the rounds that wrote the records it decodes,
   ending when it starts.  [sbits]: the syndrome volume of the decoded region. *)
type stream_input = { swindow : idx; sbits : idx }

type op =
  { kind : opkind
  ; at : idx                  (* start time, ns — the user's schedule *)
  ; sites : site list
  ; writes : rec_band list    (* record bands this op writes *)
  ; reads : rec_band list     (* record bands it reads (a decode's input) *)
  ; consumes : site list      (* sites destroyed — a measured ancilla *)
  (* **The workspace an instruction consumes while it runs.**  A T
     factory consumes many ancilla qubits; they are taken
     into account and explicitly expressed in the syntax.  `sites` is where the result
     lands; `work` is what the production burned to get there.  Printed as `with …`.
     Separate from `sites`, not folded into it: the two have different lifetimes.  The
     result outlives the instruction and the workspace does not, so a single list would make
     `peakLive` unable to tell a 9-qubit output from an 819-qubit distillery. *)
  ; work : site list
  (* Scratch (FORMALRV_STREAM_DECODE=1): a `DecodeSyndrome`'s streamed input, printed
     `bits=N  streamed  window_ns=W ns`.  A decode without one is printed non-streamed: a one-shot
     readout has nothing to stream, and an input R2 did not derive is never guessed. *)
  ; stream : stream_input option }

let mk ?(at = Lit 0) ?(sites = []) ?(writes = []) ?(reads = []) ?(consumes = [])
       ?(work = []) ?stream kind =
  { kind; at; sites; writes; reads; consumes; work; stream }

(* The qubits an operation holds: a table update names targets and holds none. *)
let held_sites (o : op) = match o.kind with PauliFrameTable -> [] | _ -> o.sites

(* Whether this decode is printed (and charged) as streamed: the flag and a derived input. *)
let streamed_op (o : op) = streamed_decodes () && o.stream <> None
let map_stream e (s : stream_input) = { swindow = e s.swindow; sbits = e s.sbits }

(* §3.  The program.  Five arms, as at the .qec layer. *)

type prog =
  | Skip
  | Op of op
  | Seq of prog * prog
  (* The per-trip period is part of the loop, not an annotation.
     `SysProg` in `FormalRV/System/SysProg.lean` states what it buys: it is what makes
     `QParamSpecSys.Schedule.body_fits_no_cross_trip_conflict` statable at all -
     without it a reader knows when each op inside one trip runs and nothing
     about whether trip r+1 may start before trip r has finished.  A printer
     that omits it retires that
     obligation in silence.  It is derived at all three construction sites and
     never declared:
       - `lower`'s rule    the sub-clock's advance over one trip;
       - the seam's round  the same, across the two check measurements;
       - the extract loop  the extraction gadget's own `gspan`, which is a pure
                           function of the code (`extraction_gadget`), so no table
                           of callee spans is needed at the call site.
     Do not supply a sentinel for a period you cannot derive: it would make
       the Lean cross-trip check pass on a number nobody computed, which is worse
       than the gap it hides. *)
  | ForRange of string * idx * idx * idx * prog
  | Call of string * idx list * idx      (* name, args, period *)
  (** **A runtime-guarded block — `when <record band>: <body>`.**

      The image of `QECProg.guard`, and it exists for the same reason: without it
      R2 has to emit a guarded correction unconditionally, which is a different
      program on exactly the outcomes where the guard does not fire.  `CondFrame`
      shows the listing can carry a runtime condition — it names the bits
      it consumes in `reads` — but a single instruction's `reads` cannot scope a
      block, and a T-injection's S-correction is five instructions.

      The bands are a conjunction, and their XOR-parity is each one's value —
        the same reading `pauli_frame_update`'s `reads` has. *)
  | Guard of rec_band list * prog
  (** `when ¬<record band>, ...: <body>` - the body runs when every band's parity is 0: the
      outcome-0 branch of a measurement.  Like `Guard`, the bands are
      read before the body and a resource bound reserves the body as if it runs. *)
  | GuardNot of rec_band list * prog
  (** A dispatch - `case <selector>:` with arms `n:` (docs/design/DECLARED_TRIP_CLOCKS.md).
      Exactly the arm whose literal equals the selector runs, or none.  The exact-order word
      walk of a synthesized rotation is what needs it: one item class per position. *)
  | Case of idx * (int * prog) list

let rec nodes : prog -> int = function
  | Skip -> 1
  | Op _ -> 1
  | Seq (a, b) -> 1 + nodes a + nodes b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> 1 + nodes b
  | Case (_, arms) -> List.fold_left (fun n (_, b) -> n + nodes b) 1 arms
  | Call _ -> 1

let rec has_call : prog -> bool = function
  | Skip | Op _ -> false
  | Seq (a, b) -> has_call a || has_call b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> has_call b
  | Case (_, arms) -> List.exists (fun (_, b) -> has_call b) arms
  | Call _ -> true

(** Listing tables: constants the compiler derived (certified word codes, per-item spans and
    their per-depth sums) and signs off with the listing.  The lowering registers them; the
    renderer prints the ones a listing reads as `table NAME = [n0, n1, ...]`. *)
let listing_tables : (string, int array) Hashtbl.t = Hashtbl.create 8
let register_table (name : string) (entries : int array) = Hashtbl.replace listing_tables name entries

(** Set-bit certificates (`table-cert`): `certificate T pop=P pos=Q base=B width=W` lines, printed after the
    listing tables when the listing reads P; the VM ties P and Q to the bounded table T. *)
let certificates : string list ref = ref []
let register_certificate (line : string) =
  if not (List.mem line !certificates) then certificates := !certificates @ [ line ]

(** FORMALRV_DECLARED_STEPS=1: a loop whose trip period varies is declared by its exact step
    (`step S ns`) and the clock after it is the sum of the steps, instead of the widest trip's
    pitch. *)
let declared_steps () = Sys.getenv_opt "FORMALRV_DECLARED_STEPS" = Some "1"

(* Does the period read a table or hold a sum?  Memoised: clocks are shared DAGs. *)
let clock_reads_table (per : idx) =
  let memo = Gexpr.IndexNodes.create 32 in
  let rec go e = match Gexpr.IndexNodes.find_opt memo e with
    | Some answer -> answer
    | None ->
        let answer = match e with
          | Arr _ | TableMax _ | Sum _ -> true
          | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> go a || go b
          | _ -> false in
        Gexpr.IndexNodes.add memo e answer; answer in
  go per

let rec clock_has_sum (per : idx) = match per with
  | Sum _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> clock_has_sum a || clock_has_sum b
  | _ -> false

(** `step` or `every`: a period that mentions the loop's own binder or sums a clock is a
    declared step; with declared steps on, so is one that reads a table. *)
let declared_step (v : string) (per : idx) =
  mentions v per || clock_has_sum per || (declared_steps () && clock_reads_table per)

let mk_seq a b = match (a, b) with Skip, x -> x | x, Skip -> x | x, y -> Seq (x, y)
let seq_all ps = List.fold_left mk_seq Skip ps

(* Compiler-owned timing evidence for an emitted loop's original body. This is
   transient metadata, never source syntax or a VM certificate. Keep it through
   address/time renaming so lifetime placement can reuse the lowering clock.
   Hand-built or parsed schedules have no entry and use completion analysis. *)
module LoopEnds = Ephemeron.K1.Make(struct
  type t = prog
  let equal a b = a == b
  let hash = function ForRange(v,lo,hi,per,_)->Hashtbl.hash(v,lo,hi,per) | _->0
end)
let loop_ends = LoopEnds.create 64
let known_loop_end p = match p with ForRange _->LoopEnds.find_opt loop_ends p | _->None
let note_loop_end p finish = LoopEnds.replace loop_ends p finish;p
(* A declared-step loop's start: its completion is the start plus the sum of its steps. *)
let loop_starts = LoopEnds.create 16
let known_loop_start p = match p with ForRange _->LoopEnds.find_opt loop_starts p | _->None
let note_loop_start p start = LoopEnds.replace loop_starts p start;p
let preserve_loop_end ?(map=Fun.id) source result =
  (match known_loop_start source with None->() | Some start->ignore (note_loop_start result (map start)));
  match known_loop_end source with None->result | Some finish->note_loop_end result (map finish)
let preserve_loop_start ?(map=Fun.id) source result =
  match known_loop_start source with None->result | Some start->note_loop_start result (map start)

(* Map numeric fields without changing names, registers, ownership or control.
   Callers introducing private variables must establish capture freedom first. *)
let map_indices e body =
  let site s = {s with sidx=e s.sidx;shi=Option.map e s.shi} in
  let band b = {b with rbase=e b.rbase;rlen=e b.rlen} in
  let kind = function
    | RequestAncilla n -> RequestAncilla(e n)
    | ReleaseAncilla n -> ReleaseAncilla(e n)
    | DecodeSyndrome n -> DecodeSyndrome(e n)
    | DecodeSyndromeInput(n,t) -> DecodeSyndromeInput(e n,e t)
    | DecodeSyndromeStreamed(n,b,w) -> DecodeSyndromeStreamed(e n,e b,e w)
    | IdleExtract(n,r) -> IdleExtract(e n,e r)
    | PpmRotate r -> PpmRotate {r with pexp=e r.pexp;pmagic=e r.pmagic;
        prounds=e r.prounds;pbits=e r.pbits}
    | ParityRecord (v,n,m,bd,bits) -> ParityRecord (v,e n,e m,List.map band bd,e bits)
    | k -> k in
  let rec walk = function
    | Skip -> Skip
    | Op o -> Op {o with kind=kind o.kind;at=e o.at;stream=Option.map (map_stream e) o.stream;
        sites=List.map site o.sites;work=List.map site o.work;
        consumes=List.map site o.consumes;
        reads=List.map band o.reads;writes=List.map band o.writes}
    | Seq(a,b) -> Seq(walk a,walk b)
    | ForRange(v,lo,hi,period,b) as original ->
        preserve_loop_end ~map:e original (ForRange(v,e lo,e hi,e period,walk b))
    | Guard(bs,b) -> Guard(List.map band bs,walk b)
    | GuardNot(bs,b) -> GuardNot(List.map band bs,walk b)
    | Case(sel,arms) -> Case(e sel,List.map (fun (k,b) -> k,walk b) arms)
    | Call(name,args,at) -> Call(name,List.map e args,e at) in
  walk body

(* R2-owned syndrome call frames have a distinct temporary identity while loop
   relocation runs. Erase that identity before scheduling/export: both call the
   very same extraction implementation and use its one local resource contract. *)
let has_prefix prefix s = String.length s>=String.length prefix &&
  String.sub s 0 (String.length prefix)=prefix

let canonical_extraction_call = function
  | "rv_maintenance_data" -> "surfaceRound"
  | "rv_maintenance_ancilla" -> "surfaceRoundLogicalAncilla"
  | name when has_prefix "rv_maintenance_data__" name ->
      "surfaceRound__" ^ String.sub name 21 (String.length name-21)
  | name when has_prefix "rv_maintenance_ancilla__" name ->
      "surfaceRoundLogicalAncilla__" ^ String.sub name 24 (String.length name-24)
  | name -> name

let extraction_role name =
  let name=canonical_extraction_call name in
  if name="surfaceRound" || has_prefix "surfaceRound__" name then Some RData
  else if name="surfaceRoundLogicalAncilla" || has_prefix "surfaceRoundLogicalAncilla__" name then Some RAncPatch
  (* Scratch FORMALRV_SHARED_ENCODER helper: same convention, block in `ancilla` at `dbase`. *)
  else if name="prepareYPlusEncoder" then Some RAncPatch
  else None

let rec erase_maintenance_calls = function
  | Call(name,args,time) -> Call(canonical_extraction_call name,args,time)
  | Seq(a,b) -> Seq(erase_maintenance_calls a,erase_maintenance_calls b)
  | ForRange(v,lo,hi,period,body) ->
      ForRange(v,lo,hi,period,erase_maintenance_calls body)
  | Guard(records,body) -> Guard(records,erase_maintenance_calls body)
  | GuardNot(records,body) -> GuardNot(records,erase_maintenance_calls body)
  | Case(sel,arms) -> Case(sel,List.map (fun (k,b) -> k,erase_maintenance_calls b) arms)
  | p -> p

(** What a declaration must state.
    The totals a reviewer needs to check SSA bounds and resource claims without
    reading the body: how many classical bits, ancilla qubits and data qubits
    this gadget uses.  Computed from the body, never asserted — a declared
    total that the body can contradict is worse than none. *)
(* The declaration is a bound, in the `.prog` bracket form.

   The form is the `.prog` file's: `program
   groverProgram[q: rec + n, c: n]`.  In a `.prog` file, a program or gadget states the total
   qubit number and total classical bits number at declaration.  At system level a unit
   also declares the total number of data qubits, the total number of ancilla
   qubits and the total number of classical bits (two classical registers) in
   the same format.  This makes every access checkable against the index
   bound, and enforces the SSA rule.

     (a) The shape.  `.prog` puts a bracket before the formals: `gadget f[q: E, c: E](x):`.
         A suffix — `gadget f(x) uses c: 8, anc: 8, q: 9:` — breaks every reader that
         looks at the end of a header
         line, and the `.qec` gadget production silently swallows it into its
         formal list.

     (b) The meaning.  A count, computed by walking the body, cannot
         disagree with the body, and leaves nothing to check.  A declaration is a
         bound: `anc: 8` says every `ancilla[i]` in this unit has `i < 8`.  That is a
         claim an access can violate, which is the whole point, and under SSA — where
         nothing is reused — a unit that stays inside a bound of `N` and never repeats
         an index is a unit using exactly `N` distinct virtual qubits.  One number
         carries both obligations.

   Four registers, and why not six.  The system layer has six site registers, but
     `patch` and `data` are both data — the reusable resource — and `ancpatch` and
     `ancilla` are both VM-provided.  A bound over the union of two index spaces is a
     valid bound for each, and a generous bound is allowed; four fields
     cost only tightness. *)
type totals = { t_data : idx; t_anc : idx; t_c : idx; t_syn : idx }

(** The bracket, exactly as `.prog` writes it. *)
let totals_pretty (t : totals) : string =
  Printf.sprintf "[data: %s, ancilla: %s, c: %s, syndrome: %s]" (pp (fold_pr t.t_data))
    (pp (fold_pr t.t_anc)) (pp (fold_pr t.t_c)) (pp (fold_pr t.t_syn))

type gadget =
  { gname : string; gformals : string list; gspan : idx; gbody : prog
  ; gtotals : totals }

type sys_file =
  { (* The machine parameters, as the `#` header lines.
       They are not decoration: `QParamSys/Parser.lean`'s `SysHeader` parses them,
       and `QParamSpecSys` cannot state a factory-supply or backlog invariant without them.
       Every `#guard` in `Examples/SystemDemos/Proof.lean` that reads `.header.d`, `.react`,
       `.factories` or `.holds` fails against a listing without them.
       Carried as text, not as a record, because the machine model lives in `Rules2` and
         this module is below it.  `Rules2.compile` derives the lines from the code and the
         machine it was given, so nothing here is a transcription. *)
    mhdr : string list
    (* The authored machine block, `machine { … }`.  The compiler does not invent it:
       it is carried from the source's own `machine` declaration, the same
       way `code` and `witness` are, so a regeneration cannot silently drop it.  Empty
       unless the source declares one: a machine nobody authored must not appear. *)
  ; mblock : string list
    (* The authored obligation block, `spec { … }` — the bounds this listing
       claims, carried verbatim from the source's own `spec { … }` declaration the
       same way `mblock` carries the machine.  It is never computed here, and
       that is the whole point: `#sys_resource` checks the listing against these
       numbers, so a compiler that derived them would be checking the schedule
       against itself.  Empty unless the source declares one: an obligation
       nobody authored must not appear. *)
  ; sblock : string list
  ; params : string list
  ; witness : (string * int) list
  ; gadgets : gadget list
  ; body : prog
  ; ftotals : totals }

(* Where each declaration block of a listing with derived contracts is printed (the staged
   compiler's `derive-contracts`).  With a layout, `mblock` and `sblock` are not printed where
   they stand by default; the same blocks are printed in this order instead:

     machine input (the machine line and the machine's own specs)   first, before the census line
     census `resource` line, `params`, tables, `witness`             as always
     `before`                                                         specs that belong to no gadget
     per gadget: its spec (when it has one), then the gadget          a spec stands beside its body
     `program_spec`, then `program[`

   so that a stage folder holds one member for the machine input and `<g>.spec` beside `<g>`.
   Readers find every block by its keyword, in any order. *)
type spec_layout =
  { machine_input : string list
  ; before : string list
  ; gadget_spec : (string * string) list
  ; program_spec : string list }

(* §4.  Printing. *)

let indent n = String.make (2 * n) ' '

(** No wrapper brackets.  `[` and `]` mean indexing and nothing else, so
    `H a[abase]` rather than `H [a[abase]]`: the second form has two bracket
    meanings one character apart, and a reader has to know which is which. *)
(* Run-length shorthand for an operand list.

   A maximal run of consecutive indices in one register collapses to `reg[lo:hi]`,
   inclusive at both ends.  `data[dbase], data[dbase + 1], data[dbase + 2]` becomes
   `data[dbase:dbase + 2]`.

   Runs, not spans, and an example shows why.  The line

       route ancilla[1], data[dbase], data[dbase + 1], data[dbase + 3], data[dbase + 4]

   has support {0,1,3,4} - qubit 2 is absent, because that check's support is
   `X[0]X[1]X[3]X[4]`.  Collapsing it to `data[dbase: dbase + 4]` would put qubit 2
   into a stabiliser that does not contain it, which is a different operator.  So
   this collapses `{0,1}` and `{3,4}` separately and leaves the gap visible.

   The run is detected symbolically: two indices are consecutive when their folded
     forms differ by exactly the literal 1, so `dbase + 3` and `dbase + 4` join even
     though neither is a number. *)
let idx_succ (a : idx) (b : idx) : bool =
  (* `b = a + 1`, after folding.  Compares the shapes, since neither need be a
     literal: `(x + 3) + 1` folds to `x + 4`, which is `b` syntactically. *)
  fold (Add (a, Lit 1)) = fold b

let site_list_pretty ?relative (sts : site list) : string =
  let rec runs acc cur = function
    | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
    | st :: rest -> (
        match cur with
        (* A site that is already a block never joins a run.  Merging `ancilla[9:80]` with a
           neighbouring `ancilla[81]` would print `ancilla[9:81]` and silently widen the claim;
           the run-collapse exists to shorten a list of single qubits. *)
        (* And never across two different Paulis.  `Z data[0..8]` beside `X data[9..17]` is a
           mixed product — the corpus has them — and merging the runs would print
           `data[0:17]`, which names no axis at all and so can express neither factor.  Same axis
           on adjacent patches does
           merge, and that is exact: `Z[a] Z[b]` on adjacent blocks is `Z data[a..b]`. *)
        | (prev : site) :: _
          when prev.sreg = st.sreg && prev.shi = None && st.shi = None
               && prev.spauli = st.spauli
               && idx_succ prev.sidx st.sidx ->
            runs acc (st :: cur) rest
        | [] -> runs acc [ st ] rest
        | _ -> runs (List.rev cur :: acc) [ st ] rest)
  in
  let show (run : site list) : string =
    match run with
    | [] -> ""
    | [ st ] -> site_pretty ?relative st
    | st :: _ ->
        let last = List.nth run (List.length run - 1) in
        let ax = match st.spauli with None -> "" | Some p -> paxis_pretty p ^ " " in
        let show = index_pretty (relative_quantum relative st.sreg) in
        Printf.sprintf "%s%s[%s:%s]" ax (reg_pretty st.sreg) (show st.sidx) (show last.sidx)
  in
  String.concat ", " (List.map show (runs [] [] sts))

let op_line ?relative (o : op) : string =
  let b = Buffer.create 96 in
  Buffer.add_string b (Printf.sprintf "@%s ns " (pp (fold_pr o.at)));
  (* The arrow always points right, so a read's source goes on the left - before the
     instruction it feeds.  Writing `decode_syndrome rounds=3 c[0:3] ->` would leave
     the arrow pointing at nothing; `c[0:3] -> decode_syndrome rounds=3` is the
     reading that makes left is the source, right is the destination true of every
     line in the listing - a measurement's `data[0] -> c[0:1]` and a decoder's
     alike. *)
  if o.reads <> [] then
    Buffer.add_string b
      (" " ^ String.concat ", " (List.map (band_pretty ?relative) o.reads) ^ " ->");
  (* **An instruction that burns a workspace puts its result on the left.**
       `@194625 ns  ancilla[218:226] request_magic  state=|T> with ancilla[X:Y]`:
       `ancilla[X:Y]` is the ancilla qubits used in magic state cultivation or distillation,
        `ancilla[218:226]` is where the result is stored.
     The prefix position is only for an instruction with a `work` list, and that is what
       keeps the reading in `op_line`'s own note above true — left is the source, right is
       the destination — while still letting a distillation name two operand lists without
       either one being guessed from position alone.  No other instruction has it. *)
  if o.work <> [] && o.sites <> [] then
    Buffer.add_string b (" " ^ site_list_pretty ?relative o.sites);
  Buffer.add_string b (Printf.sprintf " %s" (opkind_pretty o.kind));
  (match o.kind, o.stream with
   | DecodeSyndrome _, Some s when streamed_decodes () ->
       Buffer.add_string b (Printf.sprintf "  bits=%s  streamed  window_ns=%s ns"
         (pp (fold_pr s.sbits)) (pp (fold_pr s.swindow)))
   | _ -> ());
  (* Scratch (FORMALRV_BACKGROUND=1): a logical block is maintained while allocated.
     R2 tags its allocation site with an axis (a site of a request carries none
     otherwise) and the release copies that site; the listing says `patch`. *)
  let o = match o.kind, o.sites with
    | (RequestAncilla _ | ReleaseAncilla _), [ ({ spauli = Some _; _ } as s) ] ->
        Buffer.add_string b "  patch";
        { o with sites = [ { s with spauli = None } ] }
    | _ -> o in
  (* `consumes` is not printed.  It would say nothing the operand list does not: a
     `measure` consumes what it measures, and every virtual resource is
     single-assignment, so nothing is ever handed back.  The internal `consumes`
     field stays - `check_requests` and `check_declared` count a consumed site as a
     use, and dropping that would let a listing measure a qubit it never requested. *)
  (* A request names every qubit it claims: `request_ancilla count=9` is written
     with `ancilla[0:8]`, not `ancilla[0]`.

     And it is not only a spelling.  `count=9 ancilla[0]` names one site, so the
       eight qubits `1..8` would appear in no operand list anywhere in the listing — the
       claim on them would live only inside the `count=` field.  `check_requests`
       expands the count, but
       the artifact must say it too, or a reader — and any checker that walks operands
       rather than opcodes — sees a one-qubit request followed by uses of eight qubits
       nothing asked for.

     The range is `base .. base + count - 1`, the same `[lo:hi]` reading as every
       other bracket pair on every other line (see `band_pretty`).  A `count=1`
       request prints the bare index, because that is the same range. *)
  (* The extent is on the site (`site_block`), so this prints it like any other operand
     list — see the note on `type site`. *)
  if o.sites <> [] && o.work = [] then
    Buffer.add_string b ("  " ^ site_list_pretty ?relative o.sites);
  (* The workspace, last, behind `with` — what the production consumed to make the result. *)
  if o.work <> [] then
    Buffer.add_string b ("  with " ^ site_list_pretty ?relative o.work);
  if o.writes <> [] then
    Buffer.add_string b ("  -> " ^ String.concat ", " (List.map (band_pretty ?relative) o.writes));
  Buffer.contents b

(* `record-cases` (Sysc_record_cases): a case whose selector is a fresh `rv_rcase<n>` and whose arms 1 and 0 are a
   guard and the negated guard on one band prints as `case record <band>:`, the VM's record case *)
let record_case ?relative (sel : idx) (arms : (int * prog) list) : string option =
  let rec first_guard = function
    | Guard (bs, _) | GuardNot (bs, _) -> Some bs
    | Seq (a, b) -> (match first_guard a with Some bs -> Some bs | None -> first_guard b)
    | _ -> None in
  match sel, arms with
  | Var v, [ (1, a); (0, b) ] when String.length v > 8 && String.sub v 0 8 = "rv_rcase" ->
      (match first_guard a, first_guard b with
       | Some ba, Some bb when ba = bb -> Some (String.concat ", " (List.map (band_pretty ?relative) ba))
       | _ -> None)
  | _ -> None

let rec prog_lines ?relative (ind : int) (p : prog) : string list =
  (* Explicit pending scopes preserve indentation and instruction order without
     repeatedly copying the prefix of a large, left-associated sequence. *)
  let rec walk pending result = match pending with
  | [] -> List.rev result
  | (ind,Skip)::rest -> walk rest ((indent ind ^ "skip")::result)
  | (ind,Op o)::rest -> walk rest ((indent ind ^ op_line ?relative o)::result)
  | (ind,Seq(a,b))::rest -> walk ((ind,a)::(ind,b)::rest) result
  | (ind,ForRange (v, lo, hi, per, b))::rest ->
      let line=indent ind
       ^ Printf.sprintf "for %s <= %s < %s %s %s ns:" (pp (fold_pr lo)) v (pp (fold_pr hi))
           (if declared_step v per then "step" else "every") (pp (fold_pr per)) in
      walk ((ind+1,b)::rest) (line::result)
  | (ind,Case (sel, arms))::rest ->
      let arm_lines = List.concat_map (fun (k, b) ->
        (indent (ind+1) ^ string_of_int k ^ ":") :: prog_lines ?relative (ind+2) b) arms in
      let head = match record_case ?relative sel arms with
        | Some bands -> "case record " ^ bands ^ ":"
        | None -> "case " ^ pp (fold_pr sel) ^ ":" in
      walk rest (List.rev_append arm_lines ((indent ind ^ head)::result))
  (* The guard is a block, in the `.qec`'s own spelling one layer up.  Its
     bands print exactly as a `pauli_frame_update`'s `reads` do, so a reader sees
     the same record in the same form whether it gates one op or five. *)
  | (ind,Guard (bs, b))::rest ->
      let line=indent ind ^ "when " ^ String.concat ", " (List.map (band_pretty ?relative) bs) ^ ":" in
      walk ((ind+1,b)::rest) (line::result)
  (* the outcome-0 branch: every band negated, with the `.qec`'s `¬` *)
  | (ind,GuardNot (bs, b))::rest ->
      let line=indent ind ^ "when " ^ String.concat ", " (List.map (fun x -> "\xc2\xac" ^ band_pretty ?relative x) bs) ^ ":" in
      walk ((ind+1,b)::rest) (line::result)
  (* One line, whatever the callee holds.  Flat, `primer` is of order 10^5
     lines; the extraction circuit is written once and every `extract` in the
     source is a single call. *)
  | (ind,Call (nm, args, at))::rest ->
      let shown_args = match relative with
        | None -> List.map (fun e -> pp (fold_pr e)) args
        | Some(qbase,sbase) ->
            (* a contact round (`contact-rounds`) also names its cat qubits, an ancilla base *)
            let bases = match extraction_role nm with
              | Some RAncPatch -> [Some qbase;Some qbase;Some sbase;Some qbase]
              | Some RData -> [None;Some qbase;Some sbase;Some qbase]
              | _ -> invalid_arg "relative operand printer: unsupported callee" in
            if List.length args<>3 && List.length args<>4 then invalid_arg "relative operand printer: call arity";
            let bases = List.filteri (fun i _ -> i < List.length args) bases in
            List.map2 index_pretty bases args in
      let line=indent ind
        (* The direction survives to the physical layer.  `uncompute g` is a
           `.prog` primitive, so every layer below it must say so rather than drop
           it: a listing that prints `call g(...)` for a backwards run is a listing
           of a different program. *)
        ^ Printf.sprintf "@%s ns  call %s" (pp (fold_pr at))
            (Qec_ast.call_pretty nm
               (String.concat ", " shown_args)) in
      walk rest (line::result)
  in walk [ind,p] []

(* §5.  The resource census — B8a's home. *)

type counts =
  { gate1q : int; gate2q : int; measures : int; allocs : int; routes : int
  ; decodes : int; magic : int; frames : int; idles : int; calls : int
  ; loops : int; nodes_ : int
  ; releases : int; frees : int; injects : int; rots : int; requests : int
  ; merge_reads : int; cond_frames : int
  (* Runtime-guarded blocks the listing keeps.  Its companion one layer up is
     `drops.cond_flattened` — the blocks that could not be kept — which is 0. *)
  ; guards : int }

let counts_zero =
  { gate1q = 0; gate2q = 0; measures = 0; allocs = 0; routes = 0; decodes = 0
  ; magic = 0; frames = 0; idles = 0; calls = 0; loops = 0; nodes_ = 0
  ; releases = 0; frees = 0; injects = 0; rots = 0; requests = 0
  ; merge_reads = 0; cond_frames = 0; guards = 0 }

let rec count (a : counts) (p : prog) : counts =
  let a = { a with nodes_ = a.nodes_ + 1 } in
  match p with
  | Skip -> a
  | Call _ -> { a with calls = a.calls + 1 }
  | Seq (x, y) -> count (count a x) y
  | ForRange (_, _, _, _, b) -> count { a with loops = a.loops + 1 } b
  | Guard (_, b) | GuardNot (_, b) -> count { a with guards = a.guards + 1 } b
  | Case (_, arms) -> List.fold_left (fun a (_, b) -> count a b) a arms
  | Op o -> (
      match o.kind with
      | Gate1q _ -> { a with gate1q = a.gate1q + 1 }
      | Gate2q _ -> { a with gate2q = a.gate2q + 1 }
      | Measure b ->
          (* An X-basis measurement of an ancilla that writes a band is a merge
             readout.  Counted separately so the "compiler-invented bits" note
             has a number behind it. *)
          let is_merge =
            b = BX && o.writes <> []
            && List.exists (fun (st : site) -> st.sreg = RAnc) o.sites
          in
          { a with measures = a.measures + 1
          ; merge_reads = a.merge_reads + (if is_merge then 1 else 0) }
      | Route -> { a with routes = a.routes + 1 }
      | DecodeSyndrome _ | DecodeSyndromeInput _ | DecodeSyndromeStreamed _ -> { a with decodes = a.decodes + 1 }
      | RequestMagic _ -> { a with magic = a.magic + 1 }
      | PauliFrameUpdate | PauliFrameTable ->
          (* A frame update that reads a record band is outcome-conditioned — the
             split fixup.  One that reads nothing is an unconditional frame
             commutation.  Counted apart so the split guard has a number. *)
          { a with frames = a.frames + 1
          ; cond_frames = a.cond_frames + (if o.reads <> [] then 1 else 0) }
      | IdleExtract _ -> { a with idles = a.idles + 1 }
      | RequestAncilla _ -> { a with requests = a.requests + 1; allocs = a.allocs + 1 }
      (* `releases` counts this. *)
      | ReleaseAncilla _ -> { a with releases = a.releases + 1 }
      | PpmRotate _ -> { a with rots = a.rots + 1 }
      | ParityRecord _ | Premise _ -> a)

(* Declared register extents bound every named address plus one, including reads,
   writes, operands and factory workspace. They are not simultaneous physical
   resource counts; the lifetime ledger establishes those separately. *)
(* Discharge one lexical loop with the shared interval analysis. The temporary
   binder keeps an endpoint's reference to an outer, equally named parameter
   distinct from the newly bound body variable. No witness or trip enumeration. *)
let loop_ceiling v lo hi expression =
  if not (mentions v expression) then expression else
  let rec fresh n =
    let name="rv_declaration_bound" ^ string_of_int n in
    if name=v || List.exists (mentions name) [lo;hi;expression] then fresh (n+1) else name in
  let binder=fresh 0 in
  let renamed=subst_idx [v,Var binder] expression in
  match bound_over ~v:binder ~lo ~hi renamed with
  | Some upper -> upper
  | None -> raise (Gexpr.Refused (Printf.sprintf
      "system declaration: cannot bound `%s` across loop `%s` in [%s,%s)"
      (pp expression) v (pp lo) (pp hi)))

let gadget_totals_for_export (g : gadget) : totals =
  let base name = if List.mem name g.gformals then Var name else Lit 0 in
  let pa = base "rv_pabase" and syn = base Qec_ast.syn_base_formal
  and recs = base Qec_ast.rec_base_formal in
  {g.gtotals with t_anc=fold(Add(pa,g.gtotals.t_anc));
    t_syn=fold(Add(syn,g.gtotals.t_syn));
    t_c=fold(Add(Qec_ast.max_idx syn recs,g.gtotals.t_c))}

(* Use the same public declaration as the emitted callee, with simultaneous
   argument substitution. Hidden frames have names, not guessed positions. *)
let call_totals (g : gadget) args =
  if List.length g.gformals <> List.length args then
    raise (Gexpr.Refused ("system declaration: wrong argument count for " ^ g.gname));
  if List.length (List.sort_uniq String.compare g.gformals) <> List.length g.gformals then
    raise (Gexpr.Refused ("system declaration: duplicate formals in " ^ g.gname));
  let bindings=List.combine g.gformals args in
  let apply e=fold(subst_idx bindings e) in
  let t=gadget_totals_for_export g in
  {t_data=apply t.t_data;t_anc=apply t.t_anc;t_c=apply t.t_c;t_syn=apply t.t_syn}

let rec totals_env (gs : gadget list) (p : prog) : totals =
  (* Each is a conservative register ceiling N, so every addressed index is below N.
     Symbolic joins and interval bounds need not produce the smallest such N. *)
  let dat = ref (Lit 0) and anc = ref (Lit 0)
  and cc = ref (Lit 0) and syn = ref (Lit 0) in
  (* A conservative upper bound on two non-negative indices.  The same helper, for the
     same reason, as `Qec_ast.max_idx`: with a plain assignment `bits := ...` the declared
     classical total is whichever band happens to be written last.  `gadget probe`
     would declare `c: 9` for a body writing 267 bits - the header understating its own
     footprint by a factor of thirty, and a declaration that exists to bound indices
     bounding nothing.  `check_declared` catches that. *)
  let max_idx (a : idx) (b : idx) : idx =
    match (fold a, fold b) with
    | Lit x, Lit y -> Lit (max x y)
    | a', b' when a' = b' -> a'
    (* Symbolic: no order to appeal to, and both are non-negative, so their sum is an
       upper bound on their max.  Loose, never wrong, and never silently 0. *)
    | a', b' -> fold (Add (a', b'))
  in
  (* Each lexical body's totals are bounded before joining its parent. Merely
     substituting hi-1 misses decreasing addresses and interior table peaks. *)
  let maxb (b : rec_band) =
    let hi = fold (Add (b.rbase, b.rlen)) in
    match b.rreg with
    | CRec | CScratch -> cc := max_idx !cc hi
    | CSyn | CSeam -> syn := max_idx !syn hi
    | CSrc _ -> ()
  in
  (* Inclusive runs reach their stated endpoint. Bare counted allocations use the
     instruction count, while ordinary operands and factory work use width one. *)
  let maxs fallback (st : site) =
    let endpoint = match st.shi with
      | Some hi -> Add(hi,Lit 1)
      | None -> Add(st.sidx,fallback) in
    let hi = fold endpoint in
    match st.sreg with
    | RData | RPatch -> dat := max_idx !dat hi
    | RAnc | RSurg | RAncPatch -> anc := max_idx !anc hi
    | RSyn -> syn := max_idx !syn hi
  in
  let rec go (mult : idx) (q : prog) : unit =
    match q with
    | Skip -> ()
    (* A call contributes its callee's totals — without this a program made of
       calls declares nothing, which defeats the purpose of declaring. *)
    | Call (nm, args, _) -> (
        match List.filter (fun (g : gadget) -> String.equal g.gname nm) gs with
        | [] -> raise (Gexpr.Refused ("system declaration: undeclared callee " ^ nm))
        | [g] ->
            let t=call_totals g args in
            syn:=max_idx !syn t.t_syn;cc:=max_idx !cc t.t_c;
            anc:=max_idx !anc t.t_anc;dat:=max_idx !dat t.t_data
        | _ -> raise (Gexpr.Refused ("system declaration: ambiguous callee " ^ nm)))
    | Seq (a, b) -> go mult a; go mult b
    (* A declaration is a ceiling: a guarded block's sites are declared whether
       or not the outcome asks for them. *)
    | Guard (_, b) | GuardNot (_, b) -> go mult b
    (* A declaration is a ceiling over every arm. *)
    | Case (_, arms) -> List.iter (fun (_, b) -> go mult b) arms
    | ForRange (v, lo, hi, _, b) ->
        if fold (Sub(hi,lo)) <> Lit 0 then begin
          let saved= !dat,!anc,!cc,!syn in
          dat:=Lit 0;anc:=Lit 0;cc:=Lit 0;syn:=Lit 0;
          go mult b;
          let d,a,c,s=saved in
          dat:=max_idx d (loop_ceiling v lo hi !dat);
          anc:=max_idx a (loop_ceiling v lo hi !anc);
          cc:=max_idx c (loop_ceiling v lo hi !cc);
          syn:=max_idx s (loop_ceiling v lo hi !syn)
        end
    | Op o ->
        ignore mult;
        (* Every band, read or written, and every site, named or consumed.  Counting
           only `writes` and only three of the six site registers would
           compute a count of what the unit allocates.  A bound is about what
           the unit addresses: a decoder reading `syndrome[54:48]` needs bit 101 to be
           inside the declared bound just as much as the measurement that wrote it, and
           a `measure ... consumes ancilla[7]` addresses qubit 7 whether or not this
           unit is the one that requested it. *)
        List.iter maxb (o.writes @ o.reads);
        let fallback = match o.kind with
          | RequestAncilla count | ReleaseAncilla count -> count
          | _ -> Lit 1 in
        List.iter (maxs fallback) o.sites;
        List.iter (maxs (Lit 1)) (o.work @ o.consumes)
  in
  go (Lit 1) p;
  { t_data = !dat; t_anc = !anc; t_c = !cc; t_syn = !syn }

let totals_of (p : prog) : totals = totals_env [] p

let count_file (f : sys_file) : counts =
  List.fold_left (fun a (g : gadget) -> count a g.gbody) (count counts_zero f.body) f.gadgets

let counts_pretty (c : counts) : string =
  Printf.sprintf
    "resource { gate1q: %d, gate2q: %d, measures: %d, allocs: %d, routes: %d, \
     decodes: %d, magic: %d, frame_updates: %d, idle_extracts: %d, call_sites: %d, \
     loops: %d, guards: %d, nodes: %d }"
    c.gate1q c.gate2q c.measures c.allocs c.routes c.decodes c.magic c.frames
    c.idles c.calls c.loops c.guards c.nodes_

(* The extraction builders use local-zero frames for the OCaml SSA walks.
   SysProg calls, however, substitute their declared scalar arguments; the text
   has no implicit address-frame metadata. Export the existing bases explicitly
   before RAnc/RAncPatch both become the spelling "ancilla". The maintained
   logical patch already names dbase and must not receive abase a second time. *)
let extraction_body_for_export (g : gadget) : prog =
  if (extraction_role g.gname <> None)
     && (g.gformals = ["dbase"; "abase"; "cbase"] || g.gformals = ["dbase"; "abase"; "cbase"; "kbase"]) then
    let site (s : site) = match s.sreg with
      | RAnc -> {s with sidx=Add (Var "abase",s.sidx);
          shi=Option.map (fun h -> Add (Var "abase",h)) s.shi}
      | _ -> s in
    let band (r : rec_band) = match r.rreg with
      | CSyn -> {r with rbase=Add (Var "cbase",r.rbase)}
      | _ -> r in
    let rec go = function
      | Skip -> Skip
      | Op o -> Op {o with sites=List.map site o.sites;
          consumes=List.map site o.consumes; work=List.map site o.work;
          kind=map_parity_band band o.kind;
          reads=List.map band o.reads; writes=List.map band o.writes}
      | Seq (a,b) -> Seq (go a,go b)
      | ForRange (v,lo,hi,period,b) -> ForRange (v,lo,hi,period,go b)
      | Guard (rs,b) -> Guard (List.map band rs,go b)
      | GuardNot (rs,b) -> GuardNot (List.map band rs,go b)
      | Case (sel,arms) -> Case (sel,List.map (fun (k,b) -> k,go b) arms)
      | Call _ -> invalid_arg "extraction export requires a gate-level body" in
    go g.gbody
  else g.gbody

(* The executable text must expose all frames that the OCaml SSA walk applies
   implicitly. In particular, repeated calls cannot all write c[0], syndrome[0],
   or allocate ancilla[0]. Nested call bases are relative to this same frame. *)
let gadget_body_for_export ?(gadgets = []) (g : gadget) : prog =
  let body = extraction_body_for_export g in
  let base name = if List.mem name g.gformals then Var name else Lit 0 in
  let pa = base "rv_pabase" and syn = base Qec_ast.syn_base_formal
  and recs = base Qec_ast.rec_base_formal in
  let add b value = fold (Add (b,value)) in
  let site (s : site) = match s.sreg with
    | RAnc | RSurg | RAncPatch -> {s with sidx=add pa s.sidx;
        shi=Option.map (add pa) s.shi}
    | _ -> s in
  let band (r : rec_band) = match r.rreg with
    | CScratch | CSeam | CSyn -> {r with rbase=add syn r.rbase}
    | CRec -> {r with rbase=add recs r.rbase}
    | CSrc _ -> r in
  let call name args =
    let intrinsic=extraction_role name <> None in
    let preparation=name="prepareYReturn" in
    let canonical=["dbase";"abase";"cbase"] in
    let formals=match List.filter (fun child -> child.gname=name) gadgets with
      | [child] -> child.gformals
      (* Gate-level inspection tools may omit the table for these two fixed helpers only. *)
      | [] when intrinsic && gadgets=[] -> canonical
      | [] -> invalid_arg ("gadget export needs callee declarations for " ^ name)
      | _ -> invalid_arg ("gadget export: ambiguous callee " ^ name) in
    (* a contact round (`contact-rounds`): the base signature and its cat qubits' ancilla base *)
    if intrinsic && formals<>canonical && formals<>canonical @ ["kbase"] then
      invalid_arg ("gadget export: reserved extraction signature for " ^ name);
    if preparation && formals<>["prep_abase";"prep_sbase"] then
      invalid_arg ("gadget export: reserved preparation signature for " ^ name);
    if List.length formals<>List.length args then
      invalid_arg ("gadget export: argument count for " ^ name);
    if List.length (List.sort_uniq String.compare formals)<>List.length formals then
      invalid_arg ("gadget export: duplicate formals for " ^ name);
    List.map2 (fun formal value ->
      if formal="rv_pabase" || (intrinsic && (formal="abase" || formal="kbase")) ||
          (preparation && formal="prep_abase") ||
          (extraction_role name=Some RAncPatch && formal="dbase") then add pa value
      else if formal=Qec_ast.syn_base_formal || (intrinsic && formal="cbase") ||
          (preparation && formal="prep_sbase") then add syn value
      else if formal=Qec_ast.rec_base_formal then add recs value
      else value) formals args in
  let rec go = function
    | Skip -> Skip
    | Op o -> Op {o with reads=List.map band o.reads;writes=List.map band o.writes;
        kind=map_parity_band band o.kind;
        sites=List.map site o.sites;consumes=List.map site o.consumes;work=List.map site o.work}
    | Seq (a,b) -> Seq (go a,go b)
    | ForRange (v,lo,hi,period,b) -> ForRange (v,lo,hi,period,go b)
    | Guard (rs,b) -> Guard (List.map band rs,go b)
    | GuardNot (rs,b) -> GuardNot (List.map band rs,go b)
    | Case (sel,arms) -> Case (sel,List.map (fun (k,b) -> k,go b) arms)
    | Call (name,args,time) -> Call (name,call name args,time) in
  go body

(* Rendering owns the normalization cache. Scope exit, including a refused
   arithmetic expression, restores the caller's previous cache setting. *)
let with_render_cache run =
  let previous = !render_normalizer in
  let previous_printer = !render_printer in
  (* An installed normaliser (the canonical pass, `Canon_emit.enable`) is kept: it memoises
     on its own, and replacing it here would silently print the default spelling for every
     .sysprog while the flag claims otherwise.  Only the absent case gets the cached `norm`. *)
  render_normalizer := Some (match previous with Some f -> f | None -> shared_normalizer ());
  render_printer := Some (shared_printer ());
  Fun.protect ~finally:(fun () -> render_normalizer := previous; render_printer := previous_printer) (fun () ->
    with_fold_cache (fun () -> with_physical_fold_cache (fun () ->
      run ())))

let render_with_current_cache ?entrypoint ?(relative_gadgets=[]) ?layout (f : sys_file) : string =
  let b = Buffer.create 65536 in
  let add s = Buffer.add_string b s; Buffer.add_char b '\n' in
  (* a layout: the machine input before everything else *)
  (match layout with Some l -> List.iter add l.machine_input | None -> ());
  (* the machine header first - `isBodyLine` skips `#` lines, so it sits outside the
     round-trip text comparison and inside every check that reads a machine parameter *)
  List.iter add f.mhdr;
  add (counts_pretty (count_file f));
  (* after `resource`, before `params` -- the position primer.sysprog already uses *)
  if layout = None then List.iter add f.mblock;
  (* The machine, then the claim.  `ParallelExtraction_d3.sysprog` (hand-written)
     happens to carry the two the other way round; `QParamSpecSys.Check` finds each by
     `parseBlockKV "machine"` / `parseBlockKV "spec"`, which scans for the line and does
     not care about order, so this fixes one order for everything the compiler emits:
     what the hardware is, then what the listing claims of it. *)
  if layout = None then List.iter add f.sblock;
  (* **The listing declares every name it uses, not just the ones the source
     declared.**  `f.params` is the `.qppm`'s own `params` line, carried down
     verbatim — and it is incomplete.  `dim`, the program's data width, appears
     throughout the body of `GE2021.sysprog` and of `CainXu2026`
     (`idle_extract patches=dim + 2 - 3`, every syndrome-band index) and is on
     neither `params` line.

     That is not cosmetic: `QParamSys/Parser.lean` refuses a `witness` that binds
     a name no `params` line declares, so `dim` could not be bound at all — and
     `SysFile.env` sends an unbound name to 0, which silently prices every
     `idle_extract` at a width of `0 + 2 - 3 = 0` patches and every syndrome band at
     the wrong offset.  A parameter the artifact uses and does not declare is a
     parameter no reader can supply and every reader silently gets wrong.

     So the line is derived from the emitted text: declared names first, in the
     source's order, then every other free name in first-appearance order.  A gadget's
     formals and a loop's binder are bound and are excluded; what is left is exactly
     what a `witness` must supply. *)
  let free_names (f : sys_file)
      : string list * (string, unit) Hashtbl.t * (string, unit) Hashtbl.t =
    let seen = Hashtbl.create 64 and order = ref [] in
    let tables : (string, unit) Hashtbl.t = Hashtbl.create 8 in
    let binders : (string, unit) Hashtbl.t = Hashtbl.create 32 in
    let note bound v =
      if (not (List.mem v bound)) && not (Hashtbl.mem seen v) then begin
        Hashtbl.replace seen v (); order := v :: !order
      end
    in
    (* Cache names required by the immutable expression, then apply lexical
       binding at each use. Shared clocks can occur under many different loop
       scopes; revisiting their entire DAG for every scope is unnecessary. *)
    (* Pure ordered-name summaries can be recomputed after eviction. Retaining
       a bounded collision chain avoids rescanning many related clock nodes. *)
    let module NameNodes = Gexpr.BoundedIndexMemo in
    let visited = NameNodes.create 128 in
    let ordered_union left right = left @ List.filter (fun name -> not(List.mem name left)) right in
    let rec required expression = match NameNodes.find_opt visited expression with
      | Some names -> names
      | None -> let names=match expression with
      | Lit _ -> [],[]
      | Var v -> [v],[]
      (* A table name is not a scalar parameter.  `idx_eval` resolves `Arr (nm, e)`
         through `env "nm[k]"`, so binding `nm` itself in a `witness` would do
         nothing at all.  Recorded separately, never emitted as a param. *)
      | Arr (nm, e) | TableMax (nm, e) ->
          let scalars,references=required e in scalars,ordered_union [nm] references
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
          let av,at=required a and bv,bt=required b in
          ordered_union av bv,ordered_union at bt
      (* A sum's binder is bound in its body only. *)
      | Sum (w, n, b) ->
          let nv,nt=required n and bv,bt=required b in
          ordered_union nv (List.filter (fun x -> x <> w) bv),ordered_union nt bt
      | IfLt _ | RecBand _ -> Gexpr.no_index_image expression in
      NameNodes.add visited expression names; names
    in
    let ge bound expression =
      let scalars,references=required expression in
      List.iter (note bound) scalars;
      List.iter (fun name -> Hashtbl.replace tables name ()) references
    in
    let gk bound = function
      | Gate1q _ | Gate2q _ | Measure _ | Route | RequestMagic _ | PauliFrameUpdate | PauliFrameTable | Premise _ -> ()
      | DecodeSyndrome r -> ge bound r
      | DecodeSyndromeInput (r, input) -> ge bound r; ge bound input
      | DecodeSyndromeStreamed (r, bits, window) -> ge bound r; ge bound bits; ge bound window
      | IdleExtract (a, b) -> ge bound a; ge bound b
      | RequestAncilla n | ReleaseAncilla n -> ge bound n
      | PpmRotate r -> ge bound r.pexp; ge bound r.pmagic; ge bound r.prounds; ge bound r.pbits
      | ParityRecord (v, n, m, bd, bits) ->
          ge bound n; ge bound bits;
          List.iter (ge (v :: bound)) (m :: List.concat_map (fun b -> [b.rbase; b.rlen]) bd)
    in
    let gop bound (o : op) =
      gk bound o.kind; ge bound o.at;
      Option.iter (fun s -> ge bound s.swindow; ge bound s.sbits) o.stream;
      List.iter (fun (x : site) ->
        ge bound x.sidx; Option.iter (ge bound) x.shi)
        (o.sites @ o.work @ o.consumes);
      List.iter (fun (b : rec_band) -> ge bound b.rbase; ge bound b.rlen) (o.writes @ o.reads)
    in
    let rec gp bound = function
      | Skip -> ()
      | Op o -> gop bound o
      | Seq (a, b) -> gp bound a; gp bound b
      | ForRange (v, lo, hi, per, b) ->
          (* The bounds and the period are in the enclosing scope; only the body
             sees the binder. *)
          Hashtbl.replace binders v ();
          ge bound lo; ge bound hi; ge (v :: bound) per; gp (v :: bound) b
      | Guard (bs, b) | GuardNot (bs, b) ->
          List.iter (fun (x : rec_band) -> ge bound x.rbase; ge bound x.rlen) bs;
          gp bound b
      | Case (sel, arms) -> ge bound sel; List.iter (fun (_, b) -> gp bound b) arms
      | Call (_, args, at) -> List.iter (ge bound) args; ge bound at
    in
    let gt bound (t : totals) =
      ge bound t.t_data; ge bound t.t_anc; ge bound t.t_c; ge bound t.t_syn
    in
    List.iter
      (fun (g : gadget) ->
        NameNodes.clear visited;
        let b = g.gformals in
        Compile_profile.stage ("SysProg free names " ^ g.gname) (fun () ->
          gt b g.gtotals; ge b g.gspan; gp b g.gbody))
      f.gadgets;
    NameNodes.clear visited;
    gt [] f.ftotals; gp [] f.body;
    (List.rev !order, tables, binders)
  in
  let free, tables, binders = Compile_profile.stage "SysProg free names" (fun () -> free_names f) in
  let extra = List.filter (fun v -> not (List.mem v f.params)) free in
  (* **A name that is a loop binder somewhere and free somewhere else has
     escaped its loop, and it is a defect, not a parameter.**  Putting
     such a name on the `params` line would let a `witness` bind it, papering over
     the escape with a number nobody derived.  They are reported instead. *)
  let escaped = List.filter (fun v -> Hashtbl.mem binders v) extra in
  let extra = List.filter (fun v -> not (Hashtbl.mem binders v)) extra in
  (* **A `rv_`-prefixed name is a compiler sentinel, not a parameter, and putting
     it on the `params` line would invite exactly the claim it exists to refuse.**
     `ambient_data_width = Var (reserved_prefix ^ "datawidth")` is emitted by
     `bounds_of` to mean "the ambient data width, which this file does not state" —
     a library declares no `program[q: ...]`, so the width its gadgets run on is not
     in the file, and `rules2.ml` uses a reserved symbol precisely so the bound
     check can skip it rather than pretend to verify it.  An artifact that did
     witness it would ground the compiler's sentinel at its own number and turn
     "unstated" into a claim.  Listing it as a parameter is how a `witness` would
     come to do that.
     `Qec_ast.reserved_prefix` is refused in source by `Qppm_parse`, so no genuine
     artifact parameter can ever be caught by this filter. *)
  let is_reserved v =
    String.length v >= String.length Qec_ast.reserved_prefix
    && String.sub v 0 (String.length Qec_ast.reserved_prefix) = Qec_ast.reserved_prefix
  in
  let sentinels = List.filter is_reserved extra in
  let extra = List.filter (fun v -> not (is_reserved v)) extra in
  if extra <> [] then
    invalid_arg ("undeclared system parameters: " ^ String.concat ", " extra);
  if escaped <> [] then
    invalid_arg ("escaped system loop binders: " ^ String.concat ", " escaped);
  let all_params = f.params in
  if all_params <> [] then add ("params  " ^ String.concat ", " all_params);
  (* The two kinds of name no `witness` can supply, carried in the artifact.
     An absent obligation and a satisfied one must not look the same, and a reader
     who prices this listing needs to know which of its numbers cannot be grounded. *)
  let tbl = Hashtbl.fold (fun k () acc -> k :: acc) tables [] |> List.sort compare in
  let listed, tbl = List.partition (Hashtbl.mem listing_tables) tbl in
  List.iter (fun name -> add (Printf.sprintf "table %s = [%s]" name
    (String.concat ", " (List.map string_of_int (Array.to_list (Hashtbl.find listing_tables name)))))) listed;
  List.iter (fun line -> match String.split_on_char ' ' line with
      | _ :: _ :: pop :: _ when String.length pop > 4 && List.mem (String.sub pop 4 (String.length pop - 4)) listed -> add line
      | _ -> ()) !certificates;
  if tbl <> [] then
    Printf.eprintf "System artifact contains unbindable table reads: %s\n" (String.concat ", " tbl);
  if escaped <> [] then
    add ("# [rv] ⚠⚠ LOOP BINDERS THAT ESCAPED THEIR LOOP (free at a use site, bound at           another): " ^ String.concat ", " escaped);
  if sentinels <> [] then
    Printf.eprintf "System artifact contains unresolved compiler quantities: %s\n" (String.concat ", " sentinels);
  if f.witness <> [] then
    add ("witness "
         ^ String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s=%d" k v) f.witness));
  (* a layout: the specs of no gadget, each its own block *)
  (match layout with
   | Some l -> List.iter (fun spec -> add ""; add spec) l.before
   | None -> ());
  List.iter
    (* Similar clocks from earlier gadgets otherwise remain in physical-key
       caches and create long collision chains. Each definition owns its cache;
       the exact normalization and printed expressions are unchanged. *)
    (fun (g : gadget) -> with_render_cache(fun () -> Compile_profile.stage ("SysProg render " ^ g.gname) (fun () ->
      (* a layout: the gadget's spec stands just before it, as its own block *)
      (match layout with
       | Some l -> (match List.assoc_opt g.gname l.gadget_spec with
           | Some spec -> add ""; add spec
           | None -> ())
       | None -> ());
      add "";
      (* The `.prog` shape: `gadget NAME[bounds](formals):`.  The bracket comes
         before the formals, as `Grover.prog` writes
         `gadget groverIterate[q: anc + n - 2](n, s, anc):`.  A suffix
         (`gadget f(x) uses c: 8, ...:`) is a different language and is also
         what every reader that inspects the end of a header line trips over. *)
      add
        (Printf.sprintf "gadget %s%s(%s) spans %s ns:" g.gname
           (totals_pretty (gadget_totals_for_export g)) (String.concat ", " g.gformals)
           (pp (fold_pr g.gspan)));
      List.iter add (prog_lines ?relative:(List.assoc_opt g.gname relative_gadgets) 1
        (gadget_body_for_export ~gadgets:f.gadgets g));
      if Sys.getenv_opt "FORMALRV_PROFILE"=Some "1" then
        Printf.eprintf "SysProg bytes through %s: %d\n%!" g.gname (Buffer.length b))))
    f.gadgets;
  (match layout with
   | Some l -> List.iter (fun spec -> add ""; add spec) l.program_spec
   | None -> ());
  add "";
  (match entrypoint with
   | Some false ->
       add "# [rv] LIBRARY: source has no program entry point; skip is intentional.";
       add "# [rv] The program budget covers this empty body, not execution of the gadgets."
   | Some true -> add "# [rv] PROGRAM: lowered from the source program entry point."
   | None -> ());
  with_render_cache(fun () -> Compile_profile.stage "SysProg render program" (fun () ->
    add (Printf.sprintf "program%s:" (totals_pretty f.ftotals));
    List.iter add (prog_lines 1 f.body)));
  Artifact_io.without_comments (Buffer.contents b)

let render ?entrypoint ?(relative_gadgets=[]) ?layout f =
  with_render_cache(fun () -> render_with_current_cache ?entrypoint ~relative_gadgets ?layout f)

(* §6.  Physical-ancilla base shifting — R1's base-formal machinery, one layer
   down.

   R1 gives every `.qec` gadget ancilla and syndrome base formals so two call sites get
   disjoint logical ancilla patches and syndrome bands.  The system layer needs
   the same thing for physical ancillas.  Without it every gadget's
   extraction ancillas are relative to the caller's logical ancilla base, which
   advances by the callee's patch count — a completely different number from its
   physical qubit count: `gidneyFirst` and `gidneyInterior` would both reach a[397].

   The two widths are not related.  A gadget may allocate one ancilla patch and
     run 3 rounds x 8 checks x 3 patches = 72 physical ancillas, or the reverse.
     Deriving one base from the other is exactly the kind of plausible arithmetic
     that produces a program that parses and aliases. *)

let pa_base_formal : string = "rv_pabase"

(** Add [base] to every physical-ancilla index in the program. *)
(** Shift physical-ancilla indices by [base].

    [regs] says which registers move.  The distinction is load-bearing:

      · at gadget / call / outer-loop level both `a` (syndrome ancillas) and
        `sg` (the surgery ancilla) must shift, or two merges in different
        gadgets name the same `sg[0]`;
      · inside a merge's own round loop only `a` shifts — the surgery ancilla
        lives for the whole seam, across all rounds.  Shifting it there makes it
        collide with that round's syndrome ancilla and emits `CNOT [a i, a i]`,
        a self-gate that clears the wire. *)
let rec shift_pa_regs ?(fixed = fun _ -> false) (regs : reg list) (base : idx) (p : prog) : prog =
  let shift_pa = shift_pa_regs ~fixed regs in
  let moved e = if fixed e then e else Add (base, e) in
  let site (st : site) =
    (* The endpoint moves with the base.  Shifting only `sidx` would slide a block's start and
       leave its end where it was — the block would grow by the shift instead of moving. *)
    if List.mem st.sreg regs then
      { st with sidx = moved st.sidx
              ; shi = Option.map moved st.shi }
    else st
  in
  let result = match p with
  | Skip -> Skip
  (* **`work` is rebased too.**

     Otherwise the factory's workspace stays put while its output port moves.  With
       `sites` and `consumes` rebased and `work` skipped,
       the Cain-Xu listing has `qclaInitG` request a magic state into
       `ancilla[k*8685 + 218 : k*8685 + 226]` — correctly per-trip — with the
       workspace pinned at the fixed `ancilla[227:1045]`, and its release naming
       that same fixed band.  At `n = 2` both trips consume the same 819 factory
       ancilla identities.  Sequential timing does not make that legal:
       everything but data is VM-provided and SSA, and two
       trips holding one identity is exactly what SSA forbids.
     Every resource-bearing field of an `op` takes every renaming, which is
       the invariant to keep rather than a list to remember: a field added later
       and left out here fails the same way, silently. *)
  | Op o ->
      Op { o with sites = List.map site o.sites
                ; consumes = List.map site o.consumes
                ; work = List.map site o.work }
  | Seq (a, b) -> Seq (shift_pa base a, shift_pa base b)
  | ForRange (v, lo, hi, per, b) -> ForRange (v, lo, hi, per, shift_pa base b)
  | Guard (bs, b) -> Guard (bs, shift_pa base b)
  | GuardNot (bs, b) -> GuardNot (bs, shift_pa base b)
  | Case (sel, arms) -> Case (sel, List.map (fun (k, b) -> k, shift_pa base b) arms)
  (* A call's physical base is its last argument — the same positional
     convention the `.qec` base formals use one layer up.  `surfaceRound`'s is its second
     argument (`abase`), because that gadget predates the convention and is
     called directly rather than through it.

     `surfaceRoundLogicalAncilla` has an arm of its own: the generic arm would shift
       the wrong register.  Its argument list is the same `(dbase, abase, cbase)` as
       `surfaceRound`'s — no physical base appended — so "the last argument" is
       `cbase`, a syndrome index, and `abase` would never be shifted at all.
       In Shor's `nparH` loop body, the two extractions of one trip would be:

           call surfaceRound((base + i)*9, i*327 + (61 + rv_r*8), i*144 + rv_r*8)
           call surfaceRoundLogicalAncilla(0, 85 + rv_r*8, i*327 + (i*144 + 24 + rv_r*8))

       Every trip would run the ancilla-block extraction on `ancilla[85..]` — the
       grounded walk reports `ancilla[85] ALLOCATED TWICE` at `i=0` and `i=1`
       — and write its syndrome `i*327` bits past the band R1
       declares, on top of a later trip's `surfaceRound` band.

     And its first argument is physical ancilla space too.  For `surfaceRound`,
       `dbase` names `data` and stays put; for the LogicalAncilla variant it is
       the block being maintained, which lives in `ancilla` at a base R2 draws
       from the same cursor as every other ancilla (`Alloc` → `fresh_pa`), so it
       is a gadget-local offset exactly like `abase` and moves with it.  It
       follows `RAncPatch` — the register the block's own `request_ancilla`
       carries — so `shift_pa_anc` (a merge's round loop, `RAnc` only) would not
       move a block a corridor round happens to mention.
     The name is a literal here because `Sys_ast` cannot see `Rules2`, which
       owns `lanc_extraction_gadget_name`; the three checkers carry the same
       literal for the same reason. *)
  | Call (nm, args, t) ->
      (* argument 3 of a contact round is the base of its cat qubits, physical ancillas *)
      if extraction_role nm = Some RData then
        Call (nm, List.mapi (fun i e -> if i = 1 || (i = 3 && List.mem RAnc regs) then moved e else e) args, t)
      else if extraction_role nm = Some RAncPatch then
        Call
          ( nm
          , List.mapi
              (fun i e ->
                if (i = 0 && List.mem RAncPatch regs) || ((i = 1 || i = 3) && List.mem RAnc regs)
                then moved e
                else e)
              args
          , t )
      else
        Call
          ( nm
          , (match List.rev args with
             | [] -> []
             | h :: r -> List.rev (moved h :: r))
          , t ) in
  preserve_loop_end p result

(** Both registers — gadget, call and outer-loop level. *)
let shift_pa (base : idx) (p : prog) : prog =
  (* RAncPatch shifts with the rest.  It has to: it draws from the same cursor,
     so a gadget's patch indices are gadget-local offsets exactly like its physical
     ancillas, and leaving it unshifted would put every call site's patch at the
     same place. *)
  shift_pa_regs [ RAnc; RSurg; RAncPatch ] base p

(** Syndrome ancillas only — a merge's own round loop, where the surgery ancilla
    must stay put because it spans every round. *)
let shift_pa_anc (base : idx) (p : prog) : prog = shift_pa_regs [ RAnc ] base p

(** The classical twin of `shift_pa`.

    R2 invents classical bands (`CSeam`) that no `.qec` text declares, so no
    cursor upstream shifts them.  Inside a loop that means every trip writes the
    same bits, and across two call sites of one gadget it means the second site's
    seam lands on the first's — the exact defect the per-trip `shift_pa` exists
    to prevent for qubits, one register over.

    It also shifts the call's classical base argument, and it must: a call
      inside a loop is the case where the two halves are indistinguishable in the
      text.  The argument is found by name (`nameOfSynFormal`, supplied by the
      caller), never by position — `surfaceRound` predates the convention and
      takes its base third.

    It must not touch `CSyn`.  Those are R1's bands, already shifted by R1's
      own `shift_syn` at exactly this loop; shifting them again moves them twice
      and the second trip lands past the end of the band the gadget declared. *)
let rec shift_seam_at (argpos : string -> int option) (base : idx) (p : prog) : prog =
  let go = shift_seam_at argpos base in
  let band (b : rec_band) =
    match b.rreg with CSeam | CScratch -> { b with rbase = Add (base, b.rbase) } | _ -> b
  in
  let result = match p with
  | Skip -> Skip
  | Op o ->
      Op { o with writes = List.map band o.writes; reads = List.map band o.reads;
        kind = map_parity_band band o.kind }
  | Seq (a, b) -> Seq (go a, go b)
  | ForRange (v, lo, hi, per, b) -> ForRange (v, lo, hi, per, go b)
  (* The guard's own bands move too — a guard that reads the trip's seam bits
     must move with them, exactly as `CondFrame`'s selector does one layer up. *)
  | Guard (bs, b) -> Guard (List.map band bs, go b)
  | GuardNot (bs, b) -> GuardNot (List.map band bs, go b)
  | Case (sel, arms) -> Case (sel, List.map (fun (k, b) -> k, go b) arms)
  | Call (nm, args, t) -> (
      match argpos nm with
      | None -> Call (nm, args, t)
      | Some i -> Call (nm, List.mapi (fun j a -> if j = i then Add (base, a) else a) args, t)) in
  preserve_loop_end p result
