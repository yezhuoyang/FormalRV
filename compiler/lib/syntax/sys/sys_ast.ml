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
   through that one, and the stored `.qppm` files have its spelling.
   Value-preserving, so a number this changes is still the same number -
   only its spelling, hundreds of terms long, gets shorter. *)
let render_normalizer = ref None
let render_printer = ref None
let pp expression = match !render_printer with Some show -> show expression | None -> Gexpr.pp expression

let fold_pr (e : idx) : idx =
  let normalize = Option.value ~default:norm !render_normalizer in
  normalize (fold e)

(** [idx_pred e] — `e - 1`, spent against the Add spine's literal when there is one.

    `Sub (e, Lit 1)` is arithmetically right and prints badly. Every inclusive upper endpoint below is `base +
    len - 1`, and on a symbolic length that comes out as `syndrome[174:n*24 + 174 - 1]` — a trailing `- 1` on
    a spine that already carries a literal `174`, which `norm` cannot collect because the subtraction sits
    outside the spine. Reaching into the spine keeps the endpoint in the same shape as every other index in
    the artifact: `n*24 + 173`.

    Value-preserving, and it falls back to the honest `e - 1` when the spine holds no literal to spend — `n*24
    \- 1` is then what the reader sees, which is exact. It never borrows past zero: a literal `0` is left
    alone, so `Sub` (monus) still governs the empty case rather than a negative literal appearing in a
    listing. *)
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
  (fold_pr (Add (base, Sub (Lit 1, count))), fold_pr (idx_pred (Add (base, count))))

(* Registers and sites. *)

(* Which register a site names.  They are kept apart: `patch` is logical (a whole
    code block), `d`/`a` are physical data and ancilla qubits, `s` is a syndrome
    bit.  Conflating them is how a logical index gets used as a physical one. *)
(* The ancilla patch is a register of its own.  A `.qec` `alloc anc[lo,hi)`
    names an ancilla **patch** — a whole logical code block used as a merge seam
    or to hold a |Y+> — while a syndrome round's `a[...]` names a **physical**
    qubit inside one patch.  They are not the same object
    and they are not even the same unit. *)

(** Which basis a measurement is taken in. *)
type basis = BX | BZ

let basis_pretty = function BX -> "X" | BZ -> "Z"

(** **Which Pauli acts on a site.**

    In the `.qppm`, `frame X q[1]`, the Pauli frame update has a clear Pauli type. At the system layer it is
    as explicit: a `pauli_frame_update` states the exact string of Paulis it updates.

    The `.qec` carries the axis per factor — `frame on c[0] Z[LogicData[0][0]] X[LogicData[1][0]]` — and a
    site names a qubit of the patch. Without the axis on the site a frame update says which qubits and never
    which operator, and `Z ⊗ X` and `X ⊗ Z` print identically. Products that mix two axes occur in the corpus
    (474 of 7,293 `frame` statements at one count).

    The loss would be ambiguity, not falsity, and the distinction is worth keeping straight. The all-ones Z
    string is a valid logical-Z representative for every code in `code.ml`'s registry (rotated surface
    d=3/5/7, Steane, LP2), so an axis-free line does not name a different operator — it names one that can be
    read as either. What makes the axis load-bearing is that it cannot be recovered: `log_x` is column 0 and
    `log_z` is row 0 on the rotated patch (`code.ml`), two different qubit sets — while on Steane and LP2
    `log_x = log_z` exactly, so even the support cannot tell them apart.

    On the site, not on the op, and the `.qec` is why: a frame is a product whose axis differs per factor, so
    an op-level field could not express `Z[a] X[b]` at all — the same argument that put the register on the
    site rather than on the instruction. `None` everywhere else. A `CNOT`, a `route` or a `measure` operand
    has no axis of its own; a measurement's basis is one field of the instruction because it has exactly one.
*)
type paxis = PaX | PaY | PaZ

let paxis_pretty = function PaX -> "X" | PaY -> "Y" | PaZ -> "Z"

(* Which distilled state a `request_magic` delivers.  The spelling is the `.qec`'s own —
    `1 magic |T> -> LogicalAncilla[6,7)` — so one name travels both layers. *)
let magic_state_pretty = function
  | 0 -> "|T>"
  | 1 -> "|CCZ>"
  | 2 -> "|AutoCCZ>"
  | 3 -> "|Y+>"
  (* Not silently `|T>`.  An unknown kind is a compiler that grew a constructor and did not
     grow this table, and printing the wrong state name is worse than printing an odd one. *)
  | k -> Printf.sprintf "|?%d>" k

type reg = RData | RAnc | RAncPatch | RSyn

let reg_pretty = function
  (* One name per register, spelled out, with no abbreviations: `ancilla` and
     `data` are what they are. *)
  (* One spelling, and therefore one index space: a patch is a range of the one
     `ancilla` register - `request_ancilla count=5 ancilla[b]` means qubits
     `b .. b+4` - and nothing else can be handed those indices.  The tag
     `RAncPatch` only says which allocation was a patch. *)
  | RData -> "data"
  | RAnc | RAncPatch -> "ancilla"
  | RSyn -> "syndrome"

(** A site may be a whole block, and three opcodes name one.

    `shi` is the last index of the run, inclusive, exactly as a `rec_band`'s `hi` is and as the printer's
    run-collapse means. `None` is a single qubit.

    Without it a block is named by its first qubit only. `request_magic factory=0 ancilla[756]` delivers a
    distilled |T> onto a whole nine-qubit surface patch and would name one index of it; so would
    `release_ancilla count=9 ancilla[756]` and `request_ancilla count=9 ancilla[0]`. If the count is 9, the
    ancilla is `ancilla[0:8]` — and a magic patch is the same claim with no count field to read it from.

    The extent is on the site, not a printer special case. A range that `op_line` reconstructs from `count=`
    could never cover `request_magic`, whose width is the code's block size and appears in no field of the
    instruction — so the extent is in the site, where every consumer can see it rather than only the printer.

    Mirrors `FormalRV/System/SysProg.lean`'s `Site.hi`: the Lean reader parses `ancilla[a:b]` into an
    endpoint. *)
type site = {
  sreg : reg;
  sidx : idx;
  shi : idx option;  (** Meaningful for a frame operand and nothing else — see `paxis`. *)
  spauli : paxis option;
}

(* A reusable helper may retain the spelling of its local, already proved
   operands. Remove one explicit additive base before printing the local
   expression, then append the base outside that entire expression. Never move
   a base through natural subtraction. This changes no scheduling or ownership. *)
let local_index base expression =
  let rec remove = function
    | Var name when name = base -> Some (Lit 0)
    | Add (a, b) ->
        if mentions base a && not (mentions base b) then Option.map (fun rest -> Add (rest, b)) (remove a)
        else if mentions base b && not (mentions base a) then
          Option.map (fun rest -> Add (a, rest)) (remove b)
        else None
    | _ -> None
  in
  match remove expression with
  | Some value -> fold_pr value
  | None -> invalid_arg ("relative operand printer: missing or nonadditive base " ^ base)

let suffixed_index base local = "(" ^ pp (fold_pr local) ^ ") + " ^ base
let relative_quantum relative = function RAnc | RAncPatch -> Option.map fst relative | _ -> None

let index_pretty relative expression =
  match relative with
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
  | Some h -> Printf.sprintf "%s%s[%s:%s]" ax (reg_pretty s.sreg) (show s.sidx) (show h)

(** One qubit. *)
let site_at (r : reg) (i : idx) : site = { sreg = r; sidx = i; shi = None; spauli = None }

(** One qubit, and the Pauli acting on it. *)
let site_pauli (r : reg) (i : idx) (p : paxis) : site = { sreg = r; sidx = i; shi = None; spauli = Some p }

(** The block `base .. base + n - 1`. A width of literally 1 is a single site, not a degenerate range:
    `ancilla[7]` and `ancilla[7:7]` would be two spellings of one qubit, and the corpus uses the first. *)
let site_block (r : reg) (base : idx) (n : idx) : site =
  match fold_pr n with
  | Lit 1 -> site_at r base
  | _ ->
      let lo, hi = inclusive_endpoints base n in
      { sreg = r; sidx = lo; shi = Some hi; spauli = None }

(* Which classical register a band lives in.

    Two registers, not one.  `syndrome[i]` holds what the decoder consumes;
      `c[i]` holds algorithm outcomes — a logical measurement's result, the
      thing the program was run to learn.  In one register a
      syndrome bit and an answer bit would share an index space and only the SSA
      cursor would keep them apart.  `c` also follows the upper layer: the `.qppm`
      writes `-> c[0]`. *)
(* CSrc is the source record register: one mutable cell per source record index,
   in source coordinates, so no loop or call relocates it and a store may
   overwrite a cell. It is classical memory, not a declared record register. *)
type creg = CSyn | CRec | CSrc of Qppm_ast.creg

let creg_pretty = function CSyn -> "syndrome" | CRec -> "c" | CSrc r -> "source " ^ Qppm_ast.creg_pretty r

(** A run of classical measurement records, `base ..< base + len`. `len` is the bit count and it is symbolic,
    so one line covers `n` bits at any `n` and the listing's size does not depend on the register width. *)
type rec_band = { rreg : creg; rbase : idx; rlen : idx }

(* Inclusive natural endpoints need an explicit empty encoding at base zero:
   [base : base+len-1] otherwise invents bit zero when both base and len are zero.
   The added monus is zero for every nonempty band and one for every empty band.
   This preserves the key list for all parameter values, including symbolic zero.
   Numerical admission may still reject empty operands; printing must not invent one. *)

(** One meaning for `[a:b]` in the whole artifact: `a` is the low index and `b` is the high one, inclusive.

    Parametric indexing follows the convention that the smaller index is on the left side and the larger index
    on the right side.

    A band printed `base:LEN` would give the same three characters two meanings one field apart.
    `site_list_pretty` collapses a run to `data[lo:hi]` — the second endpoint is the last index. With
    `base:LEN`, `syndrome[168:6]` would be six bits starting at 168 and `data[168:6]` a descending run, and no
    rule in the artifact would say which reading applies where: a reader would have to know the field to know
    the grammar.

    The length is not lost, it is derived: `hi = base + len - 1`, so a band says exactly how many bits it
    holds, and `rlen` — which every checker, the decoder load and the resource line read — is the stored
    field. Only the spelling differs.

    A one-bit band drops the colon entirely: a single bit is `syndrome[rv_s*2 + 168]`, which is also exactly
    how a single site prints. Only a literal 1 collapses: a symbolic length that happens to be 1 at some
    parameter point is still a band, and printing it as a bare index would make the artifact's shape depend on
    a witness the file need not carry. *)
let band_endpoints (b : rec_band) : idx * idx = inclusive_endpoints b.rbase b.rlen

let band_pretty ?relative (b : rec_band) : string =
  let base = match (relative, b.rreg) with Some (_, base), CSyn -> Some base | _ -> None in
  let local =
    match base with
    | None -> b
    | Some base ->
        if mentions base b.rlen then invalid_arg "relative record count contains its base";
        { b with rbase = local_index base b.rbase }
  in
  let lo, hi = band_endpoints local in
  let show = match base with None -> pp | Some base -> suffixed_index base in
  match fold_pr b.rlen with
  | Lit 1 -> Printf.sprintf "%s[%s]" (creg_pretty b.rreg) (show lo)
  | _ -> Printf.sprintf "%s[%s:%s]" (creg_pretty b.rreg) (show lo) (show hi)

(* The fixed instruction set. *)

type opkind =
  | Gate1q of string (* H, S, X, Z, ... *)
  | Gate2q of string (* CNOT, CZ *)
      (** The basis is named, not numbered. `basis=1` would require the reader to know a convention that
          appears nowhere in the artifact; `basis=X` does not. *)
  | Measure of basis
  | Route
  (* The magic state, and it is the **kind** — `0` is `|T>`, `1` is `|CCZ>`.

      It is printed `state=…`, not `factory=%d`: that label would be false.  A field named
        `factory` reads as a count or an index of factories.  The
        integer is not a factory: it says which state the syscall delivers.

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
      (** Idle syndrome extraction — `patches` logical qubits, `rounds` rounds, one line.

          Every live logical qubit is extracted and decoded continuously, not only where the `.qec` says
          `extract`. A patch holding data between operations is still measured every round and still occupies
          a decoder lane — that is what keeping it alive means. Without this the decoder demand of a listing
          is the count of its explicit decodes, which under-reports by the live-patch count: Grover holds ~76
          patches live and would report `peak_decoders: 1`.

          It exists only at this layer, and that is the design (D-b). At the `.qec` layer an `extract` is
          inserted deliberately, for a lattice-surgery seam, because that layer cannot express parallelism —
          idle extraction there would be an unschedulable claim about everything happening at once. Here it is
          one instruction with a start time, and the parallelism lives in the schedule. *)
  | IdleExtract of idx * idx
  (* Request fresh physical ancillas in the tensor-product state |0>.
      This syscall includes reset and is charged `reset_ns`; there is no
      separate reset opcode. The returned sites are uncorrelated with existing
      data. Preparation circuits may therefore apply H for |+>, or a CSS
      encoder for an encoded state. A measurement's `consumes` field or an
      explicit ReleaseAncilla returns these physical resources to the pool. *)
  | RequestAncilla of idx
      (** The symmetric release. Costs no qubit, no service and no magic — it exists so the VM and the prover
          learn when the ancillas stop being live. `count` and the site together name the range, exactly as
          `RequestAncilla` does. *)
  | ReleaseAncilla of idx
      (** The parametric rotation at the system layer. Carries the angle and the resource computed from the
          code: how many magic states, how many extraction rounds each injection costs, and how many syndrome
          bits that produces. The three numbers are `magic`, `rounds` and `bits` — not one aggregate — because
          a schedule needs the factory demand, the time and the decoder load separately. *)
  (* **`pneg` — without it, `+pi/8 P` and `-pi/8 P` are the same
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

let opkind_pretty = function
  | Gate1q g -> g
  | Gate2q g -> g
  | Measure b -> Printf.sprintf "measure  basis=%s" (basis_pretty b)
  | Route -> "route"
  | RequestMagic k -> Printf.sprintf "request_magic  state=%s" (magic_state_pretty k)
  | DecodeSyndrome r -> Printf.sprintf "decode_syndrome  rounds=%s" (pp (fold_pr r))
  | DecodeSyndromeInput (r, input) ->
      Printf.sprintf "decode_syndrome  rounds=%s  input_ns=%s ns" (pp (fold_pr r)) (pp (fold_pr input))
  | DecodeSyndromeStreamed (r, bits, window) ->
      Printf.sprintf "decode_syndrome  rounds=%s  bits=%s  streamed  window_ns=%s ns"
        (pp (fold_pr r))
        (pp (fold_pr bits))
        (pp (fold_pr window))
  | PauliFrameUpdate -> "pauli_frame_update"
  | PauliFrameTable -> "pauli_frame_update  table"
  | ParityRecord (v, n, m, bd, bits) ->
      (* The VM reads the number up to its first space.  A subtraction is therefore written without
         one; a plain sum keeps the spaces of the listings of record. *)
      let rec subtracts = function
        | Sub _ -> true
        | Add (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> subtracts a || subtracts b
        | _ -> false
      in
      let count = fold_pr bits in
      let written = pp count in
      Printf.sprintf "parity  bits=%s  \xe2\x8a\x95 %s < %s . (%s \xe2\x88\xa7 %s)"
        (if subtracts count then String.concat "" (String.split_on_char ' ' written) else written)
        v
        (pp (fold_pr n))
        (String.concat " \xe2\x88\xa7 " (List.map (fun b -> band_pretty b) bd))
        (pp (fold_pr m))
  | IdleExtract (p, r) ->
      Printf.sprintf "idle_extract  patches=%s  rounds=%s" (pp (fold_pr p)) (pp (fold_pr r))
  | RequestAncilla n -> Printf.sprintf "request_ancilla  count=%s" (pp (fold_pr n))
  | ReleaseAncilla n -> Printf.sprintf "release_ancilla  count=%s" (pp (fold_pr n))
  | PpmRotate r ->
      Printf.sprintf "ppm_rotate  angle=%spi/2^%s  magic=%s  rounds=%s  bits=%s"
        (if r.pneg then "-" else "")
        (pp (fold_pr r.pexp))
        (pp (fold_pr r.pmagic))
        (pp (fold_pr r.prounds))
        (pp (fold_pr r.pbits))
  | Premise n -> Printf.sprintf "premise  name=%s" n

(* A record parity's family band relocates with the op's `reads` and `writes`. *)
let map_parity_band f = function
  | ParityRecord (v, n, m, bd, bits) -> ParityRecord (v, n, m, List.map f bd, bits)
  | k -> k

type op = {
  kind : opkind;
  at : idx; (* start time, ns — the user's schedule *)
  sites : site list;
  writes : rec_band list (* record bands this op writes *);
  reads : rec_band list (* record bands it reads (a decode's input) *);
  consumes : site list;
  (* sites destroyed — a measured ancilla *)
  (* **The workspace an instruction consumes while it runs.**  A T
     factory consumes many ancilla qubits; they are taken
     into account and explicitly expressed in the syntax.  `sites` is where the result
     lands; `work` is what the production burned to get there.  Printed as `with …`.
     Separate from `sites`, not folded into it: the two have different lifetimes.  The
     result outlives the instruction and the workspace does not, so a single list would make
     `peakLive` unable to tell a 9-qubit output from an 819-qubit distillery. *)
  work : site list;
}

let mk ?(at = Lit 0) ?(sites = []) ?(writes = []) ?(reads = []) ?(consumes = []) ?(work = []) kind =
  { kind; at; sites; writes; reads; consumes; work }

(* The qubits an operation holds: a table update names targets and holds none. *)
let held_sites (o : op) = match o.kind with PauliFrameTable -> [] | _ -> o.sites

(* The program.  Five arms, as at the .qec layer. *)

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
  | Call of string * idx list * idx (* name, args, period *)
      (** **A runtime-guarded block — `when <record band>: <body>`.**

          The image of `QECProg.guard`, and it exists for the same reason: without it a guarded correction
          would have to be emitted unconditionally, which is a different program on exactly the outcomes where
          the guard does not fire. `CondFrame` shows the listing can carry a runtime condition — it names the
          bits it consumes in `reads` — but a single instruction's `reads` cannot scope a block, and a
          T-injection's S-correction is five instructions.

          The bands are a conjunction, and their XOR-parity is each one's value — the same reading
          `pauli_frame_update`'s `reads` has. *)
  | Guard of rec_band list * prog
      (** `when ¬<record band>, ...: <body>` - the body runs when every band's parity is 0: the outcome-0
          branch of a measurement. Like `Guard`, the bands are read before the body and a resource bound
          reserves the body as if it runs. *)
  | GuardNot of rec_band list * prog
      (** A dispatch - `case <selector>:` with arms `n:` (docs/design/DECLARED_TRIP_CLOCKS.md). Exactly the
          arm whose literal equals the selector runs, or none. The exact-order word walk of a synthesized
          rotation is what needs it: one item class per position. *)
  | Case of idx * (int * prog) list

(** [f] over every part of a program: each before the parts that it holds, those in their order. *)
let rec fold_prog (f : 'a -> prog -> 'a) (acc : 'a) (p : prog) : 'a =
  let acc = f acc p in
  match p with
  | Skip | Op _ | Call _ -> acc
  | Seq (a, b) -> fold_prog f (fold_prog f acc a) b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> fold_prog f acc b
  | Case (_, arms) -> List.fold_left (fun acc (_, b) -> fold_prog f acc b) acc arms

let nodes : prog -> int = fold_prog (fun n _ -> n + 1) 0

(** The names that the loops of a program bind. *)
let binders (p : prog) : string list =
  List.rev (fold_prog (fun acc p -> match p with ForRange (v, _, _, _, _) -> v :: acc | _ -> acc) [] p)

let rec has_call : prog -> bool = function
  | Skip | Op _ -> false
  | Seq (a, b) -> has_call a || has_call b
  | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> has_call b
  | Case (_, arms) -> List.exists (fun (_, b) -> has_call b) arms
  | Call _ -> true

(** Listing tables: constants the compiler derived (certified word codes, per-item spans and their per-depth
    sums) and signs off with the listing. The lowering registers them; the renderer prints the ones a listing
    reads as `table NAME = [n0, n1, ...]`. *)
let listing_tables : (string, int array) Hashtbl.t = Hashtbl.create 8

let register_table (name : string) (entries : int array) = Hashtbl.replace listing_tables name entries

(** Set-bit certificates (`table-cert`): `certificate T pop=P pos=Q base=B width=W` lines, printed after the
    listing tables when the listing reads P; the VM ties P and Q to the bounded table T. *)
let certificates : string list ref = ref []

let register_certificate (line : string) =
  if not (List.mem line !certificates) then certificates := !certificates @ [ line ]

let rec clock_has_sum (per : idx) =
  match per with
  | Sum _ -> true
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      clock_has_sum a || clock_has_sum b
  | _ -> false

(** `step` or `every`: a period that mentions the loop's own binder or sums a clock is a declared step. *)
let declared_step (v : string) (per : idx) = mentions v per || clock_has_sum per

let mk_seq a b = match (a, b) with Skip, x -> x | x, Skip -> x | x, y -> Seq (x, y)
let seq_all ps = List.fold_left mk_seq Skip ps
let site_indices (s : site) : idx list = s.sidx :: Option.to_list s.shi
let band_indices (b : rec_band) : idx list = [ b.rbase; b.rlen ]

(** The indices of an operation's kind, each with the name that is bound in it alone: the step of a parity. *)
let kind_indices : opkind -> (string option * idx) list = function
  | Gate1q _ | Gate2q _ | Measure _ | Route | RequestMagic _ | PauliFrameUpdate | PauliFrameTable | Premise _
    ->
      []
  | RequestAncilla n | ReleaseAncilla n | DecodeSyndrome n -> [ (None, n) ]
  | DecodeSyndromeInput (a, b) | IdleExtract (a, b) -> [ (None, a); (None, b) ]
  | DecodeSyndromeStreamed (a, b, c) -> [ (None, a); (None, b); (None, c) ]
  | PpmRotate r -> [ (None, r.pexp); (None, r.pmagic); (None, r.prounds); (None, r.pbits) ]
  | ParityRecord (v, n, mask, bands, bits) ->
      (None, n) :: (None, bits) :: List.map (fun e -> (Some v, e)) (mask :: List.concat_map band_indices bands)

(* Map numeric fields without changing names, registers, ownership or control.
   Callers introducing private variables must establish capture freedom first. *)
let map_indices e body =
  let site s = { s with sidx = e s.sidx; shi = Option.map e s.shi } in
  let band b = { b with rbase = e b.rbase; rlen = e b.rlen } in
  let kind = function
    | RequestAncilla n -> RequestAncilla (e n)
    | ReleaseAncilla n -> ReleaseAncilla (e n)
    | DecodeSyndrome n -> DecodeSyndrome (e n)
    | DecodeSyndromeInput (n, t) -> DecodeSyndromeInput (e n, e t)
    | DecodeSyndromeStreamed (n, b, w) -> DecodeSyndromeStreamed (e n, e b, e w)
    | IdleExtract (n, r) -> IdleExtract (e n, e r)
    | PpmRotate r ->
        PpmRotate { r with pexp = e r.pexp; pmagic = e r.pmagic; prounds = e r.prounds; pbits = e r.pbits }
    | ParityRecord (v, n, m, bd, bits) -> ParityRecord (v, e n, e m, List.map band bd, e bits)
    | k -> k
  in
  let rec walk = function
    | Skip -> Skip
    | Op o ->
        Op
          {
            kind = kind o.kind;
            at = e o.at;
            sites = List.map site o.sites;
            work = List.map site o.work;
            consumes = List.map site o.consumes;
            reads = List.map band o.reads;
            writes = List.map band o.writes;
          }
    | Seq (a, b) -> Seq (walk a, walk b)
    | ForRange (v, lo, hi, period, b) -> ForRange (v, e lo, e hi, e period, walk b)
    | Guard (bs, b) -> Guard (List.map band bs, walk b)
    | GuardNot (bs, b) -> GuardNot (List.map band bs, walk b)
    | Case (sel, arms) -> Case (e sel, List.map (fun (k, b) -> (k, walk b)) arms)
    | Call (name, args, at) -> Call (name, List.map e args, e at)
  in
  walk body

let has_prefix prefix s =
  String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

(** The register an extraction gadget works on, by its name. *)
let extraction_role name =
  if name = "surfaceRound" || has_prefix "surfaceRound__" name then Some RData
  else if name = "surfaceRoundLogicalAncilla" || has_prefix "surfaceRoundLogicalAncilla__" name then
    Some RAncPatch
  else None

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

(** What a declaration must state. The totals a reviewer needs to check SSA bounds and resource claims without
    reading the body: how many classical bits, ancilla qubits and data qubits this gadget uses. Computed from
    the body, so the body cannot contradict it. *)
type totals = { t_data : idx; t_anc : idx; t_c : idx; t_syn : idx }

(** The bracket, exactly as `.prog` writes it. *)
let totals_pretty (t : totals) : string =
  Printf.sprintf "[data: %s, ancilla: %s, c: %s, syndrome: %s]"
    (pp (fold_pr t.t_data))
    (pp (fold_pr t.t_anc))
    (pp (fold_pr t.t_c))
    (pp (fold_pr t.t_syn))

type gadget = { gname : string; gformals : string list; gspan : idx; gbody : prog; gtotals : totals }

type sys_file = {
  (* The machine parameters, as the `#` header lines.
       They are not decoration: `QParamSys/Parser.lean`'s `SysHeader` parses them,
       and `QParamSpecSys` cannot state a factory-supply or backlog invariant without them.
       Every `#guard` in `Examples/SystemDemos/Proof.lean` that reads `.header.d`, `.react`,
       `.factories` or `.holds` fails against a listing without them.
       Carried as text, not as a record, because the machine model lives above this module;
         the compiler derives the lines from the code and the machine it was given. *)
  mhdr : string list;
      (* The authored machine block, `machine { … }`.  The compiler does not invent it:
       it is carried from the source's own `machine` declaration, the same
       way `code` and `witness` are, so a regeneration cannot silently drop it.  Empty
       unless the source declares one: a machine nobody authored must not appear. *)
  mblock : string list;
      (* The authored obligation block, `spec { … }` — the bounds this listing
       claims, carried verbatim from the source's own `spec { … }` declaration the
       same way `mblock` carries the machine.  It is never computed here, and
       that is the whole point: `#sys_resource` checks the listing against these
       numbers, so a compiler that derived them would be checking the schedule
       against itself.  Empty unless the source declares one: an obligation
       nobody authored must not appear. *)
  sblock : string list;
  params : string list;
  witness : (string * int) list;
  gadgets : gadget list;
  body : prog;
  ftotals : totals;
}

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
type spec_layout = {
  machine_input : string list;
  before : string list;
  gadget_spec : (string * string) list;
  program_spec : string list;
}
