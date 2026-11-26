(* ────────────────────────────────────────────────────────────────────────────
   RULE TABLE R1 :  .qppm  →  .qec

   SEVENTEEN CONSTRUCTORS in the OCaml QPPM AST. Every constructor has a row or a
   NAMED refusal.  There is NO CATCH-ALL — a catch-all is what lets a new
   constructor lower to `Skip`, costing nothing, the day it is added.

     R1.1  nop            → Skip
     R1.2  app            → mk_seq (skip-absorbing)
     R1.3  forRange       → ForRange, SAME binder, SAME bounds, body ONCE
     R1.4  forRangeH      → ForRange (same: foldr and foldl give the same trips)
     R1.5  forRangeDown   → ascending nest + one-trip binder, ORDER-FAITHFUL
     R1.6  ite            → Iverson-bracketed one-trip loops
     R1.7  call           → Call — ONE NODE, never inlined
     R1.8  cond           → complete Guard body, or direct CondFrame
     R1.9  measP          → the scoped surgery block
     R1.10 meas           → canonical singleton Z surgery
     R1.11 prepMagic T/CCZ→ explicit allocation and encoded Magic delivery
     R1.12 prepMagic Y+   → explicit allocation and stabilizer-state preparation
     R1.13 ppmRot         → retained PpmRot with its resource fields
     R1.14 frameP         → Frame
     R1.15 frameC         → REFUSED: the OCaml representation omits its signed angle
     R1.16 gate | rot     → REFUSED: requires gate-to-PPM lowering first
     R1.17 embed          → checked data placement, preserving child control structure

   FormalRV/Compile/README.md documents the proof boundary: CanonicalProduct
   and CanonicalSurgery verify local constructions, not an executable mirror
   of this complete OCaml lowering.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Qppm_ast
open Qec_ast

exception Refuse1 of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refuse1 s)) fmt

(* ── §1.  BANDS — the flat-wire → family[block][logical] bridge.       [A5] ── *)

(** A flat wire range belonging to one code family. At k=1, wire i is family[i][0].
    At larger k, block and logical indices use quotient and remainder. *)
type band_map =
  { fam : string           (* the family name, e.g. "LogicData" *)
  ; base : idx             (* where this family's patches start *)
  ; per_block : int }      (* logical qubits per block — k *)

(** A5a/A5d: resolve a flat index into (block, logical). Both literal and symbolic
    indices support k>1 codes through the QEC index language's division/modulo forms. *)
let band_resolve (b : band_map) (reg : string) (e : idx) : idx * idx =
  if b.per_block = 1 then (e, Lit 0)
  else
    match fold e with
    | Lit v -> (Lit (v / b.per_block), Lit (v mod b.per_block))
    (* A SYMBOLIC INDEX IN A k>1 FAMILY RESOLVES NOW.  The refusal here said the
       split "is (e / k, e mod k), and IdxExpr is lit|var|add|sub|mul|pow — it has
       NEITHER div NOR mod".  That was exactly right, and it stopped being true when
       those two arms were added for `testBit`: the split is simply written out.
       `reg` stays in the signature because a family whose per-block layout is NOT
         a flat quotient will need to refuse by name again. *)
    | e' ->
        ignore reg;
        (fold (Div (e', Lit b.per_block)), fold (Mod (e', Lit b.per_block)))

(* `prepare_qec --wires-per-block N`: a data block holds N wires, on its labels 0 .. N - 1, and its
   labels from N up hold no wire.  For a code whose last labels are not to be used: the residual
   pairs of a lifted-product code (Lp_canonical), which a surgery window on a column or row also
   measures.  Unset: every label, the code's k. *)
let wires_per_block : int option ref = ref None
let data_per_block (code : Code.block) : int =
  let k = Code.logical_per_block code in
  match !wires_per_block with
  | None -> k
  | Some n when n >= 1 && n <= k -> n
  | Some n -> failwith (Printf.sprintf "--wires-per-block %d: a block of `%s` has %d labels" n code.Code.name k)

(* ── §2.  THE LOWERING CONTEXT — every floorplan and cost decision, NAMED. ── *)

(** One outcome a unit produces, in the form a LATER READER can match against.

    [esrc] is the SOURCE slot index the producing statement wrote, in the names
    visible where the export is held — a gadget's own formals while it is being
    lowered, the caller's expressions once a call site has instantiated it.
    [ebnd] is the loop binder it varies over, if any, with that loop's range.
    [eband] is the `.qec` band the outcome actually landed in, and [edepth] the
    loop depth its WRITER was bound at — which is what `shift_rec` needs, and
    tagging a resolved selector with the READER's depth instead double-shifts it. *)
type cexport =
  { esrc : idx
  ; esrc_reg : Qppm_ast.creg
  ; emaybe_written : bool
  ; eopaque : bool
  ; eunsupported_escape : string option
  ; ebnd : (string * idx * idx) option
  ; eband : band
  ; edepth : int }

(* Source ancilla names are global across calls. Entries are newest first;
   an uncertain writer prevents a later read from falling back to an old port. *)
type aexport =
  | PreparedPort of idx * idx * int
  | UncertainPort of idx option * string

and ctx =
  { code : Code.block            (* THE USER'S CODE.  Every derived number
                                    below is a function of THIS.        [A6] *)
  ; q_band : band_map
  ; layout : Code_layout.t option
  (* THE ENCODED-ANCILLA REGISTER.  It has a CODE, like `q_band` does - a magic port
     is a code block and a reader must be told which code the factory emits into.
     The PHYSICAL ancilla has no `band_map` because it is not addressed by block: it
     is raw space, named only by band. *)
  ; lanc_band : band_map
  ; emit_corridor : bool         (* request/release around a merge *)
  ; free_after_y_prep : bool     (* see R1.12 *)
  (* SYMBOLIC, NOT `int`.  A call inside `for v in lo..hi` must advance the
     caller's cursor by `(hi - lo) * W` — a number no `int` can hold.  With an
     int cursor every trip of a loop wrote the SAME band, which is the SSA
     defect measured on MeasAdder. *)
  (* TWO CLASSICAL CURSORS, because there are TWO REGISTERS.  `syndrome[i]`
     is decoder input; `c[i]` is the algorithm's answers.  Sharing one cursor
     kept them apart only by accident of ordering; separate registers are
     separate index spaces and each is SSA in its own. *)
  ; mutable syn_next : idx       (* syndrome[] - A8c/A8d *)
  ; mutable c_next : idx         (* c[] - the upper layer's own register *)
  (** **WHERE EACH `.qppm` OUTCOME SLOT LANDED IN THE `.qec`.**   [owner, 2026-09-04]

      Keyed by the SOURCE slot's printed form (`m[0]`, `c[cb]`), valued by the `.qec` selector the
      measurement that wrote it produced.  LAST WRITER WINS, and it must: 6,122 slots in the
      corpus are rewritten within one unit — `m[0]`/`m[1]` are scratch names reused every loop
      trip — so this is SSA renaming, not a table built once.
      A LOOP BODY GETS A COPY, which is the right scope: a binding made inside a trip does not
        escape it, and `{ c with … }` gives that for free. *)
  ; mutable c_slots : (string * Qec_ast.csel) list
  (** **WHERE EVERY OUTCOME THIS UNIT PRODUCES CAN BE FOUND BY A LATER
      READER — INCLUDING ONE IN ANOTHER GADGET.**                [2026-09-04]

      `c_slots` IS KEYED ON THE PRINTED SOURCE SLOT AND STARTS EMPTY IN EVERY
        GADGET, so a consumer in gadget B could never find a producer in gadget A.
        `of_csite` then fell through to its unbound arm and fabricated a ONE-BIT
        selector at the raw source index, which `shift_rec` promptly rebased by
        the CONSUMER's own output cursor.  Measured on the review's probe:
        `mxDescending(1,0,1,40)` then `ventCorrectAt(40,1,1,1,1)` — both naming
        source `c[40]` — produced `c[9,12)` and read `c[52]`, a bit nobody wrote.
        96 such sites in `Gidney2025` and `CainXu2026`.

      THIS IS THE OTHER HALF: the source INDEX EXPRESSION a producer wrote, kept
        beside the `.qec` band it landed in, so a call site can INSTANTIATE it in
        the caller's own names.  `c_slots` answers "did I write this exact slot";
        this answers "did anything I called write a slot that this expression
        denotes", which is the question a cross-gadget read asks.
      A LIST, MOST RECENT FIRST — last writer wins, exactly as `c_slots` does. *)
  ; mutable c_exports : cexport list
  (** The loop binders this context is lowering inside, with their ranges.  Used
      ONLY to discharge "the solved binder value is inside the producer's range":
      an export match that cannot be shown in range is REFUSED and the slot stays
      counted.  Under-resolving is safe; over-resolving is a silent wrong band. *)
  ; mutable c_binders : (string * idx * idx) list
  (* TWO CURSORS, BECAUSE TWO REGISTERS.  Sharing one made a surgery corridor and a
     T-port consecutive in a single space, so `merge … with LogicalAncilla[1,6)` and
     `magic |T> -> LogicalAncilla[0,1)` read as neighbours in one register when they
     are not in the same register at all. *)
  ; mutable anc_next : idx       (* PHYSICAL ancilla: corridors, syndrome space *)
  ; mutable lanc_next : idx      (* LOGICAL ancilla: encoded ancilla blocks *)
  ; mutable src_next : idx       (* SOURCE cells for host-input selection bits (`mask=input`), relative *)
  ; src_base : idx               (* where those cells start: `rv_srcbase` in a gadget, 0 in the program *)
  (* THE SOURCE'S ANCILLA-SLOT NAMESPACE, MAPPED INTO THE ALLOCATOR'S. [M2]

     THEY WERE THE SAME REGISTER WITH NO COORDINATION, AND THEY COLLIDED.
       `.qppm` writes `prepare |T> -> anc[0+6]` and then
       `measure Z q[a] Z anc[0+6]`, so `anc[6]` is a LOGICAL HELPER PATCH named
       by the user.  Meanwhile the local plan hands out `anc[1,9)` as a
       MERGE'S ROUTING CHAIN from the same cursor and the same register.  In
       primer both are live at once: the chain occupying tiles 1..8 IS, by
       index, the helper patch `anc[1]` .. `anc[8]` that three merges measure
       against.

     AND NOTHING EVER ALLOCATED THE HELPER AT ALL.  The emitted `.qec` read

           1 magic |T>
           alloc ancilla[42,47)
           merged2 T6 = merge Z[Q[a][0]] Z[anc[6][0]] with ancilla[42,47)

       - the magic names no destination, the only `alloc` is the merge's chain,
       and `anc[6]` is measured without ever being brought online.

     THE FIX IS A BINDING, NOT A CONVENTION.  Owner: *"The only reusable
       Resource is data qubits!  Everything else are maintained by VM and must
       follow SSA."*  So the COMPILER owns the `anc` index space: a `prepare`
       allocates a fresh 1-tile patch and BINDS the source's slot to it, and
       every later factor naming that slot RESOLVES through the binding.  A
       re-`prepare` of the same source slot allocates a fresh patch and rebinds
       - which is exactly what SSA renaming means. *)
  (* THE WIRE OFFSET AN `@ shift(e)` BLOCK IS UNDER.  A shift is an operation on the
     SOURCE's FLAT index, applied BEFORE `band_resolve` turns it into
     `family[block][logical]`. *)
  ; mutable wire_off : idx
  (* Each binding remembers the LOOP DEPTH it was made at (`lfactor.bound_depth`):
     the loop rule shifts a factor's patch by exactly the loops its `prepare` sat
     inside, which its value cannot say. *)
  ; mutable anc_env : aexport list
  ; effects : Qppm_effects.table
  ; call_signatures : (string * Call_summary.signature) list
  (* HOW MANY LOOP BODIES THIS CONTEXT IS INSIDE.  0 at a unit's top level; each
     loop rule lowers its body in a sub-context one deeper.  Not a cursor: nothing
     advances it, and `if` branches (R1.6) stay at their parent's depth because
     their separate source-binding contexts keep the same depth and are never shifted. *)
  ; depth : int
  (* Kept for the legacy report shape; unprepared ports are now refused. *)
  ; mutable anc_unprepared : int
  ; mutable blk_next : int }     (* merged-block names: T0, T1, ...  *)

(* THE DATA FAMILY IS `data`.  It defaulted to `Q`, so the `.qec` addressed logical
   data qubits as `Q[a][0]` while the `.sysprog` called the same objects `data[i]` -
   one resource, two names, one layer apart. *)
(* ── A CODE BLOCK IS `LogicData`.                            [owner, QEC layer] ──

   Owner: *"At QEC layer, all code blocks should be named after LogicData, with index
   convention LogicData0, LogicData1, LogicData2 … with type defined by user such as
   Surfacecode."*

   So the family is `LogicData` and a block is `LogicData[i]` - which is what
   `LogicData0`, `LogicData1` spell out.  The TYPE stays the user's: it comes from the
   `codes:` declaration (`Surface`, `merged2`, whatever the file declares), never from
   the compiler.

   THIS IS NOT THE `.sysprog`'s `data`, AND THE DIFFERENCE IS THE POINT.  At the QEC
     layer the thing being addressed is a LOGICAL CODE BLOCK - `LogicData[a][0]` is
     block `a`'s logical qubit 0, an encoded qubit made of `n` physical ones.  At the
     system layer `data[i]` is one PHYSICAL data qubit.  They were both called `data`,
     which read as one register at two layers when they are two different objects; the
     `.qec` factor `Z[data[a][0]]` and the listing's `data[54]` are not the same kind
     of thing and no longer share a name. *)
(* ── `LogicalAncilla` AT THE QEC LAYER.                        [owner] ──

   Owner: *"you should also call it LogicalAncilla when there is a magic state
   distillation!!  `ancilla` just means physical ancilla."*

   And it is right of EVERY ancilla at this layer, not only the magic port: the `.qec`
   has no physical qubits in it at all.  `alloc ancilla[0,5)` allocates TILES - whole
   code blocks used as a routing chain; `Z[ancilla[0][0]]` is a logical operator on an
   encoded ancilla; `magic |T> -> ancilla[0,1)` names the code block the factory's
   state lands on.  Every one of those is a LOGICAL ancilla.

   SO THE LAYERS NOW SEPARATE FOUR THINGS, NOT TWO:

       .qec       LogicData[i]        an encoded data qubit (a code block)
                  LogicalAncilla[i]   an encoded ancilla    (a code block)
       .sysprog   data[i]             one physical data qubit
                  ancilla[i]          one physical ancilla qubit

   `ancilla` unqualified now means exactly one thing - a physical ancilla qubit - and
   it appears only in the listing, where that is the only kind there is. *)
let ctx_of_code ?(fam = "LogicData") (code : Code.block) : ctx =
  { code
  ; layout = None
  ; q_band = { fam; base = Lit 0; per_block = data_per_block code }
  (* The family a helper patch is addressed under.  `Z[ancilla[42][0]]`, not
     `Z[anc[42][0]]` - the same register, spelled the same way everywhere. *)
  ; lanc_band = { fam = "LogicalAncilla"; base = Lit 0; per_block = 1 }
  ; emit_corridor = true
  ; free_after_y_prep = false
  ; syn_next = Lit 0
  ; c_next = Lit 0
  ; c_slots = []
  ; c_exports = []
  ; c_binders = []
  ; anc_next = Lit 0
  ; lanc_next = Lit 0
  ; src_next = Lit 0
  ; src_base = Lit 0
  ; wire_off = Lit 0
  ; anc_env = []
  ; effects = []
  ; call_signatures = []
  ; depth = 0
  ; anc_unprepared = 0
  ; blk_next = 0 }

let resource_cursors (c : ctx) : Resource_frame.t =
  {syndrome=c.syn_next;physical=c.anc_next;logical=c.lanc_next;records=c.c_next;source=c.src_next}

let set_resource_cursors (c : ctx) (r : Resource_frame.t) =
  c.syn_next <- r.syndrome; c.anc_next <- r.physical;
  c.lanc_next <- r.logical; c.c_next <- r.records; c.src_next <- r.source

(* ── §3.  Leaves. ─────────────────────────────────────────────────────────── *)

(** The key a `.qppm` outcome slot is remembered under — its printed form, folded, so `m[0+0]`
    and `m[0]` are one slot. *)
let slot_key (s : csite) : string =
  Qppm_ast.creg_pretty s.creg ^ "[" ^ pp (fold (of_gexpr s.cidx)) ^ "]"

(** Remember where a measurement's outcome landed.  PREPENDED, so the lookup finds the LAST
    writer first — see `ctx.c_slots`. *)
let bind_slot (c : ctx) (s : csite) (sel : Qec_ast.csel) : unit =
  c.c_slots <- (slot_key s, sel) :: c.c_slots;
  (* AND THE SAME BINDING IN THE FORM A CROSS-GADGET READER CAN USE.  Only a
     `CRec` band is exportable: `SelSeam` names bits R2 owns and has no index a
     caller could instantiate. *)
  match sel with
  | Qec_ast.SelBits (Qec_ast.CRec, bd, d) ->
      c.c_exports <-
        { esrc = fold (of_gexpr s.cidx); esrc_reg = s.creg; emaybe_written = false
        ; eopaque = false; eunsupported_escape = None; ebnd = None; eband = bd; edepth = d }
        :: c.c_exports
  | _ -> ()

(** THE GUARD'S `.qec` SELECTOR — resolved against the measurement that wrote the slot.

    IT USED TO BE `of_gexpr s.cidx`: the `.qppm` index passed through VERBATIM into a `.qec`
      `c[...]`, dropping the register and ignoring where the outcome actually landed.  `when m[1]`
      became `frame on c[1]` while the measurement had written `c[bits*84, bits*84+3)`, so
      `check_bits` reported the guard reading a bit nothing wrote — on 6 of 24 listings.

    AN UNBOUND SLOT IS NEVER GUESSED.  A slot no measurement in the same unit wrote is a
      record measured outside the unit (a caller's, or the program's input).  The old
      pass-through printed the raw source index, bits no statement writes, and so deleted the
      correction.  Such a read now names the cell of the source record register (`SelSrc`), which
      every write of that register stores; R1 refuses it only while the register is off, and
      [compile] then turns the register on and lowers again. *)
(** **THE SOURCE SLOTS NO PRODUCER IN THIS UNIT ACCOUNTS FOR.**  [2026-09-04]

    `of_csite` resolves a guard against the measurement that wrote its slot —
    within the unit, and, since the export map, across a call the unit itself
    makes.  What it CANNOT resolve is a read inside a CALLEE whose producer is a
    sibling call in the caller: a gadget body is lowered ONCE, independently of
    every call site, so the band it should name does not exist yet.  Those slots
    keep a pass-through selector and are counted (`drops.outcome_slot`) — and now
    NAMED, because a count says how many and never which. *)
let unresolved_slots : (string, unit) Hashtbl.t = Hashtbl.create 8

(** THE SOURCE RECORD REGISTER.  A register listed in [store_regs] is kept in the `.qec`
    itself, cell by source index: every measurement into it stores its outcome (`StoreSrc`), and
    every conditional frame or runtime guard that reads it reads the cell (`SelSrc`), whether or
    not the static lookup could name the writer's bits.  A gadget is lowered once,
    on its own, so a read of a record measured outside it names the cell by the source index its
    own formals give: nothing is supplied by a caller, and no call is inlined.  [compile] turns a
    register on only when a read the static lookup cannot resolve needs it ([store_wanted]), so
    every other artifact is unchanged.  Which reads use the cell then depends only on the kept
    registers, not on how far the lookup gets, and the Lean layout makes the same choice
    (`LayoutDerive`).  A parity family keeps its per-trip bands. *)
let store_regs : Qppm_ast.creg list ref = ref []
let store_wanted : Qppm_ast.creg list ref = ref []

(** The store a write of [dst] adds when its register is kept in the source record register. *)
let store_after (dst : csite) (sel : Qec_ast.csel) (p : prog) : prog =
  if List.mem dst.creg !store_regs then
    let index=fold(of_gexpr dst.cidx) in
    (match sel with SelSrc(r,i) when r=dst.creg && i=index -> p
     | _ -> Seq (p, Stmt (Qec_ast.StoreSrc (dst.creg, index, sel))))
  else p

(** Is [k] provably inside `[lo, hi)` given the binder ranges [bs] in scope?

    CONSERVATIVE BY CONSTRUCTION.  `Gexpr.extremes` closes `k` over each
    enclosing binder in turn; the answer is accepted only when both endpoints
    then compare as literals or as equal residual expressions plus literal offsets.
    A zero residual is below every natural residual. These are the offset inequalities
    proved by Lean's SymbolicSelectorRange.leq_sound.
    Anything else is `false`, and the caller leaves the slot counted. *)
let idx_in_range (bs : (string * idx * idx) list) (k : idx) (lo : idx) (hi : idx) : bool =
  let rec offset = function
    | Lit n -> (Lit 0, n)
    | Add (a, Lit n) -> let base, k = offset a in (base, checked_add k n)
    | Add (Lit n, a) -> let base, k = offset a in (base, checked_add n k)
    | a -> (a, 0) in
  let le a b =
    let abase, ak = offset (norm (fold a)) in
    let bbase, bk = offset (norm (fold b)) in
    (abase = bbase || abase = Lit 0) && ak <= bk in
  let ge a b = le b a in
  match k with
  (* THE COMMON CASE, AND THE ONE THAT CARRIES THE CORPUS: the solved trip IS an
     enclosing loop's binder, so the obligation is RANGE CONTAINMENT — the reader's
     trips are a subset of the writer's.  `[0, W)` inside `[0, W)` discharges by
     syntactic equality, which `W - 1 < W` never would: `fold` is a normaliser, not
     an arithmetic decision procedure, and asking it to settle a monus inequality
     is how a discharge quietly starts returning `false` for everything. *)
  | Var u when List.exists (fun (v, _, _) -> String.equal v u) bs ->
      let _, ulo, uhi = List.find (fun (v, _, _) -> String.equal v u) bs in
      ge ulo lo && le uhi hi
  | _ ->
      (* Otherwise close `k` over every binder in scope and compare endpoints. *)
      let close (l, h) (v, blo, bhi) =
        match (Gexpr.extremes ~v ~lo:blo ~hi:bhi l, Gexpr.extremes ~v ~lo:blo ~hi:bhi h) with
        | Some (l', _), Some (_, h') -> (l', h')
        | _ -> (l, h)
      in
      let kmin, kmax = List.fold_left close (k, k) bs in
      let lt a b = le (Add (a, Lit 1)) b in
      ge kmin lo && lt kmax hi

let subst_band (e : (string * idx) list) (b : band) : band =
  { lo = fold (subst_idx e b.lo); hi = fold (subst_idx e b.hi) }

(* An exported trip is bound in its source index and outcome band, but not in
   its bounds. Rename before inserting caller actuals or the caller record base:
   later trip selection must not substitute inside those caller expressions. *)
let protect_export_binder (bindings : (string * idx) list) (base : idx) (e : cexport) =
  let incoming = base :: List.map snd bindings in
  match e.ebnd with
  | Some (binder, lo, hi) when List.exists (mentions binder) incoming ->
      let avoid = e.esrc :: e.eband.lo :: e.eband.hi :: lo :: hi ::
        incoming @ List.map (fun (name, _) -> Var name) bindings in
      let rec fresh i =
        let name = "rv_export" ^ string_of_int i in
        if name = binder || List.exists (mentions name) avoid then fresh (i + 1) else name in
      let renamed = fresh 0 in
      let substitution = [binder, Var renamed] in
      {e with esrc = fold (subst_idx substitution e.esrc);
        eband = subst_band substitution e.eband; ebnd = Some (renamed, lo, hi)}
  | _ -> e

(* Only an injective affine source index has the single-trip export that this
   representation supports. A constant slot needs the last executed iteration. *)
let export_step (v : string) (src : idx) : int option =
  let n x = norm (fold x) in
  let at k = n (subst_idx [ (v, Lit k) ] src) in
  match fold (Sub (at 1, at 0)) with
  | Lit st when st > 0 && n src = n (Add (at 0, Mul (Lit st, Var v))) -> Some st
  | _ -> None

(* An uncertain newest writer must block an older binding. Only proven range
   separation permits skipping it; unknown or possibly-empty loops need a phi. *)
let export_may_alias (c : ctx) (read : idx) (e : cexport) : bool =
  if e.eopaque then true else
  let close bounds (v, lo, hi) = match bounds with
    | None -> None
    | Some (l, h) ->
        (match Gexpr.extremes ~v ~lo ~hi l, Gexpr.extremes ~v ~lo ~hi h with
         | Some (l', _), Some (_, h') -> Some (l', h')
         | _ -> None) in
  let source = match e.ebnd with
    | None -> Some (e.esrc, e.esrc)
    | Some b -> close (Some (e.esrc, e.esrc)) b in
  let source = List.fold_left close source c.c_binders in
  let target = List.fold_left close (Some (read, read)) c.c_binders in
  let after a b = Nat_inequality.le (Add(b,Lit 1)) a in
  let separated = e.ebnd = None && (after e.esrc read || after read e.esrc) in
  if separated then false else match source, target with
  | Some (sl, sh), Some (tl, th) -> not (after sl th || after tl sh)
  | _ -> true

(** MATCH A READ AGAINST ONE EXPORT.  For a binder-free export this is
    equality of the folded source expressions.  For an export written inside a
    loop the source index is affine in that binder, so the binder value is solved
    and then VERIFIED BY RE-SUBSTITUTION — an identity, not a pattern guess — and
    the range obligation is discharged separately. *)
let export_selector (c : ctx) (reg : Qppm_ast.creg) (read : idx) (e : cexport) : Qec_ast.csel option =
  let n x = norm (fold x) in
  let result = if reg <> e.esrc_reg || e.eopaque ||
      Option.is_some e.eunsupported_escape then None else match e.ebnd with
  | None ->
      if n read = n e.esrc then
        Some (Qec_ast.SelBits (Qec_ast.CRec, e.eband, e.edepth))
      else None
  | Some (v, lo, hi) -> (
      let at k = n (subst_idx [ (v, k) ] e.esrc) in
      let s0 = at (Lit 0) in
      match export_step v e.esrc with
      | Some st ->
          let kv = fold (Div (fold (Sub (read, s0)), Lit st)) in
          let checked candidate =
            if at candidate = n read && idx_in_range c.c_binders candidate lo hi
            then Some candidate else None in
          (* Prefer the arithmetic inverse. A reader's in-scope binder is also
             a candidate, useful when natural division does not normalize away.
             Both candidates must pass the same identity and range checks. *)
          let selected = match checked kv with
            | Some _ as found -> found
            | None -> List.find_map (fun (name, _, _) -> checked (Var name)) c.c_binders in
          Option.map (fun chosen ->
            Qec_ast.SelBits
              (Qec_ast.CRec, subst_band [ (v, chosen) ] e.eband, e.edepth)) selected
      | _ -> None) in
  result

(** A read the static lookup cannot resolve reads its cell of the source record register,
    which holds the source's latest write, whichever statement made it.  While the register is
    off, the read requests it and is refused; [compile] then turns it on and lowers again. *)
let source_register_read (reg : Qppm_ast.creg) (read : idx) (why : string) : Qec_ast.csel =
  if List.mem reg !store_regs then Qec_ast.SelSrc (reg, read)
  else begin
    if not (List.mem reg !store_wanted) then store_wanted := reg :: !store_wanted;
    refuse "%s; the read needs the source record register" why
  end

let match_export (c : ctx) (reg : Qppm_ast.creg) (read : idx) (e : cexport) : Qec_ast.csel option =
  let result = export_selector c reg read e in
  if reg = e.esrc_reg && result = None && export_may_alias c read e then
    Some (source_register_read reg read (Printf.sprintf
      "source outcome %s[%s] may alias a newer write (%s); selecting its latest value requires proven index separation or last-writer/SSA phi resolution"
      (Qppm_ast.creg_pretty reg) (pp read)
      (match e.eunsupported_escape with Some why -> why ^ "; writer " ^ pp e.esrc ^
           (match e.ebnd with None -> "" | Some(v,lo,hi) ->
             " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi)
       | None -> if e.ebnd = None then "source index " ^ pp e.esrc
           else "trip membership or source-index inversion is unproved for writer " ^ pp e.esrc ^
             (match e.ebnd with None -> "" | Some(v,lo,hi) ->
               " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi))))
  else if Option.is_some result && e.emaybe_written then
    Some (source_register_read reg read (Printf.sprintf
      "source outcome %s[%s] may be unwritten because its latest producer is runtime-guarded; reading it outside that guard requires SSA phi/old-value selection"
      (Qppm_ast.creg_pretty reg) (pp read)))
  else result

(** Carry the exports a loop BODY produced up into the enclosing context, with
    the same rebase `shift_rec` applied to the program and the trip binder
    recorded so a later reader can solve for it.

    THE DEPTH IS RE-TAGGED TO THE PARENT'S.  `shift_rec` moves a selector iff
      its recorded depth is DEEPER than the level being shifted; an export lifted
      out of a loop has already been rebased here, so leaving it at the body's
      depth would let the next enclosing loop shift it a second time. *)
let lift_exports ?unsupported ?last_value (c : ctx) (sub : ctx) (v : string) (lo : idx) (hi : idx) (base : idx) : unit =
  let fresh =
    let n = List.length sub.c_exports - List.length c.c_exports in
    if n <= 0 then [] else List.filteri (fun i _ -> i < n) sub.c_exports
  in
  let fresh = if fold (Sub (hi, lo)) = Lit 0 then [] else fresh in
  (* A nonempty loop with a fixed, unconditional source-write footprint can
     export its final iteration. Preserve an inner binder and specialize only
     the outer record offset. Requiring the WHOLE footprint to be invariant
     prevents a varying earlier write from superseding an invariant later one
     on a different trip. Optional writers still need old-value selection. *)
  let fixed_footprint e =
    not e.emaybe_written && not e.eopaque && e.eunsupported_escape = None &&
    not (mentions v e.esrc) &&
    (match e.ebnd with
     | None -> true
     | Some (inner, lower, upper) ->
         inner <> v && not (mentions v lower) && not (mentions v upper)) in
  let final_iteration = (unsupported = None || Option.is_some last_value) &&
    idx_in_range c.c_binders lo lo hi &&
    List.for_all fixed_footprint fresh in
  (* Exports are grouped by body position, whereas execution orders iteration
     before body position. An earlier body write in a LATER trip can supersede
     this export (for example c[i] followed by c[i+1], then an escaping c[1]).
     Identical injective source expressions can only collide in the same trip;
     otherwise require disjoint ranges before preserving this summary's priority.
     Put the binder on the export as well as on the read context: the ordinary
     pointwise i <> i+1 shortcut is not separation between different trips. *)
  let range_context = { c with c_binders = (v, lo, hi) :: c.c_binders } in
  let multiple_trips = match fold (Sub (hi, lo)) with
    | Lit n -> n > 1 | _ -> true in
  let rec order_safe = function
    | [] -> []
    | e :: older ->
        let cross_trip_alias = multiple_trips && List.exists (fun earlier ->
          e.esrc_reg = earlier.esrc_reg &&
          norm (fold e.esrc) <> norm (fold earlier.esrc) &&
          export_may_alias range_context earlier.esrc { e with ebnd = Some (v, lo, hi) }) older in
        let e = if cross_trip_alias then
          { e with eunsupported_escape = Some
              "overlapping loop exports require iteration-before-body last-writer selection" }
          else e in
        e :: order_safe older in
  let fresh = if final_iteration then fresh else order_safe fresh in
  c.c_exports <-
    List.map
      (fun e ->
        if final_iteration then
          { e with eband = subst_band [v, Option.value ~default:(fold (Sub (hi, Lit 1))) last_value]
              { lo = fold (Add (base, e.eband.lo)); hi = fold (Add (base, e.eband.hi)) }
          ; edepth = c.depth }
        else
        { e with
          eband = { lo = fold (Add (base, e.eband.lo)); hi = fold (Add (base, e.eband.hi)) }
        ; eunsupported_escape =
            (match unsupported, e.eunsupported_escape, e.ebnd with
             | Some why, _, _ | _, Some why, _ -> Some why
             | _, _, Some _ -> Some "nested loop output has no single-trip export"
             | _, _, None -> if export_step v e.esrc = None then
                 Some "constant or non-affine source slot" else None)
        ; ebnd = (match e.ebnd with Some _ -> e.ebnd | None -> Some (v, lo, hi))
        ; edepth = c.depth })
      fresh
    @ c.c_exports

let of_csite (c : ctx) (s : csite) =
  if Local_plan.uses_source_bindings () && List.mem s.creg !store_regs then
    (SelSrc(s.creg,fold(of_gexpr s.cidx)),drops_zero)
  else
  (* Both local writes and imported call writes enter c_exports in chronological
     order. Prefer this last-writer map to an older local c_slots binding. *)
  match List.find_map (fun e -> match_export c s.creg (fold (of_gexpr s.cidx)) e)
    c.c_exports with
  | Some sel -> (sel, drops_zero)
  | None -> (
      match List.assoc_opt (slot_key s) c.c_slots with
      | Some sel -> (sel, drops_zero)
      | None ->
          (* A read with no writer in this unit before it.  A gadget is lowered once,
             independently of its call sites, and sees only its own records: its
             caller's are not part of its interface.  Encapsulation: a callee never
             reads its caller's state, and a caller never supplies it implicitly;
             information a gadget needs must be explicit in the source.  The old
             fallback printed the raw source index `c[r, r+1)` of the gadget's own
             record frame, bits no statement writes, so the artifact dropped the
             correction whenever the record was 1. *)
          if List.mem s.creg !store_regs then
            (Qec_ast.SelSrc (s.creg, fold (of_gexpr s.cidx)), drops_zero)
          else begin
            if not (List.mem s.creg !store_wanted) then store_wanted := s.creg :: !store_wanted;
            refuse "%s[%s] is read but no statement of this unit writes it before the read; %s"
              (Qppm_ast.creg_pretty s.creg) (pp (fold (of_gexpr s.cidx)))
              "the read needs the source record register"
          end)

(** The read of a conditional frame or runtime guard: the cell of a kept register, else the
    static lookup. *)
let read_record (c : ctx) (s : csite) =
  if List.mem s.creg !store_regs then
    (Qec_ast.SelSrc (s.creg, fold (of_gexpr s.cidx)), drops_zero)
  else of_csite c s

(** A source Pauli factor → a logical factor.  This is where A5's naive map is
    actually applied. *)
(** Running total of factors that named an unbound ancilla slot, across every
    gadget and the program body.  Module-level for the same reason `pa_width` is:
    each gadget gets its own `ctx`, so a per-`ctx` field cannot be summed at the
    end.  Reset by `compile`. *)
let unprepared_total : int ref = ref 0



(** The key a source ancilla slot is bound under: its FOLDED printed form, so
    `anc[0+6]` and `anc[6]` are one slot and a symbolic `anc[i]` is its own. *)
let anc_key (e : idx) : string = pp (fold e)

(* A loop's source ancilla bindings are local to its body. Retain a barrier
   against old ports when the loop may prepare that slot; a later unconditional
   preparation is newer than the barrier and supplies a valid replacement. *)
let lift_loop_anc ?entry (c : ctx) (sub : ctx) (lo : idx) (hi : idx) : unit =
  let entry = match entry with None -> c | Some snapshot -> snapshot in
  if fold (Sub (hi, lo)) <> Lit 0 then begin
    let fresh_count = List.length sub.anc_env - List.length entry.anc_env in
    let fresh = List.filteri (fun i _ -> i < fresh_count) sub.anc_env in
    let uncertain = function
      | PreparedPort (e, _, _) | UncertainPort (Some e, _) ->
          UncertainPort ((match fold e with Lit _ as e -> Some e | _ -> None),
            "escaping loop/branch preparation requires last-iteration or guarded state selection")
      | UncertainPort (None, why) -> UncertainPort (None, why) in
    c.anc_env <- List.map uncertain fresh @ c.anc_env
  end

(** Resolve a source ancilla slot to the patch the compiler allocated for it, and
    the loop depth that allocation was made at. *)
(* `when !m` (S-ACCX): the selectors of the enclosing guards, and the guard under which each
   destructive readout consumed its port.  A port consumed under `when s` is still readable under
   `when !s` (the branches are exclusive), and nowhere else.  Only a guard on an SSA record band
   (`SelBits`, written once) makes a mark, and a mark is honoured only in the gadget frame that made
   it: a callee's band and a caller's band can print the same and be different records. *)
let guard_stack : Qec_ast.csel list ref = ref []
let guarded_marks : (int, int * Qec_ast.csel) Hashtbl.t = Hashtbl.create 16
let next_mark = ref 0
let cur_frame = ref 0
let next_frame = ref 0
let guarded_prefix = "consumed by a destructive readout under guard #"

let guarded_id (why : string) : int option =
  let n = String.length guarded_prefix in
  if String.length why > n && String.sub why 0 n = guarded_prefix
  then int_of_string_opt (String.sub why n (String.length why - n)) else None

(* Only an SSA record band can carry a mark: a source-register cell or a seam may be rewritten. *)
let markable (sel : Qec_ast.csel) : bool =
  match sel with Qec_ast.SelBits _ | Qec_ast.SelNot (Qec_ast.SelBits _) -> true | _ -> false

(* Lower one gadget body in a fresh frame with an empty guard stack; restore both on every exit. *)
let with_frame (f : unit -> 'a) : 'a =
  let saved_stack = !guard_stack and saved_frame = !cur_frame in
  incr next_frame;
  cur_frame := !next_frame;
  guard_stack := [];
  Fun.protect ~finally:(fun () -> guard_stack := saved_stack; cur_frame := saved_frame) f

let anc_lookup (c : ctx) (e : idx) : idx * int =
  let e = norm (fold e) in
  let disjoint x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    (* `12*k` and `k*12 + 2` are one base spelled two ways: after a common +1 shift both
       normalise to `base + n`, and equal bases with different n are different cells
       (fixed 2026-10-06; `fold (Sub ..)` cannot cancel the two spellings). *)
    let split z = match norm (fold (Add (z, Lit 1))) with
      | Add (b, Lit n) -> Some (b, n) | _ -> None in
    positive (fold (Sub (x, y))) || positive (fold (Sub (y, x)))
    || (match split x, split y with
        | Some (bx, nx), Some (by, ny) -> bx = by && nx <> ny
        | _ -> false) in
  let rec lookup = function
    | [] ->
        refuse "source ancilla anc[%s] has no prepared logical port in this scope; importing a caller's preparation requires an explicit port binding" (pp e)
    | PreparedPort (source, patch, depth) :: rest ->
        let source = norm (fold source) in
        if source = e then (patch, depth)
        else if disjoint source e then lookup rest
        else refuse "source ancilla anc[%s] may alias a newer preparation anc[%s]; selecting its latest logical port requires an explicit alias/state selection" (pp e) (pp source)
    | UncertainPort (source, why) :: rest ->
        (match source, guarded_id why with
         | Some source, _ when disjoint (norm (fold source)) e -> lookup rest
         | Some source, Some id when norm (fold source) = e ->
             (match Hashtbl.find_opt guarded_marks id with
              | Some (frame, sel) when frame = !cur_frame && List.mem (negate sel) !guard_stack ->
                  lookup rest
              | _ -> refuse "source ancilla anc[%s]: consumed by a destructive readout under another guard" (pp e))
         | _ -> refuse "source ancilla anc[%s]: %s" (pp e) why) in
  lookup c.anc_env

let of_factor (c : ctx) (f : pfactor) : lfactor =
  let e = of_gexpr f.qubit in
  (* Scratch: a record-selected factor's record resolves exactly as a `when` selector does
     (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A). *)
  let lsel = match f.sel with
    | None -> None
    | Some s -> Some (fst (of_csite c s)) in
  let with_sel (lf : lfactor) = { lf with lsel } in
  with_sel @@ match f.reg with
  (* NOT `band_resolve`.  An ancilla slot is not a flat index into a k-logical
     family; it is a NAME the source gave a helper patch, and the compiler's
     answer is whichever patch it allocated under that name. *)
  | Anc ->
      let patch, bound_depth = anc_lookup c e in
      { lfam = c.lanc_band.fam; patch; logical = Lit 0; lkind = f.kind; bound_depth; lsel = None }
  | Q ->
      let bm = c.q_band in
      (* the enclosing `@ shift(...)`, if any — zero outside one *)
      let e = fold (Add (c.wire_off, e)) in
      let family,blk,log = match c.layout with
        | None -> let blk,log=band_resolve bm (preg_pretty f.reg) e in bm.fam,blk,log
        | Some layout -> (try Code_layout.resolve ~allow_default:true layout ~binders:c.c_binders e
            with Code_layout.Invalid s -> refuse "%s" s) in
      { lfam = family; patch = blk; logical = log; lkind = f.kind; bound_depth = 0; lsel = None }

let is_mixed_axis (p : pfactor list) : bool =
  match p with
  | [] -> false
  | f :: tl -> List.exists (fun g -> g.kind <> f.kind) tl

(* R1.9: every nonempty Pauli-product measurement uses the nondestructive
   eight-instruction surgery protocol: allocate and prepare the helper in |+>,
   allocate the two checks per round, merge, extract the distinct parent checks,
   decode parent syndromes, decode merge outcomes, and split to the same operands.
   Singleton measurements use this protocol too, preserving other logical qubits
   in a multi-logical code block. All allocations are fresh virtual resources. *)

(** Check the pairwise-commuting Pauli-factor contract shared by measurement
    and rotation. Symbolic separation is retained as an explicit obligation. *)
let check_pauli_factors (operation : string) (p : pfactor list) : bool =
  if p = [] then refuse "a `%s` with no Pauli factor has no .qec image" operation;
  (* Distinct logical wires commute, even inside one multi-logical block.
     Different axes on an aliased wire violate this factorwise contract. Do not
     guess whether an unresolved symbolic alias gives a Hermitian generator. *)
  let commuting = ref true in
  let rec check_axes = function
    | [] -> ()
    | a :: rest ->
        List.iter (fun b ->
          if a.reg = b.reg && a.kind <> b.kind then begin
            let x = norm (fold (of_gexpr a.qubit)) in
            let y = norm (fold (of_gexpr b.qubit)) in
            let positive = function Lit n -> n > 0 | _ -> false in
            (* Scratch (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A): an unselected
               factor and a record-selected one of another letter on one wire measure, for every record
               value, the XOR of their letters (X, or Y = X.Z^1 with sign +), which is Hermitian. *)
            if x = y && operation = "measurement" && (a.sel = None) <> (b.sel = None) then ()
            else if x = y then
              refuse "mixed-axis Pauli factors alias at %s; the commuting-factor contract for a Hermitian Pauli %s is violated"
                (pp x) operation
            else if not (positive (fold (Sub (x, y))) || positive (fold (Sub (y, x)))) then
              commuting := false
          end) rest;
        check_axes rest in
  check_axes p;
  !commuting

(** Every source Pauli measurement, including Meas and singleton MeasP,
    is nondestructive. A destructive transversal physical readout is a separate
    QEC operation and is never substituted for these source measurements. *)
(* Scratch FORMALRV_DEAD_PORT_READ=1: a one-factor X or Z measurement of a
   prepared ancilla port is lowered as the destructive transversal readout of
   that block, and the port is marked consumed.  In ppmc's output every port is
   prepared once and read once, so this is its final use; any later reference is
   refused by `anc_lookup` instead of being misread.  The outcome distribution and
   the effect on every other qubit equal those of the nondestructive protocol.
   Only a port prepared in the same loop trip is read out: a port prepared before
   an enclosing loop is measured again by the next trip, which would read a
   consumed block. *)
let dead_port_read = Optional_passes.dead_port_read.cell

(* A fused gadget's own block is read out transversally: `Optional_passes.own_block_read`. *)
let own_block_read (c : ctx) = Optional_passes.own_block_read ~layout:c.layout

(* The destructive readout of a port in X or Z into [dst], consuming the port, or None when the
   port's code has no positive uniform representative of that kind. *)
let port_readout (c : ctx) (f : pfactor) (dst : csite) : prog option =
  (* Under a layout too: a port is a `LogicalAncilla` block of [c.code] (`Lower_readout.enabled`). *)
  if f.reg <> Anc
     || not (f.kind = X || f.kind = Z)
     || snd (anc_lookup c (of_gexpr f.qubit)) <> c.depth then None else
  let pauli = if f.kind = X then Code.PX else Code.PZ in
  match Code.logical_row c.code pauli 0 with
  | Some row when (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell)) && Code.uniform_kind row = Some pauli
                  && not row.Code.negative ->
      let port = of_factor c f in
      let at = resource_cursors c in
      let width = List.length (Code.support row) in
      let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
      set_resource_cursors c { at with records = bits.hi };
      bind_slot c dst (SelBits (CRec, bits, c.depth));
      c.anc_env <- UncertainPort (Some (norm (fold (of_gexpr f.qubit))),
        "consumed by a destructive readout") :: c.anc_env;
      (* A kept register's cell takes the outcome, as after every other write of it. *)
      Some (store_after dst (SelBits (CRec, bits, c.depth))
        (seq_all [ Stmt (MeasLogical (port, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ]))
  | _ -> None

let dead_port_readout (c : ctx) (f : pfactor) (dst : csite) : prog option =
  if not !dead_port_read then None else port_readout c f dst

(* Scratch (FORMALRV_RESET_READ=1), owner-approved `reset`: ppmc's
     R(Z_q) R(X_q) R(Z_q); measure Z q -> c; when c: [body; frame X q]
   (three |Y+> quarter rotations, each a port, M(P Z_y), M(X_y) and two
   conditional P frames, all with the same sign) is H, a Z readout and a flip to
   |0>.  R(Z)R(X)R(Z) conjugates Z to X for either uniform sign, so c has the
   distribution of an X readout, and q ends in |0> on both outcomes.  Lowered as
   the destructive transversal X read of q bound to c, `reset Z[q]`, the decode,
   and `when c: body`; the body must not mention q. The Clifford-transported
   spelling `measure X q; when c: [body; Z q]; H q` (`reset-read-transported`) has the same instrument
   and reset, so it uses the same protocol and source-record store. *)
let reset_read_enabled = Optional_passes.reset_read.cell
(* `reset-read-linear`: the rule also tells two records apart by a nonzero constant difference of
   their index polynomials (`const_diff`), as `match_fused` does; without it only a folded difference
   that is a positive literal counts, and `m[6·i]` beside `m[6·i + 1]` is not told apart, so a
   canonical `.qppm`'s loop of H, readout and flip keeps its three |Y+> quarter rotations (finding J9).
   Off by default: it changes R1's output wherever the rule then applies. *)
let reset_read_linear = Optional_passes.reset_read_linear.cell
let reset_read_count = ref 0

(* The Q-register wires a guard body names, or None for a node it cannot see
   through (then the rule is not applied). *)
let rec q_keys ?(record_ok=(fun (_ : csite) -> true)) (p : ast) : idx list option =
  let factors_ok pl = List.for_all (fun f ->
    Option.fold ~none:true ~some:record_ok f.sel) pl in
  match p with
  | Nop | PrepMagic _ -> Some []
  | App (a, b) ->
      (match q_keys ~record_ok a, q_keys ~record_ok b with Some x, Some y -> Some (x @ y) | _ -> None)
  | Cond (s, b) | CondNot (s, b) when record_ok s -> q_keys ~record_ok b
  | MeasP (pl, dst) when record_ok dst && factors_ok pl ->
      Some (List.filter_map (fun (f : pfactor) ->
        if f.reg = Q then Some (norm (fold (of_gexpr f.qubit))) else None) pl)
  | FrameP pl when factors_ok pl ->
      Some (List.filter_map (fun (f : pfactor) ->
        if f.reg = Q then Some (norm (fold (of_gexpr f.qubit))) else None) pl)
  | Meas (q, dst) when record_ok {creg=C;cidx=dst} -> Some [ norm (fold (of_gexpr q)) ]
  | _ -> None

let reset_read_obligations = ref 0

(* The code of the block that holds the qubit a reset read reads: the file's code, or under a family
   layout the code of the qubit's family (2026-10-12; the rule was off under a layout).  None when
   the qubit's family cannot be named (the rule is then not applied). *)
let reset_read_code (c : ctx) (family : unit -> string) : Code.block option =
  match c.layout with
  | None -> Some c.code
  | Some fs -> (try Some (Code_layout.code_for fs ~ancilla:c.code (family ())) with
      | Refuse1 _ | Code_layout.Invalid _ | Gexpr.Refused _ -> None)

let rec flatten_items = function
  | App (a, rest) -> flatten_items a @ flatten_items rest
  | Nop -> []
  | x -> [ x ]

(* Exact polynomial expansion over atoms; a monomial is its sorted atom list. *)
let rec poly_of (e : Gexpr.expr) : (string list * int) list =
  let add a b =
    List.fold_left (fun acc (m, c) ->
      let c0 = try List.assoc m acc with Not_found -> 0 in
      (m, c0 + c) :: List.remove_assoc m acc) a b
    |> List.filter (fun (_, c) -> c <> 0) in
  match e with
  | Gexpr.Lit n -> if n = 0 then [] else [ ([], n) ]
  | Gexpr.Var v -> [ ([ v ], 1) ]
  | Gexpr.Add (a, b) -> add (poly_of a) (poly_of b)
  | Gexpr.Mul (a, b) ->
      List.fold_left (fun acc (ma, ca) ->
        add acc (List.map (fun (mb, cb) -> (List.sort compare (ma @ mb), ca * cb)) (poly_of b)))
        [] (poly_of a)
  | other -> [ ([ "#" ^ Gexpr.pp (norm (fold other)) ], 1) ]

let const_diff (a : Gexpr.expr) (b : Gexpr.expr) : int option =
  let pa = poly_of a and pb = poly_of b in
  let neg = List.map (fun (m, c) -> (m, - c)) pb in
  let d = List.fold_left (fun acc (m, c) ->
      let c0 = try List.assoc m acc with Not_found -> 0 in
      (m, c0 + c) :: List.remove_assoc m acc) pa neg
    |> List.filter (fun (_, c) -> c <> 0) in
  match d with
  | [] -> Some 0
  | [ ([], c) ] -> Some c
  | _ -> None

let match_reset_read (items : ast list) : (pfactor * csite * csite * ast) option =
  let key e = norm (fold (of_gexpr e)) in
  let same_q f g = f.reg = g.reg && key f.qubit = key g.qubit in
  let port k a f = f.reg = Anc && f.kind = k && f.sel = None && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg ||
    (!reset_read_linear && (match const_diff (key x.cidx) (key y.cidx) with Some c -> c <> 0 | None -> false)) ||
    positive (fold (Sub (key x.cidx, key y.cidx))) || positive (fold (Sub (key y.cidx, key x.cidx))) in
  let rec distinct = function
    | [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  let rot kind = function
    | [ PrepMagic (YPlus, a); MeasP ([ p; za ], r); MeasP ([ xa ], r')
      ; Cond (s, FrameP [ p1 ]); Cond (s', FrameP [ p2 ]) ] ->
        if p.reg = Q && p.kind = kind && p.sel = None
           && List.for_all (fun f -> same_q p f && f.kind = kind && f.sel = None) [ p1; p2 ]
           && port Z a za && port X a xa && record r s && record r' s'
           && r.creg = M && r'.creg = M
        then Some (p, [ r; r' ]) else None
    | _ -> None in
  let orientation = match items with
    | [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14;
        ((MeasP _ | Meas _) as meas); Cond (sc, body) ] ->
        Some (Z, X, [i0;i1;i2;i3;i4;i5;i6;i7;i8;i9;i10;i11;i12;i13;i14], meas, sc, body)
    | meas :: Cond (sc, body) :: h when !(Optional_passes.reset_read_transported.cell) ->
        Some (X, Z, h, meas, sc, body)
    | _ -> None in
  match orientation with
  | Some (measured_kind, correction_kind,
      [i0;i1;i2;i3;i4;i5;i6;i7;i8;i9;i10;i11;i12;i13;i14], meas, sc, body) ->
      let measured = match meas with
        | MeasP ([ z ], rc) when z.reg = Q && z.kind = measured_kind && z.sel = None -> Some (z, rc)
        | Meas (qq, dst) when measured_kind = Z -> Some ({ Qppm_ast.reg = Q; kind = Z; qubit = qq; sel = None }, { Qppm_ast.creg = C; cidx = dst })
        | _ -> None in
      (match rot Z [ i0; i1; i2; i3; i4 ], rot X [ i5; i6; i7; i8; i9 ],
             rot Z [ i10; i11; i12; i13; i14 ], measured with
       | Some (z1, ra), Some (x1, rb), Some (z3, rc3), Some (zm, rc) ->
           let parts = List.rev (flatten_items body) in
           (match parts with
            | FrameP [ fx ] :: rest_rev
              when fx.kind = correction_kind && fx.sel = None
                   && List.for_all (same_q z1) [ x1; z3; zm; fx ]
                   && record rc sc && distinct (ra @ rb @ rc3 @ [ rc ]) ->
                let body' = List.fold_right (fun x acc -> App (x, acc)) (List.rev rest_rev) Nop in
                (match q_keys ~record_ok:(fun r ->
                    List.for_all (separated r) (ra @ rb @ rc3)) body' with
                 | None -> None
                 | Some ks ->
                     let k = key z1.qubit in
                     let positive = function Lit n -> n > 0 | _ -> false in
                     if List.mem k ks then None else begin
                       (* The body runs after the reset; a wire it names that is
                          not provably another wire is kept as an obligation. *)
                       if List.exists (fun k' -> not (positive (fold (Sub (k, k')))
                           || positive (fold (Sub (k', k))))) ks then incr reset_read_obligations;
                       Some (z1, rc, sc, body')
                     end)
            | _ -> None)
       | _ -> None)
  | _ -> None

let lower_measp (c : ctx) (p : pfactor list) (dst : csite) :
    prog * drops =
  match (match p with [ f ] -> dead_port_readout c f dst | _ -> None) with
  | Some prog -> (prog, drops_zero)
  | None ->
  let commuting = check_pauli_factors "measurement" p in
  let tgt = List.map (of_factor c) p in
  let dr = if is_mixed_axis p then { drops_zero with mixed_axis = 1 } else drops_zero in
  let protocol = match c.layout with
    | None -> Local_plan.measurement_protocol ~code:c.code ~commuting tgt
    | Some fs -> Local_plan.measurement_protocol_for_families
        ~code_of:(Code_layout.code_for fs ~ancilla:c.code) ~commuting tgt in
  let plan = Local_plan.place_measurement ~source_store:(List.mem dst.creg !store_regs) ~start:(resource_cursors c)
    ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next) ~destination:dst protocol in
  set_resource_cursors c (Local_plan.measurement_finish plan);
  let destination,selector = Local_plan.measurement_binding ~depth:c.depth plan in
  bind_slot c destination selector;
  c.blk_next <- c.blk_next + 1;
  (store_after destination selector (Local_plan.measurement_body ~depth:c.depth plan), dr)

(* ── §5.  The lowered gadget table.                                    [A2] ── *)

type lowered =
  { lname : string
  ; lsummary : Call_summary.t
  ; lbody : prog
  ; ldrops : drops
  (** THE OUTCOMES THIS GADGET PRODUCES, IN ITS OWN NAMES.  A caller
      instantiates them with the call's arguments and its own record base, so a
      later read in the CALLER resolves to the band the CALLEE actually wrote.
      INVISIBLE TO THE ARTIFACT: `lowered` is a private OCaml record; nothing
        in `qec_print` or in either Lean reader sees this field. *)
  ; lcmap : cexport list
  ; lamap : aexport list
  (* Only a self-recursion stub has this caller-scope rank. Its calls are admitted
     solely in a positive-rank branch; at rank zero they reserve no resources. *)
  ; lself_rank : string option
  ; lrecursion : Recursive_contract.report option }

type lenv = lowered list

(* The finite interface used while lowering a recursive body. It contains no
   recursive body or guessed output bindings. Keep the four widths separate:
   the probe uses zero widths, and the real pass uses the solved resource frame. *)
let recursive_stub (contract : Recursive_contract.t) ~data_family ~ancilla_family
    (effects : Qppm_effects.flags) (widths : Recursive_contract.resources) : lowered =
  { lname = Recursive_contract.name contract
  ; lsummary = Call_summary.create
      (Call_summary.with_source
        (Call_summary.signature ~parameters:(Recursive_contract.formals contract)
          ~data_family ~logical_family:ancilla_family) (Gexpr.fold widths.source <> Gexpr.Lit 0)) widths
  ; lbody = Skip
  ; ldrops = drops_zero
  ; lself_rank = Some (Recursive_contract.rank contract)
  ; lrecursion = None

  ; lcmap = List.filter_map (fun (reg, written) -> if not written then None else Some
      { esrc = Lit 0; esrc_reg = reg; emaybe_written = true; eopaque = true
      ; eunsupported_escape = Some
          "recursive call source record writes require a fixed-point record-binding analysis"
      ; ebnd = None; eband = { lo = Lit 0; hi = Lit 0 }; edepth = 0 })
      [C, effects.c; M, effects.m]
  ; lamap = if effects.ports then [UncertainPort (None,
      "recursive call source ancilla writes require a fixed-point port-binding analysis")]
      else [] }

let lenv_find (e : lenv) (nm : string) : lowered option =
  List.find_opt (fun l -> String.equal l.lname nm) e

(* Does the lowered callee take the source-frame base (`rv_srcbase`)? For moving its argument with a loop. *)
let has_source_in (e : lenv) (nm : string) : bool =
  match lenv_find e nm with Some l -> Call_summary.has_source l.lsummary | None -> false

(* Immutable evidence from the actual lowering walk. These are inputs for an
   independent checker, not proof certificates. Keep source-visible bindings
   distinct from reservation counters, particularly at guarded exits. *)
type plan_state =
  { resources : Recursive_contract.resources
  ; record_slots : (string * Qec_ast.csel) list
  ; record_exports : cexport list
  ; ports : aexport list
  ; binders : (string * idx * idx) list
  ; wire_offset : idx
  ; depth : int
  ; block_next : int }

type lowering_plan =
  { source_node : Qppm_ast.ast
  ; target_node : Qec_ast.prog
  ; before : plan_state
  ; after : plan_state
  ; serial_before : int
  ; serial_after : int
  ; losses : drops
  ; children : lowering_plan list
  ; loop_pitch : Recursive_contract.resources option
  ; callee : lowered option }

let plan_state (c : ctx) : plan_state =
  { resources = resource_cursors c; record_slots = c.c_slots
  ; record_exports = c.c_exports; ports = c.anc_env; binders = c.c_binders
  ; wire_offset = c.wire_off; depth = c.depth; block_next = c.blk_next }

(** WHY A GADGET DID NOT LOWER — its OWN reason, kept by name.

    WITHOUT THIS TABLE THE CALLER REPORTS A CAUSE THAT DOES NOT EXIST.
      `DJ`'s program calls `djOracle`, a LEAF gadget refused for `testBit`.
      The call site could see only "declared, but not in the environment" and
      concluded CYCLIC — naming a cycle in a call graph that has none, and
      hiding the one fact a reader needs.  Measured on 6 of the 19 artifacts.

    A cycle is now what is left after every concrete reason is accounted for:
    a gadget whose ONLY obstacle is a call to another gadget that is itself
    still missing. *)
let failed : (string, string) Hashtbl.t = Hashtbl.create 16

let note_failure (nm : string) (why : string) : unit = Hashtbl.replace failed nm why

let failure_of (nm : string) : string option = Hashtbl.find_opt failed nm

(* ── §6.  THE WALK.  Structurally recursive; no fuel, no `partial`.

   `n` is a fresh-binder counter: the derived forms name their binders `#g<n>`,
   `#d<n>`, and the .qec reader strips everything from `#` to end of line, so NO
   SOURCE LINE CAN NAME ONE and no user index can capture one.        [A3e] ── *)


(* EVERY PITCH THAT IS NOT THE TRIP'S OWN WIDTH IS ON RECORD.  A header laid
   out at the widest trip's pitch over-declares, and a reader who takes the
   `.qec` resource line as tight must be told where it is not.  Keyed by text so
   the fixpoint's repeated lowerings of one gadget record one line; cleared per
   compile like `failed`. *)
let pitched : (string, unit) Hashtbl.t = Hashtbl.create 8

type bound_obligation =
  { binder : string; lower : idx; upper : idx; demand : idx; ceiling : idx; register : string }

(* Preserve the actual successful bound queries for independent parametric checking. *)
let bound_obligations : bound_obligation list ref = ref []


let clip (n : int) (s : string) : string =
  if String.length s <= n then s else String.sub s 0 n ^ " ..."

let note_pitch ~(v : string) ~(hi : idx) (what : string) (w : idx) (b : idx) : unit =
  Hashtbl.replace pitched
    (Printf.sprintf "`for %s < %s` %s: `%s` laid out at `%s`" v (clip 40 (Gexpr.pp hi))
       what (clip 100 (Gexpr.pp w)) (clip 100 (Gexpr.pp b)))
    ()

(** The binder-free slot width of one cursor for a loop `for v in [lo,hi)`, or a
    refusal that names the loop, the register and the width.  ONE helper for
    the three loop arms (R1.3/R1.4/R1.5) and all four cursors. *)
let slot_width ~(v : string) ~(lo : idx) ~(hi : idx) (what : string) (w : idx) : idx =
  match Gexpr.bound_over ~v ~lo ~hi w with
  | Some b ->
      bound_obligations := {binder=v;lower=lo;upper=hi;demand=w;ceiling=b;register=what}
        :: !bound_obligations;
      if Gexpr.mentions v w then note_pitch ~v ~hi what w b;
      b
  | None ->
      refuse
        "loop `for %s < %s`: per-trip %s width `%s` varies with the binder and no          endpoint of the range is known to bound the others; the loop rule lays          trips at `base + (%s - lo)*W` and will not guess a pitch"
        v (Gexpr.pp hi) what (Gexpr.pp w) v

(* An imported binding may have been replaced by the previous iteration. Until
   this iteration establishes a new binding, resolving that import needs a phi
   value. Keep barriers at loop entry instead of reusing the pre-loop writer. *)
let loop_entry (c : ctx) (_lg : lenv) ~v:_ lo hi body : ctx =
  match fold (Sub (hi, lo)) with
  | Lit n when n <= 1 -> c
  | _ ->
      (* A recursive lowering stub has no record exports yet. An empty lcmap is
         therefore not evidence that the source call cannot write a register. *)
      let writes = Qppm_effects.body (Qppm_effects.lookup c.effects) body in
      let anc, creg, mreg = writes.ports, writes.c, writes.m in
      let why = "loop-carried overwrite requires previous-iteration state selection" in
      { c with
        anc_env = if not anc then c.anc_env else List.map (function
          | PreparedPort (source,_,_) as entry ->
              if (Qppm_effects.body ~port:source (Qppm_effects.lookup c.effects) body).ports
              then UncertainPort (Some source,why) else entry
          | UncertainPort _ as e -> e) c.anc_env;
        c_exports = List.map (fun e ->
          if (e.esrc_reg = C && creg) || (e.esrc_reg = M && mreg)
          then { e with eunsupported_escape = Some why } else e) c.c_exports }

(* Opt-in two-qubit Clifford fusion.  ppmc lowers CX(c,t) and the k=0
   controlled phase CZ(a,b) to three quarter rotations, each through its own
   |Y+> port: seventeen statements.  CX is exp(i pi/4 Z_c X_t),
   exp(-i pi/4 Z_c), exp(-i pi/4 X_t); CZ is exp(-i pi/4 Z_a), exp(-i pi/4 Z_b),
   exp(i pi/4 Z_a Z_b).  Both source patterns were checked equal to their gate
   on all 64 outcome branches.  The fused image is one lattice-surgery gate
   with target Pauli P (X for CX, Z for CZ):
     |+>_x; M(Z_c Z_x) -> m1; M(X_x P_t) -> m2; destructive M(Z_x) -> m3;
     frames Z_c^m2 and P_t^(m1 xor m3),
   checked equal to the gate on all 8 branches, and end to end through R1/R2
   by test/fused_cx.ml.  FORMALRV_FUSE_CX=1 fuses CX, FORMALRV_FUSE_CZ=1 fuses
   CZ.  Only the exact pattern with six distinct records is fused.  Operands
   that are literally equal are never fused (CX refuses exactly as its unfused
   first merge does); an unresolved symbolic separation is counted as an
   obligation, as the unfused CX merge's `commuting=required` kept it.  The
   fused block binds none of the six source record slots and none of the three
   source ports, so a later reader of them is refused, not misread. *)
let fuse_cx_enabled = Optional_passes.fuse_cx.cell
let fuse_cz_enabled = Optional_passes.fuse_cz.cell
let fused_cx_count = ref 0
let fused_cz_count = ref 0
let fused_cx_obligations = ref 0

type fused_gate = FusedCX | FusedCZ

(* Scratch (FORMALRV_FUSE_CX_PAIR=1), see `match_fused_pair`. *)
let fuse_cx_pair_enabled = Optional_passes.fuse_cx_pair.cell

let rec spine_take k p =
  if k = 0 then Some ([], p) else
  match p with
  | App (App (a, b), rest) -> spine_take k (App (a, App (b, rest)))
  (* Scratch (FORMALRV_FUSE_CX_PAIR=1): a nested statement list ends in Nop
     (e.g. the Toffoli fusion's re-emitted negative quarter); it is no item. *)
  | App (Nop, rest) when !fuse_cx_pair_enabled -> spine_take k rest
  | Nop -> None
  | App (x, rest) -> Option.map (fun (xs, r) -> (x :: xs, r)) (spine_take (k - 1) rest)
  | x when k = 1 -> Some ([ x ], Nop)
  | _ -> None

let match_fused (items : ast list) : (fused_gate * pfactor * pfactor) option =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let port k a f = f.reg = Anc && f.kind = k && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg ||
    (match const_diff (key x.cidx) (key y.cidx) with Some c -> c <> 0 | None -> false) ||
    positive (fold (Sub (key x.cidx, key y.cidx))) || positive (fold (Sub (key y.cidx, key x.cidx))) in
  let rec distinct = function
    | [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  let ports ps = List.for_all (fun (k, a, f) -> port k a f) ps in
  let reads records selectors = List.for_all2 record records selectors && distinct records in
  match items with
  | [ PrepMagic (YPlus, a0); MeasP ([ c1; t1; za0 ], r0); MeasP ([ xa0 ], r1)
    ; Cond (s0, FrameP [ c2; t2 ]); Cond (s1, FrameP [ c3; t3 ])
    ; PrepMagic (YPlus, a1); MeasP ([ c4; za1 ], r2); MeasP ([ xa1 ], r3)
    ; Cond (s2, FrameP [ c5 ]); Cond (s3, FrameP [ c6 ]); FrameP [ c7 ]
    ; PrepMagic (YPlus, a2); MeasP ([ t4; za2 ], r4); MeasP ([ xa2 ], r5)
    ; Cond (s4, FrameP [ t5 ]); Cond (s5, FrameP [ t6 ]); FrameP [ t7 ] ] ->
      if c1.reg = Q && c1.kind = Z && t1.reg = Q && t1.kind = X
         && List.for_all (same c1) [ c2; c3; c4; c5; c6; c7 ]
         && List.for_all (same t1) [ t2; t3; t4; t5; t6; t7 ]
         && ports [ Z, a0, za0; X, a0, xa0; Z, a1, za1; X, a1, xa1; Z, a2, za2; X, a2, xa2 ]
         && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ]
      then Some (FusedCX, c1, t1) else None
  | [ PrepMagic (YPlus, a1); MeasP ([ c4; za1 ], r2); MeasP ([ xa1 ], r3)
    ; Cond (s2, FrameP [ c5 ]); Cond (s3, FrameP [ c6 ]); FrameP [ c7 ]
    ; PrepMagic (YPlus, a0); MeasP ([ c1; t1; za0 ], r0); MeasP ([ xa0 ], r1)
    ; Cond (s0, FrameP [ c2; t2 ]); Cond (s1, FrameP [ c3; t3 ])
    ; PrepMagic (YPlus, a2); MeasP ([ t4; za2 ], r4); MeasP ([ xa2 ], r5)
    ; Cond (s4, FrameP [ t5 ]); Cond (s5, FrameP [ t6 ]); FrameP [ t7 ] ]
    when !fuse_cx_pair_enabled ->
      (* Scratch (FORMALRV_FUSE_CX_PAIR=1): the same CX with its Z_c quarter
         first, as the Toffoli fusion leaves it; the rotations commute. *)
      if c1.reg = Q && c1.kind = Z && t1.reg = Q && t1.kind = X
         && List.for_all (same c1) [ c2; c3; c4; c5; c6; c7 ]
         && List.for_all (same t1) [ t2; t3; t4; t5; t6; t7 ]
         && ports [ Z, a0, za0; X, a0, xa0; Z, a1, za1; X, a1, xa1; Z, a2, za2; X, a2, xa2 ]
         && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ]
      then Some (FusedCX, c1, t1) else None
  | [ PrepMagic (YPlus, a0); MeasP ([ z1; za0 ], r0); MeasP ([ xa0 ], r1)
    ; Cond (s0, FrameP [ z2 ]); Cond (s1, FrameP [ z3 ]); FrameP [ z4 ]
    ; PrepMagic (YPlus, a1); MeasP ([ w1; za1 ], r2); MeasP ([ xa1 ], r3)
    ; Cond (s2, FrameP [ w2 ]); Cond (s3, FrameP [ w3 ]); FrameP [ w4 ]
    ; PrepMagic (YPlus, a2); MeasP ([ z5; w5; za2 ], r4); MeasP ([ xa2 ], r5)
    ; Cond (s4, FrameP [ z6; w6 ]); Cond (s5, FrameP [ z7; w7 ]) ] ->
      if z1.reg = Q && z1.kind = Z && w1.reg = Q && w1.kind = Z
         && List.for_all (same z1) [ z2; z3; z4; z5; z6; z7 ]
         && List.for_all (same w1) [ w2; w3; w4; w5; w6; w7 ]
         && ports [ Z, a0, za0; X, a0, xa0; Z, a1, za1; X, a1, xa1; Z, a2, za2; X, a2, xa2 ]
         && reads [ r0; r1; r2; r3; r4; r5 ] [ s0; s1; s2; s3; s4; s5 ]
      then Some (FusedCZ, z1, w1) else None
  | _ -> None

(* Scratch (FORMALRV_FUSE_HCXH=1): ppmc's H_t, CX(c,t), H_t, where H is three
   same-sign |Y+> quarters R(Z_t) R(X_t) R(Z_t) (each exactly H up to phase) and
   CX is the seventeen-statement pattern `match_fused` accepts, is CZ(c,t): one
   lattice-surgery CZ (`lower_fused` with a Z target). *)
let fuse_hcxh_enabled = Optional_passes.fuse_hcxh.cell
let fused_hcxh_count = ref 0

let h_block (items : ast list) : (pfactor * csite list) option =
  let key e = norm (fold (of_gexpr e)) in
  let port k a f = f.reg = Anc && f.kind = k && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let rot kind = function
    | [ PrepMagic (YPlus, a); MeasP ([ p; za ], r); MeasP ([ xa ], r')
      ; Cond (s, FrameP [ p1 ]); Cond (s', FrameP [ p2 ]) ] ->
        if p.reg = Q && p.kind = kind
           && List.for_all (fun f -> f.reg = Q && f.kind = kind && key f.qubit = key p.qubit) [ p1; p2 ]
           && port Z a za && port X a xa && record r s && record r' s'
        then Some (p, [ r; r' ]) else None
    | _ -> None in
  match items with
  | [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14 ] ->
      (match rot Z [ i0; i1; i2; i3; i4 ], rot X [ i5; i6; i7; i8; i9 ],
             rot Z [ i10; i11; i12; i13; i14 ] with
       | Some (z1, ra), Some (x1, rb), Some (z3, rc) when key x1.qubit = key z1.qubit
                                                    && key z3.qubit = key z1.qubit ->
           Some (z1, ra @ rb @ rc)
       | _ -> None)
  | _ -> None

let rec take_n n l = if n = 0 then Some ([], l) else
  match l with [] -> None | x :: r -> Option.map (fun (a, b) -> (x :: a, b)) (take_n (n - 1) r)

let match_hcxh (items : ast list) : (pfactor * pfactor) option =
  let key e = norm (fold (of_gexpr e)) in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg ||
    positive (fold (Sub (key x.cidx, key y.cidx))) || positive (fold (Sub (key y.cidx, key x.cidx))) in
  let rec distinct = function
    | [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  let cx_records = function
    | [ _; MeasP (_, r0); MeasP (_, r1); _; _; _; MeasP (_, r2); MeasP (_, r3); _; _; _
      ; _; MeasP (_, r4); MeasP (_, r5); _; _; _ ] -> Some [ r0; r1; r2; r3; r4; r5 ]
    | _ -> None in
  match take_n 15 items with
  | None -> None
  | Some (h1, rest) ->
  match take_n 17 rest with
  | None -> None
  | Some (cx, h2) ->
      (match h_block h1, match_fused cx, h_block h2, cx_records cx with
       | Some (t1, r1), Some (FusedCX, ctrl, t2), Some (t3, r3), Some rc
         when key t2.qubit = key t1.qubit && key t3.qubit = key t1.qubit
              && distinct (r1 @ rc @ r3) ->
           Some (ctrl, { t1 with kind = Z })
       | _ -> None)

(* Scratch (FORMALRV_FUSE_CX_PAIR=1): ppmc's CX(c,t) CX(c,u) whose two -pi/4
   Z_c quarters were merged into one Z_c frame:
     R(Z_c X_t); frame Z_c; R(X_t) frame X_t; R(Z_c X_u); R(X_u) frame X_u,
   R(P) being a |Y+> port, M(P Z_y), M(X_y) and the two conditional P frames.
   The five factors commute and two -pi/4 Z_c quarters are Z_c up to phase, so
   this is CX(c,t) CX(c,u), lowered as one fan-out CNOT by `lower_fused`. *)
let fused_cx_pair_count = ref 0

let match_fused_pair (items : ast list) : (pfactor * pfactor * pfactor) option =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let port k a f = f.reg = Anc && f.kind = k && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg ||
    positive (fold (Sub (key x.cidx, key y.cidx))) || positive (fold (Sub (key y.cidx, key x.cidx))) in
  let rec distinct = function
    | [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  match items with
  | [ PrepMagic (YPlus, a0); MeasP ([ c1; t1; za0 ], r0); MeasP ([ xa0 ], r1)
    ; Cond (s0, FrameP [ c2; t2 ]); Cond (s1, FrameP [ c3; t3 ]); FrameP [ c4 ]
    ; PrepMagic (YPlus, a1); MeasP ([ t4; za1 ], r2); MeasP ([ xa1 ], r3)
    ; Cond (s2, FrameP [ t5 ]); Cond (s3, FrameP [ t6 ]); FrameP [ t7 ]
    ; PrepMagic (YPlus, a2); MeasP ([ c5; u1; za2 ], r4); MeasP ([ xa2 ], r5)
    ; Cond (s4, FrameP [ c6; u2 ]); Cond (s5, FrameP [ c7; u3 ])
    ; PrepMagic (YPlus, a3); MeasP ([ u4; za3 ], r6); MeasP ([ xa3 ], r7)
    ; Cond (s6, FrameP [ u5 ]); Cond (s7, FrameP [ u6 ]); FrameP [ u7 ] ] ->
      let records = [ r0; r1; r2; r3; r4; r5; r6; r7 ] in
      if c1.reg = Q && c1.kind = Z && t1.reg = Q && t1.kind = X && u1.reg = Q && u1.kind = X
         && List.for_all (same c1) [ c2; c3; c4; c5; c6; c7 ]
         && List.for_all (same t1) [ t2; t3; t4; t5; t6; t7 ]
         && List.for_all (same u1) [ u2; u3; u4; u5; u6; u7 ]
         && List.for_all (fun (k, a, f) -> port k a f)
              [ Z, a0, za0; X, a0, xa0; Z, a1, za1; X, a1, xa1
              ; Z, a2, za2; X, a2, xa2; Z, a3, za3; X, a3, xa3 ]
         && List.for_all2 record records [ s0; s1; s2; s3; s4; s5; s6; s7 ]
         && distinct records
      then Some (c1, t1, u1) else None
  | _ -> None

(* `transversal G A B` (docs/design/TRANSVERSAL_GATES.md), then [ra] syndrome rounds of A and [rb]
   of B, each decoded.  A block takes one round per physical layer it sees (Zhou et al. 2025,
   Sec. IV.2): one for a direct gate, three for the block that carries H̄, CX, H̄⁻¹ (`rounds_of`).
   A block given no round is a port read out next: its destructive readout supplies its last
   syndrome.  A `LogicalAncilla` block keeps the depth it was bound at, so the statement moves
   with the block's `alloc` (`Qec_ast.shift_lanc`); it takes no round here, since an `extract`
   names its block by an address that carries no bound depth. *)
let transversal_rounds (c : ctx) (code : Code.block) (gate : string) (fa : lfactor) (fb : lfactor)
    (ra : int) (rb : int) : prog =
  let checks = Code.check_count code in
  let at = resource_cursors c in
  let band base lo w = { lo = fold (Add (base, Lit lo)); hi = fold (Add (base, Lit (lo + w))) } in
  set_resource_cursors c
    { at with physical = fold (Add (at.physical, Lit ((ra + rb) * checks)));
              syndrome = fold (Add (at.syndrome, Lit ((ra + rb) * checks))) };
  let round (f : lfactor) rounds lo =
    if rounds = 0 then Skip else begin
      if f.lfam = c.lanc_band.fam then invalid_arg "transversal_rounds: a round of a LogicalAncilla block";
      Stmt (Extract (Lit rounds, Some { eblk = { fam = f.lfam; blk = f.patch; log = Lit 0 }
                                      ; edst = band at.syndrome lo (rounds * checks); eblocks = 1
                                      ; eanc = Some (band at.physical lo (rounds * checks)); eparents = None
                                      ; ephase = None; erange = None })) end in
  let decode rounds lo =
    if rounds = 0 then Skip else Stmt (Decode (Lit rounds, Some (CSyn, band at.syndrome lo (rounds * checks)))) in
  let block (f : lfactor) = Qec_ast.block_factor ~depth:f.bound_depth f.lfam f.patch in
  seq_all
    [ Stmt (Transversal { tgate = gate; tblocks = [ block fa; block fb ] })
    ; round fa ra 0; round fb rb (ra * checks); decode ra 0; decode rb (ra * checks) ]

(* The rounds the block at [side] (0 = first) takes after a transversal gate realised as [r]. *)
let rounds_of (r : Sysc_transversal.realisation) (side : int) =
  match r with Sysc_transversal.Via_h (s, _) when s = side -> 3 | _ -> 1

(* `transversal-gates`: a fused CX (control Z, target X) or CZ (both Z) between logical 0 of two
   data blocks of one k = 1 code that realises that transversal gate (`Sysc_transversal.realise`)
   is that gate, then the syndrome rounds of each block, all decoded: no helper block, no merge,
   no record.  A fused CX pair (one control, [more] = a second target of the same kind) is one
   such gate per target, in order.  Anything else (a port, another logical, another Pauli, two
   codes, a code without the certificate) is lowered by surgery as before. *)
let transversal_two (c : ctx) (cf : lfactor) (tf : lfactor) (more : pfactor list) : prog option =
  let code_of (f : lfactor) = match c.layout with
    | None -> c.code
    | Some fs -> Code_layout.code_for fs ~ancilla:c.code f.lfam in
  let data (f : lfactor) = f.lfam <> c.lanc_band.fam && fold f.logical = Lit 0 && f.lsel = None in
  let targets = tf :: List.map (of_factor c) more in
  let gate = match cf.lkind, tf.lkind with Qppm_ast.Z, Qppm_ast.X -> Some "CX" | Qppm_ast.Z, Qppm_ast.Z -> Some "CZ" | _ -> None in
  match gate with
  | None -> None
  | Some _ when not !(Optional_passes.transversal_gates.cell) || not (List.for_all data (cf :: targets))
               || List.exists (fun (t : lfactor) -> t.lkind <> tf.lkind) targets -> None
  | Some gate ->
    let code = code_of cf in
    let realised = if List.exists (fun t -> (code_of t).Code.name <> code.Code.name) targets || code.Code.k <> 1 then None
      else match Sysc_transversal.realise code gate with Ok r -> Some r | Error _ -> None in
    Option.map (fun r ->
      seq_all (List.map (fun t -> transversal_rounds c code gate cf t (rounds_of r 0) (rounds_of r 1)) targets)) realised

let lower_fused ?(more = []) (c : ctx) (ctrl : pfactor) (targ : pfactor) : prog =
  let cf = of_factor c ctrl and tf = of_factor c targ in
  match transversal_two c cf tf more with
  | Some p -> p
  | None ->
  let tfs = tf :: List.map (of_factor c) more in
  let start = resource_cursors c in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_resource_cursors c { start with logical = block.hi };
  let port kind =
    { lfam = c.lanc_band.fam; patch = block.lo; logical = Lit 0; lkind = kind; bound_depth = c.depth; lsel = None } in
  let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
  let surgery tgt =
    let protocol = match c.layout with
      | None -> Local_plan.measurement_protocol ~code:c.code ~commuting:true tgt
      | Some fs -> Local_plan.measurement_protocol_for_families
          ~code_of:(Code_layout.code_for fs ~ancilla:c.code) ~commuting:true tgt in
    let plan = Local_plan.place_measurement ~start:(resource_cursors c)
      ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next) ~destination:unbound protocol in
    set_resource_cursors c (Local_plan.measurement_finish plan);
    c.blk_next <- c.blk_next + 1;
    let _, sel = Local_plan.measurement_binding ~depth:c.depth plan in
    (Local_plan.measurement_body plan, sel) in
  let zz, m1 = surgery [ cf; port Z ] in
  let xp, m2 = surgery (port X :: tfs) in
  let readout, m3 =
    match Code.logical_row c.code Code.PZ 0 with
    | Some row when own_block_read c
                    && (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell)) && Code.uniform_kind row = Some Code.PZ
                    && not row.Code.negative ->
        let at = resource_cursors c in
        let width = List.length (Code.support row) in
        let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
        set_resource_cursors c { at with records = bits.hi };
        (seq_all [ Stmt (MeasLogical (port Z, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
         SelBits (CRec, bits, c.depth))
    | _ -> surgery [ port Z ] in
  seq_all
    [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSPlus, PFresh block)); zz; xp; readout
    ; Stmt (CondFrame ([ m2 ], [ cf ]))
    ; Stmt (CondFrame ([ m1 ], tfs))
    ; Stmt (CondFrame ([ m3 ], tfs)) ]

(* Opt-in fan-out fusion (FORMALRV_FUSE_FANOUT=1).  A loop
     for v in [lo, hi): if P(v): <ppmc's CX(c, t(v))>
   whose control does not mention v and whose target does is one CNOT from c to
   every selected t(v):
     |+>_x; M(Z_c Z_x) -> m1; M(X_x * PROD_{v, P(v)} X_t(v)) -> m2; M(Z_x) -> m3;
     frames Z_c^m2 and, for every selected v, X_t(v)^(m1 xor m3).
   The product is the owner-approved symbolic-arity primitive (Qec_ast.fan).
   Distinct targets and c <> t(v) are the source's own requirements; they are
   counted as obligations, as for the single fused CX. *)
let fuse_fanout_enabled = Optional_passes.fuse_fanout.cell
let fused_fanout_count = ref 0

let fanout_target (v : string) (body : ast) : (pfactor * pfactor) option =
  match spine_take 17 body with
  | Some (items, Nop) -> (
      match match_fused items with
      | Some (FusedCX, ctrl, targ)
        when not (mentions v (of_gexpr ctrl.qubit)) && mentions v (of_gexpr targ.qubit) ->
          Some (ctrl, targ)
      | _ -> None)
  | _ -> None

(* A sound natural-number interval [low, high] (both inclusive) of `e` over `v` in [lo, hi),
   hi > lo, with every other variable fixed.  `Sub` is monus (increasing in its first argument,
   decreasing in its second), `Div`/`Mod` by a divisor that does not mention `v`; anything else
   that mentions `v` (a table read, a power with `v` in it, a conditional) has no interval here:
   `None`, and the caller keeps the per-member form.  Used for `over FAM[PLO,PHI)`. *)
let rec fan_interval (v : string) (lo : idx) (hi : idx) (e : idx) : (idx * idx) option =
  let mentions_v x = mentions v x in
  if not (mentions_v e) then Some (e, e) else
  match e with
  | Var x when x = v -> Some (lo, fold (Sub (hi, Lit 1)))
  | Add (a, b) ->
      Option.bind (fan_interval v lo hi a) (fun (al, ah) ->
      Option.map (fun (bl, bh) -> (fold (Add (al, bl)), fold (Add (ah, bh)))) (fan_interval v lo hi b))
  | Sub (a, b) ->
      Option.bind (fan_interval v lo hi a) (fun (al, ah) ->
      Option.map (fun (bl, bh) -> (fold (Sub (al, bh)), fold (Sub (ah, bl)))) (fan_interval v lo hi b))
  | Mul (a, b) ->
      Option.bind (fan_interval v lo hi a) (fun (al, ah) ->
      Option.map (fun (bl, bh) -> (fold (Mul (al, bl)), fold (Mul (ah, bh)))) (fan_interval v lo hi b))
  | Div (a, d) when not (mentions_v d) ->
      Option.map (fun (al, ah) -> (fold (Div (al, d)), fold (Div (ah, d)))) (fan_interval v lo hi a)
  | Mod (a, m) when not (mentions_v m) ->
      (* a % m <= m - 1 when 0 < m, and a % 0 = a: the upper end is a bracket on 0 < m *)
      Option.map (fun (_, ah) ->
          let pos = Sub (Lit 1, Sub (Lit 1, m)) in
          (Lit 0, fold (Add (Mul (pos, Sub (m, Lit 1)), Mul (Sub (Lit 1, m), ah))))) (fan_interval v lo hi a)
  | _ -> None

let lower_fanout ?(select : idx option) (c : ctx) (v : string) (lo : gexpr) (hi : gexpr) (pred : gpred)
    (ctrl : pfactor) (targ : pfactor) : prog =
  let lo' = of_gexpr lo and hi' = of_gexpr hi in
  let cf = of_factor c ctrl in
  let tf = of_factor { c with c_binders = (v, lo', hi') :: c.c_binders } targ in
  let start = resource_cursors c in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_resource_cursors c { start with logical = block.hi };
  let port kind =
    { lfam = c.lanc_band.fam; patch = block.lo; logical = Lit 0; lkind = kind; bound_depth = c.depth; lsel = None } in
  let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
  let surgery tgt =
    let protocol = match c.layout with
      | None -> Local_plan.measurement_protocol ~code:c.code ~commuting:true tgt
      | Some fs -> Local_plan.measurement_protocol_for_families
          ~code_of:(Code_layout.code_for fs ~ancilla:c.code) ~commuting:true tgt in
    let plan = Local_plan.place_measurement ~start:(resource_cursors c)
      ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next) ~destination:unbound protocol in
    set_resource_cursors c (Local_plan.measurement_finish plan);
    c.blk_next <- c.blk_next + 1;
    let _, sel = Local_plan.measurement_binding ~depth:c.depth plan in
    (Local_plan.measurement_body plan, sel) in
  let zz, m1 = surgery [ cf; port Z ] in
  (* The fan-out product and its resources: one helper, 2*rounds checks and
     outcomes, and extraction for 1 + (hi - lo) parents. *)
  let rounds = Code.rounds c.code in
  let per_round = Code.check_count c.code in
  (* `over FAM[PLO,PHI)` (owner decision 2026-10-06): with k > 1 logical qubits per block the
     members are not distinct blocks, so the family is extracted per block of its members' block
     range instead of per member.  Only with one declared code (no layout), k > 1, a member family
     that is not the fixed parent's, and an interval for the member's block index. *)
  let fixed_family = c.lanc_band.fam in
  (* The member's block is `(N(v))/D`.  Split N into the addends that mention `v` and the rest
     (placement bases such as `rv_database` among them): the block index of member v lies in
     [L/D, (L + S)/D] with L = N at the low ends of the v-addends and S = the sum of their
     interval widths.  That range has at most S/D + 2 blocks whatever L is, so the band's WIDTH,
     (1 + S/D + 2) x rounds x checks, depends on no placement base (a call summary refuses one
     that does); only the printed range start does.  The +2 covers a range straddling two block
     boundaries; at an alignment where it does not, one block more is extracted (stated). *)
  let range_count =
    if c.layout <> None || c.code.Code.k <= 1 || tf.lfam = fixed_family then None
    else match tf.patch with
      | Div (num, d) when not (mentions v d) ->
          let rec addends = function Add (a, b) -> addends a @ addends b | e -> [ e ] in
          let parts = addends num in
          let vparts = List.filter (mentions v) parts in
          let ivs = List.map (fan_interval v lo' hi') vparts in
          if vparts = [] || List.mem None ivs then None
          else
            let ivs = List.map Option.get ivs in
            let width = fold (List.fold_left (fun a (l, h) -> Add (a, Sub (h, l))) (Lit 0) ivs) in
            let low = fold (List.fold_left (fun a p ->
                match List.assq_opt p (List.combine vparts ivs) with
                | Some (l, _) -> Add (a, l) | None -> Add (a, p)) (Lit 0) parts) in
            let count = fold (Add (Div (width, d), Lit 2)) in
            (* a placement base (`rv_...`) in the count, or a form not walked here, keeps the
               per-member band *)
            let rec hidden = function
              | Lit _ -> false
              | Var x -> String.length x >= 3 && String.sub x 0 3 = "rv_"
              | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
                  hidden a || hidden b
              | Arr (_, e) | TableMax (_, e) -> hidden e
              | _ -> true in
            let hidden = hidden count in
            if hidden then None
            else
              (* THE PRINTED SHAPE IS LOAD-BEARING: PLO = L/D and PHI = L/D + S/D + 2, the same
                 numerator L and divisor D.  The staged compiler's P2 proves coverage from it
                 (numerators under the common divisor); change it only together with P2. *)
              let start = fold (Div (low, d)) in
              Some ((tf.lfam, { lo = start; hi = fold (Add (start, count)) }), count)
      | _ -> None in
  let range = Option.map fst range_count in
  let parents = match range_count with
    | None -> fold (Add (Lit 1, Sub (hi', lo')))
    | Some (_, count) -> fold (Add (Lit 1, count)) in
  let at = resource_cursors c in
  let helper = { lo = at.physical; hi = fold (Add (at.physical, Lit 1)) } in
  let checks = { lo = helper.hi; hi = fold (Add (helper.hi, Lit (2 * rounds))) } in
  let width = fold (Mul (parents, Lit (rounds * per_round))) in
  let workspace = { lo = checks.hi; hi = fold (Add (checks.hi, width)) } in
  let outcome = { lo = at.records; hi = fold (Add (at.records, Lit (2 * rounds))) } in
  let syndrome = { lo = at.syndrome; hi = fold (Add (at.syndrome, width)) } in
  set_resource_cursors c
    { syndrome = syndrome.hi; physical = workspace.hi; logical = at.logical; records = outcome.hi; source = at.source };
  let fmask = fold (of_gpred pred) in
  (* `mask=input` is printed with the per-block form (`over`), the families whose product the
     staged compiler can take from host-input selection bits; elsewhere the text is unchanged. *)
  let finput = range <> None && reads_array fmask in
  (* With `mask=input`, each execution of this merge reads its own hi - lo source cells: the source
     cursor advances by the member count, and the cells are absolute (`rv_srcbase + cursor`). *)
  let fsrc =
    if not finput then None
    else begin
      let now = resource_cursors c in
      set_resource_cursors c { now with source = fold (Add (now.source, Sub (hi', lo'))) };
      Some (fold (Add (c.src_base, now.source)))
    end in
  let fam = { fbinder = v; flo = lo'; fhi = hi'; fmask; ffactor = tf; finput; fsrc; frec = select } in
  (* One canonical merge whose target is the fixed factor and the family; its
     extraction, decodes and split as for any merge. *)
  let fixed = [ port X ] in
  let merged = { mty = (match c.layout with None -> Code.merged_type_name c.code 1
                         | Some _ -> Qec_families.merged_name 1);
                 mname = Printf.sprintf "LogicDataMerged%d" c.blk_next;
                 manc = helper; mcheck_anc = checks; mout = outcome; mcommuting = true;
                 mfan = Some fam } in
  c.blk_next <- c.blk_next + 1;
  let extraction = { eblk = { fam = merged.mname; blk = Lit 0; log = Lit 0 }; edst = syndrome;
                     eblocks = List.length fixed; eanc = Some workspace; eparents = Some fixed; ephase = None; erange = range } in
  let fanout = seq_all
    [ Stmt (Alloc (APhys, helper)); Stmt (PrepPlus helper); Stmt (Alloc (APhys, checks))
    ; Stmt (MergeOp (fixed, Some merged))
    ; Stmt (Extract (Lit rounds, Some extraction))
    ; Stmt (Decode (Lit rounds, Some (CSyn, syndrome)))
    ; Stmt (Decode (Lit rounds, Some (CRec, outcome)))
    ; Stmt (Split (Some { sblk = merged.mname; yields = fixed })) ] in
  let m2 = SelBits (CRec, { lo = fold (Sub (outcome.hi, Lit 2)); hi = outcome.hi }, c.depth) in
  let readout, m3 =
    match Code.logical_row c.code Code.PZ 0 with
    | Some row when own_block_read c
                    && (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell)) && Code.uniform_kind row = Some Code.PZ
                    && not row.Code.negative ->
        let at = resource_cursors c in
        let width = List.length (Code.support row) in
        let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
        set_resource_cursors c { at with records = bits.hi };
        (seq_all [ Stmt (MeasLogical (port Z, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
         SelBits (CRec, bits, c.depth))
    | _ -> surgery [ port Z ] in
  let guard = Printf.sprintf "rv_fan_g%d" c.blk_next in
  seq_all
    [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSPlus, PFresh block)); zz; fanout; readout
    ; Stmt (CondFrame ([ m2 ], [ cf ]))
    ; (let frames = seq_all [ Stmt (CondFrame ([ m1 ], [ tf ])); Stmt (CondFrame ([ m3 ], [ tf ])) ] in
       ForRange (v, lo', hi', match select with
         | None -> ForRange (guard, Lit 0, fam.fmask, frames)
         | Some sel ->
             let bit = fold (Add (sel, Sub (Var v, lo'))) in
             Guard ([ SelBits (CRec, { lo = bit; hi = fold (Add (bit, Lit 1)) }, c.depth) ], frames))) ]

(* Opt-in CCZ-state fusion (FORMALRV_FUSE_CCZ=1), the paper's Toffoli method.
   ppmc lowers CCZ(a,b,c) to seven pi/8 injections on Z_a, Z_b, Z_c (positive),
   Z_aZ_b, Z_aZ_c, Z_bZ_c (negative) and Z_aZ_bZ_c (positive), each a |T> port
   with its conditional S correction.  The fused image teleports one CCZ state
   on blocks x, y, z:
     M(Z_a Z_x) -> ma; M(Z_b Z_y) -> mb; M(Z_c Z_z) -> mc; read x, y, z in X;
     Z_a^sx Z_b^sy Z_c^sz; CZ_bc^ma CZ_ac^mb CZ_ab^mc; Z_c^(ma mb) Z_b^(ma mc) Z_a^(mb mc),
   checked equal to CCZ on all 64 outcome branches.  Operands must be pairwise
   distinct; an unresolved symbolic separation is counted as an obligation. *)
let fuse_ccz_enabled = Optional_passes.fuse_ccz.cell
let fused_ccz_count = ref 0

(* One quarter rotation as ppmc emits it: |Y+> port, M(P Z_port), M(X_port), two
   conditional frames, and for a negative rotation an unconditional frame. *)
let quarter_items (axis : pfactor list) (neg : bool) (items : ast list) : bool =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let axis_eq a b = List.length a = List.length b && List.for_all2 same a b in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  match items with
  | PrepMagic (YPlus, a) :: MeasP (fs, r0) :: MeasP ([ xa ], r1)
    :: Cond (s0, FrameP p0) :: Cond (s1, FrameP p1) :: tail ->
      let n = List.length fs in
      n >= 2
      && (let last = List.nth fs (n - 1) in
          last.reg = Anc && last.kind = Z && key last.qubit = key a)
      && axis_eq (List.filteri (fun i _ -> i < n - 1) fs) axis
      && xa.reg = Anc && xa.kind = X && key xa.qubit = key a
      && record r0 s0 && record r1 s1 && axis_eq p0 axis && axis_eq p1 axis
      && (match tail with
          | [] -> not neg
          | [ FrameP p2 ] -> neg && axis_eq p2 axis
          | _ -> false)
  | _ -> false

(* One pi/8 injection as ppmc emits it.  Returns its axis, its sign and the rest. *)
let take_injection (p : ast) : (pfactor list * bool * ast) option =
  let key e = norm (fold (of_gexpr e)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f.qubit = key g.qubit in
  let axis_eq a b = List.length a = List.length b && List.for_all2 same a b in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  match spine_take 5 p with
  | Some ([ PrepMagic (TState, a); MeasP (fs, m0); MeasP ([ xa ], m1);
            Cond (s1, FrameP p1); Cond (s0, body) ], rest) ->
      let n = List.length fs in
      if n < 2 then None else
      let axis = List.filteri (fun i _ -> i < n - 1) fs in
      let last = List.nth fs (n - 1) in
      let head_ok = last.reg = Anc && last.kind = Z && key last.qubit = key a
        && xa.reg = Anc && xa.kind = X && key xa.qubit = key a
        && record m1 s1 && record m0 s0 && axis_eq p1 axis in
      let correction_ok = match spine_take 5 body with
        | Some (items, Nop) -> quarter_items axis false items
        | _ -> false in
      if not (head_ok && correction_ok) then None else
      (match spine_take 6 rest with
       | Some (items, rest') when quarter_items axis true items -> Some (axis, true, rest')
       | _ -> Some (axis, false, rest))
  | _ -> None

let match_ccz (p : ast) : (pfactor * pfactor * pfactor * ast) option =
  let key f = norm (fold (of_gexpr f.qubit)) in
  let rec take k p acc =
    if k = 0 then Some (List.rev acc, p) else
    match take_injection p with
    | Some (axis, neg, rest) -> take (k - 1) rest ((axis, neg) :: acc)
    | None -> None in
  match take 7 p [] with
  | Some ([ ([ a ], false); ([ b ], false); ([ c ], false);
            ([ a1; b1 ], true); ([ a2; c2 ], true); ([ b3; c3 ], true);
            ([ a4; b4; c4 ], false) ], rest) ->
      let z f = f.reg = Q && f.kind = Z in
      let eq f g = key f = key g in
      if List.for_all z [ a; b; c ]
         && eq a a1 && eq b b1 && eq a a2 && eq c c2 && eq b b3 && eq c c3
         && eq a a4 && eq b b4 && eq c c4
         && key a <> key b && key a <> key c && key b <> key c
      then Some (a, b, c, rest) else None
  | _ -> None

(* The surgery measurement and the destructive readout, shared by the CCZ fusion. *)
let rv_surgery (c : ctx) (tgt : ltarget) =
  let unbound = { Qppm_ast.cidx = Lit 0; creg = Qppm_ast.M } in
  let protocol = match c.layout with
    | None -> Local_plan.measurement_protocol ~code:c.code ~commuting:true tgt
    | Some fs -> Local_plan.measurement_protocol_for_families
        ~code_of:(Code_layout.code_for fs ~ancilla:c.code) ~commuting:true tgt in
  let plan = Local_plan.place_measurement ~start:(resource_cursors c)
    ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next) ~destination:unbound protocol in
  set_resource_cursors c (Local_plan.measurement_finish plan);
  c.blk_next <- c.blk_next + 1;
  let _, sel = Local_plan.measurement_binding ~depth:c.depth plan in
  (Local_plan.measurement_body plan, sel)

(* Scratch (FORMALRV_QEC_BATCH=1; docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition B):
   commuting products measured as one `mergebatch`; returns the block and product i's outcome selector. *)
let rv_batch (c : ctx) (products : ltarget list) =
  if c.layout <> None then refuse "a joint measurement batch with a family layout is not implemented";
  let b = Local_plan.place_batch ~start:(resource_cursors c)
      ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next) ~code:c.code ~commuting:true products in
  set_resource_cursors c (Local_plan.batch_finish b);
  c.blk_next <- c.blk_next + 1;
  (Local_plan.batch_body b, List.mapi (fun i _ -> Local_plan.batch_binding ~depth:c.depth b i) products)

let rv_readout (c : ctx) (port : lfactor) =
  let pauli = match port.lkind with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
  match Code.logical_row c.code pauli 0 with
  | Some row when own_block_read c
                  && (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell)) && Code.uniform_kind row = Some pauli
                  && not row.Code.negative ->
      let at = resource_cursors c in
      let width = List.length (Code.support row) in
      let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
      set_resource_cursors c { at with records = bits.hi };
      (seq_all [ Stmt (MeasLogical (port, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ],
       SelBits (CRec, bits, c.depth))
  | _ -> rv_surgery c [ port ]

let parallel_toffoli = Optional_passes.parallel_toffoli.cell

let pgroup (members : prog list) : prog =
  if not !parallel_toffoli then seq_all members else
  ForRange ("rv_pgroup", Lit 0, Lit 1,
    seq_all (List.map (fun m -> ForRange ("rv_pmember", Lit 0, Lit 1, m)) members))

(* The fused CX/CZ of `lower_fused`, as stages: |+>_x and M(Z_c Z_x); M(X_x P_t); readout of x; frames. *)
let fused_stages (c : ctx) (ctrl : pfactor) (targ : pfactor) =
  let cf = of_factor c ctrl and tf = of_factor c targ in
  let start = resource_cursors c in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_resource_cursors c { start with logical = block.hi };
  let port kind =
    { lfam = c.lanc_band.fam; patch = block.lo; logical = Lit 0; lkind = kind; bound_depth = c.depth; lsel = None } in
  let zz, m1 = rv_surgery c [ cf; port Z ] in
  let xp, m2 = rv_surgery c [ port X; tf ] in
  let ro, m3 = rv_readout c (port Z) in
  (Stmt (Alloc (ALogical, block)),
   (seq_all [ Stmt (PrepState (PSPlus, PFresh block)); zz ], xp, ro,
    seq_all [ Stmt (CondFrame ([ m2 ], [ cf ])); Stmt (CondFrame ([ m1 ], [ tf ]));
              Stmt (CondFrame ([ m3 ], [ tf ])) ]))

let fuse_h_enabled = Optional_passes.fuse_h.cell
let fused_h_count = ref 0

let fusable_h (p : ast) : (pfactor * ast) option =
  if not !fuse_h_enabled then None else
  match spine_take 15 p with
  | Some (items, rest) ->
      let part i = List.filteri (fun j _ -> j >= 5 * i && j < 5 * (i + 1)) items in
      (match List.hd items with
       | PrepMagic (YPlus, _) ->
           (match List.nth items 1 with
            | MeasP ([ f; _ ], _) when f.reg = Q && (f.kind = Z || f.kind = X) ->
                let other = { f with kind = (if f.kind = Z then X else Z) } in
                if quarter_items [ f ] false (part 0) && quarter_items [ other ] false (part 1)
                   && quarter_items [ f ] false (part 2)
                then (incr fused_h_count; Some ({ f with kind = Z }, rest)) else None
            | _ -> None)
       | _ -> None)
  | None -> None

let lower_h (c : ctx) (q : pfactor) : prog =
  let zq = of_factor c { q with kind = Z } and xq = of_factor c { q with kind = X } in
  let start = resource_cursors c in
  let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
  set_resource_cursors c { start with logical = block.hi };
  let port kind =
    { lfam = c.lanc_band.fam; patch = block.lo; logical = Lit 0; lkind = kind; bound_depth = c.depth; lsel = None } in
  let s1, m1 = rv_surgery c [ xq; port Z ] in
  let s2, m2 = rv_surgery c [ zq ] in
  let fix = Stmt (CondFrame ([ m2 ], [ xq ])) in
  let s3, m3 = rv_surgery c [ port X; xq ] in
  let s4, m4 = rv_readout c (port Z) in
  seq_all
    [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSPlus, PFresh block)); s1; s2; fix; s3; s4
    ; Stmt (CondFrame ([ m1; m4 ], [ xq ])); Stmt (CondFrame ([ m2; m3 ], [ zq ])) ]

(* `--opt uniform-fixups`: the CX or CZ fix-up selected by [m] (`lower_fused` lays it out on one fresh block x:
   |+>_x, M(P1 Z_x), M(X_x P2), M(Z_x)), with its two data measurements run whether or not it is needed, on two
   fresh blocks: x in |+> and y in |0>; M(P1 Z_x) -> d1 and M(X_y P2) -> d2 (they commute); when needed, the Bell
   measurement M(Z_x Z_y) -> b1, M(X_x X_y) -> b2 joins the two into the gate; then M(X_x) -> r1 and M(Z_y) -> r2.
   Frames: needed, P1 on d2 and b2, P2 on d1 and b1; not needed, P1 on r1, P2 on r2. Only ancilla measurements
   depend on [m], and only through a positive guard (the listing has no negated guard; the frames' negations are
   expanded). The paper runs these fix-ups as layers of parallel ZZ or ZX measurements on up to 3P ancilla logical
   qubits (Cain-Xu main.tex:764); a surgery window measures a fixed set, not one chosen by outcomes. Exact on every
   outcome for CX and CZ: test/uniform_fixups.ml (stabilizer simulation with symbolic outcomes). *)
let uniform_fixups = Optional_passes.uniform_fixups.cell

(* A guarded body that `uniform_fused` takes: one fused CX or CZ (`match_fused`; with `fuse-hcxh` also
   `match_hcxh`'s H_t CX(c,t) H_t, a CZ), then nothing but Pauli frames.  [count] records the fusion as
   `fusable_cx` and the H.CX.H rule do. *)
let guard_fused_frames ?(count = false) (body : ast) : (pfactor * pfactor * pfactor list list) option =
  let key f = norm (fold (of_gexpr f.qubit)) in
  let positive = function Lit n -> n > 0 | _ -> false in
  let rec frames acc = function
    | Nop -> Some (List.rev acc)
    | FrameP pl -> Some (List.rev (pl :: acc))
    | App (App (a, b), rest) -> frames acc (App (a, App (b, rest)))
    | App (Nop, rest) -> frames acc rest
    | App (FrameP pl, rest) -> frames (pl :: acc) rest
    | _ -> None in
  let fused = match spine_take 17 body with
    | Some (items, rest) ->
        (match match_fused items with
         | Some (FusedCX, ctrl, targ) when !fuse_cx_enabled -> Some (`CX, ctrl, targ, rest)
         | Some (FusedCZ, a, b) when !fuse_cz_enabled && key a <> key b -> Some (`CZ, a, b, rest)
         | _ -> None)
    | None -> None in
  let fused = match fused with
    | Some _ -> fused
    | None when !fuse_hcxh_enabled ->
        (match spine_take 47 body with
         | Some (items, rest) -> Option.map (fun (ctrl, targ) -> (`HCXH, ctrl, targ, rest)) (match_hcxh items)
         | None -> None)
    | None -> None in
  Option.bind fused (fun (kind, ctrl, targ, rest) ->
      Option.map (fun fr ->
          if count then begin
            match kind with
            | `CX -> if not (check_pauli_factors "fused CX" [ ctrl; targ ]) then incr fused_cx_obligations;
                incr fused_cx_count
            | `CZ -> if not (positive (fold (Sub (key ctrl, key targ))) || positive (fold (Sub (key targ, key ctrl))))
                then incr fused_cx_obligations;
                incr fused_cz_count
            | `HCXH -> if not (check_pauli_factors "fused CZ" [ ctrl; targ ]) then incr fused_cx_obligations;
                incr fused_hcxh_count
          end;
          (ctrl, targ, fr)) (frames [] rest))

let uniform_fused (c : ctx) (m : csel) (ctrl : pfactor) (targ : pfactor) : prog =
  let cf = of_factor c ctrl and tf = of_factor c targ in
  let start = resource_cursors c in
  let blocks = { lo = start.logical; hi = fold (Add (start.logical, Lit 2)) } in
  set_resource_cursors c { start with logical = blocks.hi };
  let at k = fold (Add (blocks.lo, Lit k)) in
  let one k = { lo = at k; hi = at (k + 1) } in
  let port k kind =
    { lfam = c.lanc_band.fam; patch = at k; logical = Lit 0; lkind = kind; bound_depth = c.depth; lsel = None } in
  let d1, s1 = rv_surgery c [ cf; port 0 Z ] in
  let d2, s2 = rv_surgery c [ port 1 X; tf ] in
  let b1, t1 = rv_surgery c [ port 0 Z; port 1 Z ] in
  let b2, t2 = rv_surgery c [ port 0 X; port 1 X ] in
  let r1, u1 = rv_readout c (port 0 X) in
  let r2, u2 = rv_readout c (port 1 Z) in
  let skip = Qec_ast.negate m in
  let when_ g sel f = Guard ([ g ], Stmt (CondFrame ([ sel ], [ f ]))) in
  seq_all
    [ Stmt (Alloc (ALogical, blocks)); Stmt (PrepState (PSPlus, PFresh (one 0))); Stmt (PrepState (PSZero, PFresh (one 1)))
    ; d1; d2; Guard ([ m ], seq_all [ b1; b2 ]); r1; r2
    ; when_ m s2 cf; when_ m t2 cf; when_ m s1 tf; when_ m t1 tf
    ; when_ skip u1 cf; when_ skip u2 tf ]

(* `transversal-gates` for the CCZ state (docs/design/TRANSVERSAL_GATES.md): the surgery protocol's
   port pair M(P_a Z_x), then the X readout of x with its frame P_a^sx, is the transversal gate U
   with U (P_a Z_x) U† = Z_x and U X_x U† = X_x, then the Z readout of x: the pair is
   U† M(X_x) M(Z_x) U, and U† on x in an X eigenstate s is P_a^s, which cancels the frame.  For
   P = Z, U is CX(a -> x); for the Toffoli target, P = X, U is XCX(t, x) (H̄ on t, CX, H̄⁻¹).
   Applies when the three operands are logical 0 of data blocks of the ports' k = 1 code and the
   code realises both gates; the corrections are the fused gates of `lower_fused`, transversal
   in turn.  Returns the code and, per port, its gate and realisation. *)
(* Whether [f] is logical 0 of a data block of the ports' code [c.code], unselected: the data side
   of a transversal gate with a port. *)
let port_partner (c : ctx) (f : lfactor) =
  let code = match c.layout with
    | None -> c.code
    | Some fs -> Code_layout.code_for fs ~ancilla:c.code f.lfam in
  f.lfam <> c.lanc_band.fam && fold f.logical = Lit 0 && f.lsel = None && code.Code.name = c.code.Code.name

(* `transversal-ghz` (Zhou et al. Sec. III.8): the masked fan-out CX(c -> t_v), v in [lo, hi), through a
   GHZ copy of the control, each member one transversal gate from its target:

     g_v in |+> for every v; ports p_v in |0>;
     CX(c -> p_0), CX(g_0 -> p_0), read Z p_0 -> a_0;  CX(g_(v-1) -> p_v), CX(g_v -> p_v), read Z p_v -> a_v;
     CX(g_v -> t_v) where the mask holds, X_(t_v) when a_0 + ... + a_v is odd;
     read X g_v -> b_v for every v, Z_c when b_0 + ... + b_(hi-lo-1) is odd.

   The checks make g_v = c + a_0 + ... + a_v, and the X readouts erase the copies up to Z_c.  The checks
   run in two layers (even and odd v), so the state takes constant depth.  A prefix's parity is the XOR of
   one record band, so no parity statement is needed.  The ancilla blocks get no rounds between their gates
   (`.qec` has no extraction of a LogicalAncilla block), so this form rests on correlated decoding, as the
   paper's does.  Test on a state vector: compiler/test/transversal_gates.ml. *)
(* `record-fanout` (R1's rule; the chain's is `Lower_fuse.match_row`, the same bytes): a row of CZs or CNOTs from one control, each guarded by its own parity (a phase leaf,
   a phaseup row),

     for v in [lo, hi): parity r(v) <- ...; when r(v): G(ctrl, t(v))

   becomes the parities, then one product over the row whose member v is present when r(v) reads 1 (`lower_fanout`
   with `select`): G^r on every member through one merge, as `Fused fan-out` does for a table known at compile time.
   Its identity is the fan-out's, on the present members; test/record_fanout.ml runs it by state vector.
   The record r(v) must have no reader but this row, which the source's shape shows only for the guard here: a later
   read of r(v) finds no slot bound to it and is refused. *)
let record_fanout_enabled = Optional_passes.record_fanout.cell

let record_row (v : string) (body : ast) =
  let rec spine = function App (a, b) -> spine a @ spine b | Nop -> [] | x -> [ x ] in
  let row = match spine body with
    | [ (ParityC (_, _, _, _, dst) as parity); Cond (s, gate) ]
      when s.creg = dst.creg && norm (fold (of_gexpr s.cidx)) = norm (fold (of_gexpr dst.cidx)) -> Some (parity, gate)
    (* a guard on an earlier record of its own, maybe only for some trips: `Ite` stands for a copy of it into the
       row's band *)
    | [ Cond (s, gate) ] -> Some (Ite (PNonzero (Lit 1), Cond (s, Nop), Nop), gate)
    | [ Ite (p, Cond (s, gate), Nop) ] -> Some (Ite (p, Cond (s, Nop), Nop), gate)
    | _ -> None in
  match row with
  | Some (parity, gate) ->
      (match spine_take 17 gate with
       | Some (items, Nop) ->
           let free (f : pfactor) = not (mentions v (of_gexpr f.qubit))
           and member (f : pfactor) = mentions v (of_gexpr f.qubit) in
           (match match_fused items with
            | Some (FusedCX, c, t) when free c && member t -> Some (parity, c, t)
            | Some (FusedCZ, a, b) when free a && member b -> Some (parity, a, b)
            | Some (FusedCZ, a, b) when member a && free b -> Some (parity, b, a)
            | _ -> None)
       | _ -> None)
  | _ -> None

let lower_fanout_ghz (c : ctx) (v : string) (lo : gexpr) (hi : gexpr) (pred : gpred)
    (ctrl : pfactor) (targ : pfactor) : prog option =
  let lo' = of_gexpr lo and hi' = of_gexpr hi in
  let cf = of_factor c ctrl in
  let tf = of_factor { c with c_binders = (v, lo', hi') :: c.c_binders } targ in
  let eligible = !(Optional_passes.transversal_ghz.cell) && !(Optional_passes.transversal_gates.cell)
                 && c.code.Code.k = 1 && ctrl.kind = Z && port_partner c cf && port_partner c tf in
  match eligible, Sysc_transversal.realise c.code "CX",
        Code.logical_row c.code Code.PZ 0, Code.logical_row c.code Code.PX 0 with
  | true, Ok real, Some zr, Some xr when own_block_read c && rounds_of real 0 = 1
                                         && Code.uniform_kind zr = Some Code.PZ && Code.uniform_kind xr = Some Code.PX
                                         && not zr.Code.negative && not xr.Code.negative ->
      let n = fold (Sub (hi', lo')) in
      let zw = List.length (Code.support zr) and xw = List.length (Code.support xr) in
      let start = resource_cursors c in
      let g_base = start.logical in
      let p_base = fold (Add (g_base, n)) in
      let top = fold (Add (p_base, n)) in
      let block_at base o kind = { lfam = c.lanc_band.fam; patch = fold (Add (base, o)); logical = Lit 0;
                                   lkind = kind; bound_depth = c.depth; lsel = None } in
      let alloc_one base o = { lo = fold (Add (base, o)); hi = fold (Add (base, Add (o, Lit 1))) } in
      let a_base = start.records in
      let b_base = fold (Add (a_base, Mul (n, Lit zw))) in
      let records_top = fold (Add (b_base, Mul (n, Lit xw))) in
      set_resource_cursors c { start with logical = top; records = records_top };
      let band base w o = { lo = fold (Add (base, Mul (o, Lit w))); hi = fold (Add (base, Mul (Add (o, Lit 1), Lit w))) } in
      let sel b = SelBits (CRec, b, c.depth) in
      let read kind block bits = seq_all [ Stmt (MeasLogical ({ block with lkind = kind }, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ] in
      let plain gate x y = Stmt (Transversal { tgate = gate; tblocks =
        [ Qec_ast.block_factor ~depth:x.bound_depth x.lfam x.patch; Qec_ast.block_factor ~depth:y.bound_depth y.lfam y.patch ] }) in
      (* a loop over the trips t in [0, count), each at its own offset o(t) *)
      let fresh_binder =
        let k = c.blk_next in c.blk_next <- k + 1;
        fun tag -> Printf.sprintf "rv_ghz%s%d" tag k in
      let prep = let t = fresh_binder "p" in
        ForRange (t, Lit 0, n, seq_all
          [ Stmt (PrepState (PSPlus, PFresh (alloc_one g_base (Var t))));
            Stmt (PrepState (PSZero, PFresh (alloc_one p_base (Var t)))) ]) in
      let check o =
        seq_all [ plain "CX" (block_at g_base (Sub (o, Lit 1)) Z) (block_at p_base o Z);
                  plain "CX" (block_at g_base o Z) (block_at p_base o Z);
                  read Z (block_at p_base o Z) (band a_base zw o) ] in
      let first = seq_all
        [ transversal_rounds c c.code "CX" cf (block_at p_base (Lit 0) Z) (rounds_of real 0) 0;
          plain "CX" (block_at g_base (Lit 0) Z) (block_at p_base (Lit 0) Z);
          read Z (block_at p_base (Lit 0) Z) (band a_base zw (Lit 0)) ] in
      let even = let t = fresh_binder "e" in
        ForRange (t, Lit 1, fold (Div (Add (n, Lit 1), Lit 2)), check (fold (Mul (Var t, Lit 2)))) in
      let odd = let t = fresh_binder "o" in
        ForRange (t, Lit 0, fold (Div (n, Lit 2)), check (fold (Add (Mul (Var t, Lit 2), Lit 1)))) in
      (* the data layer: each member's gate and the round of its target, each trip its own bands *)
      let checks = Code.check_count c.code in
      let at = resource_cursors c in
      (* the members' loops under their own binder, which the scheduler reads as independent trips *)
      let w = fresh_binder "w" in
      let on_w e = Gexpr.subst_env [ (v, Var w) ] e in
      let tf = { tf with patch = on_w tf.patch; logical = on_w tf.logical } in
      let offset = fold (Sub (Var w, lo')) in
      set_resource_cursors c { at with physical = fold (Add (at.physical, Mul (offset, Lit checks)));
                                       syndrome = fold (Add (at.syndrome, Mul (offset, Lit checks))) };
      let member = transversal_rounds c c.code "CX" (block_at g_base offset Z) tf 0 1 in
      set_resource_cursors c { at with physical = fold (Add (at.physical, Mul (n, Lit checks)));
                                       syndrome = fold (Add (at.syndrome, Mul (n, Lit checks))) };
      let fmask = on_w (fold (of_gpred pred)) in
      let guard = Printf.sprintf "rv_ghz_g%d" c.blk_next in
      c.blk_next <- c.blk_next + 1;
      let writes = ForRange (w, lo', hi', ForRange (guard, Lit 0, fmask, member)) in
      let erase = let t = fresh_binder "x" in
        ForRange (t, Lit 0, n, read X (block_at g_base (Var t) X) (band b_base xw (Var t))) in
      let all_b = sel { lo = b_base; hi = records_top } in
      let prefix = sel { lo = a_base; hi = fold (Add (a_base, Mul (Add (offset, Lit 1), Lit zw))) } in
      Some (seq_all
        [ Stmt (Alloc (ALogical, { lo = g_base; hi = top })); prep; first; even; odd; writes; erase
        ; Stmt (CondFrame ([ all_b ], [ cf ]))
        ; ForRange (w, lo', hi', ForRange (guard, Lit 0, fmask, Stmt (CondFrame ([ prefix ], [ tf ])))) ])
  | _ -> None

let transversal_ccz (c : ctx) ~(toffoli : bool) (fa : lfactor) (fb : lfactor) (fc : lfactor)
    : (Code.block * (string * Sysc_transversal.realisation) list) option =
  if not !(Optional_passes.transversal_gates.cell) || c.code.Code.k <> 1
     || not (List.for_all (port_partner c) [ fa; fb; fc ]) then None else
  let gates = [ "CX"; "CX"; (if toffoli then "XCX" else "CX") ] in
  let realised = List.map (fun g -> match Sysc_transversal.realise c.code g with
    | Ok r -> Some (g, r) | Error _ -> None) gates in
  if List.mem None realised then None else Some (c.code, List.filter_map Fun.id realised)

(* `transversal-gates`: one port coupling of ppmc's injection idioms (a |Y+> quarter rotation, a
   |T> injection, docs/design/TRANSVERSAL_GATES.md): M(P_f Z_x) -> r0, M(X_x) -> r1, and the frame
   P_f^r1 among the frames that follow.  With f logical 0 of a data block and x a port of the
   ports' k = 1 code realising U (CX for P = Z, XCX for P = X), it is U, then the Z readout of x
   into r0: the pair is U† M(X_x) M(Z_x) U, and U† on x in an X eigenstate s is P_f^s, which
   cancels the frame, as for the CCZ state.  r1 is not written, so it must have no writer in this
   unit yet and not be a kept register's: a later read of it is then refused by name (`of_csite`),
   never served another value.  Returns the coupling and the rest, the other frames first. *)
let transversal_port_window (c : ctx) (p : ast) : (prog * ast) option =
  if not !(Optional_passes.transversal_gates.cell) || c.code.Code.k <> 1 then None else
  let key f = norm (fold (of_gexpr f.qubit)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && f.sel = None && g.sel = None && key f = key g in
  let record (r : csite) (r' : csite) = r.creg = r'.creg && norm (fold (of_gexpr r.cidx)) = norm (fold (of_gexpr r'.cidx)) in
  match spine_take 2 p with
  | Some ([ MeasP ([ f; a ], r0); MeasP ([ xa ], r1) ], rest)
    when f.reg = Q && (f.kind = Z || f.kind = X) && f.sel = None
         && a.reg = Anc && a.kind = Z && a.sel = None && same xa { a with kind = X } ->
      let rec frames acc p = match spine_take 1 p with
        | Some ([ Cond (s, FrameP [ g ]) ], rest') when record s r1 && same g f -> Some (List.rev acc, rest')
        | Some ([ (Cond (_, FrameP _) | FrameP _) as item ], rest') -> frames (item :: acc) rest'
        | _ -> None in
      let unwritten = not (List.mem r1.creg !store_regs)
        && List.assoc_opt (slot_key r1) c.c_slots = None
        && List.find_map (fun e -> match_export c r1.creg (fold (of_gexpr r1.cidx)) e) c.c_exports = None in
      let gate = if f.kind = Z then "CX" else "XCX" in
      (match frames [] rest, Sysc_transversal.realise c.code gate with
       | Some (others, rest'), Ok r when unwritten && port_partner c (of_factor c f) ->
           let data = of_factor c f and port = of_factor c a in
           (match port_readout c a r0 with
            | None -> None
            | Some read ->
                let coupling = transversal_rounds c c.code gate data port (rounds_of r 0) 0 in
                Some (mk_seq coupling read, Qppm_ast.seq_all (others @ [ rest' ])))
       | _ -> None)
  | _ -> None

(* `transversal-s` (Zhou2025 F22, on a code that has the gate): the quarter rotation of a Z logical as ppmc writes it,
   |Y+> port, M(Z_f Z_x), M(X_x) and its frames, is exp(-i pi/4 Z) up to phase: S (S-dagger for a negative rotation),
   on a k = 1 code whose declared S has no move, then one round.  Its two records are not written, so the rule applies
   only when neither has a reader yet that a kept register names.  The rotated surface code's S is the mid-round fold
   (docs/design/TRANSVERSAL_GATES.md, stage 4): its code declares no such gate, and it keeps its surgery. *)
let transversal_s_window (c : ctx) (p : ast) : (prog * ast) option =
  if not !(Optional_passes.transversal_s.cell) || c.code.Code.k <> 1 then None else
  let unwritten (r : csite) =
    not (List.mem r.creg !store_regs)
    && List.assoc_opt (slot_key r) c.c_slots = None
    && List.find_map (fun e -> match_export c r.creg (fold (of_gexpr r.cidx)) e) c.c_exports = None in
  let take k =
    match spine_take k p with
    | Some ((PrepMagic (YPlus, _) :: MeasP ([ f; _ ], r0) :: MeasP (_, r1) :: _ as items), rest)
      when f.reg = Q && f.kind = Z && f.sel = None && quarter_items [ f ] (k = 6) items && unwritten r0 && unwritten r1 ->
        Some (f, k = 6, rest)
    | _ -> None in
  match (match take 6 with Some x -> Some x | None -> take 5) with
  | None -> None
  | Some (f, neg, rest) ->
      let gate = if neg then "Sdg" else "S" in
      let data = of_factor c f in
      (match c.layout, Sysc_transversal.realise c.code gate with
       | None, Ok (Sysc_transversal.Declared { Code.trelabel = None; _ }) ->
           let checks = Code.check_count c.code in
           let at = resource_cursors c in
           let band base = { lo = base; hi = fold (Add (base, Lit checks)) } in
           set_resource_cursors c
             { at with physical = fold (Add (at.physical, Lit checks)); syndrome = fold (Add (at.syndrome, Lit checks)) };
           Some (seq_all
             [ Stmt (Transversal { tgate = gate; tblocks = [ Qec_ast.block_factor ~depth:data.bound_depth data.lfam data.patch ] })
             ; Stmt (Extract (Lit 1, Some { eblk = { fam = data.lfam; blk = data.patch; log = Lit 0 }
                                          ; edst = band at.syndrome; eblocks = 1; eanc = Some (band at.physical)
                                          ; eparents = None; ephase = None; erange = None }))
             ; Stmt (Decode (Lit 1, Some (CSyn, band at.syndrome))) ], rest)
       | _ -> None)

(* `transversal-autoccz`: an AutoCCZ consumption as the source writes it (S-ACCX),
     M(P_f Z_x) -> r  for the three state blocks x, then  M(X_x) -> s  for each,
   with the frame P_f^s somewhere among what follows.  Each pair is U† M(X_x) M(Z_x) U as in
   `transversal_port_window`, with U = CX(f -> x) for P = Z and XCX(f, x) for P = X.  M(Z_x) leaves x
   a product with everything else, the routing pairs linked to it included, so M(X_x) only reads a
   fresh bit s and U† is P_f^s, which the frame cancels.  So each block is U and its Z readout into r;
   s is not written, and a later read of it is refused by name.  The routing pairs are read as before.
   Returns the couplings and the rest, without those frames.  Test: compiler/test/transversal_gates.ml. *)
let transversal_autoccz_window (c : ctx) (p : ast) : (prog * ast) option =
  if not !(Optional_passes.transversal_autoccz.cell) || not !(Optional_passes.transversal_gates.cell)
     || c.code.Code.k <> 1 then None else
  let key f = norm (fold (of_gexpr f.qubit)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && f.sel = None && g.sel = None && key f = key g in
  let same_record (r : csite) (r' : csite) = r.creg = r'.creg && norm (fold (of_gexpr r.cidx)) = norm (fold (of_gexpr r'.cidx)) in
  match spine_take 6 p with
  | Some ([ MeasP ([ f0; a0 ], r0); MeasP ([ f1; a1 ], r1); MeasP ([ f2; a2 ], r2);
            MeasP ([ x0 ], s0); MeasP ([ x1 ], s1); MeasP ([ x2 ], s2) ], rest)
    when List.for_all (fun (f, a, x) ->
        f.reg = Q && (f.kind = Z || f.kind = X) && f.sel = None
        && a.reg = Anc && a.kind = Z && a.sel = None && same x { a with kind = X })
        [ (f0, a0, x0); (f1, a1, x1); (f2, a2, x2) ] ->
      let trios = [ (f0, a0, r0, s0); (f1, a1, r1, s1); (f2, a2, r2, s2) ] in
      let unwritten (s : csite) = not (List.mem s.creg !store_regs)
        && List.assoc_opt (slot_key s) c.c_slots = None
        && List.find_map (fun e -> match_export c s.creg (fold (of_gexpr s.cidx)) e) c.c_exports = None in
      let is_frame item = List.exists (fun (f, _, _, s) -> match item with
          | Cond (s', FrameP [ g ]) -> same_record s' s && same g f
          | _ -> false) trios in
      (* the whole spine, without the three frames: None unless exactly three were there *)
      let rec strip kept found p = match spine_take 1 p with
        | Some ([ item ], rest') when is_frame item -> strip kept (found + 1) rest'
        | Some ([ item ], rest') when found < 3 -> strip (item :: kept) found rest'
        | _ -> if found = 3 then Some (Qppm_ast.seq_all (List.rev_append kept [ p ])) else None in
      let couple (f, a, r, s) =
        let gate = if f.kind = Z then "CX" else "XCX" in
        match Sysc_transversal.realise c.code gate with
        | Ok real when unwritten s && port_partner c (of_factor c f) ->
            (* the port first: its readout consumes it *)
            let data = of_factor c f and port = of_factor c a in
            Option.map (fun read -> (gate, real, data, port, read)) (port_readout c a r)
        | _ -> None in
      (match strip [] 0 rest with
       | None -> None
       | Some rest' ->
           let plans = List.map couple trios in
           if List.mem None plans then None else
           let plans = List.filter_map Fun.id plans in
           let couplings = List.map (fun (gate, real, data, port, _) ->
               transversal_rounds c c.code gate data port (rounds_of real 0) 0) plans in
           let reads = List.map (fun (_, _, _, _, read) -> read) plans in
           Some (seq_all (couplings @ reads), rest'))
  | _ -> None

(* `transversal-gates`: a nondestructive measurement of one Z or X factor f, logical 0 of a data
   block of the ports' k = 1 code, is a fresh port x in |0>, U (CX(f -> x) for Z, XCX(f, x) for X)
   and the Z readout of x into [dst].  U is its own inverse and maps Z_x to P_f Z_x, so the readout
   measures P_f Z_x on x in |0>, that is P_f, and leaves f projected, x in the outcome's state (the
   surgery measurement's action). *)
let transversal_measurement (c : ctx) (pl : pfactor list) (dst : csite) : prog option =
  match pl with
  | [ f ] when !(Optional_passes.transversal_gates.cell) && c.code.Code.k = 1 && f.reg = Q
               && (f.kind = Z || f.kind = X) && f.sel = None && port_partner c (of_factor c f) ->
      let gate = if f.kind = Z then "CX" else "XCX" in
      (match Sysc_transversal.realise c.code gate with
       | Error _ -> None
       | Ok r ->
           let data = of_factor c f in
           let start = resource_cursors c in
           let block = { lo = start.logical; hi = fold (Add (start.logical, Lit 1)) } in
           set_resource_cursors c { start with logical = block.hi };
           let port = { lfam = c.lanc_band.fam; patch = block.lo; logical = Lit 0; lkind = Z
                      ; bound_depth = c.depth; lsel = None } in
           let coupling = transversal_rounds c c.code gate data port (rounds_of r 0) 0 in
           let read, sel = rv_readout c port in
           bind_slot c dst sel;
           Some (store_after dst sel (seq_all
             [ Stmt (Alloc (ALogical, block)); Stmt (PrepState (PSZero, PFresh block)); coupling; read ])))
  | _ -> None

let lower_ccz ?(toffoli = false) (c : ctx) (za : pfactor) (zb : pfactor) (zc : pfactor) : prog =
  let zc = if toffoli then { zc with kind = X } else zc in
  let fa = of_factor c za and fb = of_factor c zb and fc = of_factor c zc in
  let start = resource_cursors c in
  let blocks = { lo = start.logical; hi = fold (Add (start.logical, Lit 3)) } in
  set_resource_cursors c { start with logical = blocks.hi };
  let port k kind =
    { lfam = c.lanc_band.fam; patch = fold (Add (blocks.lo, Lit k)); logical = Lit 0;
      lkind = kind; bound_depth = c.depth; lsel = None } in
  let magic = seq_all [ Stmt (Alloc (ALogical, blocks)); Stmt (Magic (MCczState, Lit 1, Some blocks)) ] in
  match transversal_ccz c ~toffoli fa fb fc with
  | Some (code, gates) ->
      (* `transversal-gates`: each port couples by a transversal gate and is read out in Z
         (docs/design/TRANSVERSAL_GATES.md, "The CCZ state through transversal gates") *)
      let couple (f : lfactor) k (gate, r) = transversal_rounds c code gate f (port k Z) (rounds_of r 0) 0 in
      let ta = couple fa 0 (List.nth gates 0) and tb = couple fb 1 (List.nth gates 1) and tc = couple fc 2 (List.nth gates 2) in
      let ra, ma = rv_readout c (port 0 Z) in
      let rb, mb = rv_readout c (port 1 Z) in
      let rc, mc = rv_readout c (port 2 Z) in
      seq_all
        [ magic; ta; tb; tc; ra; rb; rc
        ; (if !uniform_fixups then uniform_fused c ma zb zc else Guard ([ ma ], lower_fused c zb zc))
        ; (if !uniform_fixups then uniform_fused c mb za zc else Guard ([ mb ], lower_fused c za zc))
        ; (if !uniform_fixups then uniform_fused c mc za zb else Guard ([ mc ], lower_fused c za zb))
        ; Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])))
        ; Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])))
        ; Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ]))) ]
  | None ->
  let pa, ma = rv_surgery c [ fa; port 0 Z ] in
  let pb, mb = rv_surgery c [ fb; port 1 Z ] in
  let pc, mc = rv_surgery c [ fc; port 2 Z ] in
  (* Scratch (FORMALRV_CCZ_TWIST=1; docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, identity CCZ):
     the three corrections CZ_bc^ma, CZ_ac^mb, CZ_ab^mc (CX for the Toffoli target) are absorbed into
     twisted readouts of the CCZ blocks, X_x Z_y^mc Z_z^mb, X_y Z_x^mc Z_z^ma, X_z Z_x^mb Z_y^ma, which
     commute and touch no data.  The residual frames below are unchanged.  Checked on all 64 branches
     (compiler/_scratch/qopt/tests/ccz_twist_identity.py, toffoli_twist_identity.py). *)
  let twist = !(Optional_passes.ccz_twist.cell) in
  let sel_port k kind s = { (port k kind) with lsel = Some s } in
  let batch = twist && !(Optional_passes.batch.cell) in
  let twisted = [ [ port 0 X; sel_port 1 Z mc; sel_port 2 Z mb ]
                ; [ port 1 X; sel_port 0 Z mc; sel_port 2 Z ma ]
                ; [ port 2 X; sel_port 0 Z mb; sel_port 1 Z ma ] ] in
  let joint, rx, ry, rz, sx, sy, sz =
    if batch then
      let prog, sels = rv_batch c twisted in
      (prog, Skip, Skip, Skip, List.nth sels 0, List.nth sels 1, List.nth sels 2)
    else
      let rx, sx = if twist then rv_surgery c (List.nth twisted 0) else rv_readout c (port 0 X) in
      let ry, sy = if twist then rv_surgery c (List.nth twisted 1) else rv_readout c (port 1 X) in
      let rz, sz = if twist then rv_surgery c (List.nth twisted 2) else rv_readout c (port 2 X) in
      (Skip, rx, ry, rz, sx, sy, sz) in
  let body =
    if batch then
      [ magic; pgroup [ pa; pb; pc ]; joint
      ; Stmt (CondFrame ([ sx ], [ fa ])); Stmt (CondFrame ([ sy ], [ fb ])); Stmt (CondFrame ([ sz ], [ fc ])) ]
    else if twist then
      [ magic; pgroup [ pa; pb; pc ]; pgroup [ rx; ry; rz ]
      ; Stmt (CondFrame ([ sx ], [ fa ])); Stmt (CondFrame ([ sy ], [ fb ])); Stmt (CondFrame ([ sz ], [ fc ])) ]
    else if !parallel_toffoli then begin
      let (a1, s1) = fused_stages c zb zc in
      let (a2, s2) = fused_stages c za zc in
      let (a3, s3) = fused_stages c za zb in
      let layer f = pgroup (List.map2 (fun m s -> Guard ([ m ], f s)) [ ma; mb; mc ] [ s1; s2; s3 ]) in
      [ magic; pgroup [ pa; pb; pc ]; pgroup [ rx; ry; rz ]; a1; a2; a3
      ; Stmt (CondFrame ([ sx ], [ fa ])); Stmt (CondFrame ([ sy ], [ fb ])); Stmt (CondFrame ([ sz ], [ fc ]))
      ; layer (fun (a, _, _, _) -> a); layer (fun (_, b, _, _) -> b); layer (fun (_, _, r, _) -> r)
      ; seq_all (List.map2 (fun m (_, _, _, fr) -> Guard ([ m ], fr)) [ ma; mb; mc ] [ s1; s2; s3 ]) ]
    end else
      [ magic; pa; pb; pc; rx; ry; rz
      ; Stmt (CondFrame ([ sx ], [ fa ])); Stmt (CondFrame ([ sy ], [ fb ])); Stmt (CondFrame ([ sz ], [ fc ]))
      ; (if !uniform_fixups then uniform_fused c ma zb zc else Guard ([ ma ], lower_fused c zb zc))
      ; (if !uniform_fixups then uniform_fused c mb za zc else Guard ([ mb ], lower_fused c za zc))
      ; (if !uniform_fixups then uniform_fused c mc za zb else Guard ([ mc ], lower_fused c za zb)) ] in
  seq_all
    (body @ [
      Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])))
    ; Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])))
    ; Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ]))) ])

(* Scratch (FORMALRV_AUTOCCZ=1, owner-approved 2026-09-26): the CCZ and Toffoli
   fusions consume an AutoCCZ state (Gidney & Fowler 2019, arXiv:1905.08916),
   as GE2021's adder does (main.tex 773-775).  The state is a system call
   (`magic |AutoCCZ>`): the VM's factory service delivers nine blocks, the CCZ
   state x, y, z and one delayed-choice routing pair per possible CZ fixup,
     pair (b,c): blocks 3,4 linked to y,z;  pair (a,c): 5,6 to x,z;
     pair (a,b): 7,8 to x,y,
   each pair prepared as CZ|++> and CNOT-linked from its two state qubits.
   Consumption on the data:
     M(Z_a Z_x) -> ma; M(Z_b Z_y) -> mb; M(Z_c Z_z) -> mc; read x, y, z in X;
     frames Z_a^sx Z_b^sy Z_c^sz and Z_c^(ma mb) Z_b^(ma mc) Z_a^(mb mc), as in
     `lower_ccz`;
     each pair (u,v) chosen by m (ma for (b,c), mb for (a,c), mc for (a,b)):
       both routing blocks read destructively in Z if m, in X otherwise, as a
       runtime if/else (`when m: measure Z[k] -> z_k`, `when ¬m: measure X[k] ->
       x_k`, each branch its own band);
       m = 1 applies CZ(u,v) with frames Z_u^(z2 + p_v) Z_v^(z1 + p_u);
       m = 0 skips it with frames Z_u^x1 Z_v^x2 (`when ¬m`);
     where z_k / x_k are routing block k's logical Z / X readouts and p_u is u's
     own merge outcome.
   The fixups are thus measurement bases chosen after the decode, and no Clifford
   correction touches the data.  With `toffoli`, the target couples through
   M(X_t Z_z) and its frames are X_t, exactly as in `lower_ccz`.  The code needs
   positive uniform logical Z and X representatives (k = 1); otherwise the rule
   is not used. *)

let autoccz_enabled = Optional_passes.autoccz.cell
let autoccz_count = ref 0

let autoccz_supports (code : Code.block) =
  match Code.logical_row code Code.PZ 0, Code.logical_row code Code.PX 0 with
  | Some z, Some x when code.Code.k = 1 && not z.Code.negative && not x.Code.negative
      && Code.uniform_kind z = Some Code.PZ && Code.uniform_kind x = Some Code.PX ->
      Some (List.length (Code.support z), List.length (Code.support x))
  | _ -> None

let lower_autoccz ?(toffoli = false) (c : ctx) (za : pfactor) (zb : pfactor) (zc : pfactor) : prog option =
  match autoccz_supports c.code with
  | None -> None
  | Some (zlen, xlen) ->
  incr autoccz_count;
  let zc = if toffoli then { zc with kind = X } else zc in
  let fa = of_factor c za and fb = of_factor c zb and fc = of_factor c zc in
  let start = resource_cursors c in
  let blocks = { lo = start.logical; hi = fold (Add (start.logical, Lit 9)) } in
  set_resource_cursors c { start with logical = blocks.hi };
  let port k kind =
    { lfam = c.lanc_band.fam; patch = fold (Add (blocks.lo, Lit k)); logical = Lit 0;
      lkind = kind; bound_depth = c.depth; lsel = None } in
  let magic = seq_all [ Stmt (Alloc (ALogical, blocks)); Stmt (Magic (MAutoCczState, Lit 1, Some blocks)) ] in
  let pa, ma = rv_surgery c [ fa; port 0 Z ] in
  let pb, mb = rv_surgery c [ fb; port 1 Z ] in
  let pc, mc = rv_surgery c [ fc; port 2 Z ] in
  let rx, sx = rv_readout c (port 0 X) in
  let ry, sy = rv_readout c (port 1 X) in
  let rz, sz = rv_readout c (port 2 X) in
  let bits w =
    let at = resource_cursors c in
    let b = { lo = at.records; hi = fold (Add (at.records, Lit w)) } in
    set_resource_cursors c { at with records = b.hi };
    b in
  let sel b = SelBits (CRec, b, c.depth) in
  (* Every read (the three state blocks, then the six routing blocks) comes
     first, so the reads and their decodes can run side by side; the frames,
     which are classical, follow. *)
  let pair choice (u, pu) (v, pv) (k1, k2) =
    let zb1 = bits zlen and xb1 = bits xlen and zb2 = bits zlen and xb2 = bits xlen in
    let read_as k kind b = seq_all [ Stmt (MeasLogical (port k kind, b)); Stmt (Decode (Lit 1, Some (CRec, b))) ] in
    let read k zb xb = seq_all [ Guard ([ choice ], read_as k Z zb); Guard ([ negate choice ], read_as k X xb) ] in
    let z1 = sel zb1 and x1 = sel xb1 and z2 = sel zb2 and x2 = sel xb2 in
    let on_choice s f = Guard ([ choice ], Stmt (CondFrame ([ s ], [ f ]))) in
    let off_choice s f = Guard ([ negate choice ], Stmt (CondFrame ([ s ], [ f ]))) in
    (seq_all [ read k1 zb1 xb1; read k2 zb2 xb2 ],
     seq_all
      [ (* m = 1: CZ(u,v) with Z_u^(z2 + p_v) Z_v^(z1 + p_u) *)
        on_choice z2 u; on_choice pv u; on_choice z1 v; on_choice pu v
      (* m = 0: Z_u^x1 Z_v^x2 *)
      ; off_choice x1 u; off_choice x2 v ]) in
  let read_bc, fix_bc = pair ma (fb, mb) (fc, mc) (3, 4) in
  let read_ac, fix_ac = pair mb (fa, ma) (fc, mc) (5, 6) in
  let read_ab, fix_ab = pair mc (fa, ma) (fb, mb) (7, 8) in
  Some (seq_all
    [ magic; pa; pb; pc; rx; ry; rz; read_bc; read_ac; read_ab
    ; Stmt (CondFrame ([ sx ], [ fa ])); Stmt (CondFrame ([ sy ], [ fb ])); Stmt (CondFrame ([ sz ], [ fc ]))
    ; fix_bc; fix_ac; fix_ab
    ; Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])))
    ; Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])))
    ; Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ]))) ])

(* Opt-in Toffoli fusion (FORMALRV_FUSE_TOFFOLI=1), under the CCZ fusion's
   approval.  Conjugating the CCZ-state protocol by H_t is CCX(a, b, t) itself:
   the target couples through M(X_t Z_z), its frames become X_t^sz and
   X_t^(ma mb), and the corrections CZ_bt^ma, CZ_at^mb become CNOT(b, t)^ma,
   CNOT(a, t)^mb.  All corrections still commute and no Hadamard is emitted.
   ppmc merges commuting same-axis rotations across gates, so CCX reaches R1 as
     [Q(Z_t)]  Q(X_t)  frame Z_t  CCZ(a, b, t)  Q(X_t)  [Q(Z_t)]
   where a bracketed quarter may have been absorbed by a neighbouring gate.  In
   time order Q(X_t) Z_t CCZ Q(X_t) = Q(Z_t)^-1 CCX Q(Z_t)^-1: a present outer
   quarter cancels, an absent one leaves a negative quarter on Z_t, written on
   the consumed Q(X_t)'s own port and record slots. *)
let fuse_toffoli_enabled = Optional_passes.fuse_toffoli.cell
let fused_toffoli_count = ref 0

let take_quarter (f : pfactor) p =
  match spine_take 5 p with
  | Some (items, rest) when quarter_items [ f ] false items -> Some (items, rest)
  | _ -> None

let negative_quarter (f : pfactor) (items : ast list) : ast =
  let item = function
    | MeasP ([ _; port ], r) -> MeasP ([ f; port ], r)
    | Cond (s, FrameP _) -> Cond (s, FrameP [ f ])
    | x -> x in
  List.fold_right (fun x acc -> App (x, acc)) (List.map item items @ [ FrameP [ f ] ]) Nop

let match_toffoli (p : ast) :
    (pfactor * pfactor * pfactor * ast option * ast option * ast) option =
  let key f = norm (fold (of_gexpr f.qubit)) in
  let same f g = f.reg = g.reg && f.kind = g.kind && key f = key g in
  let core (t : pfactor) p =
    let xt = { t with kind = X } in
    match take_quarter xt p with
    | None -> None
    | Some (first, p) ->
        match spine_take 1 p with
        | Some ([ FrameP [ f ] ], p) when same f t ->
            (match match_ccz p with
             | Some (a, b, c, p) when key c = key t ->
                 Option.map (fun (second, p) -> (a, b, first, second, p)) (take_quarter xt p)
             | _ -> None)
        | _ -> None in
  let finish t pre (a, b, _, second, p) =
    match take_quarter t p with
    | Some (_, rest) -> Some (a, b, t, pre, None, rest)
    | None -> Some (a, b, t, pre, Some (negative_quarter t second), p) in
  match spine_take 5 p with
  | Some (PrepMagic (YPlus, _) :: MeasP ([ f; _ ], _) :: _, _) when f.reg = Q ->
      if f.kind = Z then
        Option.bind (take_quarter f p) (fun (_, rest) ->
          Option.bind (core f rest) (finish f None))
      else if f.kind = X then
        let t = { f with kind = Z } in
        Option.bind (core t p) (fun ((_, _, first, _, _) as m) ->
          finish t (Some (negative_quarter t first)) m)
      else None
  | _ -> None

let fusable_cx p =
  if not (!fuse_cx_enabled || !fuse_cz_enabled) then None else
  match spine_take 17 p with
  | None -> None
  | Some (items, rest) ->
      let key f = norm (fold (of_gexpr f.qubit)) in
      let positive = function Lit n -> n > 0 | _ -> false in
      match match_fused items with
      | Some (FusedCX, ctrl, targ) when !fuse_cx_enabled ->
          if not (check_pauli_factors "fused CX" [ ctrl; targ ]) then incr fused_cx_obligations;
          incr fused_cx_count;
          Some (ctrl, targ, rest)
      | Some (FusedCZ, a, b) when !fuse_cz_enabled && key a <> key b ->
          if not (positive (fold (Sub (key a, key b))) || positive (fold (Sub (key b, key a)))) then
            incr fused_cx_obligations;
          incr fused_cz_count;
          Some (a, b, rest)
      | _ -> None

(* The layout-time half of a `.qec` rewrite whose loop trips need more records
   than the loop body writes (carry pipelining, FORMALRV_PIPELINE_CARRY): given a
   lowered loop and the gadgets lowered so far, the per-trip record stride it
   needs.  R1 lays the loop out with at least that stride.  Off by default. *)
let loop_record_need : (Qec_ast.prog -> Qec_ast.gadget list -> int option) ref =
  ref (fun _ _ -> None)

let qec_gadgets_so_far (c : ctx) (lg : lenv) : Qec_ast.gadget list =
  List.map (fun l -> { Qec_ast.gname = l.lname
    ; gformals = Call_summary.declaration ~code:c.code.Code.name ~data_blocks:(Lit 1)
        ~logical_blocks:(Lit 1) l.lsummary
    ; gbody = l.lbody
    ; gtotals = { t_qubits = Lit 1; t_bits = Lit 0; t_anc = Lit 0 }; grequires = []; gmagic_in = [] }) lg

let rec lower_in ?capture (c : ctx) (declared : string list) (lg : lenv) (n : int) (p : ast) :
    prog * drops * int =
  match capture with
  | None -> lower_step c declared lg n p
  | Some emit ->
      let before = plan_state c in
      let children = ref [] and pitch = ref None in
      let target, losses, next = lower_step
        ~capture:(fun child -> children := child :: !children)
        ~frame:(fun widths -> pitch := Some widths) c declared lg n p in
      (* Publish only a complete successful subtree. A failed probe/branch cannot
         leave a partial plan in the caller's collection. Calls are never opened. *)
      emit { source_node = p; target_node = target; before; after = plan_state c
        ; serial_before = n; serial_after = next; losses
        ; children = List.rev !children; loop_pitch = !pitch
        ; callee = (match p with Qppm_ast.Call (name,_,_) -> lenv_find lg name | _ -> None) };
      target, losses, next

and lower_step ?capture ?frame (c : ctx) (declared : string list) (lg : lenv)
    (n : int) (p : ast) :
    prog * drops * int =
  match (if capture = None && !fuse_toffoli_enabled then match_toffoli p else None) with
  | Some (a, b, t, pre, post, rest) ->
      let key f = norm (fold (of_gexpr f.qubit)) in
      let positive = function Lit n -> n > 0 | _ -> false in
      let separated f g = positive (fold (Sub (key f, key g))) || positive (fold (Sub (key g, key f))) in
      if not (separated a b && separated a t && separated b t) then incr fused_cx_obligations;
      incr fused_toffoli_count;
      let pp, dp, n0 = lower_in c declared lg n (Option.value pre ~default:Nop) in
      let fused = match (if !autoccz_enabled then lower_autoccz ~toffoli:true c a b t else None) with
        | Some p -> p
        | None -> lower_ccz ~toffoli:true c a b t in
      let rest = match post with Some q -> App (q, rest) | None -> rest in
      let pr, dr, n1 = lower_in c declared lg n0 rest in
      (mk_seq pp (mk_seq fused pr), drops_add dp dr, n1)
  | None ->
  match (if capture = None && !fuse_ccz_enabled then match_ccz p else None) with
  | Some (a, b, cc, rest) ->
      let key f = norm (fold (of_gexpr f.qubit)) in
      let positive = function Lit n -> n > 0 | _ -> false in
      let separated f g = positive (fold (Sub (key f, key g))) || positive (fold (Sub (key g, key f))) in
      if not (separated a b && separated a cc && separated b cc) then incr fused_cx_obligations;
      incr fused_ccz_count;
      let fused = match (if !autoccz_enabled then lower_autoccz c a b cc else None) with
        | Some p -> p
        | None -> lower_ccz c a b cc in
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq fused pr, dr, n1)
  | None ->
  match (if capture = None && !fuse_hcxh_enabled then spine_take 47 p else None) with
  | Some (items, rest) when match_hcxh items <> None ->
      let ctrl, targ = Option.get (match_hcxh items) in
      if not (check_pauli_factors "fused CZ" [ ctrl; targ ]) then incr fused_cx_obligations;
      incr fused_hcxh_count;
      let fused = lower_fused c ctrl targ in
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq fused pr, dr, n1)
  | _ ->
  match (if capture = None && !reset_read_enabled then spine_take 17 p else None) with
  | Some (items, rest) when (match match_reset_read items with
      | None -> false
      | Some (q, _, _, _) ->
          (match reset_read_code c (fun () -> (of_factor c q).lfam) with
           | Some code -> Code.logical_row code Code.PX 0 <> None && code.Code.k = 1
           | None -> false)) ->
      let q, rc, sc, body' = Option.get (match_reset_read items) in
      let qcode = Option.get (reset_read_code c (fun () -> (of_factor c q).lfam)) in
      (match Code.logical_row qcode Code.PX 0 with
       | Some row when Code.uniform_kind row = Some Code.PX && not row.Code.negative -> ()
       | _ -> refuse "reset read needs a positive uniform X logical row");
      incr reset_read_count;
      let zf = of_factor c q and xf = of_factor c { q with kind = X } in
      let at = resource_cursors c in
      let width = List.length (Code.support (Option.get (Code.logical_row qcode Code.PX 0))) in
      let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
      set_resource_cursors c { at with records = bits.hi };
      bind_slot c rc (SelBits (CRec, bits, c.depth));
      let read = seq_all [ Stmt (MeasLogical (xf, bits)); Stmt (PrepState (PSZero, prep_factor PSZero zf));
                           Stmt (Decode (Lit 1, Some (CRec, bits))) ] in
      let tail = if body' = Nop then rest else App (Cond (sc, body'), rest) in
      let pr, dr, n1 = lower_in c declared lg n tail in
      (* the outcome is stored in a retained source register, as every other measurement's is and
         as the chain's A-Readout does: the guard reads that cell, so without the store nothing
         orders it after the read (issue #37; owner, 4 November 2026) *)
      (mk_seq (store_after rc (SelBits (CRec, bits, c.depth)) read) pr, dr, n1)
  | _ ->
  match (if capture = None && !fuse_cx_pair_enabled then spine_take 23 p else None) with
  | Some (items, rest) when match_fused_pair items <> None ->
      let ctrl, t, u = Option.get (match_fused_pair items) in
      if not (check_pauli_factors "fused CX pair" [ ctrl; t; u ]) then incr fused_cx_obligations;
      incr fused_cx_pair_count;
      let fused = lower_fused ~more:[ u ] c ctrl t in
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq fused pr, dr, n1)
  | _ ->
  match (if capture = None then fusable_cx p else None) with
  | Some (ctrl, targ, rest) ->
      let fused = lower_fused c ctrl targ in
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq fused pr, dr, n1)
  | None ->
  match (if capture = None then fusable_h p else None) with
  | Some (q, rest) ->
      let fused = lower_h c q in
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq fused pr, dr, n1)
  | None ->
  match (if capture = None then transversal_autoccz_window c p else None) with
  | Some (couplings, rest) ->
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq couplings pr, dr, n1)
  | None ->
  match (if capture = None then transversal_s_window c p else None) with
  | Some (gate, rest) ->
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq gate pr, dr, n1)
  | None ->
  match (if capture = None then transversal_port_window c p else None) with
  | Some (coupling, rest) ->
      let pr, dr, n1 = lower_in c declared lg n rest in
      (mk_seq coupling pr, dr, n1)
  | None ->
  match p with
  (* R1.1 *)
  | Nop -> (Skip, drops_zero, n)
  (* R1.2.  mk_seq ABSORBS Skip, and that is not cosmetic — see qec_ast. *)
  | App (a, b) ->
      let pa, da, n1 = lower_in ?capture c declared lg n a in
      let pb, db, n2 = lower_in ?capture c declared lg n1 b in
      (mk_seq pa pb, drops_add da db, n2)
  (* THE SLOT WIDTH IS THE WIDEST TRIP'S, NOT THIS TRIP'S.
     `Gexpr.bound_over` (§8b there) turns a per-trip width that mentions the
     binder into one binder-free bound that dominates every trip, so the layout
     `base + (v - lo)*B` stays DISJOINT and the advance `(hi - lo)*B` carries no
     binder into the caller's cursor.  Measured before it existed:
       80_CainXu  `for s < lg`, anc width `(n/2^s - 1)*5904` — trips OVERLAPPED
                  (the width shrinks, trip s+1 started before trip s ended);
       70_Gidney  `for i < k`,  anc width `378 + (2^i - 1)*2952` — trips were
                  disjoint but `i` escaped into every later header.
     A width with no known direction (a remainder, a table read of the binder)
       is REFUSED by name — never laid out at a guessed pitch. *)
  (* R1.3 — SAME binder, SAME symbolic bounds, body lowered ONCE.        [A3a]

     AND EACH TRIP GETS ITS OWN BANDS.                               [A8d]
     The body is lowered in a FRESH sub-context starting at cursor ZERO, which
     yields its PER-TRIP width W.  It is then shifted by `base + (v - lo)*W`, so
     trip `v` writes a band no other trip writes, and the caller's cursor
     advances by `(hi - lo)*W`.

     WITHOUT THIS EVERY TRIP WROTE THE SAME BITS.  Measured: MeasAdder's
       `gidneyInterior(i)` decoded `c[9912,9936)` on every trip of its loop. *)
  (* R1.4 has the same iteration order, so both ascending forms share one allocator. *)
  | ForRange (v, lo, hi, body)
    when capture = None && !record_fanout_enabled && c.code.Code.k = 1 && record_row v body <> None ->
      let parity, ctrl, targ = Option.get (record_row v body) in
      incr fused_cx_obligations;
      incr fused_fanout_count;
      let select = (resource_cursors c).records in
      let parities, dp, n1 = match parity with
        | Ite (p, Cond (s, _), _) ->
            (* the copies: one-bit parities of the records read, trip by trip *)
            let scoped = { c with c_binders = (v, of_gexpr lo, of_gexpr hi) :: c.c_binders } in
            let sel, ds = of_csite scoped s in
            let bit = fold (Add (select, Sub (Var v, of_gexpr lo))) in
            let at = resource_cursors c in
            set_resource_cursors c { at with records = fold (Add (at.records, of_gexpr (Sub (hi, lo)))) };
            (ForRange (v, of_gexpr lo, of_gexpr hi,
                       Stmt (ParityRec ("rv_rowbit", Lit 1, fold (of_gpred p), [ sel ], { lo = bit; hi = fold (Add (bit, Lit 1)) }))), ds, n)
        | _ -> lower_in c declared lg n (ForRange (v, lo, hi, parity)) in
      let width = fold (Sub ((resource_cursors c).records, select)) in
      if fold (Sub (width, of_gexpr (Sub (hi, lo)))) <> Lit 0 || fold (Sub (of_gexpr (Sub (hi, lo)), width)) <> Lit 0 then
        refuse "record-fanout: the row's parities take %s records for %s trips" (pp width) (pp (fold (of_gexpr (Sub (hi, lo)))));
      let fan = lower_fanout ~select c v lo hi (PNonzero (Lit 1)) ctrl targ in
      (Seq (parities, fan), dp, n1)
  | ForRange (v, lo, hi, Ite (pred, body, Nop))
    when capture = None && !fuse_fanout_enabled && fanout_target v body <> None ->
      let ctrl, targ = Option.get (fanout_target v body) in
      (* c <> t(v) and distinct targets are the source's requirements, kept as obligations. *)
      incr fused_cx_obligations;
      incr fused_fanout_count;
      ((match lower_fanout_ghz c v lo hi pred ctrl targ with
        | Some ghz -> ghz
        | None -> lower_fanout c v lo hi pred ctrl targ), drops_zero, n)
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
      let lo' = of_gexpr lo and hi' = of_gexpr hi in
      let entry = loop_entry c lg ~v lo' hi' b in
      let sub =
        { entry with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0; src_next = Lit 0
        ; depth = c.depth + 1
        (* the binder is in scope for the body, and `idx_in_range` needs its range
           to discharge "the solved trip is inside the producer's loop" *)
        ; c_binders = (v, lo', hi') :: c.c_binders }
      in
      let pb, db, n1 = lower_in ?capture sub declared lg n b in
      let bound = slot_width ~v ~lo:lo' ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      let off = Sub (Var v, lo') in
      let rw = bound "classical-bit" sub.c_next in
      let rw = match fold rw with
        | Lit w ->
            (match !loop_record_need (ForRange (v, lo', hi', pb)) (qec_gadgets_so_far c lg) with
             | Some need when need > w -> Lit need
             | _ -> rw)
        | _ -> rw in
      let sow = bound "source-cell" sub.src_next in
      let pitch = {Recursive_contract.syndrome=sw;physical=aw;logical=lw;records=rw;source=sow} in
      Option.iter (fun emit -> emit pitch) frame;
      let layout = Resource_frame.loop ~has_source:(has_source_in lg) ~start:(resource_cursors c)
        ~pitch
        ~trip:off ~trips:(Sub(hi',lo')) ~depth:c.depth pb in
      (* AND THE EXPORTS MOVE WITH THE BANDS THEY NAME.  `shift_rec` rebases
         every band INSIDE the program; an export is held beside it, in `ctx`, and
         would otherwise still point at the body's 0-based band.  The binder and
         its range come with it, so a later reader can solve for the trip. *)
      lift_exports c sub v lo' hi' layout.at.records;
      lift_loop_anc c sub lo' hi';
      set_resource_cursors c layout.finish;
      c.blk_next <- sub.blk_next;
      (ForRange (v, lo', hi', layout.body), db, n1)
  (* R1.5 — DESCENDING, re-encoded ORDER-FAITHFULLY.                     [A3c]

     QECProg binds ASCENDING only, so `for hi > v >= 0` becomes

         for #d<n> in 0 .. hi:
           for v in (hi-1-#d<n>) .. (hi-1-#d<n>)+1:     -- ONE trip, binding v
             B

     THIS PRESERVES THE ORDER, not merely the trip SET: as #d ascends
       0,1,...,hi-1 the bound `v` takes hi-1, hi-2, ..., 0, in that order.
     The encoding DUPLICATES `hi` three times and IdxExpr has no `let`, so
       nested descending loops multiply.  The corpus has 9 sites, none nested. *)
  | ForRangeDown (v, hi, b) ->
      let hi' = of_gexpr hi in
      let entry = loop_entry c lg ~v (Lit 0) hi' b in
      let sub =
        { entry with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0; src_next = Lit 0
        ; depth = c.depth + 1
        ; c_binders = (v, Lit 0, hi') :: c.c_binders }
      in
      let pb, db, n1 = lower_in ?capture sub declared lg (n + 1) b in
      let k = Printf.sprintf "rv_d%d" n in
      (* `v` descends over [0, hi): the bound is taken over that range. *)
      let bound = slot_width ~v ~lo:(Lit 0) ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      (* THE BANDS ASCEND WITH `#d`, NOT WITH `v`.  `v` DESCENDS, so keying the
         band off it would run the syndrome record backwards while the program
         runs forwards.  `#d` is the trip counter and it is what SSA needs. *)
      let off = Var k in
      let rw = bound "classical-bit" sub.c_next in
      let sow = bound "source-cell" sub.src_next in
      let pitch = {Recursive_contract.syndrome=sw;physical=aw;logical=lw;records=rw;source=sow} in
      Option.iter (fun emit -> emit pitch) frame;
      let layout = Resource_frame.loop ~has_source:(has_source_in lg) ~start:(resource_cursors c)
        ~pitch
        ~trip:off ~trips:hi' ~depth:c.depth pb in
      (* A fixed unconditional footprint may use the final source index zero.
         Express its record offset in the source binder: hi-1-v is the ascending
         execution counter. Other descending writers retain an escape barrier. *)
      let reverse_slot = fold (Sub (Sub (hi', Lit 1), Var v)) in
      lift_exports ~unsupported:"descending-loop last-writer mapping" ~last_value:(Lit 0)
        c sub v (Lit 0) hi' (fold (Add (c.c_next, Mul (reverse_slot, rw))));
      lift_loop_anc c sub (Lit 0) hi';
      set_resource_cursors c layout.finish;
      c.blk_next <- sub.blk_next;
      let sx = Sub (Sub (hi', Lit 1), Var k) in
      (ForRange (k, Lit 0, hi', ForRange (v, sx, Add (sx, Lit 1), layout.body)), db, n1)
  (* R1.6 — `if p then x else y`, as two one-trip loops guarded by the Iverson
     bracket of `p`.  ofGPred lands in {0,1}, which is what this REQUIRES: the
     guard is used as a LOOP BOUND, so a guard that ever evaluated to 2 would
     run the body twice and charge twice, with no error anywhere. *)
  | Ite (pred, x, y) ->
      let g = fold (of_gpred pred) in
      (match g with
       | Lit 0 -> lower_in ?capture c declared lg n y
       | Lit 1 -> lower_in ?capture c declared lg n x
       | _ ->
           (* Both arms read the entry bindings. Resource cursors advance
              between arms so their reserved physical bands remain distinct. *)
           let entry = { c with c_exports = c.c_exports } in
           let cx = { entry with c_exports = entry.c_exports } in
           let px, dx, n1 = lower_in ?capture cx declared lg (n + 1) x in
           let cy = { entry with syn_next = cx.syn_next; anc_next = cx.anc_next
             ; lanc_next = cx.lanc_next; c_next = cx.c_next; src_next = cx.src_next; blk_next = cx.blk_next } in
           let py, dy, n2 = lower_in ?capture cy declared lg n1 y in
           if dx.outcome_slot > 0 || dy.outcome_slot > 0 ||
              cx.anc_unprepared > entry.anc_unprepared ||
              cy.anc_unprepared > entry.anc_unprepared then
             refuse "parameter conditional branch reads an outcome or ancilla without an entry/body producer; bindings from the other branch are unavailable";
           let exports sub =
             let count = List.length sub.c_exports - List.length entry.c_exports in
             List.filteri (fun i _ -> i < count) sub.c_exports
             |> List.map (fun e -> { e with
               eunsupported_escape = (match e.eunsupported_escape with
                 | Some _ as reason -> reason
                 | None -> Some "parameter conditional output requires a phi") }) in
           c.c_exports <- exports cx @ exports cy @ entry.c_exports;
           lift_loop_anc ~entry c cx (Lit 0) (Lit 1);
           lift_loop_anc ~entry c cy (Lit 0) (Lit 1);
           c.syn_next <- cy.syn_next; c.anc_next <- cy.anc_next;
           c.lanc_next <- cy.lanc_next; c.c_next <- cy.c_next; c.src_next <- cy.src_next;
           c.blk_next <- cy.blk_next;
           let gv = Printf.sprintf "rv_g%d" n in
           let ev = Printf.sprintf "rv_e%d" n in
           ( mk_seq
               (ForRange (gv, Lit 0, g, px))
               (ForRange (ev, Lit 0, not_i g, py))
           , drops_add dx dy
           , n2 ))
  (* R1.7 — THE CALL SURVIVES THE LOWERING.                         [A2a]
     This was an INLINING (callProg spliced the callee's body under one-trip
     binders).  That needs no fuel and costs exactly right — and it makes the
     lowered program's SIZE depend on its parameters: modmult's 28 gadgets
     expand to a megabyte at ONE parameter point, and at a symbolic point they
     do not expand at all.  With a call node, `nodes (Call ...) = 1`. *)
  (* R1.7' — A PLACED CALL IS THE CALL UNDER ITS PLACEMENT.          [2026-09-21]
     `g(args) @ shift(e)` is the only spelling of a placement since the block form
     `@ shift(e):` left the language: the offset composes into `wire_off` exactly as
     the `Embed` rule below composes it, so the placed call lowers as
     `Embed (e, g(args) @ id())` and needs nothing else.  (The former refusal argued
     about the TARGET's addresses; the shift is on the SOURCE's flat index.) *)
  | Call (nm, args, MapShift off) ->
      lower_in ?capture c declared lg n (Embed (off, Call (nm, args, MapId)))
  | Call (nm, args, mp) ->
      if c.layout<>None && fold c.wire_off<>Lit 0 then
        refuse "mapped gadget calls require the fixed global wire layout; shifted calls need specialization";
      assert (map_is_id mp);
      let as_ = List.map of_gexpr args in
      (* The upstream circuit pass materializes an inverse as its own PPM gadget.
         Resolve the exact name, including !rev!, so its actual widths and output
         records are used. An absent inverse definition is an undeclared call. *)
      (match lenv_find lg nm with
      | Some l ->
          let invocation = try Call_summary.instantiate ~source_base:c.src_base ~actuals:as_ ~data_base:c.wire_off
              ~start:(resource_cursors c) ~data_family:c.q_band.fam
              ~logical_family:c.lanc_band.fam ~self_rank:l.lself_rank l.lsummary with
            | Call_summary.Refused why -> refuse "call `%s`: %s" nm why in
          let lab = c.lanc_next and cr = c.c_next in
          let cenv = Call_summary.bindings invocation in
          let inst (w : idx) : idx = fold (subst_idx cenv w) in
          (* **THE CALLEE'S OUTCOMES BECOME THE CALLER'S, IN THE CALLER'S
             NAMES.**                                          [2026-09-04]

             NOTHING CROSSED THIS BOUNDARY BEFORE, and that is finding 2:
               `mxDescending` writes source `c[cb+k]` and lands it in a fresh
               three-bit transversal parity band, then `ventCorrectAt` reads the
               same source slot in the CALLER and found nothing — because
               `c_slots` is per-gadget and the call passed no result map.  The
               fabricated one-bit selector that resulted was then rebased by the
               CONSUMER's own output cursor, so the guard read a bit no
               measurement wrote.

             INSTANTIATION IS EXACTLY THE TWO SUBSTITUTIONS ALREADY IN HAND:
               the SOURCE index takes `cenv` (the call's arguments for the
               callee's formals) and nothing else — it is already an expression
               in the caller's namespace once the formals are gone — while the
               BAND takes `cenv` and then the caller's own record base `cr`,
               because the callee's bands are lowered 0-based and `cr` is what
               the call passes as `rv_recbase`.
             THE DEPTH BECOMES THIS CALL'S, not the callee's: the band is now
               absolute in the caller, so a loop enclosing THIS call must move
               it, and a loop inside the callee already did its own shifting. *)
          let inst_band (b : band) : band =
            { lo = fold (Add (cr, inst b.lo)); hi = fold (Add (cr, inst b.hi)) }
          in
          c.c_exports <-
            List.map
              (fun (e : cexport) ->
                let e = protect_export_binder cenv cr e in
                { esrc = inst e.esrc
                ; esrc_reg = e.esrc_reg
                ; emaybe_written = e.emaybe_written
                ; eopaque = e.eopaque
                ; eunsupported_escape = e.eunsupported_escape
                ; ebnd =
                    (match e.ebnd with
                     | Some (v, blo, bhi) -> Some (v, inst blo, inst bhi)
                     | None -> None)
                  ; eband = inst_band e.eband
                  ; edepth = c.depth })
                l.lcmap
              @ c.c_exports;
            (* Callee preparations update the same source ancilla register as
               caller preparations. Rebase only the allocated logical port;
               source slot expressions receive ordinary actual substitution. *)
            c.anc_env <- List.map (function
              | PreparedPort (source, patch, _) ->
                  PreparedPort (inst source, fold (Add (lab, inst patch)), c.depth)
              | UncertainPort (source, why) ->
                  UncertainPort (Option.map inst source, why)) l.lamap @ c.anc_env;
            set_resource_cursors c (Call_summary.finish invocation);
            (Call (nm, Call_summary.arguments invocation)
            , l.ldrops
            , n + 1)
      | None ->
          if List.mem nm declared then
            (* REPORT THE CALLEE'S OWN REASON, not a guess about the graph. *)
            match failure_of nm with
            | Some why -> refuse "call `%s`: THE CALLEE ITSELF DID NOT LOWER — %s" nm why
            | None ->
                refuse
                  "call `%s`: the gadget IS declared, has no refusal reason of its own, \
                   and was still not lowered before this call site — so the call graph \
                   is CYCLIC.  QECProg has no fixpoint, so a recursive gadget lowers \
                   only by unrolling to a NUMERAL fuel, past which the QEC program is a \
                   DIFFERENT program.  Refused rather than unrolled."
                  nm
          else
            refuse
              "call `%s`: UNDECLARED gadget.  ⚠ At the PPM layer the miss arm is \
               `none => lit 0` — a call to a name nobody defined expands to a program \
               that costs NOTHING.  A .qec file has a declaration section, so it can \
               know better."
              nm)
  (* R1.8 — the one runtime-adaptive primitive.                          [A9] *)
  | (Cond (cs, body) | CondNot (cs, body)) as guard_node ->
      (* RESOLVED BEFORE THE BODY IS LOWERED.  A guard names a slot an EARLIER measurement
         wrote; resolving after would let the body's own measurement rebind it. *)
      let sel, dsel = read_record c cs in
      (* `when !m`: the same guard on the negated selector *)
      let sel = (match guard_node with CondNot _ -> negate sel | _ -> sel) in
      let exports_before = List.length c.c_exports in
      let anc_before = List.length c.anc_env in
      let saved_guards = !guard_stack in
      guard_stack := sel :: saved_guards;
      let result = Fun.protect ~finally:(fun () -> guard_stack := saved_guards) (fun () -> match body with
      (* Guard the complete nondestructive measurement protocol, including
         preparation, extraction, decoding, and split, for every arity. *)
      | MeasP (pl, dst) ->
          let prog, dr = lower_measp c pl dst in
          (Guard ([ sel ], prog), drops_add dr dsel, n)
      (* NEW, and it is A4's whole point at this rule: a guarded FRAME is not
         "zero physical operations, therefore nothing".  It carries the outcome
         sign of everything downstream (A4c).  803 of the corpus's 880 `when`
         bodies are frame-only, and every one of them used to erase here. *)
      | FrameP pl ->
          let tgt = List.map (of_factor c) pl in
          (Stmt (CondFrame ([ sel ], tgt)), dsel, n)
      | FrameC _ ->
          refuse "FrameC has no signed angle in the OCaml source representation; it cannot be compiled as a Pauli frame"
      (* `--opt uniform-fixups`: a guard whose body is one fused CX or CZ (the source's CCZ fix-ups; with `fuse-hcxh`
         also H_t CX(c,t) H_t) followed only by Pauli frames (a measured uncompute's flip of its ancilla) runs its data
         measurements on both outcomes (`uniform_fused`), then the frames under the guard *)
      | _ when !uniform_fixups && capture = None && guard_fused_frames body <> None ->
          let ctrl, targ, frames = Option.get (guard_fused_frames ~count:true body) in
          (seq_all (uniform_fused c sel ctrl targ
                    :: List.map (fun pl -> Stmt (CondFrame ([ sel ], List.map (of_factor c) pl))) frames), dsel, n)
      | _ ->
          let pb, db, n1 = lower_in ?capture c declared lg n body in
          (* Retain nested and empty guard nodes for source-aligned replay.
             Declarations reserve body resources on both outcomes; only the
             instructions and active bindings depend on the selector. *)
          (Guard ([ sel ], pb), drops_add db dsel, n1)) in
      (* New writes are valid inside the guard. Once it closes, reading such a
         slot would need a phi selecting the old value on the false branch. *)
      let new_exports = List.length c.c_exports - exports_before in
      c.c_exports <- List.mapi (fun i e ->
        if i >= new_exports then e else { e with emaybe_written = true }) c.c_exports;
      let new_anc = List.length c.anc_env - anc_before in
      c.anc_env <- List.mapi (fun i port ->
        if i >= new_anc then port else match port with
        | PreparedPort (source, _, _) -> UncertainPort (Some source,
            "runtime-guarded preparation requires guarded lifetime/state selection")
        | UncertainPort (src, "consumed by a destructive readout") when markable sel ->
            let id = !next_mark in
            incr next_mark;
            Hashtbl.add guarded_marks id (!cur_frame, sel);
            UncertainPort (src, guarded_prefix ^ string_of_int id)
        | UncertainPort _ -> port) c.anc_env;
      result
  (* Record parity.  The family c[e(v)] resolves, for the binder v in
     [0, n), through the same loop exports a guard uses: the reader's binder is
     scoped so the export's affine inversion and range check apply.  The family
     must depend on the binder, and the result lands in one fresh record bit. *)
  | ParityC (v, cnt, src, mask, dst) ->
      let n' = of_gexpr cnt in
      if List.exists (fun (b, _, _) -> String.equal b v) c.c_binders then
        refuse "record-parity binder `%s` shadows an enclosing loop binder" v;
      let scoped = { c with c_binders = (v, Lit 0, n') :: c.c_binders } in
      let sel, dsel = of_csite scoped src in
      (match sel with
       | Qec_ast.SelBits (_, b, _) when mentions v b.lo -> ()
       (* A family no statement of this unit writes (the caller's records, e.g. the
          outcomes a gadget measures before calling its phase fixup) is read from the
          kept source record register, one cell per trip, like any other such read. *)
       | Qec_ast.SelSrc (_, i) when mentions v i -> ()
       | _ -> refuse "record-parity family %s[%s] does not resolve to a per-trip band"
                (Qppm_ast.creg_pretty src.creg) (pp (fold (of_gexpr src.cidx))));
      let bits = { lo = c.c_next; hi = fold (Add (c.c_next, Lit 1)) } in
      c.c_next <- bits.hi;
      bind_slot c dst (SelBits (CRec, bits, c.depth));
      (store_after dst (SelBits (CRec, bits, c.depth))
         (Stmt (ParityRec (v, n', fold (of_gpred mask), [ sel ], bits))), dsel, n)
  (* R1.9 *)
  | MeasP (pl, dst) ->
      (match (if capture = None then transversal_measurement c pl dst else None) with
       | Some prog -> (prog, drops_zero, n)
       | None ->
           let prog, dr = lower_measp c pl dst in
           (prog, dr, n))
  | Meas (q, dst) ->
      let prog, dr = lower_measp c
        [ { Qppm_ast.reg = Qppm_ast.Q; kind = Qppm_ast.Z; qubit = q; sel = None } ]
        { Qppm_ast.creg = Qppm_ast.C; cidx = dst } in
      (prog, dr, n)
  (* R1.11 / R1.12 *)
  | PrepMagic (sp, dst) ->
      let plan = Local_plan.preparation ~start:(resource_cursors c)
        ~source:(of_gexpr dst) sp in
      (* Prepend in preparation order: the last CCZ port is the newest binding,
         matching ordinary sequential preparations and last-writer lookup. *)
      List.iter (fun (source,patch) ->
        c.anc_env <- PreparedPort(source,patch,c.depth) :: c.anc_env)
        (Local_plan.preparation_bindings plan);
      set_resource_cursors c (Local_plan.preparation_finish plan);
      (Local_plan.preparation_body plan, drops_zero, n)
  (* R1.13 — the one node that already names RANGES.  `ppmRot` declares its
     resource as `with <magic> magic states anc[lo,hi) c[lo,hi)`, so it lowers
     to a scoped alloc + magic + free with zero new constructors.
     Three things it carries have no QECStmt image and are counted together:
       the ANGLE pi/2^exp, the AXIS, and the classical synthesis band. *)
  (* R1.13 — THE ROTATION SURVIVES AS AN INSTRUCTION.            [owner 6]

     It WAS `alloc; magic; free`, with the angle, the axis and the synthesis band
     counted as `rot_detail` and thrown away.  A rotation at symbolic depth
     pi/2^exp has no fixed Clifford+T sequence — that is the whole reason
     `ppmrot` exists at the PPM layer — so the exponent IS the instruction, and
     decomposing it discards the only thing that says which rotation this is.

     WHAT THIS LAYER ADDS is `rounds`, computed from the DECLARED CODE.  The
       source names its magic count and its two bands; it cannot name the round
       count, because that is a property of the code the program will run on. *)
  | PpmRot r ->
      let commuting = check_pauli_factors "rotation" r.paxis in
      let axis = List.map (of_factor c) r.paxis in
      let mg = of_gexpr r.pmagic in
      let lo = of_gexpr r.anc_lo and hi = of_gexpr r.anc_hi in
      let cl = of_gexpr r.c_lo and ch = of_gexpr r.c_hi in
      (match Qec_rotation_resources.bands {lo;hi} {lo=cl;hi=ch} with
       | Ok () -> () | Error message -> refuse "%s" message);
      (* Source bands are local to each service invocation. Translate both endpoints
         together, and reserve the whole interval before subsequent operations. *)
      let lo = fold (Add (c.anc_next, lo)) and hi = fold (Add (c.anc_next, hi)) in
      let cl = fold (Add (c.c_next, cl)) and ch = fold (Add (c.c_next, ch)) in
      c.anc_next <- hi;
      c.c_next <- ch;
      ( Stmt
          (PpmRot
             { rneg = r.pneg
             ; rcommuting = commuting
             ; raxis = axis
             ; rexp = of_gexpr r.pexp
             ; rmagic = mg
             ; ranc = { lo; hi }
             ; rbits = { lo = cl; hi = ch }
             ; rrounds = Lit (Code.rounds c.code) })
      , drops_zero      (* NOTHING IS DROPPED NOW — rot_detail was this arm. *)
      , n )
  (* R1.14 / R1.15 — THE FRAME SURVIVES.                              [A4a]

     These were `Skip`, with the argument that a Pauli-frame update is classical
     bookkeeping costing ZERO physical operations and this is a resource layer.
     The argument is right about COST and wrong about INFORMATION: measured, the
     corpus carries 2978 frame statements at .qppm, 0 at .qec, and 2291 at
     .sysprog — so the bottom layer's frame lines were being manufactured from
     information its own source did not contain.

     A `Frame` node still costs zero in every resource column.  It carries the
     outcome sign (A4c), which nothing else does. *)
  | FrameP pl -> (Stmt (Frame (List.map (of_factor c) pl)), drops_zero, n)
  | FrameC _ ->
      refuse "FrameC has no signed angle in the OCaml source representation; it cannot be compiled as a Pauli frame"
  (* R1.16 — REFUSED, and refusal is the CONSERVATIVE answer. *)
  | Gate _ ->
      refuse
        "`gate` has no .qec image.  X/CX/CCX are CIRCUIT leaves that have not been \
         compiled to Pauli-product form; a CCX is not free — it costs magic — so \
         lowering one to Skip would be a magic state nobody paid for.  Compile it \
         with gateToPPM at the leaf."
  | Rot _ ->
      refuse
        "`rot` has no .qec image: a rotation at symbolic depth pi/2^e has no fixed \
         Clifford+T decomposition, and depth <= 2 is Clifford while depth >= 3 is \
         not — a distinction no symbolic exponent settles.  A rotation whose angle \
         really is a parameter is `ppmrot`, which R1.13 DOES lower."
  (* R1.17 — REFUSED. *)
  (* R1.17 — THE SHIFT IS APPLIED, NOT REFUSED.  The old refusal's own text said
     "this is EFFORT, not impossibility" and proposed rewriting the `.qppm` to thread
     the offset as a formal.  That rewrite is unnecessary, and its premise pointed at
     the wrong layer: "a .qec address is family[block][logical], so there is no flat
     wire space to shift" is true of the TARGET and irrelevant to the SOURCE.
     `@ shift(e)` shifts the source's FLAT index, and `of_factor` is what resolves a
     flat index into an address - so the offset composes there, before resolution,
     and the enclosed block needs no change at all.  Nested shifts ADD, which is what
     nesting means. *)
  | Embed (off, body) ->
      let e = of_gexpr off in
      let saved = c.wire_off in
      c.wire_off <- fold (Add (saved, e));
      let prog, dr, n' = lower_in ?capture c declared lg n body in
      c.wire_off <- saved;
      (prog, dr, n')

(* Gadget definitions are emitted once; calls remain in the target. Dependencies
   are settled by the bounded table pass below. Recursive_contract checks every
   self edge and supplies the stationary resource recurrence before layout. *)

let recursive_check f =
  match f () with
  | result -> result
  | exception Recursive_contract.Refused reason -> refuse "%s" reason

let self_call_count g = recursive_check (fun () -> Recursive_contract.child_count g)
let recursion_formal g = recursive_check (fun () ->
  Option.map Recursive_contract.rank (Recursive_contract.analyze g))

(* Export lists are newest first. Repeated leaf calls reuse literal scratch
   names, so carrying every overwritten binding makes nested call summaries
   grow like the expanded circuit. Keep only bindings that a later reader can
   still reach. Only a definite, unconditional literal writer shadows; loop,
   symbolic, opaque and unsupported entries remain conservative barriers. *)
(* With `rank-copies` the latest literal writer shadows older writers of its slot even when it is
   runtime-guarded.  A read takes the first export, newest first, that selects or may alias it
   ([of_csite], [match_export]), and that depends only on the export's register, source, binder,
   opacity and escape; two literal unbound exports of one slot agree on all five, so the newer one
   answers every read the older one could (as a definition, or as a guarded barrier that asks for
   the source register), and loop lifting ([lift_exports]) and calls treat the two alike.  Only
   needed for the copies, whose summaries otherwise double per level (each node calls the level
   below twice); off, the summaries are R1's, byte for byte. *)
let shadowing_writer (maybe_written : bool) : bool =
  not maybe_written || !(Optional_passes.rank_copies.cell)

let compact_record_exports (exports : cexport list) : cexport list =
  let covered = Hashtbl.create 16 in
  List.filter (fun e ->
    match e.esrc with
    | Lit n when e.ebnd=None && not e.eopaque &&
                 e.eunsupported_escape=None ->
        let key=e.esrc_reg,n in
        if Hashtbl.mem covered key then false else (
          if shadowing_writer e.emaybe_written then
            Hashtbl.replace covered key ();
          true)
    | _ -> true) exports

let compact_port_exports (exports : aexport list) : aexport list =
  let covered = Hashtbl.create 16 in
  List.filter (function
    | PreparedPort (Lit n,_,_) ->
        if Hashtbl.mem covered n then false else (Hashtbl.add covered n ();true)
    | UncertainPort (Some (Lit n),_) -> not (Hashtbl.mem covered n)
    | _ -> true) exports

(* Frame tails (`--opt surgery-windows`, Surgery_windows_pass): widths appended to a gadget's frame after its
   body, by gadget name, so that callers lay the gadget out with room for what a QEC -> QEC pass places there.
   Empty unless that pass asks; the body's own placement never changes. [tail_start] records, per lowered
   gadget, the cursors where its tail begins (its frame without the tail). *)
let tail_reserve : (string, Recursive_contract.resources) Hashtbl.t = Hashtbl.create 8
let tail_start : (string, Recursive_contract.resources) Hashtbl.t = Hashtbl.create 8

let lower_pass ?plans (c : ctx) (declared : string list) (gs : Qppm_ast.gadget list) (acc : lenv) :
    lenv =
  List.fold_left
    (fun a (g : Qppm_ast.gadget) ->
      if lenv_find a g.gname <> None then a
      else try
        let signature = match List.assoc_opt g.gname c.call_signatures with
          | Some signature -> signature
          | None -> (try Call_summary.signature ~parameters:g.gparams
              ~data_family:c.q_band.fam ~logical_family:c.lanc_band.fam with
              | Call_summary.Refused why -> refuse "gadget `%s`: %s" g.gname why) in
        (* Gadget resources start at zero; its data base is a caller-supplied formal. *)
        let gc = { c with
          syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0;
          c_next = Lit 0; src_next = Lit 0; src_base = Var src_base_formal;
          blk_next = 0; c_slots = []; wire_off = (match c.layout with None -> Var data_base_formal | Some _ -> Lit 0) } in
        (* Probe local consumption with zero-width self calls, then lay out the
           body against the solved full callee width W(d). Call substitution
           supplies d-1 exactly once. A zero-width final layout would overlap
           parent and child allocations. *)
        let recursion = recursive_check (fun () -> Recursive_contract.analyze g) in
        let effects = Qppm_effects.lookup gc.effects g.gname in
        (* A failed probe is a failed pass, never permission to use zero-width
           recursive frames. A later fixpoint pass may supply a missing callee. *)
        let a, recursion_report =
          match recursion with
          | None -> (a, None)
          | Some plan ->
              let stub = recursive_stub plan ~data_family:gc.q_band.fam
                ~ancilla_family:gc.lanc_band.fam effects in
              let zero : Recursive_contract.resources =
                { syndrome = Lit 0; physical = Lit 0; logical = Lit 0; records = Lit 0; source = Lit 0 } in
              let a0 = a @ [stub zero] in
              let probe =
                { gc with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0
                ; c_next = Lit 0; src_next = Lit 0; blk_next = 0; c_slots = []; c_exports = [] }
              in
              let saved = !unprepared_total in
              Fun.protect ~finally:(fun () -> unprepared_total := saved)
                (fun () -> ignore (with_frame (fun () -> lower_in probe declared a0 0 g.gbody)));
              let report = recursive_check (fun () -> Recursive_contract.solve_report plan
                { syndrome = probe.syn_next; physical = probe.anc_next;
                  logical = probe.lanc_next; records = probe.c_next; source = probe.src_next }) in
              (* Keep the solved report on the real self-call interface as well.
                 An emitted recursive definition need not have an external caller;
                 its finite plan must carry its own resource evidence. The zero-width
                 probe still has no report and is never captured. *)
              let final_stub = { (stub report.solved) with lrecursion = Some report } in
              (a @ [final_stub], Some report)
        in
        let capture = Option.map (fun emit -> emit (Some g.gname)) plans in
        let p, dr, _ = with_frame (fun () -> lower_in ?capture gc declared a 0 g.gbody) in
        (match recursion with
         | Some contract when not (Recursive_contract.emitted_guarded contract p) ->
             refuse "gadget `%s`: emitted recursive call lost positive-rank protection"
               g.gname
         | _ -> ());
        Hashtbl.remove failed g.gname;
        Hashtbl.replace tail_start g.gname (resource_cursors gc);
        (match Hashtbl.find_opt tail_reserve g.gname with
         | Some r -> set_resource_cursors gc (Resource_frame.advance ~start:(resource_cursors gc) r)
         | None -> ());
        (* Store the emitted body with its actual final cursors. Resource frames are
           added on callee entry, rather than baked into each local instruction. *)
        (* drop the stub before recording the real entry *)
        let a = List.filter (fun (l : lowered) -> l.lname <> g.gname) a in
        (* Final cursors already include the child reservations. *)
        a @ [ { lname = g.gname
              ; lsummary = (let r = resource_cursors gc in
                  Call_summary.create (Call_summary.with_source signature (fold r.source <> Lit 0)) r)
              ; lbody = Qec_pairs.split_qec_pairs p
              ; ldrops = dr
              ; lcmap = compact_record_exports gc.c_exports
              ; lamap = compact_port_exports gc.anc_env
              ; lself_rank = None
              ; lrecursion = recursion_report } ]
        (* A reason recorded here may be TRANSIENT — the gadget may only be
           waiting on a callee that a later pass lowers.  It is overwritten each
           pass and removed on success, so what survives the fixpoint is the
           reason that actually stopped it. *)
        with
        | Refuse1 e -> note_failure g.gname e; a
        | Gexpr.Refused e -> note_failure g.gname e; a)
    acc gs

(** Iterate to a fixpoint, bounded by the gadget count.  An ACYCLIC call graph
    of m gadgets is fully lowered after at most m passes; anything still missing
    is a cycle. *)
let rec lower_to_fix ?plans (c : ctx) (declared : string list) (gs : Qppm_ast.gadget list)
    (fuel : int) (acc : lenv) : lenv =
  if fuel = 0 then acc
  else
    let acc' = lower_pass ?plans c declared gs acc in
    if List.length acc' = List.length acc then acc'
    else lower_to_fix ?plans c declared gs (fuel - 1) acc'

(** THE GADGET TABLE, or the first gadget that cannot be lowered — WITH ITS REAL
    ERROR.  A gadget skipped by `lower_pass` may only have been waiting on a
    callee; the real reason is recovered by re-lowering it here. *)
let lower_env_of (c : ctx) (gs : Qppm_ast.gadget list) : lenv =
  (try ignore (Qppm_admission.check_names {Qppm_ast.empty_file with gadgets=gs}) with
   | Qppm_admission.Refused why -> refuse "%s" why);
  let declared = List.map (fun (g : Qppm_ast.gadget) -> g.gname) gs in
  let lg = lower_to_fix c declared gs (List.length gs + 4) [] in
  match List.find_opt (fun (g : Qppm_ast.gadget) -> lenv_find lg g.gname = None) gs with
  | None -> lg
  | Some g -> (
      match with_frame (fun () -> lower_in c declared lg 0 g.gbody) with
      | _ -> refuse "gadget `%s` lowers in isolation but was not reached by the fixpoint" g.gname
      | exception Refuse1 e -> refuse "gadget `%s`: %s" g.gname e
      | exception Gexpr.Refused e -> refuse "gadget `%s`: %s" g.gname e)

(* ── §8.  THE ENTRY POINT.  Returns the ledger: A6's rule is that a drop
   which is not counted is the defect, and this is the only signature that
   returns the count. ─────────────────────────────────────────────────────── *)

type result =
  { file : qec_file
  ; recursion_contracts : Recursive_contract.report list
  ; recursion_layouts : (Recursive_contract.report * Recursive_contract.resources) list
  ; drops : drops
  ; refusals : (string * string) list     (* gadget name, reason *)
  ; pitched : string list                 (* loops laid out at a bound, not their width *)
  ; bounds : bound_obligation list
  ; unresolved : string list }            (* guards whose producer is in another unit *)

(* Compatibility entry point for callers that only check reserved names. *)
let check_source_names f =
  try Qppm_admission.check_reserved_names f with Qppm_admission.Refused why -> refuse "%s" why

let compile_analyzed ?(fam = "LogicData") ?plans ?layout (code : Code.block)
    (analysis : Qppm_admission.analyzed) : result =
  let selected = try Qppm_admission.select code analysis with
    | Qppm_admission.Refused why -> refuse "%s" why in
  let code = Qppm_admission.selected_code selected in
  let analysis = Qppm_admission.selected_source selected in
  let f = Qppm_admission.source analysis in
  Option.iter (fun fs ->
    Code_layout.reset_obligations ();
    (try Code_layout.validate fs;
       Code_layout.validate_width ~params:f.Qppm_ast.params fs f.prog_qubits
      with Code_layout.Invalid s -> refuse "%s" s);
    List.iter (fun (family:Code_layout.family) ->
      if family.code.name=code.name && family.code<>code then
        refuse "layout: code %s conflicts with the selected ancilla code" code.name) fs;
    if plans<>None then refuse "multi-code layout has no native-plan proof exporter yet") layout;
  let fam=match layout with Some(_::_ as fs)->Code_layout.data_family fs | _->fam in
  if String.equal fam "LogicalAncilla" then
    refuse "data family `LogicalAncilla` aliases the reserved magic-state family; choose a distinct data family";
  let call_signatures = try
    ignore (Call_summary.signature ~parameters:[] ~data_family:fam ~logical_family:"LogicalAncilla");
    List.map (fun (g : Qppm_ast.gadget) -> g.gname,
      Call_summary.signature ~parameters:g.gparams ~data_family:fam
        ~logical_family:"LogicalAncilla") f.gadgets
    with Call_summary.Refused why -> refuse "%s" why in
  let wf = Code.check_wf code in
  if not wf.Code.wf_ok then
    refuse "declared stabilizer code is not well formed: %s" (String.concat "; " wf.Code.wf_notes);
  unprepared_total := 0;
  (* The failure table is process-global, so a second job in the same process
     would inherit the first's stale reasons.  Cleared per compile. *)
  Hashtbl.reset failed;
  Hashtbl.reset pitched;
  guard_stack := [];
  Hashtbl.reset guarded_marks;
  cur_frame := 0;
  (* a second compile in one process (prepare_qec lowers twice for --opt surgery-windows) reports its own fusion
     tallies. The mark and frame counters are NOT restarted: their ids name guarded ports across compiles, and
     a restarted id met a stale one (recursive_record_context); they are never printed. *)
  List.iter (fun r -> r := 0)
    [ reset_read_count; reset_read_obligations; fused_cx_count; fused_cz_count; fused_cx_obligations; fused_hcxh_count;
      fused_cx_pair_count; fused_fanout_count; fused_ccz_count; fused_h_count; autoccz_count; fused_toffoli_count ];
  bound_obligations := [];
  Hashtbl.reset unresolved_slots;
  let c = { (ctx_of_code ~fam code) with layout;
    effects = Qppm_admission.effects analysis; call_signatures } in
  let declared = Qppm_admission.declared analysis in
  (* Lower every gadget we can; record by name the ones we cannot. *)
  let lg = lower_to_fix ?plans c declared f.gadgets (List.length f.gadgets + 1) [] in
  (* A DIAGNOSIS MUST NOT MOVE THE PROGRAM.  `lower_in` MUTATES its context
     — `syn_next`, `anc_next`, `lanc_next`, `c_next`, `blk_next`, `anc_env` all
     advance as the body is walked — and the re-derivations below exist ONLY to
     recover a refused gadget's reason.  Running them on `c`, the PROGRAM's own
     context, advanced the program's cursors by a body that is NOT in the program:
     a refusal raises PART WAY THROUGH, so `c` was left holding whatever prefix of
     the refused gadget had already been laid out, and every band of the program
     body lowered afterwards started at that offset.  Silent, because the refused
     gadget's numbers look like plausible ones.
     `probe ()` is a THROWAWAY COPY.  Every field of `ctx` holds an immutable
     value (`idx`, a list, an int), so `{ c with ... }` is a full snapshot and no
     mutation of the copy can reach `c`.  `depth` is the one immutable field, so
     it is what re-binds. *)
  let probe () = { c with depth = c.depth } in
  let reason_for (lg : lenv) (g : Qppm_ast.gadget) : (string * string) option =
    if lenv_find lg g.gname <> None then None
    else
      match with_frame (fun () -> lower_in (probe ()) declared lg 0 g.gbody) with
      | _ -> Some (g.gname, "not reached by the fixpoint (internal)")
      | exception Refuse1 e -> Some (g.gname, e)
      | exception Gexpr.Refused e -> Some (g.gname, e)
  in
  let refusals = List.filter_map (reason_for lg) f.gadgets in
  (* [!!!] THE REASON A CALLER REPORTS MUST BE THE CALLEE'S *FINAL* REASON, NOT A
     TRANSIENT ONE.  `failed` is written during `lower_to_fix`, one entry per
     gadget per pass, and a gadget is visited in DECLARATION order — so a caller
     declared BEFORE its callee always reads the callee's PREVIOUS-pass reason.
     On `GroverLegacy` that made the report say "the call graph is CYCLIC" about
     `andChain`, a gadget that lowers perfectly well, while the actual obstacle
     — `!rev!andChain` at GroverLegacy.qppm:51, the ONLY `!rev!` site in the whole
     corpus — has a dedicated arm two hundred lines up that never got to speak.
     Confirmed by rewriting that one line to `andChain`: the file then compiles
     with every check green.  A wrong diagnosis is worse than none: it sends the
     reader to a gadget that is fine.

     `refusals` above is the RE-DERIVED reason for each unlowered gadget, taken
     against the FINAL environment, so seeding the table from it makes every
     recorded reason the settled one.  Iterated to a fixpoint because a caller's
     re-derivation reads its callee's entry, and the chain can be any depth. *)
  let refusals =
    let rec settle (rs : (string * string) list) (fuel : int) =
      if fuel <= 0 then rs
      else begin
        List.iter (fun (nm, why) -> note_failure nm why) rs;
        (* SAME THROWAWAY CONTEXT: this loop runs up to |gadgets|+1 times, so on
           `c` it would have multiplied the cursor pollution above by the fuel. *)
        let rs' = List.filter_map (reason_for lg) f.gadgets in
        if rs' = rs then rs' else settle rs' (fuel - 1)
      end
    in
    settle refusals (List.length f.gadgets + 1)
  in
  let body, dr =
    match f.prog_body with
    | None -> (Skip, drops_zero)
    | Some b -> (
        let capture = Option.map (fun emit -> emit None) plans in
        match lower_in ?capture c declared lg 0 b with
        | p, d, _ -> (Qec_pairs.split_qec_pairs p, d)
        | exception Refuse1 e -> refuse "program body: %s" e
        | exception Gexpr.Refused e -> refuse "program body: %s" e)
  in
  let total =
    let t = List.fold_left (fun a l -> drops_add a l.ldrops) dr lg in
    { t with Qec_ast.anc_unprepared = !unprepared_total }
  in
  (* How many encoded ancilla blocks the program brought online - the cursor's final
     value, exactly as every other declared total is taken from its allocator. *)
  let lanc_blocks = fold c.lanc_next in
  (* Round the declared logical width up to whole code blocks, including k > 1. *)
  let prog_blocks =
    match layout with Some fs -> Code_layout.block_count fs | None ->
    match f.prog_qubits with
    | Some e -> let per = data_per_block code in fold (Div (Add (of_gexpr e, Lit (per - 1)), Lit per))
    | None -> Lit 1
  in
  (* Headers declare capacities, not the number of syntactically distinct address
     expressions. A loop over data[i] has one expression but can use every block.
     Use the typed data-family capacity and the actual allocation cursors. *)
  let gadgets =
    List.map
      (fun l -> { Qec_ast.gname = l.lname
                (* The last TWO formals are typed registers - the data blocks and
                   the encoded ancillas - and each prints as `<Type>[N] <name>`. *)
                ; gformals =
                    Call_summary.declaration ~code:code.Code.name ~data_blocks:prog_blocks
                      ~logical_blocks:lanc_blocks l.lsummary
                ; gbody = l.lbody
                ; grequires = []; gmagic_in = []
                ; gtotals =
                    { t_qubits = prog_blocks;
                      t_bits = Qec_ast.max_idx (Call_summary.widths l.lsummary).syndrome
                        (Call_summary.widths l.lsummary).records;
                      t_anc = (Call_summary.widths l.lsummary).physical } })
      lg
  in
  (* The merged-block declarations the body actually uses.  DERIVED from the
     program, never a fixed list: a `merged3` that no merge produces is a code
     block declared for nothing. *)
  let widths = Hashtbl.create 8 in
  let batches = Hashtbl.create 4 in
  let rec scan = function
    | Skip | Call _ -> ()
    | Stmt (MergeBatch (ts, Some _)) -> Hashtbl.replace batches (List.length ts) ()
    | Stmt (MergeOp (t, _)) | Stmt (CondMerge (_, t, _)) ->
        let k = List.length t in
        if k >= 1 then Hashtbl.replace widths k ()
    | Stmt _ -> ()
    | Seq (a, b) -> scan a; scan b
    | ForRange (_, _, _, b) | Guard (_, b) -> scan b
  in
  scan body;
  List.iter (fun g -> scan g.Qec_ast.gbody) gadgets;
  let merged_decls =
    Hashtbl.fold
      (fun k () acc ->
        (* k - 1 logicals, matching the merge site.  Declared and emitted must
           agree or the block a merge BINDS is not the block `codes:` declares. *)
        (match layout with None -> Code.merged_type_name code k, code.Code.name, k
          | Some _ -> Qec_families.merged_name k,Qec_families.operand_base,k)
        :: acc)
      widths []
    |> (fun l -> Hashtbl.fold (fun t () acc -> (Printf.sprintf "batch%d" t, code.Code.name, t) :: acc) batches l)
    |> List.sort compare
  in
  (* THE HEADER MUST DECLARE ENOUGH, AND THE SOURCE'S NUMBER IS NOT ENOUGH.

     `.qppm` writes `program[q: 3, c: 3]`: three classical bits, meaning three OUTCOME slots -
     the algorithm's answers.  The compiled body also writes SYNDROME, 48 bits per call site,
     into the same declared width.  The reader checks the header against what the body writes
     and refused the file with "header says c: 3 but the body writes syndrome up to bit 48" -
     a correct complaint about a header that under-declared by a factor of sixteen.

     So the emitted header declares the MAX of the source's own number and the computed total.
     Over-declaring is the safe direction for a bound whose job is to contain indices; under-
     declaring is a program whose registers do not hold what it writes.

     The same applies to `anc`, which was emitted as `None` outright while the body allocates
     ancilla patches at every merge. *)
  let tot = { t_qubits = prog_blocks;
    t_bits = Qec_ast.max_idx c.syn_next c.c_next; t_anc = c.anc_next } in
  let result = { file =
      { (* carried from the `.qppm`, not invented: the source declares its own parameters
           and its own legal point, and both must survive to the layer that prices them *)
        params = f.Qppm_ast.params
      ; witness =
          (match f.Qppm_ast.witness_decl with Some w -> w | None -> [])
      ; codes = (match layout with None -> [code] | Some fs ->
          List.sort_uniq (fun a b -> compare a.Code.name b.Code.name) (code :: Code_layout.codes fs))
      ; merged_decls
      ; gadgets
      (* `Surface[N] Q`, not `Q[1] Q`: the first slot is the CODE TYPE the `codes:` section
         declares, and the count is the program's logical width. *)
      (* THE ENCODED ANCILLA IS DECLARED, WITH ITS CODE.  Owner: *"you should also
         declare the QEC type of all Logical Ancilla you used."*  Without it the
         header said what code the DATA is in and left the reader to guess what the
         magic factory emits into - and `merge_anc_band` was pricing the corridor
         with the data code's distance for want of anywhere else to look. *)
      ; prog_formals =
          (match layout with None -> [ FFam (code.Code.name, prog_blocks, fam);
              FFam (code.Code.name, lanc_blocks, "LogicalAncilla") ]
           | Some fs -> Code_layout.formals fs @ [FFam(code.Code.name,lanc_blocks,"LogicalAncilla")])
      ; prog_q = (match f.prog_qubits with Some _ -> Some prog_blocks | None -> None)
      ; prog_c =
          Some
            (Qec_ast.max_idx
               (match f.prog_bits with Some e -> of_gexpr e | None -> Lit 0)
               tot.Qec_ast.t_bits)
      ; prog_anc = Some tot.Qec_ast.t_anc
      ; body
      ; ftotals = tot
      ; fsurgery = [] }
  ; recursion_contracts = List.filter_map (fun l -> l.lrecursion) lg
  ; recursion_layouts = List.filter_map (fun l -> Option.map (fun report ->
      (report, Call_summary.widths l.lsummary)) l.lrecursion) lg
  ; drops = total
  ; refusals
  ; pitched = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) pitched [])
  ; bounds = List.sort_uniq compare !bound_obligations
  ; unresolved =
      List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) unresolved_slots []) } in
  let result = match layout with None -> result | Some fs ->
    let blocks=Code_layout.block_families fs in
    let extra=List.tl blocks |> List.map(fun b->Var b.Code_layout.bname) in
    let rec calls = function
      | Call(name,args) -> Call(name,args @ extra)
      | Seq(a,b) -> Seq(calls a,calls b)
      | ForRange(v,lo,hi,b) -> ForRange(v,lo,hi,calls b)
      | Guard(g,b) -> Guard(g,calls b)
      | p -> p in
    let first=List.hd blocks in
    let formals xs = List.map(function
      | FFam(_,_,name) when name=fam -> FFam(first.bcode.name,first.bblocks,name)
      | x -> x) xs @ List.map (fun (b:Code_layout.block_family) -> FFam(b.bcode.name,b.bblocks,b.bname)) (List.tl blocks) in
    let file={result.file with body=calls result.file.body;
      gadgets=List.map(fun g->{g with gformals=formals g.gformals;gbody=calls g.gbody}) result.file.gadgets} in
    (* Match the conservative bound recovered from the printed QEC. This keeps
       direct and separate-stage mapped compilation reproducible, including loops. *)
    let inferred=Qec_ast.totals_env file.gadgets file.body in
    let declared=Option.value file.prog_c ~default:file.ftotals.t_bits in
    {result with file={file with ftotals={file.ftotals with
      t_bits=Qec_ast.max_idx declared inferred.t_bits}}} in
  (match (match layout with None -> Result.map (fun _ -> ()) (Qec_data_capacity.admit result.file)
      | Some _ -> (try ignore(Qec_families.admit result.file); Ok ()
          with Qec_families.Invalid message -> Error message)) with
   | Ok _ -> () | Error message -> refuse "%s" message);
  (* the unproved layout obligations, as `requires` conjuncts (Qec_families.carry_obligations) *)
  let result = match layout with None -> result
    | Some _ -> { result with file = (Qec_families.carry_obligations result.file).Qec_families.file } in
  (match Qec_global_capacity.validate result.file with
   | Ok () -> () | Error message -> refuse "%s" message);
  (* Close the emitted scalar interface before publishing R1 output. Reuse the
     same admission as R2, including dormant branches and service quantities. *)
  (match Qec_scalar_scope.validate result.file with
   | Ok () -> () | Error message -> refuse "%s" message);
  result

(* Public source compilation always crosses the admission/analysis boundary. *)
let with_source_register (run : unit -> 'a) : 'a =
  let widen () =
    let wanted = List.filter (fun r -> not (List.mem r !store_regs)) !store_wanted in
    store_regs := List.sort_uniq compare (!store_regs @ wanted);
    wanted <> [] in
  let rec go () =
    store_wanted := [];
    match run () with
    | result -> if widen () then go () else result
    | exception e -> if widen () then go () else raise e in
  (* FORMALRV_KEEP_RECORDS=C[,M]: the registers a program is known to need kept, from the start: the
     artifact the retries would reach, without the first attempt (IonQ's GCD record, read by its
     division and multiplication, needs C; its first attempt takes hours) *)
  store_regs := List.filter_map (fun r -> match String.trim r with
      | "C" | "c" -> Some Qppm_ast.C | "M" | "m" -> Some Qppm_ast.M | _ -> None)
      (String.split_on_char ',' (Option.value ~default:"" (Sys.getenv_opt "FORMALRV_KEEP_RECORDS")));
  Fun.protect ~finally:(fun () -> store_regs := []; store_wanted := []) go

(* Public source compilation always crosses the admission/analysis boundary. *)
let compile ?fam ?plans ?layout code source =
  (* No call is ever inlined: a gadget reads only its own records. *)
  let analysis = try Qppm_admission.prepare source with
    | Qppm_admission.Refused why -> refuse "%s" why in
  let run () =
    try compile_analyzed ?fam ?plans ?layout code analysis with
    | Refuse1 why -> refuse "%s"
        (Qppm_hygiene.source_diagnostic source (Qppm_admission.source analysis) why) in
  with_source_register run
