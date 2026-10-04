(* ────────────────────────────────────────────────────────────────────────────
   ★★ RULE TABLE R1 :  .qppm  →  .qec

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
    (* ★ A SYMBOLIC INDEX IN A k>1 FAMILY RESOLVES NOW.  The refusal here said the
       split "is (e / k, e mod k), and IdxExpr is lit|var|add|sub|mul|pow — it has
       NEITHER div NOR mod".  That was exactly right, and it stopped being true when
       those two arms were added for `testBit`: the split is simply written out.
       ⚠ `reg` stays in the signature because a family whose per-block layout is NOT
         a flat quotient will need to refuse by name again. *)
    | e' ->
        ignore reg;
        (fold (Div (e', Lit b.per_block)), fold (Mod (e', Lit b.per_block)))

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
  ; ezero_guard : Qec_ast.csel option
  ; eproducer : string option
  ; eparameter_guard : idx
  ; eopaque : bool
  ; eunsupported_escape : string option
  ; ebnd : (string * idx * idx) option
  ; eouter_binders : (string * idx * idx) list
  ; eband : band
  ; edepth : int }

(* Source ancilla names are global across calls. Entries are newest first;
   an uncertain writer prevents a later read from falling back to an old port. *)
type aexport =
  | PreparedPort of idx * idx * int
  | UncertainPort of idx option * string

and ctx =
  { code : Code.block            (* ★ THE USER'S CODE.  Every derived number
                                    below is a function of THIS.        [A6] *)
  ; q_band : band_map
  ; layout : Code_layout.t option
  ; zero_on_skip : (string * string) list
  ; select_record_writers : bool
  ; zero_record_producers : string list
  (* THE ENCODED-ANCILLA REGISTER.  It has a CODE, like `q_band` does - a magic port
     is a code block and a reader must be told which code the factory emits into.
     The PHYSICAL ancilla has no `band_map` because it is not addressed by block: it
     is raw space, named only by band. *)
  ; lanc_band : band_map
  ; emit_corridor : bool         (* request/release around a merge *)
  ; free_after_y_prep : bool     (* see R1.12 *)
  (* ⚠⚠ SYMBOLIC, NOT `int`.  A call inside `for v in lo..hi` must advance the
     caller's cursor by `(hi - lo) * W` — a number no `int` can hold.  With an
     int cursor every trip of a loop wrote the SAME band, which is the SSA
     defect measured on 30_MeasAdder. *)
  (* ★ TWO CLASSICAL CURSORS, because there are TWO REGISTERS.  `syndrome[i]`
     is decoder input; `c[i]` is the algorithm's answers.  Sharing one cursor
     kept them apart only by accident of ordering; separate registers are
     separate index spaces and each is SSA in its own. *)
  ; mutable syn_next : idx       (* syndrome[] - A8c/A8d *)
  ; mutable c_next : idx         (* c[] - the upper layer's own register *)
  (** ★★★ **WHERE EACH `.qppm` OUTCOME SLOT LANDED IN THE `.qec`.**   [owner, 2026-09-04]

      Keyed by the SOURCE slot's printed form (`m[0]`, `c[cb]`), valued by the `.qec` selector the
      measurement that wrote it produced.  ⚠ LAST WRITER WINS, and it must: 6,122 slots in the
      corpus are rewritten within one unit — `m[0]`/`m[1]` are scratch names reused every loop
      trip — so this is SSA renaming, not a table built once.
      ⚠ A LOOP BODY GETS A COPY, which is the right scope: a binding made inside a trip does not
        escape it, and `{ c with … }` gives that for free. *)
  ; mutable c_slots : (string * Qec_ast.csel) list
  (** ★★★ **WHERE EVERY OUTCOME THIS UNIT PRODUCES CAN BE FOUND BY A LATER
      READER — INCLUDING ONE IN ANOTHER GADGET.**                [2026-09-04]

      ⚠⚠⚠ `c_slots` IS KEYED ON THE PRINTED SOURCE SLOT AND STARTS EMPTY IN EVERY
        GADGET, so a consumer in gadget B could never find a producer in gadget A.
        `of_csite` then fell through to its unbound arm and fabricated a ONE-BIT
        selector at the raw source index, which `shift_rec` promptly rebased by
        the CONSUMER's own output cursor.  Measured on the review's probe:
        `mxDescending(1,0,1,40)` then `ventCorrectAt(40,1,1,1,1)` — both naming
        source `c[40]` — produced `c[9,12)` and read `c[52]`, a bit nobody wrote.
        96 such sites in `70_Gidney2025` and `80_CainXu2026`.

      ★ THIS IS THE OTHER HALF: the source INDEX EXPRESSION a producer wrote, kept
        beside the `.qec` band it landed in, so a call site can INSTANTIATE it in
        the caller's own names.  `c_slots` answers "did I write this exact slot";
        this answers "did anything I called write a slot that this expression
        denotes", which is the question a cross-gadget read asks.
      ⚠ A LIST, MOST RECENT FIRST — last writer wins, exactly as `c_slots` does. *)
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
  (* THE SOURCE'S ANCILLA-SLOT NAMESPACE, MAPPED INTO THE ALLOCATOR'S. [M2]

     THEY WERE THE SAME REGISTER WITH NO COORDINATION, AND THEY COLLIDED.
       `.qppm` writes `prepare |T> -> anc[0+6]` and then
       `measure Z q[a] Z anc[0+6]`, so `anc[6]` is a LOGICAL HELPER PATCH named
       by the user.  Meanwhile the local plan hands out `anc[1,9)` as a
       MERGE'S ROUTING CHAIN from the same cursor and the same register.  In
       01_primer both are live at once: the chain occupying tiles 1..8 IS, by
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
  (* ★ HOW MANY LOOP BODIES THIS CONTEXT IS INSIDE.  0 at a unit's top level; each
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
(* ── ★★ A CODE BLOCK IS `LogicData`.                            [owner, QEC layer] ──

   Owner: *"At QEC layer, all code blocks should be named after LogicData, with index
   convention LogicData0, LogicData1, LogicData2 … with type defined by user such as
   Surfacecode."*

   So the family is `LogicData` and a block is `LogicData[i]` - which is what
   `LogicData0`, `LogicData1` spell out.  The TYPE stays the user's: it comes from the
   `codes:` declaration (`Surface`, `merged2`, whatever the file declares), never from
   the compiler.

   ★ THIS IS NOT THE `.sysprog`'s `data`, AND THE DIFFERENCE IS THE POINT.  At the QEC
     layer the thing being addressed is a LOGICAL CODE BLOCK - `LogicData[a][0]` is
     block `a`'s logical qubit 0, an encoded qubit made of `n` physical ones.  At the
     system layer `data[i]` is one PHYSICAL data qubit.  They were both called `data`,
     which read as one register at two layers when they are two different objects; the
     `.qec` factor `Z[data[a][0]]` and the listing's `data[54]` are not the same kind
     of thing and no longer share a name. *)
(* ── ★★ `LogicalAncilla` AT THE QEC LAYER.                        [owner] ──

   Owner: *"you should also call it LogicalAncilla when there is a magic state
   distillation!!  `ancilla` just means physical ancilla."*

   And it is right of EVERY ancilla at this layer, not only the magic port: the `.qec`
   has no physical qubits in it at all.  `alloc ancilla[0,5)` allocates TILES - whole
   code blocks used as a routing chain; `Z[ancilla[0][0]]` is a logical operator on an
   encoded ancilla; `magic |T> -> ancilla[0,1)` names the code block the factory's
   state lands on.  Every one of those is a LOGICAL ancilla.

   ★ SO THE LAYERS NOW SEPARATE FOUR THINGS, NOT TWO:

       .qec       LogicData[i]        an encoded data qubit (a code block)
                  LogicalAncilla[i]   an encoded ancilla    (a code block)
       .sysprog   data[i]             one physical data qubit
                  ancilla[i]          one physical ancilla qubit

   `ancilla` unqualified now means exactly one thing - a physical ancilla qubit - and
   it appears only in the listing, where that is the only kind there is. *)
let ctx_of_code ?(fam = "LogicData") (code : Code.block) : ctx =
  { code
  ; layout = None
  ; zero_on_skip = []
  ; select_record_writers = false
  ; zero_record_producers = []
  ; q_band = { fam; base = Lit 0; per_block = Code.logical_per_block code }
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
  ; wire_off = Lit 0
  ; anc_env = []
  ; effects = []
  ; call_signatures = []
  ; depth = 0
  ; anc_unprepared = 0
  ; blk_next = 0 }

let resource_cursors (c : ctx) : Resource_frame.t =
  {syndrome=c.syn_next;physical=c.anc_next;logical=c.lanc_next;records=c.c_next}

let set_resource_cursors (c : ctx) (r : Resource_frame.t) =
  c.syn_next <- r.syndrome; c.anc_next <- r.physical;
  c.lanc_next <- r.logical; c.c_next <- r.records

(* ── §3.  Leaves. ─────────────────────────────────────────────────────────── *)

(** The key a `.qppm` outcome slot is remembered under — its printed form, folded, so `m[0+0]`
    and `m[0]` are one slot. *)
let slot_key (s : csite) : string =
  Qppm_ast.creg_pretty s.creg ^ "[" ^ pp (fold (of_gexpr s.cidx)) ^ "]"

(** Remember where a measurement's outcome landed.  ⚠ PREPENDED, so the lookup finds the LAST
    writer first — see `ctx.c_slots`. *)
let bind_slot (c : ctx) (s : csite) (sel : Qec_ast.csel) : unit =
  c.c_slots <- (slot_key s, sel) :: c.c_slots;
  (* ★ AND THE SAME BINDING IN THE FORM A CROSS-GADGET READER CAN USE.  Only a
     `CRec` band is exportable: `SelSeam` names bits R2 owns and has no index a
     caller could instantiate. *)
  match sel with
  | Qec_ast.SelBits (Qec_ast.CRec, bd, d) ->
      c.c_exports <-
        { esrc = fold (of_gexpr s.cidx); esrc_reg = s.creg; emaybe_written = false
        ; eopaque = false; ezero_guard = None; eproducer=None; eparameter_guard=Lit 1
        ; eunsupported_escape = None; ebnd = None; eouter_binders=[]; eband = bd; edepth = d }
        :: c.c_exports
  | _ -> ()

(** ★★★ THE GUARD'S `.qec` SELECTOR — resolved against the measurement that wrote the slot.

    ⚠⚠⚠ IT USED TO BE `of_gexpr s.cidx`: the `.qppm` index passed through VERBATIM into a `.qec`
      `c[...]`, dropping the register and ignoring where the outcome actually landed.  `when m[1]`
      became `frame on c[1]` while the measurement had written `c[bits*84, bits*84+3)`, so
      `check_bits` reported the guard reading a bit nothing wrote — on 6 of 24 listings.

    ⚠ AN UNBOUND SLOT IS COUNTED, NOT GUESSED.  8 guards in the corpus name a slot no measurement
      in the same unit wrote (a caller's, or a source defect); they keep the old pass-through so
      no correction is silently deleted, and `outcome_slot` says how many. *)
(** ★★ **THE SOURCE SLOTS NO PRODUCER IN THIS UNIT ACCOUNTS FOR.**  [2026-09-04]

    `of_csite` resolves a guard against the measurement that wrote its slot —
    within the unit, and, since the export map, across a call the unit itself
    makes.  What it CANNOT resolve is a read inside a CALLEE whose producer is a
    sibling call in the caller: a gadget body is lowered ONCE, independently of
    every call site, so the band it should name does not exist yet.  Those slots
    keep a pass-through selector and are counted (`drops.outcome_slot`) — and now
    NAMED, because a count says how many and never which. *)
let unresolved_slots : (string, unit) Hashtbl.t = Hashtbl.create 8

(** Is [k] provably inside `[lo, hi)` given the binder ranges [bs] in scope?

    ⚠ CONSERVATIVE BY CONSTRUCTION.  `Gexpr.extremes` closes `k` over each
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
  (* ★ THE COMMON CASE, AND THE ONE THAT CARRIES THE CORPUS: the solved trip IS an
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
  if e.eouter_binders<>[] then begin
    let all=e.eouter_binders @ Option.to_list e.ebnd in
    let avoid=ref(e.eparameter_guard::e.esrc::e.eband.lo::e.eband.hi::
      incoming @ List.map(fun(name,_)->Var name) bindings @
      List.concat_map(fun(v,lo,hi)->[Var v;lo;hi]) all) in
    let rec walk aliases = function
      | [] -> [],aliases
      | (v,lo,hi)::rest ->
          let lo=fold(subst_idx aliases lo) and hi=fold(subst_idx aliases hi) in
          let renamed = if List.exists(mentions v) incoming then begin
            let rec fresh i=let name="rv_export"^string_of_int i in
              if List.exists(mentions name) !avoid then fresh(i+1) else name in
            let name=fresh 0 in avoid:=Var name::!avoid;name
          end else v in
          let tail,aliases=walk ((v,Var renamed)::aliases) rest in
          (renamed,lo,hi)::tail,aliases in
    let all,aliases=walk [] all in
    let reversed=List.rev all in
    {e with esrc=fold(subst_idx aliases e.esrc);
      eparameter_guard=fold(subst_idx aliases e.eparameter_guard);
      eband=subst_band aliases e.eband;
      ebnd=Some(List.hd reversed);eouter_binders=List.rev(List.tl reversed)}
  end else
  match e.ebnd with
  | Some (binder, lo, hi) when List.exists (mentions binder) incoming ->
      let avoid = e.eparameter_guard :: e.esrc :: e.eband.lo :: e.eband.hi :: lo :: hi ::
        incoming @ List.map (fun (name, _) -> Var name) bindings in
      let rec fresh i =
        let name = "rv_export" ^ string_of_int i in
        if name = binder || List.exists (mentions name) avoid then fresh (i + 1) else name in
      let renamed = fresh 0 in
      let substitution = [binder, Var renamed] in
      {e with esrc = fold (subst_idx substitution e.esrc);
        eparameter_guard = fold (subst_idx substitution e.eparameter_guard);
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

(* The source need only be injective on its actual range. In particular v-1
   is affine on [1,hi), although testing its values at zero and one collides. *)
let export_range_step (v, lo, _hi) src =
  match export_step v src with Some _ as step -> step | None ->
  let rec fresh i =
    let name = "rv_recordtrip" ^ string_of_int i in
    if mentions name src || mentions name lo then fresh (i+1) else name in
  let local = fresh 0 in
  export_step local (norm (fold (subst_idx [v, Add(lo,Var local)] src)))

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
  let source = List.fold_left close source (List.rev e.eouter_binders) in
  let source = List.fold_left close source c.c_binders in
  let target = List.fold_left close (Some (read, read)) c.c_binders in
  let after a b = Nat_inequality.le (Add(b,Lit 1)) a in
  let separated = e.ebnd = None && e.eouter_binders=[] && (after e.esrc read || after read e.esrc) in
  if separated then false else match source, target with
  | Some (sl, sh), Some (tl, th) -> not (after sl th || after tl sh)
  | _ -> true

(** ★★ MATCH A READ AGAINST ONE EXPORT.  For a binder-free export this is
    equality of the folded source expressions.  For an export written inside a
    loop the source index is affine in that binder, so the binder value is solved
    and then VERIFIED BY RE-SUBSTITUTION — an identity, not a pattern guess — and
    the range obligation is discharged separately. *)
let export_selector (c : ctx) (reg : Qppm_ast.creg) (read : idx) (e : cexport) : Qec_ast.csel option =
  let n x = norm (fold x) in
  let result = if reg <> e.esrc_reg || e.eopaque || e.eparameter_guard <> Lit 1 || e.eouter_binders<>[] ||
      Option.is_some e.eunsupported_escape then None else match e.ebnd with
  | None ->
      if n read = n e.esrc then
        Some (Qec_ast.SelBits (Qec_ast.CRec, e.eband, e.edepth))
      else None
  | Some (v, lo, hi) -> (
      let at k = n (subst_idx [ (v, k) ] e.esrc) in
      let s0 = at (Lit 0) in
      match (if c.select_record_writers then export_range_step (v,lo,hi) e.esrc
             else export_step v e.esrc) with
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

let match_export (c : ctx) (reg : Qppm_ast.creg) (read : idx) (e : cexport) : Qec_ast.csel option =
  let result = export_selector c reg read e in
  if reg = e.esrc_reg && result = None && export_may_alias c read e then
    refuse "source outcome %s[%s] may alias a newer write (%s); selecting its latest value requires proven index separation or last-writer/SSA phi resolution"
      (Qppm_ast.creg_pretty reg) (pp read)
      (match e.eunsupported_escape with Some why -> why ^ "; writer " ^ pp e.esrc ^
           (match e.ebnd with None -> "" | Some(v,lo,hi) ->
             " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi)
       | None -> if e.ebnd = None then "source index " ^ pp e.esrc
           else "trip membership or source-index inversion is unproved for writer " ^ pp e.esrc ^
             (match e.ebnd with None -> "" | Some(v,lo,hi) ->
               " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi));
  if Option.is_some result && e.emaybe_written && e.ezero_guard=None then
    refuse "source outcome %s[%s] may be unwritten because its latest producer is runtime-guarded; reading it outside that guard requires SSA phi/old-value selection"
      (Qppm_ast.creg_pretty reg) (pp read);
  result

(** Carry the exports a loop BODY produced up into the enclosing context, with
    the same rebase `shift_rec` applied to the program and the trip binder
    recorded so a later reader can solve for it.

    ⚠ THE DEPTH IS RE-TAGGED TO THE PARENT'S.  `shift_rec` moves a selector iff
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
    not e.emaybe_written && not e.eopaque && e.eparameter_guard = Lit 1 &&
    e.eunsupported_escape = None && e.eouter_binders=[] &&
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
  (* With one export for this register, bounded outer expansion can preserve
     iteration-before-body order exactly. Multiple body positions require a
     joint trace; retain that refusal rather than grouping writes incorrectly. *)
  let single_export e = List.length(List.filter(fun other->other.esrc_reg=e.esrc_reg) fresh)=1 in
  c.c_exports <-
    List.map
      (fun e ->
        if final_iteration then
          { e with ezero_guard=None; eband = subst_band [v, Option.value ~default:(fold (Sub (hi, Lit 1))) last_value]
              { lo = fold (Add (base, e.eband.lo)); hi = fold (Add (base, e.eband.hi)) }
          ; edepth = c.depth }
        else
        { e with ezero_guard=None;
          eband = { lo = fold (Add (base, e.eband.lo)); hi = fold (Add (base, e.eband.hi)) }
        ; eunsupported_escape =
            (match unsupported, e.eunsupported_escape, e.ebnd with
             | Some why, _, _ | _, Some why, _ -> Some why
             | _, _, Some _ when c.select_record_writers && single_export e -> None
             | _, _, Some _ -> Some "nested loop output has no single-trip export"
             | _, _, None -> if (if c.select_record_writers then
                   export_range_step (v,lo,hi) e.esrc else export_step v e.esrc) = None then
                 Some "constant or non-affine source slot" else None)
        ; ebnd = (match e.ebnd with Some _ -> e.ebnd | None -> Some (v, lo, hi))
        ; eouter_binders = (if c.select_record_writers && e.ebnd<>None then
            (v,lo,hi)::e.eouter_binders else e.eouter_binders)
        ; edepth = c.depth })
      fresh
    @ c.c_exports

let of_csite_with_guard (c : ctx) (s : csite) =
  (* Both local writes and imported call writes enter c_exports in chronological
     order. Prefer this last-writer map to an older local c_slots binding. *)
  match List.find_map (fun e -> Option.map (fun sel -> sel,e.ezero_guard)
    (match_export c s.creg (fold (of_gexpr s.cidx)) e)) c.c_exports with
  | Some (sel,guard) -> (sel, guard, drops_zero)
  | None -> (
      match List.assoc_opt (slot_key s) c.c_slots with
      | Some sel -> (sel, None, drops_zero)
      | None ->
          (* ⚠⚠ **DEPTH 0, NOT `c.depth`, AND THE DIFFERENCE IS OBSERVABILITY.**
             `shift_rec` rebases a selector whose recorded depth is deeper than the
             level being shifted.  A FABRICATED selector tagged at the reader's own
             depth was therefore rebased by the reader's output cursor — and landed
             inside a band some legitimate writer owns, where `check_bits` sees a
             read of a bit that WAS written and says nothing.  Tagged 0 it stays at
             the raw source index, where the walk reports it.  The band is wrong
             either way; this way the artifact says so. *)
          ( Qec_ast.SelBits (Qec_ast.CRec, { lo = of_gexpr s.cidx
                                           ; hi = fold (Add (of_gexpr s.cidx, Lit 1)) }, 0)
          , None, (Hashtbl.replace unresolved_slots (slot_key s) ();
             { drops_zero with outcome_slot = 1 }) ))

let of_csite c s =
  let sel,guard,drops=of_csite_with_guard c s in
  if guard<>None then refuse "a zero-entry conditional outcome needs its producing guard";
  sel,drops

(* A possible scalar/one-loop export has an exact presence indicator. Solving a
   loop's affine index alone is insufficient: recheck both the source equality
   and trip membership, including empty ranges, before reading the band. *)
let parameter_export_choice read e =
  let chosen, condition, band = match e.ebnd with
    | None -> [], Qec_ast.idx_equal read e.esrc, e.eband
    | Some(v,lo,hi) ->
        let step = match export_range_step (v,lo,hi) e.esrc with Some step -> step
          | None -> refuse "record-writer selection needs an injective affine loop export" in
        let origin = fold (subst_idx [v,lo] e.esrc) in
        let index = fold (Add(lo, Div (Sub (read,origin), Lit step))) in
        let chosen = [v,index] in
        let equality = Qec_ast.idx_equal read (subst_idx chosen e.esrc) in
        let member = Mul (not_i (lt_i index lo), lt_i index hi) in
        chosen, fold (Mul(equality,member)), subst_band chosen e.eband in
  fold (Mul(condition,subst_idx chosen e.eparameter_guard)),
  Qec_ast.SelBits(Qec_ast.CRec,band,e.edepth)

(* Expand metadata, not the quantum program. Outer iterations are newest first;
   each remaining inner range is still selected by exact affine inversion.
   A hard bound makes unresolved or enormous parameter ranges explicit. *)
let expand_outer_record_exports e =
  let remaining=ref 32 and nodes=ref 256 in
  let rec expand e =
    decr nodes;if !nodes<0 then refuse "nested record selection exceeds 256 metadata nodes";
    match e.eouter_binders with
    | [] -> decr remaining;if !remaining<0 then
        refuse "nested record selection exceeds 32 outer iterations"; [e]
    | (v,lo,hi)::rest ->
        let lo,hi=fold lo,fold hi in
        match lo,hi with
        | Lit lo,Lit hi when lo>=0 && hi>=0 && hi-lo<=32 ->
            List.init (max 0 (hi-lo)) (fun offset->
              let chosen=[v,Lit(hi-1-offset)] in
              let bounds(v,l,h)=v,fold(subst_idx chosen l),fold(subst_idx chosen h) in
              expand {e with esrc=fold(subst_idx chosen e.esrc);
                eparameter_guard=fold(subst_idx chosen e.eparameter_guard);
                eband=subst_band chosen e.eband;
                ebnd=Option.map bounds e.ebnd;eouter_binders=List.map bounds rest})
            |> List.concat
        | _ -> refuse "nested record selection requires at most 32 concrete outer iterations; specialize the relevant declared scalar parameters"
  in expand e

(* Partition scalar aliases in execution order. Each arm keeps its own record
   depth: combining band endpoints would incorrectly relocate an outer writer
   when a read also has an inner-loop candidate. This bounded optional path is
   for frame corrections, whose duplication creates no writes or allocations.
   The final arm must have an established producer; equality tests never make
   an unresolved incoming record, guarded write or escaping loop safe. *)
let frame_record_choices (c : ctx) (s : csite) =
  let read = fold (of_gexpr s.cidx) in
  let rec walk remaining count = function
    | [] when count = 0 ->
        let sel, guard, drops = of_csite_with_guard c s in
        [Lit 1, sel, guard], drops
    | [] -> refuse "record-writer selection for %s[%s] has no established fallback producer"
        (Qppm_ast.creg_pretty s.creg) (pp read)
    | e :: rest ->
        match export_selector c s.creg read e with
        | Some _ ->
            let sel = Option.get (match_export c s.creg read e) in
            [remaining, sel, e.ezero_guard], drops_zero
        | None when s.creg <> e.esrc_reg || not (export_may_alias c read e) ->
            walk remaining count rest
        | None when e.eouter_binders<>[] && not e.emaybe_written && not e.eopaque &&
                    e.eunsupported_escape=None ->
            walk remaining count (expand_outer_record_exports e @ rest)
        | None when not e.emaybe_written && not e.eopaque &&
                    e.eunsupported_escape = None ->
            if count >= 32 then refuse "record-writer selection exceeds 32 scalar alias candidates";
            let present, sel = parameter_export_choice read e in
            if present = Lit 0 then walk remaining count rest else
            if present = Lit 1 then [remaining,sel,None],drops_zero else
            let later, drops = walk (fold (Mul (remaining, not_i present))) (count + 1) rest in
            (fold (Mul (remaining, present)),sel,None) :: later, drops
        | None ->
            (* Preserve the existing precise refusal, including loop and runtime
               guard barriers, rather than using equality to skip it. *)
            ignore (match_export c s.creg read e);
            assert false
  in walk (Lit 1) 0 c.c_exports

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
let anc_lookup (c : ctx) (e : idx) : idx * int =
  let e = norm (fold e) in
  let disjoint x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    positive (fold (Sub (x, y))) || positive (fold (Sub (y, x))) in
  let rec lookup = function
    | [] ->
        refuse "source ancilla anc[%s] has no prepared logical port in this scope; importing a caller's preparation requires an explicit port binding" (pp e)
    | PreparedPort (source, patch, depth) :: rest ->
        let source = norm (fold source) in
        if source = e then (patch, depth)
        else if disjoint source e then lookup rest
        else refuse "source ancilla anc[%s] may alias a newer preparation anc[%s]; selecting its latest logical port requires an explicit alias/state selection" (pp e) (pp source)
    | UncertainPort (source, why) :: rest ->
        (match source with
         | Some source when disjoint (norm (fold source)) e -> lookup rest
         | _ -> refuse "source ancilla anc[%s]: %s" (pp e) why) in
  lookup c.anc_env

let of_factor (c : ctx) (f : pfactor) : lfactor =
  let e = of_gexpr f.qubit in
  match f.reg with
  (* NOT `band_resolve`.  An ancilla slot is not a flat index into a k-logical
     family; it is a NAME the source gave a helper patch, and the compiler's
     answer is whichever patch it allocated under that name. *)
  | Anc ->
      let patch, bound_depth = anc_lookup c e in
      { lfam = c.lanc_band.fam; patch; logical = Lit 0; lkind = f.kind; bound_depth }
  | Q ->
      let bm = c.q_band in
      (* the enclosing `@ shift(...)`, if any — zero outside one *)
      let e = fold (Add (c.wire_off, e)) in
      let family,blk,log = match c.layout with
        | None -> let blk,log=band_resolve bm (preg_pretty f.reg) e in bm.fam,blk,log
        | Some layout -> (try Code_layout.resolve ~allow_default:true layout ~binders:c.c_binders e
            with Code_layout.Invalid s -> refuse "%s" s) in
      { lfam = family; patch = blk; logical = log; lkind = f.kind; bound_depth = 0 }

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
            if x = y then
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
let lower_measp (c : ctx) (p : pfactor list) (dst : csite) :
    prog * drops =
  let commuting = check_pauli_factors "measurement" p in
  let tgt = List.map (of_factor c) p in
  let dr = if is_mixed_axis p then { drops_zero with mixed_axis = 1 } else drops_zero in
  let protocol = match c.layout with
    | None -> Local_plan.measurement_protocol ~code:c.code ~commuting tgt
    | Some fs -> Local_plan.measurement_protocol_for_families
        ~code_of:(Code_layout.code_for fs ~ancilla:c.code) ~commuting tgt in
  let plan = Local_plan.place_measurement ~start:(resource_cursors c)
    ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next) ~destination:dst protocol in
  set_resource_cursors c (Local_plan.measurement_finish plan);
  let destination,selector = Local_plan.measurement_binding ~depth:c.depth plan in
  bind_slot c destination selector;
  c.blk_next <- c.blk_next + 1;
  (Local_plan.measurement_body plan, dr)

(* ── §5.  The lowered gadget table.                                    [A2] ── *)

type lowered =
  { lname : string
  ; lsummary : Call_summary.t
  ; lbody : prog
  ; ldrops : drops
  (** ★ THE OUTCOMES THIS GADGET PRODUCES, IN ITS OWN NAMES.  A caller
      instantiates them with the call's arguments and its own record base, so a
      later read in the CALLER resolves to the band the CALLEE actually wrote.
      ⚠ INVISIBLE TO THE ARTIFACT: `lowered` is a private OCaml record; nothing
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
      (Call_summary.signature ~parameters:(Recursive_contract.formals contract)
        ~data_family ~logical_family:ancilla_family) widths
  ; lbody = Skip
  ; ldrops = drops_zero
  ; lself_rank = Some (Recursive_contract.rank contract)
  ; lrecursion = None

  ; lcmap = List.filter_map (fun (reg, written) -> if not written then None else Some
      { esrc = Lit 0; esrc_reg = reg; emaybe_written = true; eopaque = true; ezero_guard=None; eproducer=None; eparameter_guard=Lit 1
      ; eunsupported_escape = Some
          "recursive call source record writes require a fixed-point record-binding analysis"
      ; ebnd = None; eouter_binders=[]; eband = { lo = Lit 0; hi = Lit 0 }; edepth = 0 })
      [C, effects.c; M, effects.m]
  ; lamap = if effects.ports then [UncertainPort (None,
      "recursive call source ancilla writes require a fixed-point port-binding analysis")]
      else [] }

let lenv_find (e : lenv) (nm : string) : lowered option =
  List.find_opt (fun l -> String.equal l.lname nm) e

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

(** ★ WHY A GADGET DID NOT LOWER — its OWN reason, kept by name.

    ⚠⚠ WITHOUT THIS TABLE THE CALLER REPORTS A CAUSE THAT DOES NOT EXIST.
      `10_DJ`'s program calls `djOracle`, a LEAF gadget refused for `testBit`.
      The call site could see only "declared, but not in the environment" and
      concluded CYCLIC — naming a cycle in a call graph that has none, and
      hiding the one fact a reader needs.  Measured on 6 of the 19 artifacts.

    A cycle is now what is left after every concrete reason is accounted for:
    a gadget whose ONLY obstacle is a call to another gadget that is itself
    still missing. *)
let failed : (string, string) Hashtbl.t = Hashtbl.create 16

let note_failure (nm : string) (why : string) : unit = Hashtbl.replace failed nm why

let failure_of (nm : string) : string option = Hashtbl.find_opt failed nm

(* ── §6.  ★★ THE WALK.  Structurally recursive; no fuel, no `partial`.

   `n` is a fresh-binder counter: the derived forms name their binders `#g<n>`,
   `#d<n>`, and the .qec reader strips everything from `#` to end of line, so NO
   SOURCE LINE CAN NAME ONE and no user index can capture one.        [A3e] ── *)


(* ★ EVERY PITCH THAT IS NOT THE TRIP'S OWN WIDTH IS ON RECORD.  A header laid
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
    refusal that names the loop, the register and the width.  ★ ONE helper for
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
let loop_entry (c : ctx) (_lg : lenv) lo hi body : ctx =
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
          | PreparedPort (source,_,_) -> UncertainPort (Some source,why)
          | UncertainPort _ as e -> e) c.anc_env;
        c_exports = List.map (fun e ->
          if (e.esrc_reg = C && creg) || (e.esrc_reg = M && mreg)
          then { e with eunsupported_escape = Some why } else e) c.c_exports }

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
  match p with
  (* R1.1 *)
  | Nop -> (Skip, drops_zero, n)
  (* R1.2.  ⚠ mk_seq ABSORBS Skip, and that is not cosmetic — see qec_ast. *)
  | App (a, b) ->
      let pa, da, n1 = lower_in ?capture c declared lg n a in
      let pb, db, n2 = lower_in ?capture c declared lg n1 b in
      (mk_seq pa pb, drops_add da db, n2)
  (* ★★ THE SLOT WIDTH IS THE WIDEST TRIP'S, NOT THIS TRIP'S.
     `Gexpr.bound_over` (§8b there) turns a per-trip width that mentions the
     binder into one binder-free bound that dominates every trip, so the layout
     `base + (v - lo)*B` stays DISJOINT and the advance `(hi - lo)*B` carries no
     binder into the caller's cursor.  Measured before it existed:
       80_CainXu  `for s < lg`, anc width `(n/2^s - 1)*5904` — trips OVERLAPPED
                  (the width shrinks, trip s+1 started before trip s ended);
       70_Gidney  `for i < k`,  anc width `378 + (2^i - 1)*2952` — trips were
                  disjoint but `i` escaped into every later header.
     ⚠ A width with no known direction (a remainder, a table read of the binder)
       is REFUSED by name — never laid out at a guessed pitch. *)
  (* R1.3 — SAME binder, SAME symbolic bounds, body lowered ONCE.        [A3a]

     ★★ AND EACH TRIP GETS ITS OWN BANDS.                               [A8d]
     The body is lowered in a FRESH sub-context starting at cursor ZERO, which
     yields its PER-TRIP width W.  It is then shifted by `base + (v - lo)*W`, so
     trip `v` writes a band no other trip writes, and the caller's cursor
     advances by `(hi - lo)*W`.

     ⚠ WITHOUT THIS EVERY TRIP WROTE THE SAME BITS.  Measured: 30_MeasAdder's
       `gidneyInterior(i)` decoded `c[9912,9936)` on every trip of its loop. *)
  (* R1.4 has the same iteration order, so both ascending forms share one allocator. *)
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
      let lo' = of_gexpr lo and hi' = of_gexpr hi in
      let entry = loop_entry c lg lo' hi' b in
      let sub =
        { entry with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0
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
      let pitch = {Recursive_contract.syndrome=sw;physical=aw;logical=lw;records=rw} in
      Option.iter (fun emit -> emit pitch) frame;
      let layout = Resource_frame.loop ~start:(resource_cursors c)
        ~pitch
        ~trip:off ~trips:(Sub(hi',lo')) ~depth:c.depth pb in
      (* ★★ AND THE EXPORTS MOVE WITH THE BANDS THEY NAME.  `shift_rec` rebases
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

     ★ THIS PRESERVES THE ORDER, not merely the trip SET: as #d ascends
       0,1,...,hi-1 the bound `v` takes hi-1, hi-2, ..., 0, in that order.
     ⚠ The encoding DUPLICATES `hi` three times and IdxExpr has no `let`, so
       nested descending loops multiply.  The corpus has 9 sites, none nested. *)
  | ForRangeDown (v, hi, b) ->
      let hi' = of_gexpr hi in
      let entry = loop_entry c lg (Lit 0) hi' b in
      let sub =
        { entry with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0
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
      (* ★ THE BANDS ASCEND WITH `#d`, NOT WITH `v`.  `v` DESCENDS, so keying the
         band off it would run the syndrome record backwards while the program
         runs forwards.  `#d` is the trip counter and it is what SSA needs. *)
      let off = Var k in
      let rw = bound "classical-bit" sub.c_next in
      let pitch = {Recursive_contract.syndrome=sw;physical=aw;logical=lw;records=rw} in
      Option.iter (fun emit -> emit pitch) frame;
      let layout = Resource_frame.loop ~start:(resource_cursors c)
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
     bracket of `p`.  ★ ofGPred lands in {0,1}, which is what this REQUIRES: the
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
             ; lanc_next = cx.lanc_next; c_next = cx.c_next; blk_next = cx.blk_next } in
           let py, dy, n2 = lower_in ?capture cy declared lg n1 y in
           if dx.outcome_slot > 0 || dy.outcome_slot > 0 ||
              cx.anc_unprepared > entry.anc_unprepared ||
              cy.anc_unprepared > entry.anc_unprepared then
             refuse "parameter conditional branch reads an outcome or ancilla without an entry/body producer; bindings from the other branch are unavailable";
           let exports condition sub =
             let count = List.length sub.c_exports - List.length entry.c_exports in
             List.filteri (fun i _ -> i < count) sub.c_exports
             |> List.map (fun e -> { e with
               eparameter_guard = (if c.select_record_writers then
                 fold (Mul(condition,e.eparameter_guard)) else e.eparameter_guard);
               eunsupported_escape = (match e.eunsupported_escape with
                 | Some _ as reason -> reason
                 | None when c.select_record_writers -> None
                 | None -> Some "parameter conditional output requires a phi") }) in
           c.c_exports <- exports g cx @ exports (not_i g) cy @ entry.c_exports;
           lift_loop_anc ~entry c cx (Lit 0) (Lit 1);
           lift_loop_anc ~entry c cy (Lit 0) (Lit 1);
           c.syn_next <- cy.syn_next; c.anc_next <- cy.anc_next;
           c.lanc_next <- cy.lanc_next; c.c_next <- cy.c_next;
           c.blk_next <- cy.blk_next;
           let gv = Printf.sprintf "rv_g%d" n in
           let ev = Printf.sprintf "rv_e%d" n in
           ( mk_seq
               (ForRange (gv, Lit 0, g, px))
               (ForRange (ev, Lit 0, not_i g, py))
           , drops_add dx dy
           , n2 ))
  (* R1.7 — ★★★ THE CALL SURVIVES THE LOWERING.                         [A2a]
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
          let invocation = try Call_summary.instantiate ~actuals:as_ ~data_base:c.wire_off
              ~start:(resource_cursors c) ~data_family:c.q_band.fam
              ~logical_family:c.lanc_band.fam ~self_rank:l.lself_rank l.lsummary with
            | Call_summary.Refused why -> refuse "call `%s`: %s" nm why in
          let lab = c.lanc_next and cr = c.c_next in
          let cenv = Call_summary.bindings invocation in
          let inst (w : idx) : idx = fold (subst_idx cenv w) in
          (* ★★★ **THE CALLEE'S OUTCOMES BECOME THE CALLER'S, IN THE CALLER'S
             NAMES.**                                          [2026-09-04]

             ⚠⚠⚠ NOTHING CROSSED THIS BOUNDARY BEFORE, and that is finding 2:
               `mxDescending` writes source `c[cb+k]` and lands it in a fresh
               three-bit transversal parity band, then `ventCorrectAt` reads the
               same source slot in the CALLER and found nothing — because
               `c_slots` is per-gadget and the call passed no result map.  The
               fabricated one-bit selector that resulted was then rebased by the
               CONSUMER's own output cursor, so the guard read a bit no
               measurement wrote.

             ★ INSTANTIATION IS EXACTLY THE TWO SUBSTITUTIONS ALREADY IN HAND:
               the SOURCE index takes `cenv` (the call's arguments for the
               callee's formals) and nothing else — it is already an expression
               in the caller's namespace once the formals are gone — while the
               BAND takes `cenv` and then the caller's own record base `cr`,
               because the callee's bands are lowered 0-based and `cr` is what
               the call passes as `rv_recbase`.
             ⚠ THE DEPTH BECOMES THIS CALL'S, not the callee's: the band is now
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
                ; ezero_guard = None
                ; eproducer = Some nm
                ; eparameter_guard = inst e.eparameter_guard
                ; eopaque = e.eopaque
                ; eunsupported_escape = e.eunsupported_escape
                ; ebnd =
                    (match e.ebnd with
                     | Some (v, blo, bhi) -> Some (v, inst blo, inst bhi)
                     | None -> None)
                ; eouter_binders=List.map(fun(v,lo,hi)->v,inst lo,inst hi) e.eouter_binders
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
            (* ★ REPORT THE CALLEE'S OWN REASON, not a guess about the graph. *)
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
  | Cond (cs, FrameP pl) when c.select_record_writers ->
      let choices, drops = frame_record_choices c cs in
      let target = List.map (of_factor c) pl in
      let next = ref n in
      let arms = List.map (fun (condition, sel, entry_guard) ->
        let frame = Stmt (CondFrame ([sel], target)) in
        let frame = match entry_guard with None -> frame | Some guard -> Guard ([guard], frame) in
        if condition = Lit 1 then frame else begin
          let binder = Printf.sprintf "rv_record%d" !next in
          incr next;
          ForRange (binder, Lit 0, condition, frame)
        end) choices in
      (List.fold_left mk_seq Skip arms, drops, !next)
  | Cond (cs, body) ->
      (* ⚠ RESOLVED BEFORE THE BODY IS LOWERED.  A guard names a slot an EARLIER measurement
         wrote; resolving after would let the body's own measurement rebind it. *)
      let sel, entry_guard, dsel = of_csite_with_guard c cs in
      let exports_before = List.length c.c_exports in
      let anc_before = List.length c.anc_env in
      let result = (match body with
      (* Guard the complete nondestructive measurement protocol, including
         preparation, extraction, decoding, and split, for every arity. *)
      | MeasP (pl, dst) ->
          let prog, dr = lower_measp c pl dst in
          (Guard ([ sel ], prog), drops_add dr dsel, n)
      (* ★ NEW, and it is A4's whole point at this rule: a guarded FRAME is not
         "zero physical operations, therefore nothing".  It carries the outcome
         sign of everything downstream (A4c).  803 of the corpus's 880 `when`
         bodies are frame-only, and every one of them used to erase here. *)
      | FrameP pl ->
          let tgt = List.map (of_factor c) pl in
          (Stmt (CondFrame ([ sel ], tgt)), dsel, n)
      | FrameC _ ->
          refuse "FrameC has no signed angle in the OCaml source representation; it cannot be compiled as a Pauli frame"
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
        if i >= new_exports then e else
        (* This is an explicit semantic contract on the selected source call:
           its C outputs are zero when this guard is skipped. It is not inferred
           from a witness or from absence of a previous local writer. Preserve
           default refusals, M temporaries, nested guards and escaping calls. *)
        let fresh_zero = c.depth=0 && entry_guard=None && e.esrc_reg=C &&
          not e.emaybe_written && not e.eopaque &&
          (match e.eproducer with Some name->List.mem name c.zero_record_producers | None->false) in
        { e with emaybe_written = true; ezero_guard=(if fresh_zero then Some sel else None) }) c.c_exports;
      let new_anc = List.length c.anc_env - anc_before in
      c.anc_env <- List.mapi (fun i port ->
        if i >= new_anc then port else match port with
        | PreparedPort (source, _, _) -> UncertainPort (Some source,
            "runtime-guarded preparation requires guarded lifetime/state selection")
        | UncertainPort _ -> port) c.anc_env;
      (match entry_guard,result with
       | None,_ -> result
       | Some guard,(program,drops,next) -> Guard([guard],program),drops,next)
  (* R1.9 *)
  | MeasP (pl, dst) ->
      let prog, dr = lower_measp c pl dst in
      (prog, dr, n)
  | Meas (q, dst) ->
      let prog, dr = lower_measp c
        [ { Qppm_ast.reg = Qppm_ast.Q; kind = Qppm_ast.Z; qubit = q } ]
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
     ⚠ Three things it carries have no QECStmt image and are counted together:
       the ANGLE pi/2^exp, the AXIS, and the classical synthesis band. *)
  (* R1.13 — ★★ THE ROTATION SURVIVES AS AN INSTRUCTION.            [owner 6]

     It WAS `alloc; magic; free`, with the angle, the axis and the synthesis band
     counted as `rot_detail` and thrown away.  A rotation at symbolic depth
     pi/2^exp has no fixed Clifford+T sequence — that is the whole reason
     `ppmrot` exists at the PPM layer — so the exponent IS the instruction, and
     decomposing it discards the only thing that says which rotation this is.

     ★ WHAT THIS LAYER ADDS is `rounds`, computed from the DECLARED CODE.  The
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
      , drops_zero      (* ★ NOTHING IS DROPPED NOW — rot_detail was this arm. *)
      , n )
  (* R1.14 / R1.15 — ★ THE FRAME SURVIVES.                              [A4a]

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
  (* R1.17 — ★ THE SHIFT IS APPLIED, NOT REFUSED.  The old refusal's own text said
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
        let gc = { c with zero_record_producers=List.filter_map(fun(owner,producer)->
            if owner=g.gname then Some producer else None) c.zero_on_skip;
          syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0;
          c_next = Lit 0; blk_next = 0; c_slots = []; wire_off = (match c.layout with None -> Var data_base_formal | Some _ -> Lit 0) } in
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
                { syndrome = Lit 0; physical = Lit 0; logical = Lit 0; records = Lit 0 } in
              let a0 = a @ [stub zero] in
              let probe =
                { gc with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0
                ; c_next = Lit 0; blk_next = 0; c_slots = []; c_exports = [] }
              in
              let saved = !unprepared_total in
              Fun.protect ~finally:(fun () -> unprepared_total := saved)
                (fun () -> ignore (lower_in probe declared a0 0 g.gbody));
              let report = recursive_check (fun () -> Recursive_contract.solve_report plan
                { syndrome = probe.syn_next; physical = probe.anc_next;
                  logical = probe.lanc_next; records = probe.c_next }) in
              (* Keep the solved report on the real self-call interface as well.
                 An emitted recursive definition need not have an external caller;
                 its finite plan must carry its own resource evidence. The zero-width
                 probe still has no report and is never captured. *)
              let final_stub = { (stub report.solved) with lrecursion = Some report } in
              (a @ [final_stub], Some report)
        in
        let capture = Option.map (fun emit -> emit (Some g.gname)) plans in
        let p, dr, _ = lower_in ?capture gc declared a 0 g.gbody in
        (match recursion with
         | Some contract when not (Recursive_contract.emitted_guarded contract p) ->
             refuse "gadget `%s`: emitted recursive call lost positive-rank protection"
               g.gname
         | _ -> ());
        Hashtbl.remove failed g.gname;
        (* Store the emitted body with its actual final cursors. Resource frames are
           added on callee entry, rather than baked into each local instruction. *)
        (* drop the stub before recording the real entry *)
        let a = List.filter (fun (l : lowered) -> l.lname <> g.gname) a in
        (* Final cursors already include the child reservations. *)
        a @ [ { lname = g.gname
              ; lsummary = Call_summary.create signature (resource_cursors gc)
              ; lbody = p
              ; ldrops = dr
              ; lcmap = gc.c_exports
              ; lamap = gc.anc_env
              ; lself_rank = None
              ; lrecursion = recursion_report } ]
        (* ⚠ A reason recorded here may be TRANSIENT — the gadget may only be
           waiting on a callee that a later pass lowers.  It is overwritten each
           pass and removed on success, so what survives the fixpoint is the
           reason that actually stopped it. *)
        with
        | Refuse1 e -> note_failure g.gname e; a
        | Gexpr.Refused e -> note_failure g.gname e; a)
    acc gs

(** Iterate to a fixpoint, bounded by the gadget count.  ★ An ACYCLIC call graph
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
      match lower_in c declared lg 0 g.gbody with
      | _ -> refuse "gadget `%s` lowers in isolation but was not reached by the fixpoint" g.gname
      | exception Refuse1 e -> refuse "gadget `%s`: %s" g.gname e
      | exception Gexpr.Refused e -> refuse "gadget `%s`: %s" g.gname e)

(* ── §8.  THE ENTRY POINT.  ★ Returns the ledger: A6's rule is that a drop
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

let compile_analyzed ?(fam = "LogicData") ?plans ?layout ?(zero_on_skip=[])
    ?(select_record_writers=false) (code : Code.block)
    (analysis : Qppm_admission.analyzed) : result =
  let selected = try Qppm_admission.select code analysis with
    | Qppm_admission.Refused why -> refuse "%s" why in
  let code = Qppm_admission.selected_code selected in
  let analysis = Qppm_admission.selected_source selected in
  let f = Qppm_admission.source analysis in
  List.iter(fun(owner,producer)->List.iter(fun name ->
    if not(List.exists(fun (g:Qppm_ast.gadget)->g.gname=name) f.gadgets) then
      refuse "zero-on-skip contract names an unknown gadget: %s" name) [owner;producer]) zero_on_skip;
  if zero_on_skip<>[] && plans<>None then
    refuse "zero-on-skip lowering has no native-plan certificate exporter yet";
  if select_record_writers && plans<>None then
    refuse "record-writer selection has no native-plan certificate exporter yet";
  Option.iter (fun fs ->
    Code_layout.reset_obligations ();
    (try Code_layout.validate fs;
       Code_layout.validate_width ~params:f.Qppm_ast.params fs f.prog_qubits
      with Code_layout.Invalid s -> refuse "%s" s);
    List.iter (fun (family:Code_layout.family) ->
      if family.code.name=code.name && family.code<>code then
        refuse "layout: code %s conflicts with the selected ancilla code" code.name) fs;
    if plans<>None then refuse "multi-code layout has no native-plan proof exporter yet") layout;
  let fam=match layout with Some(f::_)->f.Code_layout.name | _->fam in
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
  (* ⚠ The failure table is process-global, so a second job in the same process
     would inherit the first's stale reasons.  Cleared per compile. *)
  Hashtbl.reset failed;
  Hashtbl.reset pitched;
  bound_obligations := [];
  Hashtbl.reset unresolved_slots;
  let c = { (ctx_of_code ~fam code) with layout; zero_on_skip; select_record_writers;
    effects = Qppm_admission.effects analysis; call_signatures } in
  let declared = Qppm_admission.declared analysis in
  (* Lower every gadget we can; record by name the ones we cannot. *)
  let lg = lower_to_fix ?plans c declared f.gadgets (List.length f.gadgets + 1) [] in
  (* ⚠⚠ A DIAGNOSIS MUST NOT MOVE THE PROGRAM.  `lower_in` MUTATES its context
     — `syn_next`, `anc_next`, `lanc_next`, `c_next`, `blk_next`, `anc_env` all
     advance as the body is walked — and the re-derivations below exist ONLY to
     recover a refused gadget's reason.  Running them on `c`, the PROGRAM's own
     context, advanced the program's cursors by a body that is NOT in the program:
     a refusal raises PART WAY THROUGH, so `c` was left holding whatever prefix of
     the refused gadget had already been laid out, and every band of the program
     body lowered afterwards started at that offset.  Silent, because the refused
     gadget's numbers look like plausible ones.
     ★ `probe ()` is a THROWAWAY COPY.  Every field of `ctx` holds an immutable
     value (`idx`, a list, an int), so `{ c with ... }` is a full snapshot and no
     mutation of the copy can reach `c`.  `depth` is the one immutable field, so
     it is what re-binds. *)
  let probe () = { c with depth = c.depth } in
  let reason_for (lg : lenv) (g : Qppm_ast.gadget) : (string * string) option =
    if lenv_find lg g.gname <> None then None
    else
      match lower_in (probe ()) declared lg 0 g.gbody with
      | _ -> Some (g.gname, "not reached by the fixpoint (internal)")
      | exception Refuse1 e -> Some (g.gname, e)
      | exception Gexpr.Refused e -> Some (g.gname, e)
  in
  let refusals = List.filter_map (reason_for lg) f.gadgets in
  (* [!!!] THE REASON A CALLER REPORTS MUST BE THE CALLEE'S *FINAL* REASON, NOT A
     TRANSIENT ONE.  `failed` is written during `lower_to_fix`, one entry per
     gadget per pass, and a gadget is visited in DECLARATION order — so a caller
     declared BEFORE its callee always reads the callee's PREVIOUS-pass reason.
     On `ex_Grover` that made the report say "the call graph is CYCLIC" about
     `andChain`, a gadget that lowers perfectly well, while the actual obstacle
     — `!rev!andChain` at ex_Grover.qppm:51, the ONLY `!rev!` site in the whole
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
        (* ★ SAME THROWAWAY CONTEXT: this loop runs up to |gadgets|+1 times, so on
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
        | p, d, _ -> (p, d)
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
    | Some e -> fold (Div (Add (of_gexpr e, Lit (code.Code.k - 1)), Lit code.Code.k))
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
                ; gtotals =
                    { t_qubits = prog_blocks;
                      t_bits = Qec_ast.max_idx (Call_summary.widths l.lsummary).syndrome
                        (Call_summary.widths l.lsummary).records;
                      t_anc = (Call_summary.widths l.lsummary).physical } })
      lg
  in
  (* The merged-block declarations the body actually uses.  ★ DERIVED from the
     program, never a fixed list: a `merged3` that no merge produces is a code
     block declared for nothing. *)
  let widths = Hashtbl.create 8 in
  let rec scan = function
    | Skip | Call _ -> ()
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
        (* ⚠ k - 1 logicals, matching the merge site.  Declared and emitted must
           agree or the block a merge BINDS is not the block `codes:` declares. *)
        (match layout with None -> Code.merged_type_name code k, code.Code.name, k
          | Some _ -> Qec_families.merged_name k,Qec_families.operand_base,k)
        :: acc)
      widths []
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
      (* ★ THE ENCODED ANCILLA IS DECLARED, WITH ITS CODE.  Owner: *"you should also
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
      ; ftotals = tot }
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
    let extra=List.tl fs |> List.map(fun f->Var f.Code_layout.name) in
    let rec calls = function
      | Call(name,args) -> Call(name,args @ extra)
      | Seq(a,b) -> Seq(calls a,calls b)
      | ForRange(v,lo,hi,b) -> ForRange(v,lo,hi,calls b)
      | Guard(g,b) -> Guard(g,calls b)
      | p -> p in
    let first=List.hd fs in
    let formals xs = List.map(function
      | FFam(_,_,name) when name=fam -> FFam(first.code.name,Code_layout.blocks first,name)
      | x -> x) xs @ Code_layout.formals(List.tl fs) in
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
let compile ?fam ?plans ?layout ?zero_on_skip ?select_record_writers code source =
  let analysis = try Qppm_admission.prepare source with
    | Qppm_admission.Refused why -> refuse "%s" why in
  try compile_analyzed ?fam ?plans ?layout ?zero_on_skip ?select_record_writers code analysis with
  | Refuse1 why -> refuse "%s"
      (Qppm_hygiene.source_diagnostic source (Qppm_admission.source analysis) why)
