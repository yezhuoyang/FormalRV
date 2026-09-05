(* ────────────────────────────────────────────────────────────────────────────
   ★★ RULE TABLE R1 :  .qppm  →  .qec

   SEVENTEEN RULES over QParamPPMAST's nineteen arms.  Every arm has a row or a
   NAMED refusal.  There is NO CATCH-ALL — a catch-all is what lets a new
   constructor lower to `Skip`, costing nothing, the day it is added.

     R1.1  nop            → Skip
     R1.2  app            → mk_seq (skip-absorbing)
     R1.3  forRange       → ForRange, SAME binder, SAME bounds, body ONCE
     R1.4  forRangeH      → ForRange (same: foldr and foldl give the same trips)
     R1.5  forRangeDown   → ascending nest + one-trip binder, ORDER-FAITHFUL
     R1.6  ite            → Iverson-bracketed one-trip loops
     R1.7  call           → Call — ONE NODE, never inlined
     R1.8  cond           → CondMerge | CondFrame | Skip | UNCONDITIONAL (⚠ A9a)
     R1.9  measP          → the scoped surgery block
     R1.10 meas           → canonical singleton Z surgery
     R1.11 prepMagic T/CCZ→ Magic
     R1.12 prepMagic Y+   → Alloc            (|Y+> is a STABILISER state)
     R1.13 ppmRot         → Alloc; Magic; Free
     R1.14 frameP         → Frame            ★ NEW — was Skip
     R1.15 frameC         → Frame            ★ NEW — was Skip
     R1.16 gate | rot     → REFUSED by name
     R1.17 embed          → REFUSED by name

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

(** A flat wire range belonging to one code family.

    ★ THE NAIVE DEFAULT ASSIGNMENT, which is owner's rule 2: wire `i` of
      register `reg` is `family[i][0]`.  At `k = 1` the inverse of the flat map
      is the IDENTITY, so `q[i]` is `Q[i][0]` with NO ARITHMETIC — and IdxExpr
      has no division to express the general inverse with. *)
type band_map =
  { fam : string           (* the family name, e.g. "LogicData" *)
  ; base : idx             (* where this family's patches start *)
  ; per_block : int }      (* logical qubits per block — k *)

(** A5a/A5d: resolve a flat index into `(block, logical)`.

    ⚠⚠ `k > 1` — THE QLDPC CASE — IS WHERE THE ARITHMETIC RUNS OUT, AND IT IS
      NAMED RATHER THAN FAKED.  Splitting a flat index is `(e / k, e mod k)`,
      and IdxExpr is lit|var|add|sub|mul|pow: it has NEITHER.  So a LITERAL flat
      index is handled exactly (the division happens in OCaml and the result is
      two literals) and a SYMBOLIC one is REFUSED by name.

    ★ A5d: this returns a CORRECT address or an error.  Never a wrong address. *)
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
  ; eunsupported_escape : string option
  ; ebnd : (string * idx * idx) option
  ; eband : band
  ; edepth : int }

and ctx =
  { code : Code.block            (* ★ THE USER'S CODE.  Every derived number
                                    below is a function of THIS.        [A6] *)
  ; q_band : band_map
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
       by the user.  Meanwhile `fresh_anc_band` hands out `anc[1,9)` as a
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
  ; mutable anc_env : (string * (idx * int)) list
  ; mutable conditional_anc : string list
  ; mutable loop_anc_barriers : (int * string option) list
  (* ★ HOW MANY LOOP BODIES THIS CONTEXT IS INSIDE.  0 at a unit's top level; each
     loop rule lowers its body in a sub-context one deeper.  Not a cursor: nothing
     advances it, and `if` branches (R1.6) stay at their parent's depth because
     their separate source-binding contexts keep the same depth and are never shifted. *)
  ; depth : int
  (* A factor naming a slot no `prepare` brought online is a real defect in the
     source, and it is COUNTED rather than refused: the binding is created on
     first use so the artifact stays consistent, and the count says how often
     that happened.  A silent allocation here would hide exactly the defect this
     environment exists to expose. *)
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
  ; conditional_anc = []
  ; loop_anc_barriers = []
  ; depth = 0
  ; anc_unprepared = 0
  ; blk_next = 0 }

(** Allocate a fresh c[] band of exactly the requested width. Canonical
    surgery records its two check outcomes per round here; later selectors
    name the final pair's parity without inventing another measurement. *)
let fresh_meas_bits (c : ctx) (w : int) : band =
  let lo = c.c_next in
  c.c_next <- fold (Add (lo, Lit w));
  { lo; hi = fold (Add (lo, Lit w)) }

(** A7d: hand out the NEXT ancilla band, exactly `width` tiles wide.
    ★ DISJOINT BY CONSTRUCTION, exactly as the syndrome allocator: this is the
      only function that produces an ancilla band and it only moves forward.
    ⚠ The placeholder it replaces was `{row 0, cols 0 +w}` at EVERY site — the
      same region for every alloc in the program, so "the ancilla bands are
      disjoint" was not merely unproved, it was FALSE of the emitted text. *)
(** PHYSICAL ancilla: a lattice-surgery corridor, or syndrome space. *)
let fresh_anc_band (c : ctx) (width : int) : band =
  let lo = c.anc_next in
  c.anc_next <- fold (Add (lo, Lit width));
  { lo; hi = fold (Add (lo, Lit width)) }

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
        ; eunsupported_escape = None; ebnd = None; eband = bd; edepth = d }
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
    then compare as LITERALS or fold to syntactically the same expression.
    Anything else is `false`, and the caller leaves the slot counted. *)
let idx_in_range (bs : (string * idx * idx) list) (k : idx) (lo : idx) (hi : idx) : bool =
  let eq a b = norm (fold a) = norm (fold b) in
  (* `a >= b` / `a <= b`, decided only where it can be: two literals, or the very
     same expression.  Everything else is `false` and the slot stays counted. *)
  let ge a b = match (fold a, fold b) with Lit x, Lit y -> x >= y | _ -> eq a b in
  let le a b = match (fold a, fold b) with Lit x, Lit y -> x <= y | _ -> eq a b in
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
      let lt a b = match (fold a, fold b) with Lit x, Lit y -> x < y | _ -> false in
      ge kmin lo && lt kmax hi

let subst_band (e : (string * idx) list) (b : band) : band =
  { lo = fold (subst_idx e b.lo); hi = fold (subst_idx e b.hi) }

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
  let after a b = match fold (Sub (norm (fold a), norm (fold b))) with
    | Lit n -> n > 0 | _ -> false in
  match source, target with
  | Some (sl, sh), Some (tl, th) -> not (after sl th || after tl sh)
  | _ -> true

(** ★★ MATCH A READ AGAINST ONE EXPORT.  For a binder-free export this is
    equality of the folded source expressions.  For an export written inside a
    loop the source index is affine in that binder, so the binder value is solved
    and then VERIFIED BY RE-SUBSTITUTION — an identity, not a pattern guess — and
    the range obligation is discharged separately. *)
let match_export (c : ctx) (reg : Qppm_ast.creg) (read : idx) (e : cexport) : Qec_ast.csel option =
  let n x = norm (fold x) in
  let result = if reg <> e.esrc_reg || Option.is_some e.eunsupported_escape then None else match e.ebnd with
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
          if at kv = n read && idx_in_range c.c_binders kv lo hi then
            Some
              (Qec_ast.SelBits
                 (Qec_ast.CRec, subst_band [ (v, kv) ] e.eband, e.edepth))
          else None
      | _ -> None) in
  if reg = e.esrc_reg && result = None &&
     (Option.is_some e.ebnd || Option.is_some e.eunsupported_escape) &&
     export_may_alias c read e then
    refuse "source outcome %s[%s] may be overwritten by an unsupported escaping loop write (%s); selecting its latest value requires last-iteration/SSA phi resolution"
      (Qppm_ast.creg_pretty reg) (pp read)
      (match e.eunsupported_escape with Some why -> why
       | None -> "trip membership or source-index inversion is unproved");
  if Option.is_some result && e.emaybe_written then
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
let lift_exports ?unsupported (c : ctx) (sub : ctx) (v : string) (lo : idx) (hi : idx) (base : idx) : unit =
  let fresh =
    let n = List.length sub.c_exports - List.length c.c_exports in
    if n <= 0 then [] else List.filteri (fun i _ -> i < n) sub.c_exports
  in
  let fresh = if fold (Sub (hi, lo)) = Lit 0 then [] else fresh in
  c.c_exports <-
    List.map
      (fun e ->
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

let of_csite (c : ctx) (s : csite) : Qec_ast.csel * drops =
  (* Both local writes and imported call writes enter c_exports in chronological
     order. Prefer this last-writer map to an older local c_slots binding. *)
  match List.find_map (match_export c s.creg (fold (of_gexpr s.cidx))) c.c_exports with
  | Some sel -> (sel, drops_zero)
  | None -> (
      match List.assoc_opt (slot_key s) c.c_slots with
      | Some sel -> (sel, drops_zero)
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
          , (Hashtbl.replace unresolved_slots (slot_key s) ();
             { drops_zero with outcome_slot = 1 }) ))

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

(** Bind a source ancilla slot to a freshly allocated 1-tile patch, and return
    the band that brings it online.  A later binding SHADOWS an earlier one,
    which is SSA renaming: the same source name, a new patch. *)
(** LOGICAL ancilla: one encoded block, from its OWN cursor. *)
let fresh_lanc_band (c : ctx) (width : int) : band =
  let lo = c.lanc_next in
  c.lanc_next <- fold (Add (lo, Lit width));
  { lo; hi = fold (Add (lo, Lit width)) }

let anc_bind (c : ctx) (e : idx) : band =
  let b = fresh_lanc_band c 1 in
  c.conditional_anc <- List.filter (fun key -> key <> anc_key e) c.conditional_anc;
  c.anc_env <- (anc_key e, (b.lo, c.depth)) :: c.anc_env;
  b

(* A loop's source ancilla bindings are local to its body. Retain a barrier
   against old ports when the loop may prepare that slot; a later unconditional
   preparation is newer than the barrier and supplies a valid replacement. *)
let lift_loop_anc ?entry (c : ctx) (sub : ctx) (lo : idx) (hi : idx) : unit =
  let entry = match entry with None -> c | Some snapshot -> snapshot in
  if fold (Sub (hi, lo)) <> Lit 0 then begin
    let fresh_count = List.length sub.anc_env - List.length entry.anc_env in
    let fresh = List.filteri (fun i _ -> i < fresh_count) sub.anc_env in
    let keys = List.map (fun (key, _) ->
      if Option.is_some (int_of_string_opt key) then Some key else None) fresh in
    let inherited_count = List.length sub.loop_anc_barriers - List.length entry.loop_anc_barriers in
    let nested = List.filteri (fun i _ -> i < inherited_count) sub.loop_anc_barriers in
    let stamp = List.length c.anc_env in
    c.loop_anc_barriers <- List.map (fun key -> (stamp, key))
      (keys @ List.map snd nested) @ c.loop_anc_barriers
  end

(** Resolve a source ancilla slot to the patch the compiler allocated for it, and
    the loop depth that allocation was made at. *)
let anc_lookup (c : ctx) (e : idx) : idx * int =
  if List.mem (anc_key e) c.conditional_anc then
    refuse "source ancilla anc[%s] was prepared only under a runtime guard; an outside use requires guarded lifetime/state selection"
      (pp e);
  let key = anc_key e in
  let rec position i = function
    | [] -> 0
    | (k, _) :: tl -> if k = key then List.length c.anc_env - i else position (i + 1) tl in
  let newest_binding = position 0 c.anc_env in
  if List.exists (fun (stamp, source) -> newest_binding <= stamp &&
      (match source with None -> true
       | Some k -> k = key || Option.is_none (int_of_string_opt key))) c.loop_anc_barriers then
    refuse "source ancilla anc[%s] may be prepared by an escaping loop; selecting its latest physical port requires last-iteration/guarded state resolution"
      (pp e);
  match List.assoc_opt (anc_key e) c.anc_env with
  | Some p -> p
  | None ->
      c.anc_unprepared <- c.anc_unprepared + 1;
      incr unprepared_total;
      ((anc_bind c e).lo, c.depth)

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
      let blk, log = band_resolve bm (preg_pretty f.reg) e in
      { lfam = bm.fam; patch = blk; logical = log; lkind = f.kind; bound_depth = 0 }

let is_mixed_axis (p : pfactor list) : bool =
  match p with
  | [] -> false
  | f :: tl -> List.exists (fun g -> g.kind <> f.kind) tl

(* ── §4.  R1.9 — A PAULI-PRODUCT MEASUREMENT IS A SCOPED BLOCK.

     alloc <merge ancilla>
       syscall request <corridor>
         mergeOp <target>
         extract d
         syscall decode d
         split
       syscall release
     free

   ★ SCOPED, SO IT IS BALANCE-ZERO BY CONSTRUCTION (A7a).  `split` is emitted by
   the same builder that emitted the merge and `free` by the same builder that
   emitted the `alloc`, so "a split yields what was merged" and "every alloc has
   its free" are not checks — they are facts about the only function that can
   produce these nodes.

   ⚠ request/release ARE EMITTED even though they are not in the owner's six.
     `canMerge` requires `s.grant.isSome`, so the bare six-node form is REFUSED
     by the reference monitor at the merge — it is not a smaller program, it is
     one the monitor rejects.  `emit_corridor := false` gives the six literal
     nodes back; a flag rather than a default so that choosing the refused form
     is a decision somebody made rather than one nobody noticed.

   ⚠ A SINGLE-FACTOR MEASUREMENT IS NOT A MERGE.  `canMerge` needs two patches.
     A one-factor product lowers to `extract; decode` with NO merge and NO
     ancilla, and because `Extract` carries only rounds + site, THE PAULI AXIS
     DOES NOT SURVIVE.  Counted as `axis_erased`.  It is a missing constructor,
     not something this rule can repair. ────────────────────────────────────── *)

(** Every source Pauli measurement, including Meas and singleton MeasP,
    is nondestructive. A destructive transversal physical readout is a separate
    QEC operation and is never substituted for these source measurements. *)
let lower_measp (c : ctx) (p : pfactor list) (dst : csite) :
    prog * drops =
  if p = [] then refuse "a `measure` with no Pauli factor has no .qec image";
  (* Distinct logical wires commute, even inside one multi-logical block.
     Different axes on an aliased wire would instead give an anti-Hermitian
     product. A parametric site whose separation is unproved must not compile
     into a measurement of a guessed Hermitian operator. *)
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
              refuse "mixed-axis Pauli factors alias at %s; their product is not a Hermitian Pauli measurement"
                (pp x)
            else if not (positive (fold (Sub (x, y))) || positive (fold (Sub (y, x)))) then
              commuting := false
          end) rest;
        check_axes rest in
  check_axes p;
  let tgt = List.map (of_factor c) p in
  let dr = if is_mixed_axis p then { drops_zero with mixed_axis = 1 } else drops_zero in
  (* measP is a nondestructive Pauli-product measurement, including a singleton.
     A transversal read measures more observables and destroys spectator logicals
     when the code has k > 1. Use the same canonical product protocol at every
     nonempty weight. The source Meas arm uses this same protocol with one Z factor. *)
    let k = List.length tgt in
    let r = Lit (Code.rounds c.code) in
    let _, parents = distinct_block_slots tgt in
    let width = fold (Mul (parents, Lit (Code.syndrome_width c.code))) in
    (* Reserve a simple upper bound, while the emitted bands name the EXACT
       distinct-parent footprint. Unused index gaps are not allocations. This
       keeps a callee's capacity independent of its operand addresses. *)
    let reserved = match fold parents with Lit _ -> width
      | _ -> Lit (k * Code.syndrome_width c.code) in
    let bnd = { lo = c.syn_next; hi = fold (Add (c.syn_next, width)) } in
    c.syn_next <- fold (Add (c.syn_next, reserved));
    let anc = fresh_anc_band c 1 in
    let check_anc = fresh_anc_band c (2 * Code.rounds c.code) in
    let parent_lo = c.anc_next in
    c.anc_next <- fold (Add (parent_lo, reserved));
    let parent_anc = { lo = parent_lo; hi = fold (Add (parent_lo, width)) } in
    let outcome = fresh_meas_bits c (2 * Code.rounds c.code) in
    let last_pair = { lo = fold (Sub (outcome.hi, Lit 2)); hi = outcome.hi } in
    bind_slot c dst (SelBits (CRec, last_pair, c.depth));
    let blk_ty = Printf.sprintf "merged%d" k in
    (* ⚠ A FRESH NAME PER MERGE.  Binding every merge to `T` makes
       `extract T[0][0]` ambiguous the moment a gadget has two of them — and a
       gadget with one merge looks fine, so the defect only shows at the second. *)
    (* ★ A MERGED BLOCK IS A CODE BLOCK, so it is named after `LogicData` too - it
       was `T0`, `T1`, the last block name at this layer that was not.

       ⚠ ITS OWN FAMILY, NOT AN INDEX IN `LogicData`'s.  A merged block cannot simply
         continue the register's numbering: the program's block count is often
         SYMBOLIC (`Surface[2*n] LogicData`), so there is no literal index a seam
         could take that is guaranteed not to collide with block `2*n - 1`.  It is
         also a different TYPE (`merged2`, with its own n, k and d) and lives only
         between a `merge` and its `split`. *)
    let blk_name = Printf.sprintf "LogicDataMerged%d" c.blk_next in
    c.blk_next <- c.blk_next + 1;
    let mblk =
      { mty = blk_ty
      ; mname = blk_name
      ; manc = anc; mcheck_anc = check_anc; mout = outcome; mcommuting = !commuting }
    in
    let merge_stmt = Stmt (MergeOp (tgt, Some mblk)) in
    let site =
      (* eblocks is a capacity bound. eparents gives the actual addressed
         factors; extraction deduplicates their (family, block) pairs, and the
         emitted bands have exactly that symbolic distinct-parent width. *)
      { eblk = { fam = blk_name; blk = Lit 0; log = Lit 0 }; edst = bnd; eblocks = k
      ; eanc = Some parent_anc; eparents = Some tgt }
    in
    let inner =
      seq_all
        [ merge_stmt
        ; Stmt (Extract (r, Some site))
        ; Stmt (Decode (r, Some (CSyn, bnd)))
        ; Stmt (Decode (r, Some (CRec, outcome)))
        ; Stmt (Split (Some { sblk = blk_name; yields = tgt })) ]
    in
    (* ⚠⚠ NO `request` / `release` / `free`.  Owner, 2026-09-01: *"`syscall
       release` and `free` are unnecessary, delete them completely"* — and the
       corridor `request` goes with them, for three reasons:

         · ALL QUBITS ARE VIRTUAL AND SSA.  Nothing is ever returned to a pool,
           so there is nothing for a `release` or a `free` to mean at this layer.
         · THE REGION IT NAMED WAS FABRICATED.  It printed
           `{row 0, cols 0 +5}` — a placeholder this compiler invented, not a
           corridor any floorplan granted.  A syscall carrying made-up data is
           worse than no syscall.
         · IT WAS NOT EXPLICIT.  "request" does not say WHAT is requested.
           `alloc anc[lo,hi)` does, and it is the instruction that was already
           carrying the real demand. *)
    ( seq_all [ Stmt (Alloc (APhys, anc)); Stmt (PrepPlus anc)
              ; Stmt (Alloc (APhys, check_anc)); inner ]
    , dr )

(* ── §5.  The lowered gadget table.                                    [A2] ── *)

type lowered =
  { lname : string
  ; lformals : string list
  ; lbody : prog
  ; ldrops : drops
  (* ★ THE CALLEE'S OWN BAND WIDTHS — what a call site must advance by.  Without
     these the caller cannot know how many bits the callee consumed, and two call
     sites of one gadget silently share a band. *)
  ; lsyn : idx
  ; lanc : idx
  ; llanc : idx
  ; lrec : idx
  (** ★ THE OUTCOMES THIS GADGET PRODUCES, IN ITS OWN NAMES.  A caller
      instantiates them with the call's arguments and its own record base, so a
      later read in the CALLER resolves to the band the CALLEE actually wrote.
      ⚠ INVISIBLE TO THE ARTIFACT: `lowered` is a private OCaml record; nothing
        in `qec_print` or in either Lean reader sees this field. *)
  ; lcmap : cexport list }

type lenv = lowered list

let lenv_find (e : lenv) (nm : string) : lowered option =
  List.find_opt (fun l -> String.equal l.lname nm) e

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
      if Gexpr.mentions v w then note_pitch ~v ~hi what w b;
      b
  | None ->
      refuse
        "loop `for %s < %s`: per-trip %s width `%s` varies with the binder and no          endpoint of the range is known to bound the others; the loop rule lays          trips at `base + (%s - lo)*W` and will not guess a pitch"
        v (Gexpr.pp hi) what (Gexpr.pp w) v

let rec lower_in (c : ctx) (declared : string list) (lg : lenv) (n : int) (p : ast) :
    prog * drops * int =
  match p with
  (* R1.1 *)
  | Nop -> (Skip, drops_zero, n)
  (* R1.2.  ⚠ mk_seq ABSORBS Skip, and that is not cosmetic — see qec_ast. *)
  | App (a, b) ->
      let pa, da, n1 = lower_in c declared lg n a in
      let pb, db, n2 = lower_in c declared lg n1 b in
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
  | ForRange (v, lo, hi, b) ->
      let lo' = of_gexpr lo and hi' = of_gexpr hi in
      let sub =
        { c with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0
        ; depth = c.depth + 1
        (* the binder is in scope for the body, and `idx_in_range` needs its range
           to discharge "the solved trip is inside the producer's loop" *)
        ; c_binders = (v, lo', hi') :: c.c_binders }
      in
      let pb, db, n1 = lower_in sub declared lg n b in
      let bound = slot_width ~v ~lo:lo' ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      let off = Sub (Var v, lo') in
      let rw = bound "classical-bit" sub.c_next in
      let pb = shift_syn (fold (Add (c.syn_next, Mul (off, sw)))) c.depth pb in
      let pb = shift_anc (fold (Add (c.anc_next, Mul (off, aw)))) pb in
      let pb = shift_lanc (fold (Add (c.lanc_next, Mul (off, lw)))) c.depth pb in
      let pb = shift_rec (fold (Add (c.c_next, Mul (off, rw)))) c.depth pb in
      (* ★★ AND THE EXPORTS MOVE WITH THE BANDS THEY NAME.  `shift_rec` rebases
         every band INSIDE the program; an export is held beside it, in `ctx`, and
         would otherwise still point at the body's 0-based band.  The binder and
         its range come with it, so a later reader can solve for the trip. *)
      lift_exports c sub v lo' hi' (fold (Add (c.c_next, Mul (off, rw))));
      lift_loop_anc c sub lo' hi';
      let trips = Sub (hi', lo') in
      c.syn_next <- fold (Add (c.syn_next, Mul (trips, sw)));
      c.anc_next <- fold (Add (c.anc_next, Mul (trips, aw)));
      c.lanc_next <- fold (Add (c.lanc_next, Mul (trips, lw)));
      c.c_next <- fold (Add (c.c_next, Mul (trips, rw)));
      c.blk_next <- sub.blk_next;
      (ForRange (v, lo', hi', pb), db, n1)
  (* R1.4 — headfirst differs from forRange only in how the trips are
     ASSOCIATED, not in which trips run or in what order: eventsIn builds it
     with foldr (f k ++ acc) against forRange's foldl (acc ++ f k), and those
     produce the same list.  So it lowers to the same ForRange, exactly. [A3d] *)
  | ForRangeH (v, lo, hi, b) ->
      let lo' = of_gexpr lo and hi' = of_gexpr hi in
      let sub =
        { c with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0
        ; depth = c.depth + 1
        (* the binder is in scope for the body, and `idx_in_range` needs its range
           to discharge "the solved trip is inside the producer's loop" *)
        ; c_binders = (v, lo', hi') :: c.c_binders }
      in
      let pb, db, n1 = lower_in sub declared lg n b in
      let bound = slot_width ~v ~lo:lo' ~hi:hi' in
      let sw = bound "syndrome" sub.syn_next
      and aw = bound "physical-ancilla" sub.anc_next
      and lw = bound "logical-ancilla" sub.lanc_next in
      let off = Sub (Var v, lo') in
      let rw = bound "classical-bit" sub.c_next in
      let pb = shift_syn (fold (Add (c.syn_next, Mul (off, sw)))) c.depth pb in
      let pb = shift_anc (fold (Add (c.anc_next, Mul (off, aw)))) pb in
      let pb = shift_lanc (fold (Add (c.lanc_next, Mul (off, lw)))) c.depth pb in
      let pb = shift_rec (fold (Add (c.c_next, Mul (off, rw)))) c.depth pb in
      (* ★★ AND THE EXPORTS MOVE WITH THE BANDS THEY NAME.  `shift_rec` rebases
         every band INSIDE the program; an export is held beside it, in `ctx`, and
         would otherwise still point at the body's 0-based band.  The binder and
         its range come with it, so a later reader can solve for the trip. *)
      lift_exports c sub v lo' hi' (fold (Add (c.c_next, Mul (off, rw))));
      lift_loop_anc c sub lo' hi';
      let trips = Sub (hi', lo') in
      c.syn_next <- fold (Add (c.syn_next, Mul (trips, sw)));
      c.anc_next <- fold (Add (c.anc_next, Mul (trips, aw)));
      c.lanc_next <- fold (Add (c.lanc_next, Mul (trips, lw)));
      c.c_next <- fold (Add (c.c_next, Mul (trips, rw)));
      c.blk_next <- sub.blk_next;
      (ForRange (v, lo', hi', pb), db, n1)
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
      let sub =
        { c with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0; c_next = Lit 0
        ; depth = c.depth + 1 }
      in
      let pb, db, n1 = lower_in sub declared lg (n + 1) b in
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
      let pb = shift_syn (fold (Add (c.syn_next, Mul (off, sw)))) c.depth pb in
      let pb = shift_anc (fold (Add (c.anc_next, Mul (off, aw)))) pb in
      let pb = shift_lanc (fold (Add (c.lanc_next, Mul (off, lw)))) c.depth pb in
      let pb = shift_rec (fold (Add (c.c_next, Mul (off, rw)))) c.depth pb in
      (* Preserve barriers for descending-loop writers. Their physical bands
         use a different trip counter, so this export cannot resolve a later
         read; dropping it could silently expose an older source value. *)
      lift_exports ~unsupported:"descending-loop last-writer mapping" c sub v (Lit 0) hi'
        (fold (Add (c.c_next, Mul (off, rw))));
      lift_loop_anc c sub (Lit 0) hi';
      c.syn_next <- fold (Add (c.syn_next, Mul (hi', sw)));
      c.anc_next <- fold (Add (c.anc_next, Mul (hi', aw)));
      (* ⚠⚠ THE LOGICAL-ANCILLA CURSOR DID NOT ADVANCE HERE.  The body was
         SHIFTED by `lanc_next + rv_d*lw` (above) but the cursor stayed where it
         was, so everything after a descending loop re-used the loop's encoded
         ancillas: the adder's `majChain` loop (descending) allocates
         `LogicalAncilla` per trip, and the `umaChainRev(…)` that follows it was
         handed `rv_logicalancillabase = 0` — its own blocks on top of the
         loop's.  R1.3/R1.4 advance all four cursors; this arm advanced three. *)
      c.lanc_next <- fold (Add (c.lanc_next, Mul (hi', lw)));
      c.c_next <- fold (Add (c.c_next, Mul (hi', rw)));
      c.blk_next <- sub.blk_next;
      let sx = Sub (Sub (hi', Lit 1), Var k) in
      (ForRange (k, Lit 0, hi', ForRange (v, sx, Add (sx, Lit 1), pb)), db, n1)
  (* R1.6 — `if p then x else y`, as two one-trip loops guarded by the Iverson
     bracket of `p`.  ★ ofGPred lands in {0,1}, which is what this REQUIRES: the
     guard is used as a LOOP BOUND, so a guard that ever evaluated to 2 would
     run the body twice and charge twice, with no error anywhere. *)
  | Ite (pred, x, y) ->
      let g = fold (of_gpred pred) in
      (match g with
       | Lit 0 -> lower_in c declared lg n y
       | Lit 1 -> lower_in c declared lg n x
       | _ ->
           (* Both arms read the entry bindings. Resource cursors advance
              between arms so their reserved physical bands remain distinct. *)
           let entry = { c with c_exports = c.c_exports } in
           let cx = { entry with c_exports = entry.c_exports } in
           let px, dx, n1 = lower_in cx declared lg (n + 1) x in
           let cy = { entry with syn_next = cx.syn_next; anc_next = cx.anc_next
             ; lanc_next = cx.lanc_next; c_next = cx.c_next; blk_next = cx.blk_next } in
           let py, dy, n2 = lower_in cy declared lg n1 y in
           if dx.outcome_slot > 0 || dy.outcome_slot > 0 ||
              cx.anc_unprepared > entry.anc_unprepared ||
              cy.anc_unprepared > entry.anc_unprepared then
             refuse "parameter conditional branch reads an outcome or ancilla without an entry/body producer; bindings from the other branch are unavailable";
           let exports sub =
             let count = List.length sub.c_exports - List.length entry.c_exports in
             List.filteri (fun i _ -> i < count) sub.c_exports
             |> List.map (fun e -> { e with
               eunsupported_escape = Some "parameter conditional output requires a phi" }) in
           c.c_exports <- exports cx @ exports cy @ entry.c_exports;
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
  | Call (nm, args, mp) ->
      if not (map_is_id mp) then
        refuse
          "call `%s` carries a NON-IDENTITY placement map `%s`.  A .qec address is \
           family[block][logical] — three components — and a wire map is a function \
           on a FLAT index space, so there is no flat wire space at this layer to \
           map.  Rewrite the placement as an extra formal at the .qppm layer."
          nm (map_pretty mp);
      let as_ = List.map of_gexpr args in
      (* [!!!] `uncompute` IS A LANGUAGE PRIMITIVE AND EVERY LAYER CARRIES IT.
         This lookup used to use the RAW name, so a reversed call `!rev!g` found
         nothing and fell into the refusal arm below - which then argued that a
         measurement-based program has no statement-reversal.  True, and beside the
         point: NOTHING HERE INVERTS A BODY.  A `.qec` call CITES its callee (`Call`
         is ONE node whatever the callee holds), so the direction is a property of
         the CITATION - resolved through `Qec_ast.callee_of`, emitted with the
         marker intact, and printed `uncompute g(...)`.  What the artifact then
         claims is exactly what the source said, which is the most a compiler that
         does not inline can claim. *)
      (match lenv_find lg (Qec_ast.callee_of nm) with
      | Some l ->
          (* A2e — the arity is checked HERE, before the call is built: the
             inlining encoding read arguments with `getD k (Lit 0)`, so an
             unchecked mismatch bound a missing argument to ZERO. *)
          (* ⚠ THE TWO SYNTHETIC FORMALS ARE NOT THE CALLER'S TO SUPPLY, so the
             arity check is against the DECLARED count, not the stored one.  THREE now:
     `#ab`, `#cb`, `#cr`. *)
          (* FOUR SYNTHETIC FORMALS NOW: the three bases and the REGISTER.  A gadget
             addresses only the registers its own signature declares, so the register is a
             formal like any other and the caller supplies it - `seam(i, n+i, 5*i, 48*i, P)`
             in the shipped corpus.  Without it the body's `Z[Q[a][0]]` names a register the
             unit does not declare, which is where the emitted file was refused. *)
          (* SIX SYNTHETIC FORMALS NOW: four bases and TWO registers.  The encoded
             ancilla is a register like the data one - it has a code type and it is
             declared - so a gadget that addresses `LogicalAncilla[…]` must say so in
             its own signature, and the caller passes it. *)
          (* SEVEN SYNTHETIC FORMALS NOW: the DATA base joins the three other bases
             and the two registers.  `@ shift(e)` around a call is a view on the
             data register, and dropping it compiled the callee at the wrong
             block. *)
          if List.length l.lformals - 7 <> List.length as_ then
            refuse
              "call `%s` passes %d argument(s) to a gadget declaring %d formal(s).  \
               ⚠ An unchecked arity mismatch binds a missing argument to ZERO — a \
               wire index of 0 with no error anywhere."
              nm (List.length as_) (List.length l.lformals - 7);
            (* ★★ SSA AT THE CALL SITE.  The callee's body was lowered at cursor
               ZERO and shifted by its `#ab`/`#cb` FORMALS; here the caller
               supplies its own live cursors as those arguments and then advances
               them by the callee's widths.  Two call sites therefore get
               disjoint bands, and a call inside a loop gets `base + v*W` because
               the loop rule has already made the cursors symbolic. *)
            let ab = c.anc_next and lab = c.lanc_next
            and cb = c.syn_next and cr = c.c_next in
            (* ⚠⚠ THE CALLEE'S WIDTHS ARE IN THE CALLEE'S NAMES.  `l.lsyn` is
               `n*144` for `nparH(n, …)`, and adding it to the caller's cursor
               VERBATIM left the program at `syndrome[n*144 + …]` after
               `nparH(m, …)` — `n` is nobody's parameter at the program layer.
               50_Shor declares `witness m=4, …` and no `n`; the grounded walk
               read the default `n=3` and reported `/j=0 [432,504)` overlapping
               `/nparH/i=3` — an overlap between a band that does not exist and
               one that does.  25 of 36 artifacts printed "parameter `X` has no
               witness value" for this reason and for its twin in
               `Qec_ast.totals_env`.
               ★ The callee's INDEX formals are the first `|as_|` of
               `l.lformals` (the six synthetic ones follow), bound positionally
               to this call's arguments — the same env R2's `call_env` builds for
               `pa_width`/`syn_width`.  The callee's own base formals do not
               occur in its widths (the body is lowered at cursor zero), so the
               index formals are the whole story.  `Gexpr.subst_idx` is
               simultaneous: a caller whose own formal is also `n` gets `n ↦ n`
               and stops. *)
            let cenv =
              List.mapi (fun i a -> (List.nth l.lformals i, a)) as_
            in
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
                  { esrc = inst e.esrc
                  ; esrc_reg = e.esrc_reg
                  ; emaybe_written = e.emaybe_written
                  ; eunsupported_escape = e.eunsupported_escape
                  ; ebnd =
                      (match e.ebnd with
                       | Some (v, blo, bhi) -> Some (v, inst blo, inst bhi)
                       | None -> None)
                  ; eband = inst_band e.eband
                  ; edepth = c.depth })
                l.lcmap
              @ c.c_exports;
            c.syn_next <- fold (Add (cb, inst l.lsyn));
            c.anc_next <- fold (Add (ab, inst l.lanc));
            c.lanc_next <- fold (Add (lab, inst l.llanc));
            c.c_next <- fold (Add (cr, inst l.lrec));
            (* THE REGISTER GOES LAST.  The reader rebuilds a gadget's binding order as
               `indexFormals ++ registerBases` regardless of where the declaration sits, so
               the register argument must be the last one.  `shift_syn`/`shift_anc`/`shift_rec`
               count from the end and were moved by one to match. *)
            (* ★★ THE ENCLOSING PLACEMENT TRAVELS WITH THE CALL.       [2026-09-04]
               `c.wire_off` is the accumulated `@ shift(...)` this call site sits
               under (R1.17 composes nested ones by addition).  It was READ by
               `of_factor` for the caller's own leaves and DROPPED here, so a
               gadget invoked under a shift was compiled as though there were
               none.  The callee's body names `LogicData[rv_database + k]`, so
               supplying the offset here is all the composition needs. *)
            (Call
               ( nm
               , as_
                 @ [ c.wire_off; ab; lab; cb; cr; Var c.q_band.fam; Var c.lanc_band.fam ] )
            , l.ldrops
            , n + 1)
      | None ->
          let nm = Qec_ast.callee_of nm in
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
  | Cond (cs, body) ->
      (* ⚠ RESOLVED BEFORE THE BODY IS LOWERED.  A guard names a slot an EARLIER measurement
         wrote; resolving after would let the body's own measurement rebind it. *)
      let sel, dsel = of_csite c cs in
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
      | FrameC pl ->
          let tgt = List.map (of_factor c) pl in
          (Stmt (CondFrame ([ sel ], tgt)), dsel, n)
      | _ ->
          let pb, db, n1 = lower_in c declared lg n body in
          (match pb with
          (* Case 2: the body erased entirely.  A guarded block of zero
             operations costs nothing whether the guard fires or not — EXACT,
             and nothing is counted. *)
          | Skip -> (Skip, drops_add db dsel, n1)
          (* Case 3: ★★★ THE GUARD SURVIVES, AS A BLOCK.                [2026-09-04]

             ⚠⚠⚠ IT WAS EMITTED UNCONDITIONALLY, counted as `cond_flattened`, and
               defended as "over-charges, never under-charges".  That defence is
               about COST and the artifact is read as what the machine RUNS: for
               one exponent qubit initially zero, `60_GE2021`'s `gExpAllMeasure`
               skips its correction in the source and applies `X(expWire+g)` in
               the target, so the promised cleaned exponent comes out as one.
               111 blocks in `30_MeasAdder` alone.

             ★ `QECProg.guard` now exists, so nothing needs flattening: the body
               lowers exactly as it would unguarded and the selector wraps it.
               NESTED GUARDS CONJOIN — a `when` inside a `when` appends its
               selector rather than opening a second block, which is the same
               list `CondFrame`/`CondMerge` already carry.
             ⚠ A GUARDED BLOCK STILL RESERVES ITS RESOURCES UNCONDITIONALLY
               (`totals`), because a declaration is a ceiling; only the
               INSTRUCTIONS are conditional. *)
          | Guard (inner, q) -> (Guard (sel :: inner, q), drops_add db dsel, n1)
          | q -> (Guard ([ sel ], q), drops_add db dsel, n1))) in
      (* New writes are valid inside the guard. Once it closes, reading such a
         slot would need a phi selecting the old value on the false branch. *)
      let new_exports = List.length c.c_exports - exports_before in
      c.c_exports <- List.mapi (fun i e ->
        if i < new_exports then { e with emaybe_written = true } else e) c.c_exports;
      let new_anc = List.length c.anc_env - anc_before in
      List.iteri (fun i (key, _) -> if i < new_anc then
        c.conditional_anc <- key :: c.conditional_anc) c.anc_env;
      result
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
      (* Translated so a bad index is still an error; then discarded — `Magic`
         names a band, not a wire.  Counted. *)
      let e = of_gexpr dst in
      (match sp with
      (* THE DESTINATION IS THE POINT, AND IT USED TO BE THROWN AWAY.
         Owner: *"you need actually inject it on a logical helper qubit, not
         just a random set of qubits"*.  The source says WHICH helper patch
         (`prepare |T> -> anc[0+6]`), and R1 dropped it - counting the loss as
         `magic_site_erased` while R2 then hardcoded `patch[0]` and `patch[1]`
         at every injection site in every program.

         Now: allocate the helper patch (one tile of the declared code, SSA),
         bind the source's slot to it, bring it online with `alloc`, and name it
         as the magic statement's DESTINATION.  `QECStmt.magic` has carried a
         destination band all along; nothing here needed a new grammar. *)
      (* [!] NO RELEASE HERE.  `release_ancilla` is a SYSTEM-LAYER instruction only (owner,
         2026-09-04): the `.qec` says what is allocated and what is done with it, and the VM
         layer says when the qubits stop being live.  R2 derives the release from the magic
         injection it is already lowering — it knows the port's base and its width — so
         nothing at this layer needs to state it, and `LogicalAncilla` keeps its meaning as
         a purely logical declaration. *)
      | TState ->
          let b = anc_bind c e in
          (seq_all [ Stmt (Alloc (ALogical, b)); Stmt (Magic (MTState, Lit 1, Some b)) ],
           drops_zero, n)
      | CczState ->
          let b0 = anc_bind c e in
          let _ = anc_bind c (fold (Add (e, Lit 1))) in
          let b2 = anc_bind c (fold (Add (e, Lit 2))) in
          let b = { lo = b0.lo; hi = b2.hi } in
          (seq_all [ Stmt (Alloc (ALogical, b)); Stmt (Magic (MCczState, Lit 1, Some b)) ],
           drops_zero, n)
      (* ★ NOT Magic.  |Y+> is a STABILISER state — a Clifford makes one from
         |0> and no factory is involved.  830 of the corpus's 1012 preparations
         are |Y+>; routing them to a factory would inflate the T count roughly
         fivefold.
         ⚠⚠ ITS `free` IS NOT EMITTED BY DEFAULT, DELIBERATELY.  A |Y+> must
           stay live until the gadget consuming it measures it, and the artifact
           does not say when that is.  Freeing immediately would UNDER-state
           peak tiles, which is the forbidden direction; leaving it allocated
           over-states liveness, which is the safe one. *)
      | YPlus ->
          (* Same defect one arm over: this allocated a patch and bound it to
             nothing, so `measure Z q[a] Z anc[0+7]` named a DIFFERENT patch
             than the one `prepare |Y+> -> anc[0+7]` brought online, and the two
             agreed only by accident of cursor arithmetic. *)
          let b = anc_bind c e in
          (* ★★★ AND THE STATE ITSELF SURVIVES NOW.                [2026-09-04]
             ⚠⚠⚠ THIS ARM WAS THE `alloc` ALONE, and it reported NOTHING dropped.
               An allocation says a block exists; the quarter-rotation gadget
               needs the Y EIGENSTATE, and `alloc LogicalAncilla[k,k+1)` cannot
               establish it — nor state what preparing it costs.  830 of the
               corpus's 1012 preparations take this arm.
             ★ `PrepState` is NOT `Magic`: no factory is involved, so no resource
               column charges a distilled state.  Its physical realisation is one
               seeded qubit plus `d` rounds of the DECLARED code's own checks,
               which R2 emits — a contract that is a function of the code, as it
               has to be.
             ⚠ Still no `free`: a |Y+> must stay live until the gadget consuming
               it measures it, and the artifact does not say when that is. *)
          ( seq_all [ Stmt (Alloc (ALogical, b)); Stmt (PrepState (PSYPlus, b)) ]
          , drops_zero
          , n ))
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
      let axis = List.map (of_factor c) r.paxis in
      let mg = of_gexpr r.pmagic in
      let lo = of_gexpr r.anc_lo and hi = of_gexpr r.anc_hi in
      let cl = of_gexpr r.c_lo and ch = of_gexpr r.c_hi in
      ( Stmt
          (PpmRot
             { rneg = r.pneg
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
  | FrameC pl -> (Stmt (Frame (List.map (of_factor c) pl)), drops_zero, n)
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
      let prog, dr, n' = lower_in c declared lg n body in
      c.wire_off <- saved;
      (prog, dr, n')

(* ── §7.  Lowering the gadget table, in dependency order.              [A2] ──

   ★ Gadgets are lowered ONCE, in dependency order, and a call site emits a
   `Call` node against the ALREADY-LOWERED entry.  That is what keeps §6
   structurally recursive: nothing there ever descends into a gadget body, so
   there is no fuel, no `partial` and no unrolling. ───────────────────────── *)

(* ── ★★ A SELF-RECURSIVE GADGET LOWERS, AND IS NOT UNROLLED.           [owner] ──

   `unaryQROMSegCoh(d, …)` calls `unaryQROMSegCoh(d-1, …)`; `andChain(k, …)` calls
   `andChain(k-1, …)`.  The fixpoint pass lowers a gadget only once every callee is
   lowered, so a self-caller was never lowerable and three corpus programs refused
   with "the call graph is CYCLIC".

   ⚠ THE OLD REFUSAL'S REASONING WAS ABOUT THE WRONG THING.  It said a recursive
     gadget "lowers only by unrolling to a NUMERAL fuel, past which the QEC program is
     a DIFFERENT program" - true, and irrelevant, because NOTHING HERE UNROLLS.  The
     `.qec` keeps the call: a caller cites its callee.  What was actually circular was
     only the WIDTHS - how many bands the gadget consumes - because the caller's
     cursors advance by the callee's totals and the callee is itself.

   ★ AND THAT RECURRENCE HAS A CLOSED FORM.  For a linear structural recursion,
     `W(d) = local + W(d-1)` with `W(base) = 0`, so `W(d) = d * local`: measure the
     body's OWN consumption with the self-call contributing zero, then multiply by the
     recursion depth.

   ★ THE DEPTH IS INFERRED, NOT ASSUMED.  `recursion_formal` looks for the formal
     whose self-call argument is exactly `that formal - 1`.  Finding none, the gadget
     is refused exactly as before - a recursion this cannot price is not one it
     silently mis-prices. *)
(** How many times the body calls ITSELF.  ⚠ THE ARITY OF THE RECURRENCE, and it
    was ASSUMED TO BE ONE: `unaryQROMSegCoh` calls itself TWICE, so its footprint
    is a BINARY TREE — `W(d) = local + 2*W(d-1)`, i.e. `(2^(d+1) - 1) * local` —
    and pricing it as `d * local` under-reserves by an exponential factor.  Every
    call site inside the body was then laid out against a stub of width zero, so
    the child's bands started exactly where the parent's continued. *)
let self_call_count (g : Qppm_ast.gadget) : int =
  let rec go (a : Qppm_ast.ast) : int =
    match a with
    | Qppm_ast.Call (nm, _, _) when String.equal (Qec_ast.callee_of nm) g.Qppm_ast.gname -> 1
    | Qppm_ast.App (x, y) | Qppm_ast.Ite (_, x, y) -> go x + go y
    | Qppm_ast.ForRange (_, _, _, b)
    | Qppm_ast.ForRangeH (_, _, _, b)
    | Qppm_ast.ForRangeDown (_, _, b)
    | Qppm_ast.Embed (_, b)
    | Qppm_ast.Cond (_, b) -> go b
    | _ -> 0
  in
  (try go g.Qppm_ast.gbody with _ -> 0)

let recursion_formal (g : Qppm_ast.gadget) : string option =
  let rec scan (a : Qppm_ast.ast) : string option =
    match a with
    | Qppm_ast.Call (nm, args, _) when String.equal nm g.Qppm_ast.gname ->
        (* the formal whose argument is `formal - 1` *)
        let n = min (List.length g.Qppm_ast.gparams) (List.length args) in
        let rec go i =
          if i >= n then None
          else
            let fml = List.nth g.Qppm_ast.gparams i in
            match fold (of_gexpr (List.nth args i)) with
            | Sub (Var v, Lit 1) when String.equal v fml -> Some fml
            | _ -> go (i + 1)
        in
        go 0
    | Qppm_ast.App (x, y) -> (match scan x with Some r -> Some r | None -> scan y)
    | Qppm_ast.Ite (_, x, y) -> (match scan x with Some r -> Some r | None -> scan y)
    | Qppm_ast.ForRange (_, _, _, b)
    | Qppm_ast.ForRangeH (_, _, _, b)
    | Qppm_ast.ForRangeDown (_, _, b)
    | Qppm_ast.Embed (_, b)
    | Qppm_ast.Cond (_, b) -> scan b
    | _ -> None
  in
  (try scan g.Qppm_ast.gbody with _ -> None)

let lower_pass (c : ctx) (declared : string list) (gs : Qppm_ast.gadget list) (acc : lenv) :
    lenv =
  List.fold_left
    (fun a (g : Qppm_ast.gadget) ->
      if lenv_find a g.gname <> None then a
      else
        (* ★ A FRESH CONTEXT PER GADGET, STARTING AT ZERO.  The body's bands are
           then pure offsets, and shifting them by the two synthetic formals is
           what makes the gadget reusable at more than one base. *)
        let gc =
          { c with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0
          (* ⚠ A GADGET IS ITS OWN UNIT, so its slots start empty — carrying the program's
             bindings in would let a guard resolve against a measurement in another scope. *)
          ; c_next = Lit 0; blk_next = 0; c_slots = []
          (* ★★ THE DATA REGISTER'S BASE IS A FORMAL, NOT ZERO.  Every `q[...]`
             leaf in this body resolves to `LogicData[rv_database + e]`, so the
             caller's enclosing `@ shift(...)` composes by supplying that
             argument — and every grounded walk gets the ABSOLUTE index for free,
             because the formal is bound positionally like any other.
             ⚠ A LITERAL BASE WOULD HAVE BEEN THE OLD MISTAKE (`#ab + 47`): this
               is a NAME, and the emitted text stays readable. *)
          ; wire_off = Var data_base_formal }
        in
        (* ★★★ **TWO PASSES: MEASURE THE BODY, THEN LAY IT OUT AGAINST THE SOLVED
           CHILD WIDTH.**                                          [2026-09-04]

           ⚠⚠⚠ ONE PASS AGAINST A ZERO-WIDTH STUB PUT THE CHILD ON TOP OF THE
             PARENT.  A self-call was resolved against a stub declaring `lsyn =
             lanc = llanc = lrec = 0`, so every band the body allocated AFTER a
             recursive call started where the call began — and the child, lowered
             at local zero and rebased to exactly that argument, wrote the same
             indices.  Measured on `40_Lookup` at `d=2`: the parent writes
             `syndrome[1320,1392)` and `c[63,66)` immediately after handing the
             child the bases `syndrome=1320, c=63`, and the child's first
             accesses are `syndrome[1320,1368)` and `c[63,66)`.  Scaling the
             HEADER afterwards cannot repair an address already embedded in the
             body.

           ★ THE RECURRENCE, SOLVED.  With `k` self-calls and per-level
             consumption `local`, `W(d) = local + k*W(d-1)` and `W(0) = local`, so
             `W(d) = local * (k^(d+1) - 1)/(k - 1)`, and the CHILD at `d-1` is
             worth `local * (k^d - 1)/(k - 1)`.  For `k = 1` those are
             `local*(d+1)` and `local*d`; for `k = 2`, `local*(2^(d+1) - 1)` and
             `local*(2^d - 1)` — both writable in this index language without
             division.  ⚠ `k >= 3` IS REFUSED rather than approximated: the
             closed form needs a division this language would have to fake.

           ⚠ AND THE CLOSED FORM NEEDS `local` INDEPENDENT OF `d`.  If the
             per-level consumption itself varied with the recursion formal the
             solution would be a different series, so that is CHECKED and refused
             by name — today it refuses nothing. *)
        let selfrec = recursion_formal g in
        let kself = if selfrec = None then 0 else max 1 (self_call_count g) in
        let stub (w : idx) : lowered =
          { lname = g.gname
          ; lformals =
              g.gparams
              @ [ data_base_formal; anc_base_formal; lanc_base_formal
                ; syn_base_formal; rec_base_formal; gc.q_band.fam
                ; gc.lanc_band.fam ]
          ; lbody = Skip
          ; ldrops = drops_zero
          ; lsyn = w; lanc = w; llanc = w; lrec = w
          (* a stub produces no outcome a caller could read *)
          ; lcmap = [] }
        in
        let a0 = match selfrec with None -> a | Some _ -> a @ [ stub (Lit 0) ] in
        (* PASS A — the body's OWN consumption, self-calls priced at zero. *)
        let localw =
          match selfrec with
          | None -> None
          | Some _ -> (
              let probe =
                { gc with syn_next = Lit 0; anc_next = Lit 0; lanc_next = Lit 0
                ; c_next = Lit 0; blk_next = 0; c_slots = []; c_exports = [] }
              in
              let saved = !unprepared_total in
              match lower_in probe declared a0 0 g.gbody with
              | _ -> unprepared_total := saved;
                     Some (probe.syn_next, probe.anc_next, probe.lanc_next, probe.c_next)
              | exception _ -> unprepared_total := saved; None)
        in
        (* PASS B — the same body, with the self-call worth its solved width. *)
        let a =
          match (selfrec, localw) with
          | Some v, Some (ls, la, lla, lr) ->
              let mentions_v w = Gexpr.mentions v w in
              if mentions_v ls || mentions_v la || mentions_v lla || mentions_v lr then
                refuse
                  "gadget `%s` recurses on `%s`, and its PER-LEVEL consumption depends on \
                   `%s` as well.  The closed form `local * (k^d - 1)/(k - 1)` assumes a \
                   level cost that does not vary with the depth; refusing rather than \
                   laying the recursion out against a series that is not its own."
                  g.gname v v;
              (* ⚠⚠ THE STUB DECLARES `W(d)` IN ITS **OWN** FORMAL, NOT the child's
                 width directly.  A call site instantiates it with the call's
                 argument — `d - 1` — so writing `W(d-1)` here would be applied at
                 `d - 1` again and price the child at `W(d-2)`: one level short,
                 which at k=2 is a factor of two under-reserved per level.
                 `W(d) = local * (k^(d+1) - 1)/(k - 1)`. *)
              let child =
                match kself with
                | 1 -> fold (Add (Var v, Lit 1))
                | 2 -> fold (Sub (Pow (Lit 2, Add (Var v, Lit 1)), Lit 1))
                | k ->
                    refuse
                      "gadget `%s` calls itself %d times; the footprint recurrence \
                       `W(d) = local + %d*W(d-1)` has closed form \
                       `local*(%d^d - 1)/%d`, which needs a division this index \
                       language must not fake.  Refused rather than laid out at a \
                       width that is not the child's."
                      g.gname k k k (k - 1)
              in
              let w x = fold (Mul (child, x)) in
              a @ [ { (stub (Lit 0)) with
                      lsyn = w ls; lanc = w la; llanc = w lla; lrec = w lr } ]
          | Some _, None -> a0
          | None, _ -> a
        in
        match lower_in gc declared a 0 g.gbody with
        | p, dr, _ ->
            Hashtbl.remove failed g.gname;
            (* ★★ GADGET-LOCAL INDEX SPACES.                        [owner 1,3]
               The body is NOT shifted by its base formals: inside a gadget the
               ancillas are `ancilla[0], ancilla[1], …`, the syndrome bits are
               `syndrome[0], …`, each starting at 0.

               ⚠ THE BASE STILL EXISTS — it is passed at the CALL SITE and the
                 gadget DECLARES how many of each it uses.  That pair (base at
                 the call, width in the declaration) is what the SSA checker
                 composes; baking the base into the body made every index an
                 opaque `#ab + 47` and the body unreadable and un-reusable.

               ⚠⚠ SO THE CHECKER MUST ADD THE BASE WHEN IT DESCENDS INTO A CALL.
                 Without that every gadget appears to write `syndrome[0]`. *)
            (* drop the stub before recording the real entry *)
            let a = List.filter (fun (l : lowered) -> l.lname <> g.gname) a in
            (* ★ THE SAME SERIES, ONE LEVEL UP.  `gc`'s cursors already include the
               child widths (pass B priced the self-calls at `(k^d - 1)/(k-1)`
               levels each), so the gadget's own total is exactly what the cursors
               say — the multiplier that used to be applied here would count the
               children twice.
               ⚠ `Mul (Var v, w)` WAS THE OLD RULE AND IT WAS WRONG TWICE: it
                 assumed one recursive child, and it assumed the body had been
                 laid out against a child of width zero. *)
            let scale (w : idx) = w in
            ignore scale;
            a @ [ { lname = g.gname
                  ; lformals =
                      g.gparams
                      @ [ data_base_formal; anc_base_formal; lanc_base_formal
                        ; syn_base_formal; rec_base_formal; gc.q_band.fam
                        ; gc.lanc_band.fam ]
                  ; lbody = p
                  ; ldrops = dr
                  ; lsyn = scale gc.syn_next
                  ; lanc = scale gc.anc_next
                  ; llanc = scale gc.lanc_next
                  ; lrec = scale gc.c_next
                  ; lcmap = gc.c_exports } ]
        (* ⚠ A reason recorded here may be TRANSIENT — the gadget may only be
           waiting on a callee that a later pass lowers.  It is overwritten each
           pass and removed on success, so what survives the fixpoint is the
           reason that actually stopped it. *)
        | exception Refuse1 e -> note_failure g.gname e; a
        | exception Gexpr.Refused e -> note_failure g.gname e; a)
    acc gs

(** Iterate to a fixpoint, bounded by the gadget count.  ★ An ACYCLIC call graph
    of m gadgets is fully lowered after at most m passes; anything still missing
    is a cycle. *)
let rec lower_to_fix (c : ctx) (declared : string list) (gs : Qppm_ast.gadget list)
    (fuel : int) (acc : lenv) : lenv =
  if fuel = 0 then acc
  else
    let acc' = lower_pass c declared gs acc in
    if List.length acc' = List.length acc then acc'
    else lower_to_fix c declared gs (fuel - 1) acc'

(** THE GADGET TABLE, or the first gadget that cannot be lowered — WITH ITS REAL
    ERROR.  A gadget skipped by `lower_pass` may only have been waiting on a
    callee; the real reason is recovered by re-lowering it here. *)
let lower_env_of (c : ctx) (gs : Qppm_ast.gadget list) : lenv =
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
  ; drops : drops
  ; refusals : (string * string) list     (* gadget name, reason *)
  ; pitched : string list                 (* loops laid out at a bound, not their width *)
  ; unresolved : string list }            (* guards whose producer is in another unit *)

let compile ?(fam = "LogicData") (code : Code.block) (f : qppm_file) : result =
  let wf = Code.check_wf code in
  if not wf.Code.wf_ok then
    refuse "declared CSS code is not well formed: %s" (String.concat "; " wf.Code.wf_notes);
  unprepared_total := 0;
  (* ⚠ The failure table is process-global, so a second job in the same process
     would inherit the first's stale reasons.  Cleared per compile. *)
  Hashtbl.reset failed;
  Hashtbl.reset pitched;
  Hashtbl.reset unresolved_slots;
  let c = ctx_of_code ~fam code in
  let declared = List.map (fun (g : Qppm_ast.gadget) -> g.gname) f.gadgets in
  (* Lower every gadget we can; record by name the ones we cannot. *)
  let lg = lower_to_fix c declared f.gadgets (List.length f.gadgets + 1) [] in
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
        match lower_in c declared lg 0 b with
        | p, d, _ -> (p, d)
        | exception Refuse1 e -> refuse "program body: %s" e
        | exception Gexpr.Refused e -> refuse "program body: %s" e)
  in
  let total =
    let t = List.fold_left (fun a l -> drops_add a l.ldrops) dr lg in
    { t with Qec_ast.anc_unprepared = !unprepared_total }
  in
  (* How many blocks of the declared code the program addresses.  At k = 1 that is exactly the
     logical width the header declares; the A5 addressing rule already refuses k > 1. *)
  (* How many encoded ancilla blocks the program brought online - the cursor's final
     value, exactly as every other declared total is taken from its allocator. *)
  let lanc_blocks = fold c.lanc_next in
  let prog_blocks =
    match f.prog_qubits with
    | Some e -> fold (Div (Add (of_gexpr e, Lit (code.Code.k - 1)), Lit code.Code.k))
    | None -> Lit 1
  in
  (* Same asymmetry one layer up, and the same fix: a gadget's declaration must
     include what its calls consume.  The list is accumulated as it is built, so a
     callee (which the emitter always declares before its caller) is in the table
     by the time the caller's totals are computed. *)
  let built : Qec_ast.gadget list ref = ref [] in
  let gadgets =
    List.map
      (fun l -> { Qec_ast.gname = l.lname
                (* The LAST formal is the register declaration and prints as
                   `Surface[N] Q`; the rest are plain index formals. *)
                (* The last TWO formals are typed registers - the data blocks and
                   the encoded ancillas - and each prints as `<Type>[N] <name>`. *)
                ; gformals =
                    (match List.rev l.lformals with
                     | la :: r :: rest when String.equal r fam ->
                         List.rev_map (fun v -> FIdx v) rest
                         @ [ FFam (code.Code.name, prog_blocks, r)
                           ; FFam (code.Code.name, lanc_blocks, la) ]
                     | _ -> List.map (fun v -> FIdx v) l.lformals)
                ; gbody = l.lbody
                ; gtotals =
                    { (Qec_ast.totals_env !built l.lbody) with
                      t_bits = Qec_ast.max_idx l.lsyn l.lrec; t_anc = l.lanc } }
                |> fun g -> built := !built @ [ g ]; g)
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
        (Printf.sprintf "merged%d" k, code.Code.name, k)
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
  let tot = { (Qec_ast.totals_env gadgets body) with
    t_bits = Qec_ast.max_idx c.syn_next c.c_next; t_anc = c.anc_next } in
  { file =
      { (* carried from the `.qppm`, not invented: the source declares its own parameters
           and its own legal point, and both must survive to the layer that prices them *)
        params = f.Qppm_ast.params
      ; witness =
          (match f.Qppm_ast.witness_decl with Some w -> w | None -> [])
      ; codes = [ code ]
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
          [ FFam (code.Code.name, prog_blocks, fam)
          ; FFam (code.Code.name, lanc_blocks, "LogicalAncilla") ]
      ; prog_q = (match f.prog_qubits with Some _ -> Some prog_blocks | None -> None)
      ; prog_c =
          Some
            (Qec_ast.max_idx
               (match f.prog_bits with Some e -> of_gexpr e | None -> Lit 0)
               tot.Qec_ast.t_bits)
      ; prog_anc = Some tot.Qec_ast.t_anc
      ; body
      ; ftotals = tot }
  ; drops = total
  ; refusals
  ; pitched = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) pitched [])
  ; unresolved =
      List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) unresolved_slots []) }
