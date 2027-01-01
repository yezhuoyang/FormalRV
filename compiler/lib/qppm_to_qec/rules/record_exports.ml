(* R1, the records a guard reads, and the ones a call or a loop hands to its reader. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context

(* Leaves. *)

(** The key a `.qppm` outcome slot is remembered under — its printed form, folded, so `m[0+0]` and `m[0]` are
    one slot. *)
let slot_key (s : csite) : string = Qppm_ast.creg_pretty s.creg ^ "[" ^ pp (fold (of_gexpr s.cidx)) ^ "]"

(** Remember where a measurement's outcome landed. Prepended, so the lookup finds the last writer first — see
    `ctx.c_slots`. *)
let bind_slot (c : ctx) (s : csite) (sel : Qec_ast.csel) : unit =
  c.c_slots <- (slot_key s, sel) :: c.c_slots;
  (* And the same binding in the form a cross-gadget reader can use.  Only a
     `CRec` band is exportable: `SelSeam` names bits the system layer owns and has no index a
     caller could instantiate. *)
  match sel with
  | Qec_ast.SelBits (Qec_ast.CRec, bd, d) ->
      c.c_exports <-
        {
          esrc = fold (of_gexpr s.cidx);
          esrc_reg = s.creg;
          emaybe_written = false;
          eopaque = false;
          eunsupported_escape = None;
          ebnd = None;
          eband = bd;
          edepth = d;
        }
        :: c.c_exports
  | _ -> ()

(* The guard's `.qec` selector — resolved against the measurement that wrote the slot.

    The `.qppm` index is not passed through into a `.qec` `c[...]`: that would drop the
      register and ignore where the outcome landed.  `when m[1]` would become `frame on c[1]`
      while the measurement writes `c[bits*84, bits*84+3)`, a guard reading a bit nothing
      writes (`check_bits`).

    An unbound slot is never guessed.  A slot no measurement in the same unit wrote is a
      record measured outside the unit (a caller's, or the program's input).  Printing the raw
      source index would name bits no statement writes, and so delete the correction.
      Such a read names the cell of the source record register (`SelSrc`), which
      every write of that register stores; R1 refuses it only while the register is off, and
      [compile] then turns the register on and lowers again. *)

(** **The source slots no producer in this unit accounts for.**

    `of_csite` resolves a guard against the measurement that wrote its slot — within the unit, and, through
    the export map, across a call the unit itself makes. What it cannot resolve is a read inside a callee
    whose producer is a sibling call in the caller: a gadget body is lowered once, independently of every call
    site, so the band it should name does not exist yet. Those slots keep a pass-through selector and are
    counted (`drops.outcome_slot`) — and named, because a count says how many and never which. *)
let unresolved_slots : (string, unit) Hashtbl.t = Hashtbl.create 8

(** The source record register. A register listed in [store_regs] is kept in the `.qec` itself, cell by source
    index: every measurement into it stores its outcome (`StoreSrc`), and every conditional frame or runtime
    guard that reads it reads the cell (`SelSrc`), whether or not the static lookup could name the writer's
    bits. A gadget is lowered once, on its own, so a read of a record measured outside it names the cell by
    the source index its own formals give: nothing is supplied by a caller, and no call is inlined. [compile]
    turns a register on only when a read the static lookup cannot resolve needs it ([store_wanted]), so every
    other artifact is unchanged. Which reads use the cell then depends only on the kept registers, not on how
    far the lookup gets, and the Lean layout makes the same choice (`LayoutDerive`). A parity family keeps its
    per-trip bands. *)
let store_regs : Qppm_ast.creg list ref = ref []

let store_wanted : Qppm_ast.creg list ref = ref []

(** The store a write of [dst] adds when its register is kept in the source record register. *)
let store_after (dst : csite) (sel : Qec_ast.csel) (p : prog) : prog =
  if List.mem dst.creg !store_regs then
    let index = fold (of_gexpr dst.cidx) in
    match sel with
    | SelSrc (r, i) when r = dst.creg && i = index -> p
    | _ -> Seq (p, Stmt (Qec_ast.StoreSrc (dst.creg, index, sel)))
  else p

(* Is [k] provably inside `[lo, hi)` given the binder ranges [bs] in scope?

    Conservative by construction.  `Gexpr.extremes` closes `k` over each
    enclosing binder in turn; the answer is accepted only when both endpoints
    then compare as literals or as equal residual expressions plus literal offsets.
    A zero residual is below every natural residual. These are the offset inequalities
    proved by Lean's SymbolicSelectorRange.leq_sound.
    Anything else is `false`, and the caller leaves the slot counted. *)
let idx_in_range (bs : (string * idx * idx) list) (k : idx) (lo : idx) (hi : idx) : bool =
  let rec offset = function
    | Lit n -> (Lit 0, n)
    | Add (a, Lit n) ->
        let base, k = offset a in
        (base, checked_add k n)
    | Add (Lit n, a) ->
        let base, k = offset a in
        (base, checked_add n k)
    | a -> (a, 0)
  in
  let le a b =
    let abase, ak = offset (norm (fold a)) in
    let bbase, bk = offset (norm (fold b)) in
    (abase = bbase || abase = Lit 0) && ak <= bk
  in
  let ge a b = le b a in
  match k with
  (* The common case, and the one that carries the corpus: the solved trip is an
     enclosing loop's binder, so the obligation is range containment — the reader's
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
      let avoid =
        (e.esrc :: e.eband.lo :: e.eband.hi :: lo :: hi :: incoming)
        @ List.map (fun (name, _) -> Var name) bindings
      in
      let rec fresh i =
        let name = "rv_export" ^ string_of_int i in
        if name = binder || List.exists (mentions name) avoid then fresh (i + 1) else name
      in
      let renamed = fresh 0 in
      let substitution = [ (binder, Var renamed) ] in
      {
        e with
        esrc = fold (subst_idx substitution e.esrc);
        eband = subst_band substitution e.eband;
        ebnd = Some (renamed, lo, hi);
      }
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
  if e.eopaque then true
  else
    let close bounds (v, lo, hi) =
      match bounds with
      | None -> None
      | Some (l, h) -> (
          match (Gexpr.extremes ~v ~lo ~hi l, Gexpr.extremes ~v ~lo ~hi h) with
          | Some (l', _), Some (_, h') -> Some (l', h')
          | _ -> None)
    in
    let source =
      match e.ebnd with None -> Some (e.esrc, e.esrc) | Some b -> close (Some (e.esrc, e.esrc)) b
    in
    let source = List.fold_left close source c.c_binders in
    let target = List.fold_left close (Some (read, read)) c.c_binders in
    let after a b = Nat_inequality.le (Add (b, Lit 1)) a in
    let separated = e.ebnd = None && (after e.esrc read || after read e.esrc) in
    if separated then false
    else
      match (source, target) with
      | Some (sl, sh), Some (tl, th) -> not (after sl th || after tl sh)
      | _ -> true

(** Match a read against one export. For a binder-free export this is equality of the folded source
    expressions. For an export written inside a loop the source index is affine in that binder, so the binder
    value is solved and then verified by re-substitution — an identity, not a pattern guess — and the range
    obligation is discharged separately. *)
let export_selector (c : ctx) (reg : Qppm_ast.creg) (read : idx) (e : cexport) : Qec_ast.csel option =
  let n x = norm (fold x) in
  let result =
    if reg <> e.esrc_reg || e.eopaque || Option.is_some e.eunsupported_escape then None
    else
      match e.ebnd with
      | None -> if n read = n e.esrc then Some (Qec_ast.SelBits (Qec_ast.CRec, e.eband, e.edepth)) else None
      | Some (v, lo, hi) -> (
          let at k = n (subst_idx [ (v, k) ] e.esrc) in
          let s0 = at (Lit 0) in
          match export_step v e.esrc with
          | Some st ->
              let kv = fold (Div (fold (Sub (read, s0)), Lit st)) in
              let checked candidate =
                if at candidate = n read && idx_in_range c.c_binders candidate lo hi then Some candidate
                else None
              in
              (* Prefer the arithmetic inverse. A reader's in-scope binder is also
             a candidate, useful when natural division does not normalize away.
             Both candidates must pass the same identity and range checks. *)
              let selected =
                match checked kv with
                | Some _ as found -> found
                | None -> List.find_map (fun (name, _, _) -> checked (Var name)) c.c_binders
              in
              Option.map
                (fun chosen -> Qec_ast.SelBits (Qec_ast.CRec, subst_band [ (v, chosen) ] e.eband, e.edepth))
                selected
          | _ -> None)
  in
  result

(** A read the static lookup cannot resolve reads its cell of the source record register, which holds the
    source's latest write, whichever statement made it. While the register is off, the read requests it and is
    refused; [compile] then turns it on and lowers again. *)
let source_register_read (reg : Qppm_ast.creg) (read : idx) (why : string) : Qec_ast.csel =
  if List.mem reg !store_regs then Qec_ast.SelSrc (reg, read)
  else begin
    if not (List.mem reg !store_wanted) then store_wanted := reg :: !store_wanted;
    refuse "%s; the read needs the source record register" why
  end

let match_export (c : ctx) (reg : Qppm_ast.creg) (read : idx) (e : cexport) : Qec_ast.csel option =
  let result = export_selector c reg read e in
  if reg = e.esrc_reg && result = None && export_may_alias c read e then
    Some
      (source_register_read reg read
         (Printf.sprintf
            "source outcome %s[%s] may alias a newer write (%s); selecting its latest value requires proven \
             index separation or last-writer/SSA phi resolution"
            (Qppm_ast.creg_pretty reg) (pp read)
            (match e.eunsupported_escape with
            | Some why -> (
                why ^ "; writer " ^ pp e.esrc
                ^
                match e.ebnd with
                | None -> ""
                | Some (v, lo, hi) -> " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi)
            | None -> (
                if e.ebnd = None then "source index " ^ pp e.esrc
                else
                  "trip membership or source-index inversion is unproved for writer " ^ pp e.esrc
                  ^
                  match e.ebnd with
                  | None -> ""
                  | Some (v, lo, hi) -> " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi))))
  else if Option.is_some result && e.emaybe_written then
    Some
      (source_register_read reg read
         (Printf.sprintf
            "source outcome %s[%s] may be unwritten because its latest producer is runtime-guarded; reading \
             it outside that guard requires SSA phi/old-value selection"
            (Qppm_ast.creg_pretty reg) (pp read)))
  else result

(** Carry the exports a loop body produced up into the enclosing context, with the same rebase `shift_rec`
    applied to the program and the trip binder recorded so a later reader can solve for it.

    The depth is re-tagged to the parent's. `shift_rec` moves a selector iff its recorded depth is deeper than
    the level being shifted; an export lifted out of a loop has already been rebased here, so leaving it at
    the body's depth would let the next enclosing loop shift it a second time. *)
let lift_exports ?unsupported ?last_value (c : ctx) (sub : ctx) (v : string) (lo : idx) (hi : idx)
    (base : idx) : unit =
  let fresh =
    let n = List.length sub.c_exports - List.length c.c_exports in
    if n <= 0 then [] else List.filteri (fun i _ -> i < n) sub.c_exports
  in
  let fresh = if fold (Sub (hi, lo)) = Lit 0 then [] else fresh in
  (* A nonempty loop with a fixed, unconditional source-write footprint can
     export its final iteration. Preserve an inner binder and specialize only
     the outer record offset. Requiring the whole footprint to be invariant
     prevents a varying earlier write from superseding an invariant later one
     on a different trip. Optional writers still need old-value selection. *)
  let fixed_footprint e =
    (not e.emaybe_written) && (not e.eopaque) && e.eunsupported_escape = None
    && (not (mentions v e.esrc))
    &&
    match e.ebnd with
    | None -> true
    | Some (inner, lower, upper) -> inner <> v && (not (mentions v lower)) && not (mentions v upper)
  in
  let final_iteration =
    (unsupported = None || Option.is_some last_value)
    && idx_in_range c.c_binders lo lo hi && List.for_all fixed_footprint fresh
  in
  (* Exports are grouped by body position, whereas execution orders iteration
     before body position. An earlier body write in a later trip can supersede
     this export (for example c[i] followed by c[i+1], then an escaping c[1]).
     Identical injective source expressions can only collide in the same trip;
     otherwise require disjoint ranges before preserving this summary's priority.
     Put the binder on the export as well as on the read context: the ordinary
     pointwise i <> i+1 shortcut is not separation between different trips. *)
  let range_context = { c with c_binders = (v, lo, hi) :: c.c_binders } in
  let multiple_trips = match fold (Sub (hi, lo)) with Lit n -> n > 1 | _ -> true in
  let rec order_safe = function
    | [] -> []
    | e :: older ->
        let cross_trip_alias =
          multiple_trips
          && List.exists
               (fun earlier ->
                 e.esrc_reg = earlier.esrc_reg
                 && norm (fold e.esrc) <> norm (fold earlier.esrc)
                 && export_may_alias range_context earlier.esrc { e with ebnd = Some (v, lo, hi) })
               older
        in
        let e =
          if cross_trip_alias then
            {
              e with
              eunsupported_escape =
                Some "overlapping loop exports require iteration-before-body last-writer selection";
            }
          else e
        in
        e :: order_safe older
  in
  let fresh = if final_iteration then fresh else order_safe fresh in
  c.c_exports <-
    List.map
      (fun e ->
        if final_iteration then
          {
            e with
            eband =
              subst_band
                [ (v, Option.value ~default:(fold (Sub (hi, Lit 1))) last_value) ]
                { lo = fold (Add (base, e.eband.lo)); hi = fold (Add (base, e.eband.hi)) };
            edepth = c.depth;
          }
        else
          {
            e with
            eband = { lo = fold (Add (base, e.eband.lo)); hi = fold (Add (base, e.eband.hi)) };
            eunsupported_escape =
              (match (unsupported, e.eunsupported_escape, e.ebnd) with
              | Some why, _, _ | _, Some why, _ -> Some why
              | _, _, Some _ -> Some "nested loop output has no single-trip export"
              | _, _, None ->
                  if export_step v e.esrc = None then Some "constant or non-affine source slot" else None);
            ebnd = (match e.ebnd with Some _ -> e.ebnd | None -> Some (v, lo, hi));
            edepth = c.depth;
          })
      fresh
    @ c.c_exports

let of_csite (c : ctx) (s : csite) =
  if Local_plan.uses_source_bindings () && List.mem s.creg !store_regs then
    (SelSrc (s.creg, fold (of_gexpr s.cidx)), drops_zero)
  else
    (* Both local writes and imported call writes enter c_exports in chronological
     order. Prefer this last-writer map to an older local c_slots binding. *)
    match List.find_map (fun e -> match_export c s.creg (fold (of_gexpr s.cidx)) e) c.c_exports with
    | Some sel -> (sel, drops_zero)
    | None -> (
        match List.assoc_opt (slot_key s) c.c_slots with
        | Some sel -> (sel, drops_zero)
        | None ->
            (* A read with no writer in this unit before it.  A gadget is lowered once,
             independently of its call sites, and sees only its own records: its
             caller's are not part of its interface.  Encapsulation: a callee never
             reads its caller's state, and a caller never supplies it implicitly;
             information a gadget needs must be explicit in the source.  Printing
             the raw source index `c[r, r+1)` of the gadget's own record frame would
             name bits no statement writes, and the artifact would drop the
             correction whenever the record is 1. *)
            if List.mem s.creg !store_regs then (Qec_ast.SelSrc (s.creg, fold (of_gexpr s.cidx)), drops_zero)
            else begin
              if not (List.mem s.creg !store_wanted) then store_wanted := s.creg :: !store_wanted;
              refuse "%s[%s] is read but no statement of this unit writes it before the read; %s"
                (Qppm_ast.creg_pretty s.creg)
                (pp (fold (of_gexpr s.cidx)))
                "the read needs the source record register"
            end)

(** The read of a conditional frame or runtime guard: the cell of a kept register, else the static lookup. *)
let read_record (c : ctx) (s : csite) =
  if List.mem s.creg !store_regs then (Qec_ast.SelSrc (s.creg, fold (of_gexpr s.cidx)), drops_zero)
  else of_csite c s
