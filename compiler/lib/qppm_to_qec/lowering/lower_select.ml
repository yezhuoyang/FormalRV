(* L4 — instruction selection, QPPM core → VQEC.  docs/design/QPPM_TO_QEC_PASSES.md §3.2.

   Syntax-directed and environment-light: the environment is the selected code, the data
   family and its optional multi-code layout, the wire offset of enclosing `embed`s, and the
   enclosing loop binders (a multi-code layout resolves symbolic wires against their ranges).
   No record, port or resource cursor is consulted — those belong to L5.

     Σ ⊢ measP P → r         ⇒  Measure ⟦P⟧_Σ → r                       [S-Meas]
     Σ ⊢ prep σ → anc[e]     ⇒  Prepare σ → anc[e]                      [S-Prep]
     Σ ⊢ ppmrot(±,e,P,…)     ⇒  Rotate(±,e,⟦P⟧_Σ,…)                     [S-Rot]
     Σ ⊢ frame P             ⇒  Frame ⟦P⟧_Σ                             [S-Frame]
     Σ ⊢ when r (frame P)    ⇒  CondFrame r ⟦P⟧_Σ                       [S-CondFrame]
     Σ ⊢ when !r (frame P)   ⇒  CondFrameNot r ⟦P⟧_Σ                    [S-CondFrameNot]
     Σ ⊢ parity …            ⇒  Parity …                                [S-Parity]
     Σ[δ ↦ δ+e] ⊢ s ⇒ v     ⟹  Σ ⊢ embed e s ⇒ v                       [S-Embed]
     Σ ⊢ call g(ē) @ id      ⇒  call g(ē; δ)                            [S-Call]
     placed(Σ) = F            ⟹  ⟦q[e]⟧_Σ = (F, (δ+e ∸ LO_F)/k_F, (δ+e ∸ LO_F) mod k_F)   [S-Placed]
     frameC, gate, rot       ⇒  refused (R1.15, R1.16)                  [S-Refuse]

   and congruences for sequence, both loop forms, `if`, `when` and `when !`.  A literal `if` keeps only
   the arm R1 lowers; the other becomes `Dead`.  Refusals are recorded, never raised. *)

open Gexpr
open Qppm_ast
module V = Lower_ir

(* The key of an operand's resolution: its raw wire, the folded offset and the binders, compared by
   value, with the facts, the layout and the placement it was resolved under, compared by identity
   (each is one value for a whole unit; comparing a layout by value at each hit, its codes' check
   matrices included, cost more than resolving). *)
module Resolutions = Hashtbl.Make (struct
  type t =
    gexpr * idx * (string * idx * idx) list * (idx * idx) list * Code_layout.t * Data_footprint.placement

  let equal (q, o, b, f, l, p) (q', o', b', f', l', p') =
    f == f' && l == l' && p == p' && q = q' && o = o' && b = b'

  let hash (q, o, b, _, _, _) = Hashtbl.hash (q, o, b)
end)

type env = {
  code : Code.block;
  data : Lowering_context.band_map; (* data family, k logical qubits per block *)
  layout : Code_layout.t option;
  wire_off : idx; (* the folded offset of enclosing `embed`s *)
  zero_off : bool; (* the unfolded offset is a syntactic zero (zero_b) *)
  binders : (string * idx * idx) list (* enclosing loop binders and ranges *);
  placement : Data_footprint.placement; (* this unit's placement under a layout *)
  placements : string -> Data_footprint.placement (* each gadget's (Data_footprint) *);
  resolution_cache : (string * idx * idx) Resolutions.t;
}

let message = function Lowering_context.Refuse1 m | Gexpr.Refused m -> Some m | _ -> None

(* Run a conversion, recording a refusal instead of raising it. *)
let attempt f =
  match f () with x -> Ok x | exception e -> ( match message e with Some m -> Error m | None -> raise e)

(** The operand map ⟦·⟧_Σ on one factor. Mirrors `Operand_lowering.of_factor`'s data arm: the wire offset is
    added to the flat index before it is split into block and logical index. *)
let operand (s : env) (f : pfactor) : V.operand =
  (* Query the same unit-local memo before reconstructing and folding the
     index. Exact raw syntax and offset retain admission/overflow distinctions;
     the complete context (`Resolutions`) prevents reuse under other facts, bounds or layouts. *)
  let key =
    match (f.reg, s.layout, s.placement) with
    | Q, Some layout, (Data_footprint.Global | Data_footprint.Free | Data_footprint.Refused _) ->
        Some (f.qubit, s.wire_off, s.binders, !Code_layout.facts, layout, s.placement)
    | _ -> None
  in
  let data (family, blk, log) =
    V.Data ({ lfam = family; patch = blk; logical = log; lkind = f.kind; bound_depth = 0; lsel = None }, f.sel)
  in
  match Option.bind key (Resolutions.find_opt s.resolution_cache) with
  | Some resolved -> data resolved
  | None -> (
      match attempt (fun () -> of_gexpr f.qubit) with
      | Error m -> V.Bad m
      | Ok e -> (
          match f.reg with
          | Anc -> V.Port (e, f.kind, f.sel)
          | Q -> (
              let e = fold (Add (s.wire_off, e)) in
              let resolved =
                attempt (fun () ->
                    match s.layout with
                    | None ->
                        let blk, log = Lowering_context.band_resolve s.data (preg_pretty f.reg) e in
                        (s.data.fam, blk, log)
                    | Some layout -> (
                        try
                          match s.placement with
                          (* S-Placed: a gadget placed in one family maps every wire by that family *)
                          | Data_footprint.Placed family -> Code_layout.place family e
                          | _ -> Code_layout.resolve layout ~binders:s.binders e
                        with Code_layout.Invalid m -> raise (Lowering_context.Refuse1 m)))
              in
              match resolved with
              | Error m -> V.Unmapped (m, f.sel)
              | Ok resolved ->
                  (* Strict successes alone are reusable. The other operand paths,
             default-family mode and every refusal remain uncached. *)
                  Option.iter (fun key -> Resolutions.add s.resolution_cache key resolved) key;
                  data resolved)))

let operands s = List.map (operand s)
let refused ?(after = []) message = V.Leaf (V.Refused { message; after })

(** A syntactic zero: Lean L4's `zeroB` (SelectLayout.lean), the offsets its call rule admits for a global
    callee. Narrower than `fold e = Lit 0`: `n - n` folds to 0 and is not one. *)
let rec zero_b (e : gexpr) : bool =
  match e with
  | Lit 0 -> true
  | Add (a, b) -> zero_b a && zero_b b
  | Mul (a, b) -> zero_b a || zero_b b
  | Sub (a, _) | Div (a, _) | Mod (a, _) -> zero_b a
  | _ -> false

let placement_name = function
  | Data_footprint.Global -> "Global (absolute wires)"
  | Data_footprint.Placed f -> "placed in " ^ f.Code_layout.name
  | Data_footprint.Free -> "Free"
  | Data_footprint.Refused _ -> "refused a placement"

let frame_c =
  "FrameC has no signed angle in the OCaml source representation; it cannot be compiled as a Pauli frame"

(** The binders inside an arm of `if`: an arm runs only where its condition holds, so a condition that bounds
    a loop binder with literal bounds narrows its range there, for the layout's resolution of the arm's wires.
    `v ≠ 0` gives `v ≥ 1`, `v = 0` gives `v < 1`, and `a − (v + c) ≠ 0` with `a` a number gives `v < a − c`;
    any other condition changes nothing. *)
let narrow (binders : (string * idx * idx) list) (pred : gpred) (holds : bool) =
  let set v f =
    List.map
      (fun ((w, lo, hi) as b) ->
        if w <> v then b
        else
          match (fold lo, fold hi) with
          | Lit a, Lit h ->
              let a', h' = f a h in
              if a' < h' then (w, Lit a', Lit h') else b
          | _ -> b)
      binders
  in
  let nonzero e =
    match try Some (fold (of_gexpr e)) with Refused _ -> None with
    | Some (Var v) -> set v (fun a h -> (max a 1, h))
    | Some (Sub (Lit m, Add (Var v, Lit c))) | Some (Sub (Lit m, Add (Lit c, Var v))) ->
        set v (fun a h -> (a, min h (m - c)))
    | Some (Sub (Lit m, Var v)) -> set v (fun a h -> (a, min h m))
    | _ -> binders
  in
  let zero e =
    match try Some (fold (of_gexpr e)) with Refused _ -> None with
    | Some (Var v) -> set v (fun a h -> (a, min h 1))
    | _ -> binders
  in
  match (pred, holds) with
  | PNonzero e, true | PIsZero e, false -> nonzero e
  | PIsZero e, true | PNonzero e, false -> zero e
  | PTestBit _, _ -> binders

let rec select (s : env) (p : ast) : V.prog =
  match p with
  | Nop -> V.Skip
  | App (a, b) -> V.Seq (select s a, select s b)
  | ForRange (v, lo, hi, b) -> (
      match attempt (fun () -> (of_gexpr lo, of_gexpr hi)) with
      | Error m -> V.Stop m
      | Ok (lo', hi') -> V.For (v, lo', hi', select { s with binders = (v, lo', hi') :: s.binders } b, b))
  | ForRangeDown (v, hi, b) -> (
      match attempt (fun () -> of_gexpr hi) with
      | Error m -> V.Stop m
      | Ok hi' -> V.ForDown (v, hi', select { s with binders = (v, Lit 0, hi') :: s.binders } b, b))
  | Ite (pred, x, y) -> (
      match attempt (fun () -> fold (of_gpred pred)) with
      | Error m -> V.Stop m
      | Ok (Lit 0 as g) -> V.If (g, V.Dead, select s y)
      | Ok (Lit 1 as g) -> V.If (g, select s x, V.Dead)
      | Ok g ->
          V.If
            ( g,
              select { s with binders = narrow s.binders pred true } x,
              select { s with binders = narrow s.binders pred false } y ))
  | Cond (site, FrameP pl) -> V.Leaf (V.CondFrame (site, operands s pl)) (* S-CondFrame *)
  | Cond (site, body) -> V.When (site, select s body)
  | CondNot (site, FrameP pl) -> V.Leaf (V.CondFrameNot (site, operands s pl)) (* S-CondFrameNot *)
  | CondNot (site, body) -> V.WhenNot (site, select s body)
  | Embed (off, body) -> (
      (* S-Embed *)
      match attempt (fun () -> of_gexpr off) with
      | Error m -> V.Stop m
      | Ok e ->
          select { s with wire_off = fold (Add (s.wire_off, e)); zero_off = s.zero_off && zero_b off } body)
  | Call (nm, args, MapId) -> (
      (* S-Call *)
      let shifted = s.layout <> None && fold s.wire_off <> Lit 0 in
      (* Under a layout a shifted call is admitted only into a gadget placed in one family
         (or one that touches no data wire); Data_footprint decided it for every site. *)
      let admitted =
        (not shifted)
        ||
        match s.placements nm with
        | Data_footprint.Placed _ | Data_footprint.Free -> true
        | Data_footprint.Global | Data_footprint.Refused _ -> false
      in
      let free_caller =
        s.layout <> None && match s.placement with Data_footprint.Free -> true | _ -> false
      in
      let callee_free = match s.placements nm with Data_footprint.Free -> true | _ -> false in
      let callee_global = match s.placements nm with Data_footprint.Global -> true | _ -> false in
      if admitted && free_caller && not callee_free then
        (* L4 `callAdm`: a Free unit (no data wire) calls only Free gadgets *)
        V.Stop
          (Printf.sprintf
             "layout: a gadget with no data wire (Free) may call only gadgets with no data wire, but `%s` is \
              %s"
             nm
             (placement_name (s.placements nm)))
      else if admitted && s.layout <> None && (not shifted) && callee_global && not s.zero_off then
        (* L4 `callAdm`: an unshifted call to a Global gadget needs an offset Lean's `zeroB` sees *)
        V.Stop
          (Printf.sprintf
             "layout: the call to the Global gadget `%s` has an offset that folds to 0 but is not a \
              syntactic zero (L4's zeroB); write `@ id()` or `@ shift(0)`"
             nm)
      else if not admitted then
        V.Stop
          (match s.placements nm with
          | Data_footprint.Refused m -> m
          | _ -> "mapped gadget calls require the fixed global wire layout; shifted calls need specialization")
      else
        match attempt (fun () -> List.map of_gexpr args) with
        | Error m -> V.Stop m
        | Ok actuals -> V.Call (nm, actuals, s.wire_off))
  | MeasP (pl, dst) -> (
      (* S-Meas *)
      match attempt (fun () -> Measurement_lowering.check_pauli_factors "measurement" pl) with
      | Error m -> refused m
      | Ok commuting ->
          V.Leaf
            (V.Measure { operands = operands s pl; dst; commuting; mixed = Operand_lowering.is_mixed_axis pl })
      )
  | PrepMagic (species, dst) -> (
      (* S-Prep *)
      match attempt (fun () -> of_gexpr dst) with
      | Error m -> refused m
      | Ok slot -> V.Leaf (V.Prepare { species; slot }))
  | PpmRot r -> (
      (* S-Rot *)
      match attempt (fun () -> Measurement_lowering.check_pauli_factors "rotation" r.paxis) with
      | Error m -> refused m
      | Ok commuting -> (
          let axis = operands s r.paxis in
          let scalars =
            attempt (fun () ->
                let magic = of_gexpr r.pmagic in
                let anc_lo = of_gexpr r.anc_lo and anc_hi = of_gexpr r.anc_hi in
                let c_lo = of_gexpr r.c_lo and c_hi = of_gexpr r.c_hi in
                (match Qec_rotation_resources.bands { lo = anc_lo; hi = anc_hi } { lo = c_lo; hi = c_hi } with
                | Ok () -> ()
                | Error m -> raise (Lowering_context.Refuse1 m));
                (magic, anc_lo, anc_hi, c_lo, c_hi, of_gexpr r.pexp))
          in
          match scalars with
          | Error m -> refused ~after:axis m
          | Ok (magic, anc_lo, anc_hi, c_lo, c_hi, exp) ->
              V.Leaf (V.Rotate { neg = r.pneg; axis; commuting; exp; magic; anc_lo; anc_hi; c_lo; c_hi })))
  | FrameP pl -> V.Leaf (V.Frame (operands s pl)) (* S-Frame *)
  | ParityC (binder, count, src, mask, dst) ->
      (* S-Parity *)
      V.Leaf (V.Parity { binder; count; src; mask; dst })
  | FrameC _ -> refused frame_c (* S-Refuse *)
  | Gate _ ->
      refused
        "`gate` has no .qec image.  X/CX/CCX are CIRCUIT leaves that have not been compiled to Pauli-product \
         form; a CCX is not free — it costs magic — so lowering one to Skip would be a magic state nobody \
         paid for.  Compile it with gateToPPM at the leaf."
  | Rot _ ->
      refused
        "`rot` has no .qec image: a rotation at symbolic depth pi/2^e has no fixed Clifford+T decomposition, \
         and depth <= 2 is Clifford while depth >= 3 is not — a distinction no symbolic exponent settles.  A \
         rotation whose angle really is a parameter is `ppmrot`, which R1.13 DOES lower."
  | Meas _ | ForRangeH _ | Call (_, _, MapShift _) ->
      invalid_arg "Lower_select.select: input is not desugared (L3 must run first)"
