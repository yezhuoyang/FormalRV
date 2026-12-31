(* R1, operands: a source Pauli factor as a logical factor, and the scope of a loop's ancillas and guards. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports

(* A source Pauli factor → a logical factor.  This is where A5's naive map is
    actually applied. *)

(** Running total of factors that named an unbound ancilla slot, across every gadget and the program body.
    Module-level for the same reason `pa_width` is: each gadget gets its own `ctx`, so a per-`ctx` field
    cannot be summed at the end. Reset by `compile`. *)
let unprepared_total : int ref = ref 0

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
          UncertainPort
            ( (match fold e with Lit _ as e -> Some e | _ -> None),
              "escaping loop/branch preparation requires last-iteration or guarded state selection" )
      | UncertainPort (None, why) -> UncertainPort (None, why)
    in
    c.anc_env <- List.map uncertain fresh @ c.anc_env
  end

(* `when !m` (S-ACCX): the selectors of the enclosing guards, and the guard under which each
   destructive readout consumed its port.  A port consumed under `when s` is still readable under
   `when !s` (the branches are exclusive), and nowhere else.  Only a guard on an SSA record band
   (`SelBits`, written once) makes a mark, and a mark is honoured only in the gadget frame that made
   it: a callee's band and a caller's band can print the same and be different records. *)

(** Resolve a source ancilla slot to the patch the compiler allocated for it, and the loop depth that
    allocation was made at. *)
let guard_stack : Qec_ast.csel list ref = ref []

let guarded_marks : (int, int * Qec_ast.csel) Hashtbl.t = Hashtbl.create 16
let next_mark = ref 0
let cur_frame = ref 0
let next_frame = ref 0
let guarded_prefix = "consumed by a destructive readout under guard #"

let guarded_id (why : string) : int option =
  let n = String.length guarded_prefix in
  if String.length why > n && String.sub why 0 n = guarded_prefix then
    int_of_string_opt (String.sub why n (String.length why - n))
  else None

(* Only an SSA record band can carry a mark: a source-register cell or a seam may be rewritten. *)
let markable (sel : Qec_ast.csel) : bool =
  match sel with Qec_ast.SelBits _ | Qec_ast.SelNot (Qec_ast.SelBits _) -> true | _ -> false

(* Lower one gadget body in a fresh frame with an empty guard stack; restore both on every exit. *)
let with_frame (f : unit -> 'a) : 'a =
  let saved_stack = !guard_stack and saved_frame = !cur_frame in
  incr next_frame;
  cur_frame := !next_frame;
  guard_stack := [];
  Fun.protect
    ~finally:(fun () ->
      guard_stack := saved_stack;
      cur_frame := saved_frame)
    f

let anc_lookup (c : ctx) (e : idx) : idx * int =
  let e = norm (fold e) in
  let disjoint x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    (* `12*k` and `k*12 + 2` are one base spelled two ways: after a common +1 shift both
       normalise to `base + n`, and equal bases with different n are different cells
       (`fold (Sub ..)` cannot cancel the two spellings). *)
    let split z = match norm (fold (Add (z, Lit 1))) with Add (b, Lit n) -> Some (b, n) | _ -> None in
    positive (fold (Sub (x, y)))
    || positive (fold (Sub (y, x)))
    || match (split x, split y) with Some (bx, nx), Some (by, ny) -> bx = by && nx <> ny | _ -> false
  in
  let rec lookup = function
    | [] ->
        refuse
          "source ancilla anc[%s] has no prepared logical port in this scope; importing a caller's \
           preparation requires an explicit port binding"
          (pp e)
    | PreparedPort (source, patch, depth) :: rest ->
        let source = norm (fold source) in
        if source = e then (patch, depth)
        else if disjoint source e then lookup rest
        else
          refuse
            "source ancilla anc[%s] may alias a newer preparation anc[%s]; selecting its latest logical port \
             requires an explicit alias/state selection"
            (pp e) (pp source)
    | UncertainPort (source, why) :: rest -> (
        match (source, guarded_id why) with
        | Some source, _ when disjoint (norm (fold source)) e -> lookup rest
        | Some source, Some id when norm (fold source) = e -> (
            match Hashtbl.find_opt guarded_marks id with
            | Some (frame, sel) when frame = !cur_frame && List.mem (negate sel) !guard_stack -> lookup rest
            | _ ->
                refuse "source ancilla anc[%s]: consumed by a destructive readout under another guard" (pp e))
        | _ -> refuse "source ancilla anc[%s]: %s" (pp e) why)
  in
  lookup c.anc_env

let of_factor (c : ctx) (f : pfactor) : lfactor =
  let e = of_gexpr f.qubit in
  (* A record-selected factor's record resolves exactly as a `when` selector does
     (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A). *)
  let lsel = match f.sel with None -> None | Some s -> Some (fst (of_csite c s)) in
  let with_sel (lf : lfactor) = { lf with lsel } in
  with_sel
  @@
  match f.reg with
  (* Not `band_resolve`.  An ancilla slot is not a flat index into a k-logical
     family; it is a name the source gave a helper patch, and the compiler's
     answer is whichever patch it allocated under that name. *)
  | Anc ->
      let patch, bound_depth = anc_lookup c e in
      { lfam = c.lanc_band.fam; patch; logical = Lit 0; lkind = f.kind; bound_depth; lsel = None }
  | Q ->
      let bm = c.q_band in
      (* the enclosing `@ shift(...)`, if any — zero outside one *)
      let e = fold (Add (c.wire_off, e)) in
      let family, blk, log =
        match c.layout with
        | None ->
            let blk, log = band_resolve bm (preg_pretty f.reg) e in
            (bm.fam, blk, log)
        | Some layout -> (
            try Code_layout.resolve ~allow_default:true layout ~binders:c.c_binders e
            with Code_layout.Invalid s -> refuse "%s" s)
      in
      { lfam = family; patch = blk; logical = log; lkind = f.kind; bound_depth = 0; lsel = None }

let is_mixed_axis (p : pfactor list) : bool =
  match p with [] -> false | f :: tl -> List.exists (fun g -> g.kind <> f.kind) tl
