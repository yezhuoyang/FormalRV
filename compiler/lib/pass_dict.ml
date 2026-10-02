(* ────────────────────────────────────────────────────────────────────────────
   pass_dict.ml — P3, THE GATE DICTIONARY:  core `.prog` circuit -> rotation IR.

   Judgement  ⊢ c ⇒D R  (docs/design/PROG_TO_QPPM_PASSES.md §P3).  One rule per
   `Prog.circ` constructor; the only non-structural content is the LEAF TABLE,
   which is `Ppmc.gate_rots_sym_of` and nothing else:

     [D-Leaf]  g ∈ {X, CX, CCX, H, Rz, ctrl·Rz}  ⊢  g ⇒D [Leaf ⟨dict g, dist g⟩]
     [D-Skip]  skip ⇒D []
     [D-Seq]   a ⇒D A    b ⇒D B    ⊢   a ; b ⇒D A ⊕ B
     [D-Meas]  measure q ↦ c[k] ⇒D [Meas q k]
     [D-Cif]   b ⇒D B   ⊢   when c[k]: b ⇒D [Cond c[k] B]
     [D-Par]   b ⇒D B   ⊢   when parity … : b ⇒D [CondPar … B]
     [D-Embed] b ⇒D B   ⊢   embed o b ⇒D [Embed o B]        (b not an `@ id` call)
     [D-PlacedCall]  embed o (g(a) @ id) ⇒D [Call g a (shift o)]
     [D-For]   b ⇒D B   ⊢   for v … b ⇒D [Loop k v lo hi B]     (three kinds)
     [D-Ite]   x ⇒D X   y ⇒D Y   ⊢   if p x y ⇒D [Ite p X Y]
     [D-Call]  g(args) @ m ⇒D [Call g args m']                   (m' = PPM map)

   `⊕` fuses a trailing leaf with a leading one, which is exactly why a run is
   maximal across arbitrary `seq`/`skip` nesting.

   ★ SEMANTIC CONTRACT: exact.  Every leaf rule is the matrix identity
     `Π dict g = g` (up to global phase) already proved for the Lean twin of the
     table (`Descent/CoherentPPM.lean` `gateRotsSym`, `DictBridge`).  The distinctness
     list `dist g` is the leaf's OWN operand-distinctness precondition, carried as
     data for P4; P3 itself uses nothing from it.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Prog
open Pass_ir

(** A straight-line run: the rotations in program order, and the distinctness
    facts their own gate leaves assert (`CX a b` asserts `a ≠ b`, …). *)
type run = { rots : Qppm_ast.rot_sym list; dist : Ppmc.dwires }

type rot_ir = run prog

(** `R₁ ⊕ R₂` — concatenation that fuses a trailing run with a leading one. *)
let fuse (a : rot_ir) (b : rot_ir) : rot_ir =
  match (List.rev a, b) with
  | Leaf r1 :: ra, Leaf r2 :: rb ->
      List.rev_append ra (Leaf { rots = r1.rots @ r2.rots; dist = r1.dist @ r2.dist } :: rb)
  | _ -> a @ b

(** The leaf table.  `None` for every constructor that is not a run leaf. *)
let leaf (c : circ) : run option =
  match c with
  | CX_ _ | CCXg _ | CCCX _ | CH _ | CRz _ | CCtrl (_, CRz _) ->
      Some { rots = Ppmc.gate_rots_sym_of c; dist = Ppmc.run_distinct c }
  | _ -> None

let rec run (c : circ) : rot_ir =
  match leaf c with
  | Some r -> [ Leaf r ]
  | None -> (
      match c with
      | CSkip -> []
      | CSeq (a, b) -> fuse (run a) (run b)
      | CMeasure (q, k) -> [ Meas (q, k) ]
      | CCif (k, b) -> [ Cond (Ppmc.csite_of k, run b) ]
      | CCifPar (v, n, k, p, b) -> [ CondPar (v, n, Ppmc.csite_of k, p, run b) ]
      (* [D-PlacedCall] a placed call keeps its placement on the call: the `.prog` reader of
         the Lean side spells `g(a) @ shift(o)` as `embed o (g(a) @ id)`, the artifact as the
         call with the shift map — the printer's own rule (`Ppmc.render_body`). *)
      | CEmbed (o, CCall (nm, args, m)) when m = map_id -> [ Call (nm, args, Qppm_ast.MapShift o) ]
      | CEmbed (o, b) -> [ Embed (o, run b) ]
      | CForRange (v, lo, hi, b) -> [ Loop (Asc, v, lo, hi, run b) ]
      | CForRangeH (v, lo, hi, b) -> [ Loop (Head, v, lo, hi, run b) ]
      | CForRangeDown (v, hi, b) -> [ Loop (Desc, v, Lit 0, hi, run b) ]
      | CIte (p, x, y) -> [ Ite (p, run x, run y) ]
      | CCall (nm, args, m) -> [ Call (nm, args, Ppmc.to_map_expr m) ]
      | CCtrl _ ->
          raise (Ppmc.Refuse "a quantum control over anything but `Rz` has no PPM image")
      | CX_ _ | CCXg _ | CCCX _ | CH _ | CRz _ -> assert false)

(* ── Printing ─────────────────────────────────────────────────────────────── *)

let render_run (i : int) (r : run) : string list =
  List.map (fun x -> Pass_ir.ind i ^ Ppmc.rot_of x) r.rots
  @
  if r.dist = [] then []
  else
    [ Pass_ir.ind i ^ "-- distinct: "
      ^ String.concat ", "
          (List.map (fun (a, b) -> Prog.pretty a ^ " != " ^ Prog.pretty b) r.dist) ]

let render (p : rot_ir) : string list = Pass_ir.render render_run 2 p
