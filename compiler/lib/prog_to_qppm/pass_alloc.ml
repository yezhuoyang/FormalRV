(* ────────────────────────────────────────────────────────────────────────────
   pass_alloc.ml — P6, resource allocation:  template IR -> `.qppm` AST.

   The register allocator of this compiler.  It assigns every template instance
   its ancilla sites `anc[…]` and outcome records `m[…]`, as symbolic expressions,
   and it is the only pass that creates a resource index.

   Judgement  σ ⊢ V ⇝ T ⊣ σ'  with cursor σ = ⟨a, m⟩ (next free ancilla site and
   next free record).  A block is laid out at the cursor BEFORE each barrier and at
   the end of every body — including an EMPTY block, which leaves ⟨a+0, m⟩ — so every
   barrier starts from a laid-out cursor.

     [A-Block]  ⊢ ⟨a,m⟩ ⊢ [t₁…tₙ] ⇝ inst(t₁, a+A₀, m+R₀); …; inst(tₙ, a+Aₙ₋₁, m+Rₙ₋₁)
                            ⊣ ⟨a+Aₙ, m+Rₙ⟩          Aⱼ = Σ_{i<j} anc tᵢ,  Rⱼ = Σ_{i<j} rec tᵢ
     [A-Meas]   σ ⊢ Meas q k ⇝ measure Z q[q] -> c[k] ⊣ σ
     [A-Call]   σ ⊢ Call g … ⇝ g(…) @ m ⊣ σ              the callee owns its own sites
     [A-Cond]   σ ⊢ B ⇝ T ⊣ σ'   ⊢   σ ⊢ Cond c B ⇝ when c: T ⊣ σ'
     [A-Par]    ⟨a,m+1⟩ ⊢ B ⇝ T ⊣ σ'   ⊢   ⟨a,m⟩ ⊢ CondPar … B ⇝ parity m[m] <- …; when m[m]: T ⊣ σ'
     [A-Embed]  σ ⊢ B ⇝ T ⊣ σ'   ⊢   σ ⊢ Embed o B ⇝ embed o T ⊣ σ'
     [A-Ite]    σ ⊢ X ⇝ Tx ⊣ σx    σ ⊢ Y ⇝ Ty ⊣ σy
                ⊢ σ ⊢ Ite p X Y ⇝ if p Tx Ty ⊣ σx + (σy − σ)       both arms start at σ
     [A-Loop]   v ∉ fv(lo) ∪ fv(σ)     ⟨0,0⟩ ⊢ B ⇝ _ ⊣ ⟨wa(v), wm(v)⟩
                Wa ≥ wa(v), Wm ≥ wm(v) for all v ∈ [lo,hi),  v ∉ fv(Wa, Wm)
                ⟨a + (v−lo)·Wa, m + (v−lo)·Wm⟩ ⊢ B ⇝ T ⊣ _
                ⊢ ⟨a,m⟩ ⊢ Loop v lo hi B ⇝ for v … T ⊣ ⟨a + (hi−lo)·Wa, m + (hi−lo)·Wm⟩

   Semantic contract (the allocation theorem): in every execution, distinct
     template instances receive disjoint ancilla sites and disjoint records, all
     inside [σ, σ').  It is what lets P5's per-template capsules compose: each
     capsule's junk lives on sites no later instance touches.  The only premise
     that is not syntactic is A-Loop's pitch bound, which `Prog.bound_over_e`
     produces and which a validator must check rather than trust.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Prog
open Qppm_ast
open Pass_select

type cursor = { anc : gexpr; recd : gexpr }

let origin = { anc = Lit 0; recd = Lit 0 }

(** Instantiate one template at ancilla site [site] and record base [mb]. *)
let instantiate (site : gexpr) (mb : gexpr) (t : tmpl) : ast =
  match t with
  | Phase -> Nop
  | Frame ax -> FrameP ax
  | Quarter r -> Ppmc.quarter_rot site mb r
  | QuarterX r -> Ppmc.quarter_rot_x site mb r
  | Inject r -> Ppmc.inject_t_rot site (Add (site, Lit 1)) (Add (site, Lit 2)) mb r
  | Synth r -> Ppmc.ppm_rot_synth r
  | CczTel (a, b, c) -> Ppmc.ccz_tel site mb a b c
  | CcxTel (a, b, t) -> Ppmc.ccx_tel site mb a b t
  | AutoCcx (a, b, t) -> Ppmc.auto_ccx site mb a b t
  | AndTel (a, b, t) -> Ppmc.and_tel site mb a b t

(** [A-Block]. *)
let block (c : cursor) (ts : block) : ast * cursor =
  let blocks, used, mused =
    List.fold_left
      (fun (acc, n, mn) t ->
        ( instantiate (Add (c.anc, Lit n)) (fold_e (Add (c.recd, Lit mn))) t :: acc
        , n + anc_demand t
        , mn + rec_demand t ))
      ([], 0, 0) ts
  in
  (seq_all (List.rev blocks), { anc = Add (c.anc, Lit used); recd = fold_e (Add (c.recd, Lit mused)) })

exception Refuse = Ppmc.Refuse

let refuse fmt = Printf.ksprintf (fun s -> raise (Refuse s)) fmt

(** A body: blocks are laid out lazily, at the next barrier and at the end. *)
let rec body (c : cursor) (p : tmpl_ir) : ast * cursor =
  let rec go c pending acc = function
    | [] ->
        let blk, c' = block c pending in
        (Ppmc.app_s acc blk, c')
    | Pass_ir.Leaf ts :: rest -> go c (pending @ ts) acc rest
    | it :: rest ->
        let blk, c1 = block c pending in
        let t, c2 = barrier c1 it in
        go c2 [] (Ppmc.app_s acc (Ppmc.app_s blk t)) rest
  in
  go c [] Nop p

and barrier (c : cursor) (it : block Pass_ir.item) : ast * cursor =
  match it with
  | Pass_ir.Leaf _ -> assert false
  | Pass_ir.Meas (q, k) -> (Meas (q, k), c)
  | Pass_ir.Call (nm, args, m) -> (Call (nm, args, m), c)
  | Pass_ir.Cond (s, b) ->
      let t, c' = body c b in
      (Cond (s, t), c')
  | Pass_ir.CondPar (v, n, s, p, b) ->
      let dst = Ppmc.m_at c.recd 0 in
      let t, c' = body { c with recd = fold_e (Add (c.recd, Lit 1)) } b in
      (App (ParityC (v, n, s, p, dst), Cond (dst, t)), c')
  | Pass_ir.Embed (o, b) ->
      let t, c' = body c b in
      (Embed (o, t), c')
  | Pass_ir.Ite (p, x, y) ->
      let tx, cx = body c x in
      let ty, cy = body c y in
      (* An empty arm reserves no resources: its cursor denotes the incoming
         cursor (the block's +0 is only syntax). Keep both emitted branches,
         but avoid duplicating that symbolic prefix in the next cursor. *)
      let joined = if x=[] then cy else if y=[] then cx else
        { anc = Add (cx.anc, Sub (cy.anc, c.anc))
        ; recd = fold_e (Add (cx.recd, Sub (cy.recd, c.recd))) } in
      ( Ite (p, tx, ty)
      , joined )
  | Pass_ir.Loop (k, v, lo, hi, b) -> loop c k v lo hi b

(** [A-Loop]: count one trip from the origin, bound its footprint over the binder,
    then lay trip `v` at `σ + (v − lo)·W`. *)
and loop (c : cursor) (k : Pass_ir.loop_kind) (v : string) (lo : gexpr) (hi : gexpr)
    (b : tmpl_ir) : ast * cursor =
  if mentions_e v lo then
    refuse
      "loop `%s`: lower bound `%s` refers to its own binder; resource placement would capture the caller value. Rename the loop binder before compiling."
      v (pretty lo);
  if mentions_e v c.anc || mentions_e v c.recd then
    refuse
      "loop `%s`: its binder occurs in an incoming symbolic resource base. Rename the loop binder before compiling."
      v;
  let _, foot = body origin b in
  let pitch (what : string) (w : gexpr) : gexpr =
    let w = fold_e w in
    match bound_over_e ~v ~lo ~hi w with
    | Some x -> x
    | None ->
        refuse
          "loop `for %s <= %s < %s`: the per-trip %s footprint `%s` varies with the binder and no endpoint of the range is known to dominate the others."
          (pretty lo) v (pretty hi) what (pretty w)
  in
  let wa = pitch "ancilla" foot.anc and wm = pitch "record" foot.recd in
  let off = fold_e (Sub (Var v, lo)) in
  let t, _ =
    body { anc = Add (c.anc, Mul (off, wa)); recd = fold_e (Add (c.recd, Mul (off, wm))) } b
  in
  let trips = fold_e (Sub (hi, lo)) in
  let node =
    match k with
    | Pass_ir.Asc -> ForRange (v, lo, hi, t)
    | Pass_ir.Head -> ForRangeH (v, lo, hi, t)
    | Pass_ir.Desc -> ForRangeDown (v, hi, t)
  in
  (node, { anc = Add (c.anc, Mul (trips, wa)); recd = fold_e (Add (c.recd, Mul (trips, wm))) })

let run (p : tmpl_ir) : ast = fst (body origin p)
