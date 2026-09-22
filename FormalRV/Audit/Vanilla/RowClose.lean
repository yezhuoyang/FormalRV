/-
  **THE `shor` ROW, CLOSED — GOAL 2 WIRED TO THE REAL LOOP (route A, via `ControlLift`).**

  `ProgramRow.lean` §12h left the row on exactly ONE hypothesis, `ShorWorkClean` (GOAL 2).  This
  file discharges it and ships `shor_correct`.

  ## THE ONE PIECE THAT WAS MISSING, AND WHY IT WAS NOT OBVIOUS
  `ControlLift.outerRelabel_control?` consumes `Relabels C g` (a VECTOR-level predicate) and
  `Com.LeafWT C` — **not** `OuterRelabel`, which §6 of that file proves is too weak (a control
  turns a global phase into a relative one).  `SlEmbedClosure` ships the `.embed`-closed transport
  at `OuterRelabel` strength and at `c_equiv` strength, and NEITHER feeds `Relabels`: `c_equiv` is
  a CHANNEL equivalence, so it says nothing about the term `Com.control?` is handed.

  ★ §1 closes that gap: on the `slEmbed` fragment the lowering is not merely `c_equiv` to a single
  `Com.embedU` — it **IS** `gateCom dim (gateShift off g)`, syntactically.  `Circ.toBaseCom`'s four
  leaf arms and `BasisRail.gateCom`'s four are the same arms (`Gate.toUCom_CCX` is `rfl`), and the
  three loop arms fold the same way.  With that, `relabels_gateCom` / `leafWT_gateCom` fill
  `outerRelabel_control?`'s two remaining slots FOR FREE, exactly as the task predicted.

  ⚠ `outerRelabel_control?_gate` is NOT used and could not be: it routes through `Gate.ctrlBy`,
  whose `.CCX` arm is `none`, and `modmult_MCP_gate` is 722 gates full of Toffolis.

  ## §2 IS THE OTHER HALF NOBODY HAD WRITTEN
  `Circ.toBaseCom`'s general `.ctrl` arm returns `none` when `Com.control?` refuses, so without a
  proof that the compile SUCCEEDS every `∀ C, lowering = some C → …` in this lane is satisfiable
  only vacuously.  `control?_gateCom_gateShift` proves it: every wire of `gateShift m G` is `≥ m`
  and the trip control is `j < m`.  ⚠ the bound is load-bearing —
  `control?_gateCom_gateShift_needs_the_bound` exhibits the refusal one wire over.

  ## THE CHAIN
      §1 gateCom lowering  ─┐
      §2 control? succeeds ─┼→ §5 per-trip `OuterRelabel`  →  §6 `outerRelabel_modexpLoop`
      ControlLift §4       ─┘        (= (R2_Residual))
      §6 + Modexp.shor_hR2 + §7 tail `KZ`  →  §8 `ShorWorkClean`  →  §9 `shor_correct`

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Vanilla.ProgramRow
import FormalRV.Audit.Vanilla.ModexpInduction
import FormalRV.Audit.Vanilla.SlEmbedClosure
import FormalRV.Audit.Vanilla.ControlLift
-- ★ `recLoop` / `recCell` — the record-band measurement calculus.  `measurePhase`'s lowering IS
--   `recLoop` (see `mpLoop_is_recLoop`), so Grover's read-off lemmas apply verbatim and none of
--   them is re-derived here.
import FormalRV.Examples.Grover.Read
open FormalRV.QParamSpec.BasisAncillaFreshness
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpec.CorpusShorRow.WireA

/-! ## §0 THE BLOCK THIS FILE CLOSES, BOUND HERE

⚠ `scripts/survey_basis_rows.py` only scans lean files that THEMSELVES bind a `Corpus/` `.prog`
(`_CORPUS_LEAN_BYDIR` / `_lean_binding_a_corpus_prog`). This file inherits `shShorReq` through an
import, so without the line below its `shor_correct` is invisible to the ledger — the row would be
proved and uncounted, which is the mirror image of the false greens this corpus keeps producing.
★ The `rfl` pin is the point: it proves the locally bound `Req` IS the one `Audit/Vanilla/Proof.lean`
binds, so the binding is documentation, not a second source of truth. -/

qparmspec_def shShorReqRow from "FormalRV/Audit/Vanilla/50_Shor.prog" for "shor"

theorem shShorReqRow_is_the_corpus_req :
    shShorReqRow = FormalRV.QParamSpec.CorpusShor.shShorReq := rfl


open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (embed_toBaseCom)
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParam (elabAt)
open FormalRV.BQAlgo

/-! # §1  THE FRAGMENT LOWERS TO A `gateCom`, NOT MERELY `c_equiv` TO ONE -/

theorem foldl_gateCom_shift (dim off : Nat) (gt : Nat → Gate) :
    ∀ (l : List Nat) (sG : Gate),
      l.foldl (fun a k => Com.useq a (gateCom dim (gateShift off (gt k))))
          (gateCom dim (gateShift off sG))
        = gateCom dim (gateShift off (l.foldl (fun a k => Gate.seq a (gt k)) sG)) := by
  intro l
  induction l with
  | nil => intro sG; rfl
  | cons x xs ih => intro sG; exact ih (Gate.seq sG (gt x))

theorem foldr_gateCom_shift (dim off : Nat) (gt : Nat → Gate) :
    ∀ (l : List Nat) (sG : Gate),
      l.foldr (fun k a => Com.useq (gateCom dim (gateShift off (gt k))) a)
          (gateCom dim (gateShift off sG))
        = gateCom dim (gateShift off (l.foldr (fun k a => Gate.seq (gt k) a) sG)) := by
  intro l
  induction l with
  | nil => intro sG; rfl
  | cons x xs ih => intro sG; rw [List.foldr_cons, List.foldr_cons, ih sG]; rfl

/-- ★★★★★★ **THE `.embed`-CLOSED FRAGMENT LOWERS TO THE `gateCom` OF ITS OWN `Gate`.**
    Strictly stronger than `SlEmbed.slEmbed_toBaseCom_c_equiv`, which only gives `c_equiv` to a
    single `Com.embedU`. -/
theorem slEmbed_toBaseCom_gateCom (dim : Nat) (aenv : ArrEnv) :
    ∀ (c : Circ), slEmbed c = true → ∀ (env : VarEnv) (off : Nat) (g : Gate),
      c.toGate? env aenv = some g →
      c.toBaseCom aenv dim env off = some (gateCom dim (gateShift off g)) := by
  intro c
  induction c with
  | skip =>
      intro _ env off g hg
      have hgI : g = Gate.I := (Option.some.inj hg).symm
      subst hgI; rfl
  | X q =>
      intro _ env off g hg
      have hh : g = Gate.X (q.eval env aenv) := (Option.some.inj hg).symm
      subst hh; rfl
  | CX a b =>
      intro _ env off g hg
      have hh : g = Gate.CX (a.eval env aenv) (b.eval env aenv) := (Option.some.inj hg).symm
      subst hh; rfl
  | CCX a b c =>
      intro _ env off g hg
      have hh : g = Gate.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv) :=
        (Option.some.inj hg).symm
      subst hh; rfl
  | seq a b iha ihb =>
      intro hfrag env off g hg
      have hfa : slEmbed a = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.1
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.2
      obtain ⟨ga, gb, hga, hgb, hgsplit⟩ := toGate_seq_split env aenv a b g hg
      subst hgsplit
      exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off a b
        _ _ (iha hfa env off ga hga) (ihb hfb env off gb hgb)
  | ite p a b iha ihb =>
      intro hfrag env off g hg
      have hfa : slEmbed a = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.1
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed, Bool.and_eq_true] at this; exact this.2
      have hlow : (Circ.ite p a b).toBaseCom aenv dim env off
          = (if p.eval env aenv then a.toBaseCom aenv dim env off
             else b.toBaseCom aenv dim env off) := rfl
      have hgi : (if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv)
          = some g := hg
      rw [hlow]
      by_cases hp : p.eval env aenv
      · rw [if_pos hp]; rw [if_pos hp] at hgi; exact iha hfa env off g hgi
      · rw [if_neg hp]; rw [if_neg hp] at hgi; exact ihb hfb env off g hgi
  | forRange v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some (gateCom dim (gateShift off
              ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k)))) :=
        fun k => ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl dim aenv env off
        v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans (toGate_forRange_foldl env aenv v lo hi b _ hbodyG))
      subst hgg
      exact congrArg some
        (foldl_gateCom_shift dim off _ (List.range (hi.eval env aenv - lo.eval env aenv)) Gate.I)
  | forRangeH v lo hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, lo.eval env aenv + k) :: env)
        rw [hgk]; rfl
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off
          = some (gateCom dim (gateShift off
              ((b.toGate? ((v, lo.eval env aenv + k) :: env) aenv).get (hsG k)))) :=
        fun k => ih hfb ((v, lo.eval env aenv + k) :: env) off _ (hbodyG k)
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeH_foldr dim aenv env off
        v lo hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans
        (toGate_forRangeH_foldr env aenv v lo hi b _ hbodyG))
      subst hgg
      exact congrArg some
        (foldr_gateCom_shift dim off _ (List.range (hi.eval env aenv - lo.eval env aenv)) Gate.I)
  | forRangeDown v hi b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      have hsG : ∀ k, (b.toGate? ((v, k) :: env) aenv).isSome = true := by
        intro k
        obtain ⟨gk, hgk⟩ := slEmbed_translates aenv b hfb ((v, k) :: env)
        rw [hgk]; rfl
      have hbodyG := fun k => (Option.some_get (hsG k)).symm
      have hbodyC : ∀ k, b.toBaseCom aenv dim ((v, k) :: env) off
          = some (gateCom dim (gateShift off
              ((b.toGate? ((v, k) :: env) aenv).get (hsG k)))) :=
        fun k => ih hfb ((v, k) :: env) off _ (hbodyG k)
      rw [FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRangeDown_foldl dim aenv env
        off v hi b _ hbodyC]
      have hgg := Option.some.inj (hg.symm.trans
        (toGate_forRangeDown_foldl env aenv v hi b _ hbodyG))
      subst hgg
      exact congrArg some
        (foldl_gateCom_shift dim off _ ((List.range (hi.eval env aenv)).reverse) Gate.I)
  | embed o b ih =>
      intro hfrag env off g hg
      have hfb : slEmbed b = true := by
        have := hfrag; simp only [slEmbed] at this; exact this
      obtain ⟨gb, hgb, hgeq⟩ := toGate_embed_split env aenv o b g hg
      subst hgeq
      rw [embed_toBaseCom, gateShift_add]
      exact ih hfb env (off + o.eval env aenv) gb hgb
  | H _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | Rz _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | measure _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | cif _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | prim _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | call _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])
  | ctrl _ _ _ => intro hfrag; exact absurd hfrag (by simp [slEmbed])

/-! # §2  `Com.control?` SUCCEEDS ON A `gateCom` WHOSE WIRES ALL SIT ABOVE THE CONTROL

⚠ This is what makes the loop's lowering a THEOREM rather than a hypothesis: `Circ.toBaseCom`'s
general `.ctrl` arm returns `none` whenever `Com.control?` refuses, so without this the row's
`hC2` could be satisfiable only vacuously. -/

/-- the compiled control of a `Gate` tree, arm for arm — `Com.control?`'s own output, named. -/
noncomputable def ctrlGateCom (dim c : Nat) : Gate → BaseCom dim
  | .I         => Com.cskip
  | .X q       => Com.embedU (BaseUCom.control c (BaseUCom.X q))
  | .CX a b    => Com.embedU (BaseUCom.control c (BaseUCom.CNOT a b))
  | .CCX a b t => Com.embedU (BaseUCom.control c (BaseUCom.CCX a b t))
  | .seq g h   => Com.useq (ctrlGateCom dim c g) (ctrlGateCom dim c h)

/-- ★★★★★ **THE COMPILE SUCCEEDS.**  Every wire of `gateShift m G` is `≥ m`, and the control
    is `< m`, so no `embedU` leaf's guard `c ∉ u.support` can fire. -/
theorem control?_gateCom_gateShift (dim m c : Nat) (hc : c < m) :
    ∀ (G : Gate),
      Com.control? c (gateCom dim (gateShift m G))
        = some (ctrlGateCom dim c (gateShift m G)) := by
  intro G
  induction G with
  | I => rfl
  | X q =>
      refine Com.control?_embedU_of_not_mem c (BaseUCom.X (m + q)) ?_
      simp only [BaseUCom.X, UCom.support_app1, List.mem_singleton]
      omega
  | CX a b =>
      refine Com.control?_embedU_of_not_mem c (BaseUCom.CNOT (m + a) (m + b)) ?_
      simp only [BaseUCom.CNOT, UCom.support_app2, List.mem_cons, List.not_mem_nil, or_false]
      omega
  | CCX a b t =>
      refine Com.control?_embedU_of_not_mem c (BaseUCom.CCX (m + a) (m + b) (m + t)) ?_
      intro hmem
      rcases FormalRV.Framework.mem_support_CCX (m + a) (m + b) (m + t) c hmem with h | h | h <;>
        omega
  | seq g h ihg ihh => exact Com.control?_useq c ihg ihh

/-! # §3  THE LOOP'S BODY, PINNED -/

open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning (specTriple)
open FormalRV.QParamSpec.BasisAncillaFreshness (KZ PZ kz_seq lower_seq_inv)
open FormalRV.QParam.Ex1 (hBandCom bandAssign)
open FormalRV.QParamSpec.CorpusShorRow
  (shModLoop shorEnv shProgC shProgTerm shProgC_eq ShorWorkClean shor_row_one_goal
   kz_qftInv_call kz_measurePhase_call sh_rowC_at_the_smallest_legal_setting
   sh_loop_lowers_at_the_smallest_legal_setting)
open FormalRV.QParamSpec.CorpusShorRow.Modexp
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (OuterRelabel)

/-- the `for 0 ≤ j < m` body of `shModLoop`, named. -/
def shModCell : Circ :=
  Circ.ctrl (GExpr.var "j")
    (Circ.embed (GExpr.var "m")
      (Circ.call "modMulMCP"
        [GExpr.var "bits", GExpr.var "N",
          ((GExpr.var "a").pow ((GExpr.lit 2).pow
            (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N"),
          ((GExpr.var "ainv").pow ((GExpr.lit 2).pow
            (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N")]
        (MapExpr.gen (GExpr.var "#i"))))

theorem shModLoop_eq :
    shModLoop = Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") shModCell := rfl

/-- the cell's own environment: the loop binder pushed onto the program's parameters. -/
def envJ (m bits N aa ainv rec k : Nat) : VarEnv :=
  ("j", 0 + k) :: shorEnv m bits N aa ainv rec

theorem envJ_m (m bits N aa ainv rec k : Nat) :
    (GExpr.var "m").eval (envJ m bits N aa ainv rec k) [] = m := rfl

theorem envJ_bits (m bits N aa ainv rec k : Nat) :
    (GExpr.var "bits").eval (envJ m bits N aa ainv rec k) [] = bits := rfl

theorem envJ_j (m bits N aa ainv rec k : Nat) :
    (GExpr.var "j").eval (envJ m bits N aa ainv rec k) [] = k := Nat.zero_add k

theorem envJ_cst (m bits N aa ainv rec k : Nat) :
    (((GExpr.var "a").pow ((GExpr.lit 2).pow
        (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N")).eval
        (envJ m bits N aa ainv rec k) []
      = mcpCst m N aa k := by
  show aa ^ 2 ^ (m - 1 - (0 + k)) % N = _
  rw [Nat.zero_add]
  rfl

theorem envJ_cstinv (m bits N aa ainv rec k : Nat) :
    (((GExpr.var "ainv").pow ((GExpr.lit 2).pow
        (((GExpr.var "m").sub (GExpr.lit 1)).sub (GExpr.var "j")))).mod (GExpr.var "N")).eval
        (envJ m bits N aa ainv rec k) []
      = mcpCst m N ainv k := by
  show ainv ^ 2 ^ (m - 1 - (0 + k)) % N = _
  rw [Nat.zero_add]
  rfl

/-! # §4  THE CELL'S ELABORATION AND ITS LOWERING -/

/-- the ground cell, at trip `k`: `ctrl k (embed m (modMulMCP(bits, N, cst_k, cstinv_k) @ id()))`.
    ⚠ the fuel arithmetic is FORCED — `elabAt` spends one unit at the `forRange`, one at the
    `ctrl` and one at the `embed`, so the call sits at `F + 27`, which is the fuel every
    `Gate`-arrow lemma in `Audit/Vanilla/Proof.lean` is stated at. -/
theorem elab_shModCell (m bits N aa ainv rec F k : Nat) :
    elabAt shGadgets [] (F + 29) (envJ m bits N aa ainv rec k) shModCell
      = Circ.ctrl (GExpr.lit k) (Circ.embed (GExpr.lit m)
          (elabAt shGadgets [] (F + 27) (envJ m bits N aa ainv rec k)
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N,
               GExpr.lit (mcpCst m N aa k), GExpr.lit (mcpCst m N ainv k)] MapExpr.idM))) := by
  show elabAt shGadgets [] (F + 28 + 1) (envJ m bits N aa ainv rec k)
      (Circ.ctrl (GExpr.var "j") _) = _
  rw [FormalRV.QParam.elab_ctrl, envJ_j]
  show Circ.ctrl (GExpr.lit k) (elabAt shGadgets [] (F + 27 + 1) (envJ m bits N aa ainv rec k)
      (Circ.embed (GExpr.var "m") _)) = _
  rw [FormalRV.QParam.elab_embed, envJ_m,
      FormalRV.QParamSpec.CorpusShorRow.mcp_call_lits (envJ m bits N aa ainv rec k) F,
      envJ_bits, envJ_cst, envJ_cstinv]
  rfl

/-- ★★★ the `@ shift(m)`-placed `modMulMCP` call lowers to the `gateCom` of the SHIFTED gate.
    This is §1 landed on the corpus's own body. -/
theorem cell_body_lowers (dim m bits N a ainv F : Nat) (env venv : VarEnv) :
    (Circ.embed (GExpr.lit m)
      (elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM))).toBaseCom [] dim venv 0
      = some (gateCom dim (gateShift m (modmult_MCP_gate bits N a ainv))) := by
  have hg : (Circ.embed (GExpr.lit m)
      (elabAt shGadgets [] (F + 27) env
        (Circ.call "modMulMCP" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM))).toGate? venv []
      = some (gateShift m (modmult_MCP_gate bits N a ainv)) :=
    toGate?_embed venv [] (GExpr.lit m) _ _ (modMulMCP_toGate bits N a ainv F env venv)
  have h := slEmbed_toBaseCom_gateCom dim [] _
    (slEmbed_embed (GExpr.lit m) _ (slEmbed_accepts_modMulMCP bits N a ainv F env)) venv 0 _ hg
  rwa [gateShift_add, Nat.zero_add] at h

/-! # §5  THE COMPILED TRIP CELL, AND ITS `OuterRelabel` -/

/-- the compiled trip cell — `Com.control?`'s own output on the trip's `gateCom`. -/
noncomputable def shCell (dim m bits N aa ainv : Nat) (k : Nat) : BaseCom dim :=
  ctrlGateCom dim k
    (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k)))

/-- ★★★★★ **THE CELL LOWERS** — `Circ.toBaseCom`'s general `.ctrl` arm does NOT refuse here.
    ⚠ the bound `k < m` is load-bearing: at `k ≥ m` the control wire can land inside the body's
    own footprint and `Com.control?` answers `none`. -/
theorem cell_lowers (dim m bits N aa ainv rec F k : Nat) (hk : k < m) (venv : VarEnv) :
    (elabAt shGadgets [] (F + 29) (envJ m bits N aa ainv rec k) shModCell).toBaseCom
        [] dim venv 0
      = some (shCell dim m bits N aa ainv k) := by
  rw [elab_shModCell]
  show (match (Circ.embed (GExpr.lit m)
          (elabAt shGadgets [] (F + 27) (envJ m bits N aa ainv rec k)
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N,
               GExpr.lit (mcpCst m N aa k), GExpr.lit (mcpCst m N ainv k)]
              MapExpr.idM))).toBaseCom [] dim venv 0 with
        | some bc => Com.control? (0 + (GExpr.lit k).eval venv []) bc
        | none => none) = _
  rw [cell_body_lowers dim m bits N (mcpCst m N aa k) (mcpCst m N ainv k) F
        (envJ m bits N aa ainv rec k) venv]
  show Com.control? (0 + k) _ = _
  rw [Nat.zero_add]
  exact control?_gateCom_gateShift dim m k hk _

/-- the shifted trip gate is well typed at the row's own width.  ⚠ the width used is the CORPUS
    block width `4·bits+3`, not `modmult_total_dim bits = 4·bits+11`: the wider one would need
    `m + 4·bits + 11 ≤ dim`, which the row's `requires` does NOT give at every `m`. -/
theorem mcp_shift_wt (dim m bits N a ainv : Nat) (hb1 : 1 ≤ bits)
    (hdim : m + (4 * bits + 3) ≤ dim) :
    Gate.WellTyped dim (gateShift m (modmult_MCP_gate bits N a ainv)) := by
  rw [gateShift_eq_shift]
  refine FormalRV.QParamSpec.BasisRail.gate_wellTyped_mono
    (dim := m + (4 * bits + 3)) ?_ hdim
  exact Gate.shift_wellTyped
    (modmult_MCP_gate_wellTyped_at_corpus_width (4 * bits + 3) bits N a ainv hb1 (le_refl _)
      (encode_to_mult_adapter_wellTyped_tight bits (4 * bits + 3) hb1 (le_refl _)))

/-- ★★★★★★ **THE PER-TRIP OBLIGATION `outerRelabel_modexpLoop` ASKS FOR.**
    Fed by `ControlLift.outerRelabel_control?` through `relabels_gateCom` — ⚠ NOT through
    `outerRelabel_control?_gate`, whose `Gate.ctrlBy` route answers `none` on every `.CCX`. -/
theorem cell_outerRelabel (dim m bits N aa ainv k : Nat) (hk : k < m)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim) :
    OuterRelabel dim (shCell dim m bits N aa ainv k)
      (ctrlRelabel k (Gate.applyNat (mcpTripG m bits N aa ainv k))) := by
  have hwt : Gate.WellTyped dim
      (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k))) :=
    mcp_shift_wt dim m bits N (mcpCst m N aa k) (mcpCst m N ainv k) hb1 hdim
  have h := (outerRelabel_control?
      (gateCom dim (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k))))
      (shCell dim m bits N aa ainv k)
      (Gate.applyNat
        (gateShift m (modmult_MCP_gate bits N (mcpCst m N aa k) (mcpCst m N ainv k))))
      (show k < dim by omega)
      (control?_gateCom_gateShift dim m k hk _)
      (leafWT_gateCom _ hwt) (relabels_gateCom _ hwt)).1
  rw [mcpTripG_gateShift m bits N aa ainv k] at h
  exact h

open Matrix in
open FormalRV.QParamSpec.CorpusShorRow.Modexp
  (loopCom mcpState modexpAcc shorLoop_carries_the_nparH_superposition) in
/-- ★★★★★★★ **THE CONTROLLED-MODEXP LOOP, CLOSED AT THE `.prog`'s OWN LOWERED CELLS.**

`shorLoop_carries_the_nparH_superposition` is the generic rule (its cell hypothesis is an
`OuterRelabel` per trip, BOUNDED by `k < m`); `cell_outerRelabel` discharges that hypothesis at the
cells `cell_lowers` actually produces from `50_Shor.prog`.  So this is the loop half of the
composition with NOTHING abstract left in it:

    `for 0 ≤ j < m: ctrl j: @ shift(m): modMulMCP(bits, N, a^(2^(m-1-j)) % N, …)`

carries the `nparH` superposition to the pre-QFT Shor state — control branch `x` paired with
`modexpAcc m N a m x` in the data band, work band back to `|0⟩`.

★ THE TRIP COUNT STAYS SYMBOLIC.  No unrolling, no per-`m` case split: the induction is on the
invariant, exactly as a loop rule should be. -/
theorem shorLoop_at_the_real_cells (dim m bits N aa ainv : Nat) (α : Nat → ℂ)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim)
    (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1) :
    c_eval (loopCom (shCell dim m bits N aa ainv) m)
        ((∑ x ∈ Finset.range (2 ^ m), α x • f_to_vec dim (mcpState m bits x 1))
          * (∑ y ∈ Finset.range (2 ^ m), α y • f_to_vec dim (mcpState m bits y 1))ᴴ)
      = (∑ x ∈ Finset.range (2 ^ m),
            α x • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
          * (∑ y ∈ Finset.range (2 ^ m),
            α y • f_to_vec dim (mcpState m bits y (modexpAcc m N aa m y)))ᴴ :=
  shorLoop_carries_the_nparH_superposition m bits N aa ainv
    (shCell dim m bits N aa ainv) α
    (fun j hj => cell_outerRelabel dim m bits N aa ainv j hj hb1 hdim)
    hb1 hN hN2 hinv

open Matrix in
open FormalRV.QParamSpec.CorpusShorRow.Modexp
  (loopCom mcpState modexpAcc bandOver_eq_mcpState) in
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (bandOver bandOver_eq_bandOverW) in
open FormalRV.QParam.Ex1 (hBandCom bandAssign hBandCom_makes_uniform_over) in
/-- ★★★★★★★ **`nparH(m,0)` THEN THE LOOP — THE FIRST TWO STATEMENTS OF `50_Shor.prog`, COMPOSED.**

The `assumes` state is `|0⟩_q[0,m) ⊗ |rev(bits,1)⟩_q[m,m+bits) ⊗ |0⟩`, i.e. `bandAssign m bits R`
with `R = rev(bits,1)` — the CONTROL band is `|0⟩` and the DATA band is already loaded.  That is
why the zero-background Hadamard theorem does not apply and
`Ex1.hBandCom_makes_uniform_over` had to exist.

Chain: `hBandCom_makes_uniform_over` (the layer on a loaded register) → `bandOver_eq_bandOverW`
(contiguous = wire-family) → `bandOver_eq_mcpState` (the corpus's big-endian `rev` IS the
arithmetic layer's encoding) → `shorLoop_at_the_real_cells` (the loop, symbolic trip count).

⇒ the output is the pre-QFT Shor state at the `.prog`'s own lowered circuit. -/
theorem nparH_then_loop (dim m bits N aa ainv R : Nat)
    (hR : R = revN bits 1) (hfit : 0 + m ≤ dim)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim)
    (hN : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1) :
    c_eval (Com.useq (hBandCom dim 0 m) (loopCom (shCell dim m bits N aa ainv) m))
        (f_to_vec dim (bandAssign m bits R) * (f_to_vec dim (bandAssign m bits R))ᴴ)
      = (∑ x ∈ Finset.range (2 ^ m),
            ((Real.sqrt 2 / 2 : ℂ)) ^ m
              • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
          * (∑ y ∈ Finset.range (2 ^ m),
            ((Real.sqrt 2 / 2 : ℂ)) ^ m
              • f_to_vec dim (mcpState m bits y (modexpAcc m N aa m y)))ᴴ := by
  have hbg : ∀ i, i < m → bandAssign m bits R (0 + i) = false := by
    intro i hi; simp only [bandAssign]; rw [if_neg]; omega
  have hmcp : ∀ x, FormalRV.QParam.Ex1W.bandOverW (bandAssign m bits R) (fun i => 0 + i) m x
      = mcpState m bits x 1 := by
    intro x
    rw [← bandOver_eq_bandOverW (bandAssign m bits R) 0 m x]
    exact bandOver_eq_mcpState m bits R 1 x hR
  rw [c_eval_useq, hBandCom_makes_uniform_over dim 0 (bandAssign m bits R) m hfit hbg]
  simp only [hmcp]
  -- ⚠ ONE `Finset.smul_sum`, not two: the ket and the bra carry the SAME term
  --   `(√2/2)^m • ∑ x, |mcpState m bits x 1⟩`, so a single `rw` discharges both and a
  --   second one has nothing left to match.
  rw [Finset.smul_sum]
  exact shorLoop_at_the_real_cells dim m bits N aa ainv
    (fun _ => ((Real.sqrt 2 / 2 : ℂ)) ^ m) hb1 hdim hN hN2 hinv

open Matrix in
open FormalRV.QParamSpec.CorpusShorRow.Modexp (mcpState bandOver_eq_mcpState) in
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (bandOver bandOver_eq_bandOverW) in
open FormalRV.QParamSpec.CorpusShor.QftInv
  (bketOver qftInvMat qftInvMat_acts_over ph revN_revN revN_lt) in
open FormalRV.QParamSpec.CorpusShor (revN) in
/-- ★ the loop's output state, in the form the parametric IQFT theorem reads. -/
theorem mcpState_is_a_bketOver (dim m bits R u v : Nat) (hR : R = revN bits u) :
    f_to_vec dim (mcpState m bits v u)
      = bketOver (FormalRV.QParam.Ex1.bandAssign m bits R) dim 0 m v := by
  rw [bketOver, ← bandOver_eq_bandOverW (FormalRV.QParam.Ex1.bandAssign m bits R) 0 m v,
      bandOver_eq_mcpState m bits R u v hR]

open Matrix in
open FormalRV.QParamSpec.CorpusShorRow.Modexp (mcpState) in
open FormalRV.QParamSpec.CorpusShor.QftInv
  (bketOver qftInvMat qftInvMat_acts_over ph revN_revN revN_lt) in
open FormalRV.QParamSpec.CorpusShor (revN) in
/-- ★★★★★★★ **`qftInv(m,0)` ON ONE BRANCH OF THE LOOP'S OUTPUT — AT THE REAL TEMPORARY STATE.**

⚠ This is the step the standalone `qftInv` row could NOT take.  That row's `assumes` is
`{{ |rev(n,x)⟩_q[base,base+n) }}`, and `Assertion.toVec` pins every unnamed wire to `|0⟩` — so it
speaks only about an EMPTY data band.  Here the data band holds `u` (it is `a^x mod N` at the call
site), and the statement is about THAT state.

★ Nothing had to be re-proved to get it: `qftInvMat_acts_over` is the same theorem the zero-background
`qftInvMat_acts` is now an instance of.  `revN_revN` supplies the index (`rev` is an involution on
`[0,2^m)`), which is why the branch label comes back as `revN m y`. -/
theorem qftInv_on_one_loop_branch (dim m bits R u x : Nat)
    (hR : R = revN bits u) (hfit : 0 + m ≤ dim) (hx : x < 2 ^ m) :
    qftInvMat dim 0 m * f_to_vec dim (mcpState m bits x u)
      = ∑ y ∈ Finset.range (2 ^ m),
          ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
            • f_to_vec dim (mcpState m bits (revN m y) u) := by
  rw [mcpState_is_a_bketOver dim m bits R u x hR]
  rw [show x = revN m (revN m x) from (revN_revN m x hx).symm]
  rw [qftInvMat_acts_over dim 0 m (FormalRV.QParam.Ex1.bandAssign m bits R) hfit
        (revN m x) (revN_lt m x)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [mcpState_is_a_bketOver dim m bits R u (revN m y) hR, revN_revN m x hx]

open Matrix in
open FormalRV.QParamSpec.CorpusShorRow.Modexp (mcpState modexpAcc) in
open FormalRV.QParamSpec.CorpusShor.QftInv
  (qftInvCom qftInvMat c_eval_qftInvCom ph revN_lt) in
open FormalRV.QParam.Ex1 (conj_pure) in
open FormalRV.QParamSpec.CorpusShor (revN) in
/-- ★★★★★★★ **`qftInv(m,0)` ON THE WHOLE LOOP OUTPUT.**  The state is ENTANGLED — control branch
    `x` is paired with `modexpAcc m N a m x` in the data band — so the layer is applied BRANCH BY
    BRANCH by `c_eval` linearity, each branch carrying its own data band as the background.  That
    is the composition the standalone `qftInv` row cannot express. -/
theorem qftInv_on_the_loop_output (dim m bits N aa : Nat) (α : ℂ) (hfit : 0 + m ≤ dim) :
    c_eval (qftInvCom dim 0 m)
        ((∑ x ∈ Finset.range (2 ^ m),
            α • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
          * (∑ x ∈ Finset.range (2 ^ m),
            α • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))ᴴ)
      = (∑ x ∈ Finset.range (2 ^ m), α • ∑ y ∈ Finset.range (2 ^ m),
            ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
              • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))
        * (∑ x ∈ Finset.range (2 ^ m), α • ∑ y ∈ Finset.range (2 ^ m),
            ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
              • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))ᴴ := by
  -- ★ prove the KET equation once; `conj_pure` puts it on both sides, so one rewrite closes both.
  have hket : qftInvMat dim 0 m
        * (∑ x ∈ Finset.range (2 ^ m),
            α • f_to_vec dim (mcpState m bits x (modexpAcc m N aa m x)))
      = ∑ x ∈ Finset.range (2 ^ m), α • ∑ y ∈ Finset.range (2 ^ m),
          ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
            • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_range] at hx
    rw [Matrix.mul_smul,
        qftInv_on_one_loop_branch dim m bits (revN bits (modexpAcc m N aa m x))
          (modexpAcc m N aa m x) x rfl hfit hx]
  rw [c_eval_qftInvCom, conj_pure, hket]

open FormalRV.QParamSpec.CorpusShorRow.Modexp (loopCom) in
open FormalRV.Examples.Grover.Spec.Read (recLoop recCell) in
/-- ★ one `mzInto` cell lowers to Grover's `recCell` — the same two-measurement term. -/
theorem mzInto_lowers_to_recCell (dim q r : Nat) (venv : VarEnv) :
    (Circ.mzInto (GExpr.lit q) (GExpr.lit r)).toBaseCom [] dim venv 0
      = some (recCell dim q r) := by
  -- ⚠ NOT `rfl`: the `.measure` arm emits `off + q` and `off = 0`, and `Nat.add` recurses on its
  --   SECOND argument, so `0 + q` is not definitionally `q` at a variable `q`.
  simp only [Circ.mzInto, Circ.toBaseCom, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.zero_add]
  rfl

open FormalRV.QParamSpec.CorpusShorRow.Modexp (loopCom) in
open FormalRV.Examples.Grover.Spec.Read (recLoop recCell) in
/-- ★ …and the whole record loop IS the generic left-associated chain, so
    `toBaseCom_unrollAsc_bounded` applies to it. -/
theorem recLoop_eq_loopCom (dim rec : Nat) :
    ∀ n, recLoop dim rec n = loopCom (fun k => recCell dim k (rec + k)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => show Com.useq _ _ = Com.useq _ _; rw [ih]

open FormalRV.Examples.Grover.Spec.Read (recLoop recCell recLoop_eq_foldl) in
/-- ★ ONE `mzInto` CELL AT WIRE **EXPRESSIONS** — the generalisation of
    `mzInto_lowers_to_recCell` (:587) that a call site needs, and it is a bare `rfl`.
    ⚠ The literal-wire version needed `Nat.zero_add` only because it PINNED `off = 0` and then
    wrote `recCell dim q r`; naming the emitted `off + q` removes the mismatch instead of
    repairing it. -/
theorem mzInto_lowers_to_recCell_at {dim : Nat} (aenv : ArrEnv) (venv : VarEnv)
    (off : Nat) (qE cE : GExpr) :
    (Circ.mzInto qE cE).toBaseCom aenv dim venv off
      = some (recCell dim (off + qE.eval venv aenv) (cE.eval venv aenv)) := rfl

open FormalRV.Examples.Grover.Spec.Read (recLoop recCell recLoop_eq_foldl) in
/-- ★★ **THE READOUT BAND LOWERS TO A FOLD OF `recCell`s — AT AN ARBITRARY GADGET ENVIRONMENT
    AND AN ARBITRARY QUBIT EXPRESSION.**  `Grover.Read.recordBand_lowers_eq`
    (GroverRead.lean:516) is exactly the `genv = groverGenv`, `qE = .lit 0` slice of this; Shor
    needs `shGadgets` and a `base` EXPRESSION, and those two freed parameters are the whole
    content of the generalisation — the proof script is unchanged. -/
theorem recordBandAt_lowers_eq {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv)
    (env venv : VarEnv) (g off : Nat) (nE qE cE : GExpr) :
    (elabAt genv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (qE.add (.var "i")) (cE.add (.var "i"))))).toBaseCom aenv dim venv off
      = some ((List.range (nE.eval env aenv - 0)).foldl
          (fun acc k => Com.useq acc
            (recCell dim (off + (qE.eval (("i", 0 + k) :: env) aenv + (0 + k)))
              (cE.eval (("i", 0 + k) :: env) aenv + (0 + k)))) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  exact FormalRV.Examples.Grover.Spec.lower_unrollAsc_eq (fun k => by
    rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl) _

open FormalRV.Examples.Grover.Spec.Read (recLoop recCell recLoop_eq_foldl) in
/-- ★★★★ **A `measurePhase` CALL LOWERS TO `recLoop`**, at arbitrary argument expressions.
    ⚠ `hbase` is not decoration: `recLoop dim rec n` releases wire `k`, so the callee's `base`
    must EVALUATE to `0`.  At a nonzero base the lowering is still a fold of `recCell`s — of
    `recCell dim (base + k) (cb + k)` — and that is not `recLoop`. -/
theorem measurePhase_call_lowers {dim : Nat} (env venv : VarEnv) (fu : Nat)
    (nE bE recE cbE : GExpr) (hbase : bE.eval env [] = 0) :
    (elabAt shGadgets [] (fu + 6) env
        (Circ.call "measurePhase" [nE, bE, recE, cbE]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (recLoop dim (cbE.eval env []) (nE.eval env [])) := by
  obtain ⟨d, hfind, hparams, hbody⟩ :=
    FormalRV.QParamSpec.CorpusShorRow.measurePhase_defines
  show (elabAt shGadgets [] (fu + 5 + 1) env _).toBaseCom [] dim venv 0 = _
  rw [FormalRV.QParam.elab_call_idM shGadgets [] (fu + 5) env hfind
        [nE, bE, recE, cbE] idm_isId, hparams, hbody]
  show (elabAt shGadgets [] (fu + 5) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.mzInto ((GExpr.lit (bE.eval env [])).add (.var "i"))
          ((GExpr.lit (cbE.eval env [])).add (.var "i"))))).toBaseCom [] dim venv 0 = _
  rw [recordBandAt_lowers_eq shGadgets [] env venv fu 0
        (.lit (nE.eval env [])) (.lit (bE.eval env [])) (.lit (cbE.eval env [])),
      recLoop_eq_foldl]
  congr 1
  show (List.range (nE.eval env [] - 0)).foldl
      (fun acc k => Com.useq acc
        (recCell dim (0 + (bE.eval env [] + (0 + k))) (cbE.eval env [] + (0 + k))))
      Com.cskip
    = (List.range (nE.eval env [])).foldl
      (fun acc k => Com.useq acc (recCell dim k (cbE.eval env [] + k))) Com.cskip
  simp only [Nat.sub_zero, Nat.zero_add, hbase]

open FormalRV.Examples.Grover.Spec.Read (recLoop) in
/-- ★★★★★ **`mpLoop_is_recLoop`** — the pin `RowClose.lean:43` has been citing since the file
    was written.  The `shor` program's OWN `measurePhase` call, at its own elaboration and its
    own lowering, IS Grover's record loop over `[rec+m, rec+2m)`. -/
theorem mpLoop_is_recLoop (dim m bits N aa ainv rec F : Nat) (venv : VarEnv) :
    (elabAt shGadgets [] (F + 6) (shorEnv m bits N aa ainv rec)
        (Circ.call "measurePhase"
          [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
           (GExpr.var "rec").add (GExpr.var "m")]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (recLoop dim (rec + m) m) :=
  measurePhase_call_lowers (dim := dim) (shorEnv m bits N aa ainv rec) venv F
    (.var "m") (.lit 0) (.var "rec") ((GExpr.var "rec").add (GExpr.var "m")) rfl

/- ─────────────────────────────────────────────────────────────────────────────
   WHY EACH STEP IS LICENSED (checked against the definitions, not the docstrings)

   1. `elab_call_idM` (Elab.lean:285) consumes one fuel and inlines the callee body with its
      formals replaced by LITERALS: n ↦ .lit m, base ↦ .lit 0, rec ↦ .lit rec, cb ↦ .lit (rec+m).
      Body/params come from `measurePhase_defines` (ProgramRow.lean:311).  The two `show`s are
      byte-for-byte the ones `kz_measurePhase_call` (ProgramRow.lean:420) already uses, which is
      why the definitional reductions they need are known to go through.
   2. `elab_forRange` (Elab.lean:367) unrolls to `unrollAsc` with the binder at `lo.eval + k`.
      Same step `shModLoop_lowers` (RowClose.lean:626) takes.
   3. Per trip: `Circ.mzInto q r = .seq (.measure q r) (.cif r (.X q))` (GateLang.lean:548).
      `Circ.toBaseCom` (GateLangLower.lean:67) emits, for `.measure`,
      `Com.meas (off + q.eval) (Com.embedU (BaseUCom.X (r.eval))) Com.cskip` — the record index is
      NOT shifted by `off` — and for `.cif r (.X q)`,
      `Com.meas (r.eval) (Com.embedU (BaseUCom.X (off + q.eval))) Com.cskip`; the `.seq` arm joins
      them with `Com.useq`.  That is `recCell dim (off + q.eval) (r.eval)` (GroverRead.lean:72)
      DEFINITIONALLY.
   4. `FormalRV.Examples.Grover.Spec.lower_unrollAsc_eq` (Grover.lean:1323) lifts the per-trip equation to the fold.  It
      demands `∀ k`, not `∀ k < n` — legitimate here because `mzInto` lowers unconditionally.
      The bounded `toBaseCom_unrollAsc_bounded` (RowClose.lean:611) is needed only where
      `Com.control?` can refuse, i.e. on the modmult loop, not on the readout.
   5. `recLoop_eq_foldl` (GroverRead.lean:489) puts `recLoop` in exactly that fold shape;
      `simp only [Nat.sub_zero, Nat.zero_add, hbase]` closes the index bookkeeping.

   Steps 2–5 are the proof of `grover_recordBand_is_recLoop` (GroverRead.lean:541) with the gadget
   env and the qubit expression freed.

   FUEL.  `shProgC_elab_split` (RowClose.lean:678) elaborates the tail `qftInv ⨾ measurePhase` at
   `F + 20 + 9 + 1`; one `elab_seq` leaves the call at `F + 29`.  The pin needs `fu + 6`, so
   `fu := F + 23`.  `F` is universally quantified in every row theorem on this lane.

   FALLBACK.  If the term-mode pin fails, the cause is the defeq
   `((GExpr.var "rec").add (.var "m")).eval (shorEnv …) [] ≡ rec + m`.  It does reduce —
   `envJ_m` (RowClose.lean:298) proves the same shape by `rfl` at a LONGER environment — but if
   elaboration balks, use `by exact measurePhase_call_lowers …` or
   `by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using measurePhase_call_lowers …`.
   ───────────────────────────────────────────────────────────────────────────── -/

/-! # §6  THE LOOP — `(R2_Residual)`, DISCHARGED

⚠ the cell hypothesis is **BOUNDED** (`∀ k < n`), matching `outerRelabel_modexpLoop`.  The two
shipped `toBaseCom_unrollAsc`s both demand `∀ k`, which is FALSE here past `k = m`. -/

theorem toBaseCom_unrollAsc_bounded {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) :
    ∀ n, (∀ k, k < n → (g k).toBaseCom aenv dim env off = some (cell k)) →
      (FormalRV.QParam.unrollAsc g n).toBaseCom aenv dim env off = some (loopCom cell n) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      rw [FormalRV.QParam.unrollAsc_succ]
      exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim aenv env off _ _
        _ _ (ih (fun k hk => h k (by omega))) (h n (by omega))

/-- ★★★★★ **THE CONTROLLED-MODMULT LOOP LOWERS**, to the left-associated chain of compiled
    trip cells.  (Not a hypothesis: `Com.control?` is shown to succeed at every trip.) -/
theorem shModLoop_lowers (dim m bits N aa ainv rec F : Nat) (venv : VarEnv) :
    (elabAt shGadgets [] (F + 20 + 10) (shorEnv m bits N aa ainv rec) shModLoop).toBaseCom
        [] dim venv 0
      = some (loopCom (shCell dim m bits N aa ainv) m) := by
  show (elabAt shGadgets [] (F + 29 + 1) (shorEnv m bits N aa ainv rec)
      (Circ.forRange "j" (GExpr.lit 0) (GExpr.var "m") shModCell)).toBaseCom [] dim venv 0 = _
  rw [FormalRV.QParam.elab_forRange]
  exact toBaseCom_unrollAsc_bounded [] venv 0 _ _ m
    (fun k hk => cell_lowers dim m bits N aa ainv rec F k hk venv)

/-- ★★★★★★ **(R2_Residual).**  The `shor` program's controlled-modmult loop, at its OWN
    elaboration and lowering, relabels every basis PAIR by `Modexp.modexpLoop`. -/
theorem shModLoop_outerRelabel (dim m bits N aa ainv rec F : Nat) (venv : VarEnv)
    (hb1 : 1 ≤ bits) (hdim : m + (4 * bits + 3) ≤ dim) (C2 : BaseCom dim)
    (hC2 : (elabAt shGadgets [] (F + 20 + 10) (shorEnv m bits N aa ainv rec) shModLoop).toBaseCom
        [] dim venv 0 = some C2) :
    OuterRelabel dim C2 (modexpLoop m bits N aa ainv m) := by
  have hEq : C2 = loopCom (shCell dim m bits N aa ainv) m :=
    Option.some.inj (hC2.symm.trans (shModLoop_lowers dim m bits N aa ainv rec F venv))
  subst hEq
  exact outerRelabel_modexpLoop m bits N aa ainv (shCell dim m bits N aa ainv) m
    (fun j hj => cell_outerRelabel dim m bits N aa ainv j hj hb1 hdim)

/-! # §7  THE TAIL (`qftInv ⨾ measurePhase`) ONLY HAS TO PRESERVE `ZeroAt`

⚠ This is the SAME `KZ` calculus `kz_shProgC` already runs, but at a WORK-BAND wire rather than a
band-3 one — and it applies there for exactly the same two reasons: `qftInv(m,0)` and
`measurePhase(m,0,rec,rec+m)` touch only `[0,m)` and the record slots `[rec+m, rec+2m)`, and a
work-band `q` is in neither. -/

theorem kz_tail (dim q m bits N aa ainv rec G : Nat) (hqm : m ≤ q)
    (hqrec : ∀ w : Nat, w < m → q ≠ rec + m + w) :
    KZ dim q [] (shorEnv m bits N aa ainv rec) 0
      (elabAt shGadgets [] (G + 9 + 1) (shorEnv m bits N aa ainv rec)
        (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0] (MapExpr.gen (GExpr.var "#i"))
          ⨾ Circ.call "measurePhase"
              [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
               (GExpr.var "rec").add (GExpr.var "m")] (MapExpr.gen (GExpr.var "#i")))) := by
  rw [FormalRV.QParam.elab_seq]
  refine kz_seq (kz_qftInv_call _ _ (G + 1) _ _ (fun w hw => ?_))
    (kz_measurePhase_call _ _ (G + 2) _ _ _ _ (fun w hw => ?_) (fun w hw => ?_))
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ 0 + w)
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using (by omega : q ≠ 0 + w)
  · have hwm : w < m := by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hw
    have hne := hqrec w hwm
    simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, shorEnv] using hne

/-! # §8  ★★★★★★ **GOAL 2 (`ShorWorkClean`), DISCHARGED** -/

/-- the program's lowering, split into `nparH ⨾ (loop ⨾ tail)` — a `rfl` (`elab_seq` is one). -/
theorem shProgC_elab_split (m bits N aa ainv rec F : Nat) :
    elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC
      = (elabAt shGadgets [] (F + 20 + 11) (shorEnv m bits N aa ainv rec)
            (Circ.call "nparH" [GExpr.var "m", GExpr.lit 0] (MapExpr.gen (GExpr.var "#i")))
          ⨾ (elabAt shGadgets [] (F + 20 + 10) (shorEnv m bits N aa ainv rec) shModLoop
              ⨾ elabAt shGadgets [] (F + 20 + 9 + 1) (shorEnv m bits N aa ainv rec)
                  (Circ.call "qftInv" [GExpr.var "m", GExpr.lit 0]
                      (MapExpr.gen (GExpr.var "#i"))
                    ⨾ Circ.call "measurePhase"
                        [GExpr.var "m", GExpr.lit 0, GExpr.var "rec",
                         (GExpr.var "rec").add (GExpr.var "m")]
                        (MapExpr.gen (GExpr.var "#i"))))) := rfl

/-- ★★★★★★ **THE OPEN HALF OF THE `shor` ROW, CLOSED.**  Generic in `dim m bits N a ainv rec R F`.
    Every hypothesis is either the block's own `requires` or the row's own reading of `R`. -/
theorem shorWorkClean_proved (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hRv : R = revN bits 1)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    ShorWorkClean dim m bits R C := by
  rw [shProgC_elab_split] at hC
  obtain ⟨Cn, Crest, hCn, hCrest, rfl⟩ := lower_seq_inv [] hC
  obtain ⟨C2, C3, hC2, hC3, rfl⟩ := lower_seq_inv [] hCrest
  have hCn' : Cn = hBandCom dim 0 m :=
    Option.some.inj (hCn.symm.trans
      (FormalRV.QParamSpec.CorpusShorRow.NparHPin.nparH_call_lowers_at_shor dim (F + 20 + 8) m
        (shorEnv m bits N aa ainv rec) (shorEnv m bits N aa ainv rec) rfl))
  subst hCn'
  intro q hq1 hq2
  refine shorWorkClean_wire_of_modexp dim m bits N aa ainv R q (by omega) (by omega) hq1
    hbits hN h2N hinv hRv C2 C3
    (shModLoop_outerRelabel dim m bits N aa ainv rec F _ hbits (by omega) C2 hC2)
    (kz_tail dim q m bits N aa ainv rec (F + 20) (by omega) (fun w hw => by omega) C3 hC3)

/-! # §9  ★★★★★★ **THE ROW** -/

/-- ★★★★★★ **`shor`, THE PROGRAM ROW OF `50_Shor.prog`.**

    Generic in `de, Fs, c, dim, m, bits, N, a, ainv, rec, R, F` and the command `C`.  The
    hypotheses are, in order: the block's own `requires` (`1 ≤ bits`, the record/dimension
    budget, `1 < N`, `2N ≤ 2^bits`, `(a·ainv) % N = 1`), the row's own `R = rev(bits,1)` (the
    value its `assumes` writes — `Modexp.shor_R_is_revN` proves the corpus's binder produces
    exactly it), the six `SExpr.evalF` readings `shor_row_one_goal` already carried, and the
    lowering.  **No hypothesis carries the band-2 obligation** — `shorWorkClean_proved` is a
    theorem, not an argument. -/
theorem shor_correct (de : DefEnv) (Fs : Nat) (c : Ctx)
    (dim m bits N aa ainv rec R F : Nat) (C : BaseCom dim)
    (hbits : 1 ≤ bits) (hrec : m + 4 * bits + 3 ≤ rec) (hdim : rec + m + m ≤ dim)
    (hN : 1 < N) (h2N : 2 * N ≤ 2 ^ bits) (hinv : (aa * ainv) % N = 1)
    (hRv : R = revN bits 1)
    (hm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "m") = (m : ℂ))
    (hmb : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "m").add (SExpr.var "bits")) = ((m + bits : Nat) : ℂ))
    (hd : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z) (SExpr.var "dim") = (dim : ℂ))
    (hw : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      (((SExpr.var "m").add ((SExpr.lit 4).mul (SExpr.var "bits"))).add (SExpr.lit 3))
        = ((m + 4 * bits + 3 : Nat) : ℂ))
    (hrm : ∀ z : ℂ, SExpr.evalF de Fs (c.withVar "r" z)
      ((SExpr.var "rec").add (SExpr.var "m")) = ((rec + m : Nat) : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF de Fs (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R)
    (hC : (elabAt shGadgets [] (F + 20 + 12) (shorEnv m bits N aa ainv rec) shProgC).toBaseCom
            [] dim (shorEnv m bits N aa ainv rec) 0 = some C) :
    specTriple shShorReq de Fs c dim C :=
  shor_row_one_goal de Fs c dim m bits N aa ainv rec R F C hbits hrec hdim
    hm hmb hd hw hrm hR hC
    (shorWorkClean_proved dim m bits N aa ainv rec R F C hbits hrec hdim hN h2N hinv hRv hC)

/-! # §10  ⚠⚠ ANTI-VACUITY

Four things could make the above green and empty, and each gets a witness:
  (a) the loop might not LOWER at all — `KZ`/`ShorWorkClean` both read `∀ C, lowering = some C → …`,
      and `Circ.toBaseCom`'s `.ctrl` arm returns `none` whenever `Com.control?` refuses;
  (b) `Com.control?` might refuse at some trip — §2's bound `k < m` is what rules that out, and a
      NEGATIVE control shows the bound is not decoration;
  (c) the relabel might be the IDENTITY, making (R2) a statement about a channel that does nothing;
  (d) `hRv : R = rev(bits,1)` might be an extra assumption rather than the row's own binder. -/

/-- (a) ★★★★★ **THE WHOLE OF GOAL 2, AT A REAL LOWERING**, at the smallest `requires`-legal
    setting (`m=4, bits=3, N=3, a=2, ainv=2, rec=19, dim=27`, forced by the block's own
    `requires`).  `0 < comOps C` rules out the empty command. -/
theorem sh_workClean_at_the_smallest_legal_setting :
    ∃ C : BaseCom 27,
      (elabAt shGadgets [] (8 + 20 + 12) (shorEnv 4 3 3 2 2 19) shProgC).toBaseCom
        [] 27 (shorEnv 4 3 3 2 2 19) 0 = some C
      ∧ 0 < FormalRV.QParamSpec.comOps C
      ∧ ShorWorkClean 27 4 3 (revN 3 1) C := by
  obtain ⟨C, hC, hops⟩ := sh_rowC_at_the_smallest_legal_setting
  exact ⟨C, hC, hops,
    shorWorkClean_proved 27 4 3 3 2 2 19 (revN 3 1) 8 C (by omega) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num) rfl hC⟩

/-- (a′) ★★★ …and the LOOP itself lowers and relabels — so `Com.control?` really did succeed at
    all four trips, on a body of 722 gates full of Toffolis. -/
theorem sh_loop_relabels_at_the_smallest_legal_setting :
    ∃ C2 : BaseCom 27,
      (elabAt shGadgets [] (8 + 20 + 10) (shorEnv 4 3 3 2 2 19) shModLoop).toBaseCom
        [] 27 (shorEnv 4 3 3 2 2 19) 0 = some C2
      ∧ 0 < FormalRV.QParamSpec.comOps C2
      ∧ OuterRelabel 27 C2 (modexpLoop 4 3 3 2 2 4) := by
  obtain ⟨C2, hC2, hops⟩ := sh_loop_lowers_at_the_smallest_legal_setting
  exact ⟨C2, hC2, hops,
    shModLoop_outerRelabel 27 4 3 3 2 2 19 8 _ (by omega) (by omega) C2 hC2⟩

/-- (b) ⚠⚠ **THE NEGATIVE CONTROL FOR §2** — drop `k < m` and `Com.control?` REFUSES.  At `m = 1`,
    `G = X 0`, the shifted gate is `X 1` and the control wire `1` is inside its own footprint, so
    the compile is `none` and the cell would not lower.  ⇒ the bound is load-bearing. -/
theorem control?_gateCom_gateShift_needs_the_bound :
    Com.control? 1 (gateCom 4 (gateShift 1 (Gate.X 0))) = (none : Option (BaseCom 4)) :=
  Com.control?_embedU_of_mem 1 (BaseUCom.X 1) (by simp [BaseUCom.X])

/-- (c) ⚠⚠ **THE RELABEL IS NOT THE IDENTITY** at that setting — `Modexp.modexpLoop_moves_the_state`
    restated at the wire it moves, so (R2) is not about a channel that does nothing. -/
theorem sh_loop_is_not_the_identity :
    modexpLoop 4 3 3 2 2 4 (mcpState 4 3 8 1) 6 ≠ mcpState 4 3 8 1 6 :=
  modexpLoop_moves_the_state.2.2.2

/-- (d) ⚠⚠ **`hRv` IS THE ROW'S OWN BINDER, NOT AN EXTRA ASSUMPTION.**  At the corpus's own
    `shDefs` and the fuel `Audit/Vanilla/Proof.lean` states its `rev` value at, `shor_correct`'s
    `hRv` is DERIVED from `hR` — the same hypothesis `shor_row_one_goal` already carried. -/
theorem shor_hRv_from_the_rows_own_binder (F : Nat) (c : Ctx) (bits R : Nat)
    (hn : ∀ z : ℂ, SExpr.evalF shDefs (F + (bits + 1)) (c.withVar "r" z)
      (SExpr.var "bits") = (bits : ℂ))
    (hR : ∀ z : ℂ, toN (SExpr.evalF shDefs (F + (bits + 2)) (c.withVar "r" z)
      (SExpr.app "rev" [SExpr.var "bits", SExpr.lit 1])) = R) :
    R = revN bits 1 := by
  rw [← hR 0]
  exact Modexp.shor_R_is_revN F (c.withVar "r" 0) bits (hn 0)

/-- (e) ★ **§1 IS STRICTLY STRONGER THAN THE SHIPPED COLLAPSE**, and fires on `modMulMCP`'s own
    body: the lowering IS a `gateCom`, not merely `c_equiv` to a single `Com.embedU`. -/
theorem slEmbed_gateCom_fires_on_modMulMCP :
    (Circ.embed (GExpr.lit 4)
      (elabAt shGadgets [] (0 + 27) ([] : VarEnv)
        (Circ.call "modMulMCP" [GExpr.lit 1, GExpr.lit 1, GExpr.lit 0, GExpr.lit 0]
          MapExpr.idM))).toBaseCom [] 19 [] 0
      = some (gateCom 19 (gateShift 4 (modmult_MCP_gate 1 1 0 0))) :=
  cell_body_lowers 19 4 1 1 0 0 0 [] []

end FormalRV.QParamSpec.CorpusShorRow.WireA

/-! # `#print axioms` -/

#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shorLoop_at_the_real_cells
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.foldl_gateCom_shift
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.foldr_gateCom_shift
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.slEmbed_toBaseCom_gateCom
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.control?_gateCom_gateShift
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shModLoop_eq
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.envJ_j
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.envJ_cst
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.envJ_cstinv
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.elab_shModCell
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.cell_body_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.cell_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.mcp_shift_wt
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.cell_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.toBaseCom_unrollAsc_bounded
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shModLoop_lowers
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shModLoop_outerRelabel
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.kz_tail
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shProgC_elab_split
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shorWorkClean_proved
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shor_correct
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.sh_workClean_at_the_smallest_legal_setting
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.sh_loop_relabels_at_the_smallest_legal_setting
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.control?_gateCom_gateShift_needs_the_bound
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.sh_loop_is_not_the_identity
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.shor_hRv_from_the_rows_own_binder
#print axioms FormalRV.QParamSpec.CorpusShorRow.WireA.slEmbed_gateCom_fires_on_modMulMCP
